//! `match`: the arms that test and take apart a value of any type, tried
//! in order, and whether together they match every value. What a pattern
//! matches, how many cases or values a type has and how a case is written,
//! `pattern` and the type itself say; `match` names no type.

use std::num;
use std::slice;

use rustc_hash::FxHashSet;

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use mir::constant;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::builder;
use crate::destructure;
use crate::expression::expected::Target;
use crate::pattern;

/// The pattern every value matches, for a part a pattern does not test.
const EVERY: &pattern::Matches = &pattern::Matches::Every;

/// What tells apart the values of one type that rows of patterns are
/// split by: a case, by its place; a value; or, of a struct, array or
/// tuple, its one shape, read part by part at these places.
enum Split<'m> {
    Case(u32),
    Value(&'m constant::Value),
    Shape(Vec<u64>),
}

/// Whether `row`, patterns of values one after another, matches values
/// that no row of `rows` matches: asked of each arm against the arms
/// before it, and of `_` after the last. Each pattern is split by what it
/// tells apart, and a part that only `_` tests in a row matches every value.
fn matches_more(rows: &[Vec<&pattern::Matches>], row: &[&pattern::Matches]) -> bool {
    // Once no earlier pattern matches this prefix, the rest cannot change the answer.
    if rows.is_empty() {
        return true;
    }
    let Some(&first) = row.first() else {
        return false;
    };
    // A part at a time: a pattern of many parts is a deep recursion.
    source::grow_stack(|| {
        let firsts = || rows.iter().map(|row| row[0]);
        let shape = |parts: &[(u64, pattern::Matches)]| {
            let mut places: Vec<u64> = parts.iter().map(|&(place, _)| place).collect();
            for first in firsts() {
                if let pattern::Matches::Shape(parts) = first {
                    places.extend(parts.iter().map(|&(place, _)| place));
                }
            }
            places.sort_unstable();
            places.dedup();
            Split::Shape(places)
        };
        let more_in = |split: &Split<'_>| {
            let split_rows: Vec<Vec<&pattern::Matches>> = rows
                .iter()
                .filter_map(|row| split_row(row, split))
                .collect();
            let split = split_row(row, split).expect("a row splits by what its first pattern is");
            matches_more(&split_rows, &split)
        };
        match first {
            pattern::Matches::Case { place, .. } => more_in(&Split::Case(*place)),
            pattern::Matches::Value { value, .. } => more_in(&Split::Value(value)),
            pattern::Matches::Shape(parts) => more_in(&shape(parts)),
            pattern::Matches::Every => {
                // Every case or listed value the rows test, when they test all.
                let mut cases = FxHashSet::default();
                let mut values = FxHashSet::default();
                let mut count = None;
                for first in firsts() {
                    match first {
                        pattern::Matches::Shape(_) => return more_in(&shape(&[])),
                        pattern::Matches::Case {
                            place, cases: of, ..
                        } => {
                            cases.insert(*place);
                            count = Some(*of as u128);
                        }
                        pattern::Matches::Value {
                            value,
                            of: Some(of),
                        } => {
                            values.insert(value);
                            count = Some(*of);
                        }
                        pattern::Matches::Value { of: None, .. } | pattern::Matches::Every => {}
                    }
                }
                // The rows that take any value here match each value too: when
                // they cover the rest, no value needs a look of its own.
                let rest: Vec<Vec<&pattern::Matches>> = (rows.iter())
                    .filter(|row| matches!(row[0], pattern::Matches::Every))
                    .map(|row| row[1..].to_vec())
                    .collect();
                if !matches_more(&rest, &row[1..]) {
                    return false;
                }
                // Else, when the rows test every case or listed value, one of
                // them must match more; when some is left, it does.
                let tested = cases.len().max(values.len()) as u128;
                if count.is_some_and(|count| tested == count) {
                    return (cases.into_iter().map(Split::Case))
                        .chain(values.into_iter().map(Split::Value))
                        .any(|split| more_in(&split));
                }
                true
            }
        }
    })
}

/// A pattern must split by itself, even for NaN. Signed zeros match each
/// other too, including inside a slice's elements.
fn same_value(left: &constant::Value, right: &constant::Value) -> bool {
    match (left, right) {
        (constant::Value::Float(a), constant::Value::Float(b)) => {
            a == b || f64::from_bits(*a) == f64::from_bits(*b)
        }
        (constant::Value::Reference(a), constant::Value::Reference(b)) => same_value(a, b),
        (constant::Value::Aggregate(a), constant::Value::Aggregate(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(a, b)| same_value(a, b))
        }
        _ => left == right,
    }
}

/// `row` with its first pattern split by `split`: in its place, what that
/// pattern matches inside it; `None` when it matches none of it.
fn split_row<'m>(
    row: &[&'m pattern::Matches],
    split: &Split<'_>,
) -> Option<Vec<&'m pattern::Matches>> {
    let (&first, rest) = row.split_first().expect("a row to split has patterns");
    let mut inside: Vec<&pattern::Matches> = match (first, split) {
        (pattern::Matches::Every, Split::Shape(places)) => vec![EVERY; places.len()],
        (pattern::Matches::Every, Split::Case(_)) => vec![EVERY],
        (pattern::Matches::Every, Split::Value(_)) => Vec::new(),
        (pattern::Matches::Case { place, payload, .. }, Split::Case(split)) => {
            if place != split {
                return None;
            }
            vec![&**payload]
        }
        (pattern::Matches::Value { value, .. }, Split::Value(split)) => {
            if !same_value(value, split) {
                return None;
            }
            Vec::new()
        }
        (pattern::Matches::Shape(parts), Split::Shape(places)) => (places.iter())
            .map(|place| {
                (parts.iter())
                    .find(|&&(part, _)| part == *place)
                    .map_or(EVERY, |(_, matches)| matches)
            })
            .collect(),
        _ => unreachable!("the patterns of one value split the same way"),
    };
    inside.extend_from_slice(rest);
    Some(inside)
}

/// One arm of a `match`, checked: what it tests, if anything, and its
/// block, with its bindings first.
struct Arm {
    test: Option<Id<thir::Expr>>,
    block: Id<thir::Block>,
}

/// `match subject { arms }`, written at `span`: the arms, in order, as
/// tests and blocks, each arm's value the tail of its block:
///
/// ```text
/// { place subject = <subject>;
///   if subject is A { let x = subject.A; value } else if ... else { value } }
/// ```
///
/// Its value is the arms' (`ThirBuilder::check_way`), checked against
/// `target`.
///
/// `destructure::subject` prepares one subject for all tests and bindings.
/// `match &x` and `match &mut x` give each name a reference into the
/// value. The subject may be of any type. Every value must be matched: by a
/// last `_` or name, or arm by arm, every case of a type with cases or
/// every value of one whose values can be listed. An arm that matches
/// nothing new is an error. The last arm needs no test, as nothing else is
/// left.
pub(crate) fn check_match(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    subject: Id<ast::Expr>,
    arms: List<ast::MatchArm>,
    target: &mut Target<'_>,
    span: Span,
) -> thir::Expr {
    let checked = builder.add_expr(subject, None);
    let subject_span = builder.body.exprs.span(checked);
    let ty = builder.body.exprs[checked].ty;
    let holder = builder.body.add_empty_block(Some(builder.block), span);
    let outer = std::mem::replace(&mut builder.block, holder);
    let mut statements: Vec<num::NonZeroU32> = Vec::new();
    let subject = destructure::subject(builder, checked, &mut statements);
    // An invalid one was reported.
    let subject = (ty != semantic_types::TypeId::INVALID).then_some(subject);
    let checked_arms = check_arms(builder, subject, subject_span, arms, target);
    let ways = checked_arms.iter().map(|arm| builder.block_type(arm.block));
    let ty = builder.choice_type(ways, target.result());
    // From the last arm to the first, each `else` the arms after it.
    let mut otherwise: Option<Id<thir::Expr>> = None;
    for arm in checked_arms.into_iter().rev() {
        let block_span = builder.body.blocks.span(arm.block);
        let kind = match arm.test {
            Some(condition) => thir::ExprKind::If {
                condition,
                then: arm.block,
                otherwise,
            },
            None => thir::ExprKind::Block(arm.block),
        };
        let step = builder.body.add(thir::Expr { ty, kind }, block_span);
        target.join(step);
        otherwise = Some(step);
    }
    builder.block = outer;
    builder.body.blocks[holder].statements = builder.body.children.lists.add(&statements);
    builder.body.blocks[holder].tail = otherwise;
    thir::Expr {
        ty,
        kind: thir::ExprKind::Block(holder),
    }
}

/// The arms `arms` of a `match` of `subject`, written at `subject_span`,
/// checked in order, with what they match reported: an arm that matches
/// nothing new, and the cases no arm matches, unless an arm's pattern has
/// an error, as what it would match is not known. After an error in the
/// subject, the arms' values are still checked. Each arm's value is
/// checked against `target` (`ThirBuilder::check_way`).
fn check_arms(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    subject: Option<destructure::Subject>,
    subject_span: Span,
    arms: List<ast::MatchArm>,
    target: &mut Target<'_>,
) -> Vec<Arm> {
    let tree = &builder.checker.module().ast;
    let mut reachable = Vec::with_capacity(arms.len());
    // A case still tests the subject, but a bare T has no set of cases yet.
    let coverage = subject.filter(|subject| {
        !builder.checker.tables.types[builder.body.exprs[subject.place].ty].is_decided_per_copy()
    });
    let mut pattern_failed = false;
    let mut checked = Vec::with_capacity(arms.len());
    for arm in tree.children.lists.items(arms) {
        let ast::MatchArm { pattern, body } = tree.children.match_arms[arm];
        let pattern_span = tree.patterns.span(pattern);
        // A value that is no block is the tail of one of its own, which
        // holds the arm's names.
        let written = match tree.exprs[body] {
            ast::Expr::Block(block) => tree.blocks[block],
            _ => ast::Block {
                statements: List::EMPTY,
                tail: Some(body),
            },
        };
        let enclosing = builder.open_block(tree.exprs.span(body));
        let visible_from = builder.body.blocks.span(builder.block).start;
        let Some(subject) = subject else {
            pattern::declare_unknown_arm_names(builder, pattern, visible_from);
            let block = builder.close_block(written, enclosing, &[], target);
            checked.push(Arm { test: None, block });
            continue;
        };
        // Only a place needs a use span per arm. A wide constant can be large.
        let place = match &builder.body.exprs[subject.place].kind {
            thir::ExprKind::Constant(_) => subject.place,
            _ => builder
                .body
                .add(builder.body.exprs[subject.place].clone(), pattern_span),
        };
        let binds = destructure::Binds {
            lends: subject.lends,
            visible_from,
        };
        let pattern = pattern::check_pattern(builder, place, pattern, binds);
        pattern_failed |= pattern.is_none();
        // One that failed is reported, and what it matches is not known.
        let (test, bindings) = match pattern {
            Some(pattern::CheckedPattern {
                test,
                mut bindings,
                matches,
            }) => {
                if coverage.is_some() {
                    record_coverage(builder.checker, &mut reachable, pattern_span, matches);
                }
                // The last arm needs no test, even when it is the only one.
                if arms.len() == 1 {
                    subject.locate_if_ignored(builder.body, &mut bindings);
                }
                (test, bindings)
            }
            None => (None, Vec::new()),
        };
        let block = builder.close_block(written, enclosing, &bindings, target);
        checked.push(Arm { test, block });
    }
    let Some(subject) = coverage.filter(|_| !pattern_failed) else {
        return checked;
    };
    let missing = missing_cases(
        builder.checker,
        builder.body.exprs[subject.place].ty,
        &reachable,
    );
    if !missing.is_empty() {
        let message = format!("`match` does not handle {}", missing.join(", "));
        builder.checker.report(
            Diagnostic::new(diagnostics::MISSING_CASE, message)
                .label(builder.checker.current_declaration(), subject_span, "")
                .help(
                    "handle the missing values or add a final `_` arm",
                    Vec::new(),
                ),
        );
    } else if let Some(last) = checked.last_mut() {
        last.test = None;
    }
    checked
}

fn arm_rows(arms: &[(Span, pattern::Matches)]) -> Vec<Vec<&pattern::Matches>> {
    arms.iter().map(|(_, matches)| vec![matches]).collect()
}

fn record_coverage(
    checker: &mut Checker<'_, '_>,
    reachable: &mut Vec<(Span, pattern::Matches)>,
    span: Span,
    matches: pattern::Matches,
) {
    let rows = arm_rows(reachable);
    if matches_more(&rows, &[&matches]) {
        reachable.push((span, matches));
        return;
    }

    let owner = checker.current_declaration();
    let message = "unreachable pattern: earlier arms cover every value it matches";
    let mut error = Diagnostic::new(diagnostics::UNREACHABLE_ARM, message).label(owner, span, "");
    // Several arms together can cover a pattern that none covers alone.
    if let Some(index) = rows
        .iter()
        .position(|row| rows.len() == 1 || !matches_more(slice::from_ref(row), &[&matches]))
    {
        error = error.label(owner, reachable[index].0, "already matched here");
    }
    checker.report(error);
}

/// Name the missing value or cases when possible, otherwise name the type.
fn missing_cases(
    checker: &Checker<'_, '_>,
    ty: semantic_types::TypeId,
    reachable: &[(Span, pattern::Matches)],
) -> Vec<String> {
    let rows = arm_rows(reachable);
    if !matches_more(&rows, &[EVERY]) {
        return Vec::new();
    }
    if let [(_, only)] = reachable
        && let Some(missing) = only.other_value()
    {
        return vec![format!("`{missing}`")];
    }
    if !matches!(reachable.first(), Some((_, pattern::Matches::Case { .. }))) {
        return vec![format!("every `{}`", checker.type_text(ty))];
    }
    // Named by the type, not an alias of it, as the user writes a case.
    let types = &checker.tables.types;
    let ty = types.real(ty);
    let names: Vec<String> = if let Some(definition) = types[ty].definition() {
        let type_text = checker.type_text(ty);
        let file = &checker.modules[definition.module.index()].ast.file;
        let entry = model::program::entry(checker.modules, definition);
        let cases = entry.cases().expect("a type matched by case has cases");
        (cases.iter())
            .map(|case| format!("{type_text}::{}", case.text(file)))
            .collect()
    } else {
        let cases = types
            .builtin_cases(ty)
            .expect("a type matched by case has cases");
        cases.iter().map(ToString::to_string).collect()
    };
    (names.into_iter().zip(0..))
        .filter_map(|(name, place)| {
            let inside: Vec<Vec<&pattern::Matches>> = (rows.iter())
                .filter_map(|row| split_row(row, &Split::Case(place)))
                .collect();
            if inside.is_empty() {
                Some(format!("`{name}`"))
            } else if matches_more(&inside, &[EVERY]) {
                Some(format!("all of `{name}`"))
            } else {
                None
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    //! Coverage by parts.

    use std::fmt::Write;

    use crate::testing;

    /// Arms that each test one part of a wide tuple: `(true, _, ...)` and
    /// `(false, _, ...)` cover it, so every arm after them never runs. The
    /// check takes time linear in the parts, not one look per combination of
    /// their values, which at 24 parts would take minutes.
    #[test]
    fn wide_shapes() {
        const PARTS: usize = 24;
        let mut arms = String::new();
        for place in 0..PARTS {
            for value in ["true", "false"] {
                let mut parts = vec!["_"; PARTS];
                parts[place] = value;
                _ = writeln!(arms, "({}) => {{}}", parts.join(", "));
            }
        }
        let tuple = vec!["bool"; PARTS].join(", ");
        let text = format!("fn f(p: ({tuple})) {{ match p {{ {arms} }} }}");
        let (_, reported) = testing::bodies(&text);
        let never_runs = (reported.iter())
            .filter(|(code, ..)| *code == "T0047")
            .count();
        assert_eq!((never_runs, reported.len()), (2 * PARTS - 2, 2 * PARTS - 2));
    }
}
