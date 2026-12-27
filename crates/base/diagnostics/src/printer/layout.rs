//! Laying a diagnostic out: the snippets of source it shows, grouped by file
//! and nearby lines, and the rows its marks are drawn in under each line.

use std::ops::Range;
use std::sync::Arc;

use source::SourceFile;
use source::SourceMap;
use source::Span;

use crate::Diagnostic;
use crate::printer::Mark;
use crate::printer::MarkedLine;
use crate::printer::Snippet;
use crate::printer::Stroke;
use crate::printer::cell_width;

/// Arranges the labels of `d` by file: the primary label's file first, then the
/// others by name; lines in order; on a line, marks from left to right with the
/// primary one first. Labels on exactly the same span are drawn once. `map`
/// finds each label's file.
pub(crate) fn snippets<'d>(d: &'d Diagnostic, map: &'d SourceMap) -> Vec<Snippet<'d>> {
    let mut snippets: Vec<Snippet> = Vec::new();
    for (index, label) in d.labels.iter().enumerate() {
        let (file, span) = map.locate(&label.at);
        let at = if let Some(at) = snippets.iter().position(|s| Arc::ptr_eq(s.file, file)) {
            at
        } else {
            snippets.push(Snippet {
                file,
                line: 0,
                column: 0,
                lines: Vec::new(),
            });
            snippets.len() - 1
        };
        let snippet = &mut snippets[at];
        let span = clamp(file, span);
        let (start_line, start_column) = file.position(span.start as usize);
        let (end_line, end_column) = file.position(span.end as usize);
        if snippet.line == 0 || index == 0 {
            (snippet.line, snippet.column) = (start_line, start_column);
        }
        // A mark over several lines is drawn on its first and last: a line
        // between shows only its own marks, and is left out (`...`) without.
        let last = (end_line > start_line).then_some(end_line);
        for number in std::iter::once(start_line).chain(last) {
            let mut mark = Mark {
                span,
                start: if number == start_line {
                    start_column
                } else {
                    1
                },
                end: 0,
                label: index,
                messages: Vec::new(),
            };
            if number == end_line {
                mark.end = end_column;
                if !label.message.is_empty() {
                    mark.messages.push(&label.message);
                }
            }
            match snippet.lines.iter_mut().find(|l| l.number == number) {
                Some(line) => line.marks.push(mark),
                None => snippet.lines.push(MarkedLine {
                    number,
                    marks: vec![mark],
                }),
            }
        }
    }
    for snippet in &mut snippets {
        snippet.lines.sort_by_key(|l| l.number);
        for line in &mut snippet.lines {
            line.marks.sort_by_key(|m| (m.start, m.label));
            line.marks = merge_same_span(std::mem::take(&mut line.marks));
        }
    }
    if snippets.len() > 1 {
        snippets[1..].sort_by(|a, b| a.file.path.cmp(&b.file.path));
    }
    snippets
}
/// Groups that can share an underline row without hiding their endpoints.
/// Two secondary marks that touch also need separate rows in plain text:
/// otherwise two adjacent underlines of the same glyph look like one.
pub(crate) fn mark_rows<'a>(
    text: &str,
    marks: &'a [Mark],
    cells: &[Range<usize>],
) -> Vec<Vec<Stroke<'a>>> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (index, range) in cells.iter().enumerate() {
        let fits = |other: usize| {
            let taken = &cells[other];
            let different_glyph = marks[index].label == 0 || marks[other].label == 0;
            range.end < taken.start
                || taken.end < range.start
                || (different_glyph && (range.end == taken.start || taken.end == range.start))
                || (range.start < taken.start && taken.end < range.end)
                || (taken.start < range.start && range.end < taken.end)
        };
        match groups
            .iter_mut()
            .find(|group| group.iter().copied().all(fits))
        {
            Some(group) => group.push(index),
            None => groups.push(vec![index]),
        }
    }

    let width = cells.iter().map(|range| range.end).max().unwrap_or(0);
    let mut blank = Vec::with_capacity(width);
    for c in text.chars() {
        if blank.len() >= width {
            break;
        }
        blank.extend(std::iter::repeat_n(
            c.is_whitespace(),
            cell_width(c, blank.len()),
        ));
    }
    groups
        .iter()
        .flat_map(|group| mark_group(marks, cells, group, &blank))
        .collect()
}

/// One underline row and its messages: each cell shows the shortest mark
/// over it, `^` for the primary
/// place, `~` for a mark that holds another, `-` for the rest. The mark the
/// row ends with writes its messages after it; every other mark with a
/// message hangs it under a `|`. A `|` drops from a cell its own mark draws
/// over a character, not next to another `|`: its first such cell, or its
/// last for a primary place that holds other marks, so its message comes
/// before theirs. Marks with the fewest cells choose first. The
/// rightmost `|` ends first, so no message crosses one.
fn mark_group<'a>(
    marks: &'a [Mark],
    cells: &[Range<usize>],
    group: &[usize],
    blank: &[bool],
) -> Vec<Vec<Stroke<'a>>> {
    let width = group
        .iter()
        .map(|&index| cells[index].end)
        .max()
        .unwrap_or(0);
    let mut drawn: Vec<Option<usize>> = vec![None; width];
    for &index in group {
        let range = &cells[index];
        for cell in range.clone() {
            if drawn[cell].is_none_or(|other| range.len() < cells[other].len()) {
                drawn[cell] = Some(index);
            }
        }
    }
    let holds = |index: usize| {
        group.iter().copied().any(|other| {
            cells[index].start < cells[other].start && cells[other].end < cells[index].end
        })
    };
    let glyph = |index: usize| match marks[index].label {
        0 => "^",
        _ if holds(index) => "~",
        _ => "-",
    };
    let mut row: Vec<Stroke<'a>> = Vec::new();
    for (cell, index) in drawn.iter().enumerate() {
        let Some(index) = *index else {
            continue;
        };
        let label = marks[index].label;
        match row.last_mut() {
            Some(run) if run.label == label && run.cell + run.length == cell => run.length += 1,
            _ => row.push(Stroke {
                cell,
                glyph: glyph(index),
                length: 1,
                label,
                message: None,
            }),
        }
    }
    let Some(&Some(last)) = drawn.last() else {
        return Vec::new();
    };
    if let Some(run) = row.last_mut() {
        run.message = marks[last].messages.first().copied();
    }

    let own = |index: usize, cell: usize| drawn[cell] == Some(index);
    let mut hanging: Vec<usize> = group
        .iter()
        .copied()
        .filter(|&index| index != last && !marks[index].messages.is_empty())
        .collect();
    hanging.sort_by_key(|&index| {
        cells[index]
            .clone()
            .filter(|&cell| own(index, cell))
            .count()
    });
    let mut anchors: Vec<(usize, usize)> = Vec::new(); // (cell, mark)
    for index in hanging {
        let pick = |fits: &dyn Fn(usize) -> bool| {
            let mut found = cells[index].clone().filter(|&cell| fits(cell));
            match marks[index].label {
                0 if holds(index) => found.next_back(),
                _ => found.next(),
            }
        };
        let character =
            |cell: usize| own(index, cell) && !blank.get(cell).copied().unwrap_or(false);
        let cell = pick(&|cell| {
            character(cell) && anchors.iter().all(|&(taken, _)| cell.abs_diff(taken) > 1)
        })
        .or_else(|| pick(&character))
        .or_else(|| pick(&|cell| own(index, cell)))
        .expect("marks in a group keep their endpoints");
        anchors.push((cell, index));
    }
    anchors.sort_by_key(|&(cell, _)| std::cmp::Reverse(cell));

    // The `|`s of the hanging marks from `anchors[from]` on, left to right.
    let pipes = |from: usize| -> Vec<Stroke<'a>> {
        anchors[from..]
            .iter()
            .rev()
            .map(|&(cell, index)| Stroke {
                cell,
                glyph: "|",
                length: 1,
                label: marks[index].label,
                message: None,
            })
            .collect()
    };
    let message_at = |cell: usize, index: usize, message: &'a str| Stroke {
        cell,
        glyph: "",
        length: 0,
        label: marks[index].label,
        message: Some(message),
    };
    let mut rows = vec![row];
    for &message in marks[last].messages.iter().skip(1) {
        let mut row = pipes(0);
        row.push(message_at(width + 1, last, message));
        rows.push(row);
    }
    if !anchors.is_empty() {
        rows.push(pipes(0));
    }
    for (position, &(cell, index)) in anchors.iter().enumerate() {
        for &message in &marks[index].messages {
            let mut row = pipes(position + 1);
            row.push(message_at(cell, index, message));
            rows.push(row);
        }
    }
    rows
}
fn merge_same_span(marks: Vec<Mark>) -> Vec<Mark> {
    let mut merged: Vec<Mark> = Vec::with_capacity(marks.len());
    for mark in marks {
        match merged.iter_mut().find(|kept| kept.span == mark.span) {
            Some(kept) => {
                kept.label = kept.label.min(mark.label);
                kept.messages.extend(mark.messages);
            }
            None => merged.push(mark),
        }
    }
    merged
}
fn clamp(file: &SourceFile, span: Span) -> Span {
    let start = (span.start as usize).min(file.text.len());
    Span::new(start, (span.end as usize).clamp(start, file.text.len()))
}
pub(crate) fn line_number_width(d: &Diagnostic, snippets: &[Snippet], map: &SourceMap) -> usize {
    let lines = snippets
        .iter()
        .flat_map(|s| s.lines.iter().map(|l| l.number));
    let fixes = d.notes.iter().flat_map(|n| &n.shown_edits).map(|fix| {
        let (file, span) = map.locate(&fix.at);
        file.line(clamp(file, span).start as usize)
    });
    let largest = lines.chain(fixes).max().unwrap_or(1).max(1);
    largest.ilog10() as usize + 1
}
