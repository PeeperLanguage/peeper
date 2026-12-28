//! How two places in the same slot can overlap.

use std::ops::Range;

use mir::Operand;
use mir::Step;

pub(super) enum Overlap<'a> {
    Part,
    /// The second place is behind a pointer stored in the first.
    Pointee,
    /// Raw offsets select bytes within a shared part, such as a length word.
    Bytes(&'a [Step], &'a [Step]),
}

/// A runtime index can select any element, but a[i].left and a[j].right
/// still select different fields.
pub(super) fn overlap<'a>(mut left: &'a [Step], mut right: &'a [Step]) -> Option<Overlap<'a>> {
    let (tail, through) = loop {
        match (left.first(), right.first()) {
            (Some(Step::Offset(a)), Some(Step::Offset(b))) if a == b => {}
            (Some(Step::Offset(_)), _) | (_, Some(Step::Offset(_))) => {
                return Some(Overlap::Bytes(left, right));
            }
            (None, _) => break (right, Overlap::Pointee),
            (_, None) => break (left, Overlap::Part),
            (Some(Step::Field { index: a, .. }), Some(Step::Field { index: b, .. })) => {
                if a != b {
                    return None;
                }
            }
            (Some(a), Some(b)) => {
                if let (Some(x), Some(y)) = (elements(a), elements(b))
                    && (x.start >= y.end || y.start >= x.end)
                {
                    return None;
                }
            }
        }
        left = &left[1..];
        right = &right[1..];
    };
    // A slice starting at the end still reads any pointer used to get there.
    if tail.iter().any(Step::is_through) {
        return Some(through);
    }
    if tail.last().and_then(elements).is_some_and(|r| r.is_empty()) {
        return None;
    }
    Some(Overlap::Part)
}

/// Compare element numbers before multiplying by size. Even when the size
/// is zero, a[0] and a[1] are different places.
fn elements(step: &Step) -> Option<Range<u64>> {
    match *step {
        Step::Index {
            index: Operand::Constant { bits, .. },
            ..
        } => Some(bits[0]..bits[0].saturating_add(1)),
        Step::Index { count, .. } => Some(0..count.unwrap_or(u64::MAX)),
        Step::From { index, limit, .. } => {
            let start = match index {
                Operand::Constant { bits, .. } => bits[0],
                _ => 0,
            };
            Some(start..limit)
        }
        Step::Through { .. } | Step::Field { .. } | Step::Offset(_) => None,
    }
}
