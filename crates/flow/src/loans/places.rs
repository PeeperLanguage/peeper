//! Which part of a value a place selects, and which bytes hold its pointers.

use std::ops::Range;

use mir::Operand;
use mir::Step;

use crate::loans::holders::Borrowed;
use crate::loans::holders::Holders;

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

/// A slice starting at the end still reads any pointer used to get there.
fn reaches_part(steps: &[Step], own_storage: bool) -> bool {
    if steps.is_empty() {
        return true;
    }
    if steps.iter().any(Step::is_through) {
        return !own_storage;
    }
    !steps
        .last()
        .and_then(elements)
        .is_some_and(|range| range.is_empty())
}

impl Holders<'_> {
    /// Test a holder inside the span of a runtime index. Reduce its offset
    /// to one element at a time so nested arrays keep their own bounds.
    pub(super) fn selects_holder(&self, steps: &[Step], width: Option<u64>, mut at: u64) -> bool {
        let mut variable_start = false;
        for step in steps {
            let offset = step.constant_offset();
            let Some(rest) = at.checked_sub(offset.unwrap_or(0)) else {
                return false;
            };
            match *step {
                Step::Through { .. } => return at < self.pointer_bytes,
                Step::From { size, limit, .. } => {
                    if at >= limit.saturating_mul(size) {
                        return false;
                    }
                    // A store through a slice appends its index to this step.
                    variable_start = offset.is_none();
                }
                Step::Index { size, count, .. } => {
                    if size == 0 || count.is_some_and(|n| at >= n.saturating_mul(size)) {
                        return false;
                    }
                    if variable_start || offset.is_none() {
                        at = rest % size;
                        variable_start = false;
                        continue;
                    }
                }
                Step::Offset(_) | Step::Field { .. } => {}
            }
            at = rest;
        }
        width.is_none_or(|width| at < width)
    }

    /// Compare paths in the same slot. A runtime index can select any
    /// element, but a[i].left and a[j].right still select different fields.
    pub(super) fn overlaps(
        &self,
        mut steps: &[Step],
        width: Option<u64>,
        own_storage: bool,
        borrow: Borrowed,
    ) -> bool {
        let mut lent = borrow.place.steps;
        loop {
            match (steps.first(), lent.first()) {
                (Some(Step::Offset(a)), Some(Step::Offset(b))) if a == b => {}
                // A raw offset selects bytes, for example a length word after a pointer.
                (Some(Step::Offset(_)), _) | (_, Some(Step::Offset(_))) => {
                    let (a, _) = self.first_level(steps, width);
                    let (b, _) = self.first_level(lent, borrow.size);
                    return a.start < b.end && b.start < a.end;
                }
                (None, _) => return reaches_part(lent, own_storage),
                (_, None) => return reaches_part(steps, false),
                (Some(Step::Field { index: a, .. }), Some(Step::Field { index: b, .. })) => {
                    if a != b {
                        return false;
                    }
                }
                (Some(a), Some(b)) => {
                    if let (Some(a), Some(b)) = (elements(a), elements(b))
                        && (a.start >= b.end || b.start >= a.end)
                    {
                        return false;
                    }
                }
            }
            steps = &steps[1..];
            lent = &lent[1..];
        }
    }

    /// Byte span up to the first pointer, and whether it can have gaps.
    /// A runtime index leaves gaps when we select only part of each element.
    pub(super) fn first_level(&self, steps: &[Step], width: Option<u64>) -> (Range<u64>, bool) {
        let mut start = 0u64;
        let mut last = 0u64;
        let mut end = u64::MAX;
        let mut stride = 0;
        for step in steps {
            // A write through a view appends its index to the borrowed path.
            // Even a runtime index stays inside the original array.
            if let Step::From { size, limit, .. } = *step {
                end = last.saturating_add(limit.saturating_mul(size));
            }
            if let Some(offset) = step.constant_offset() {
                start = start.saturating_add(offset);
                last = last.saturating_add(offset);
                continue;
            }
            match *step {
                Step::Through { .. } => {
                    let end = last.saturating_add(self.pointer_bytes);
                    return (start..end, stride > self.pointer_bytes);
                }
                Step::Index { size, count, .. } => {
                    stride = stride.max(size);
                    let index = count.unwrap_or(u64::MAX).saturating_sub(1);
                    last = last.saturating_add(index.saturating_mul(size));
                }
                Step::From { size, .. } => {
                    stride = stride.max(size);
                    last = end;
                }
                Step::Field { .. } | Step::Offset(_) => unreachable!("fixed offset"),
            }
        }
        let end = match width {
            Some(0) => start,
            Some(width) => end.min(last.saturating_add(width)),
            None => end,
        };
        (start.min(end)..end, stride > width.unwrap_or(0))
    }
}
