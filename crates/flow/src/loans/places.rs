//! Which bytes hold pointers and which loans an access can reach.

use std::ops::Range;

use mir::Step;

use crate::loans::holders::Borrowed;
use crate::loans::holders::Holders;
use crate::places;
use crate::places::Overlap;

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

    pub(super) fn overlaps(
        &self,
        steps: &[Step],
        width: Option<u64>,
        own_storage: bool,
        borrow: Borrowed,
    ) -> bool {
        match places::overlap(steps, borrow.place.steps) {
            None => false,
            Some(Overlap::Part) => true,
            Some(Overlap::Pointee) => !own_storage,
            Some(Overlap::Bytes(access, lent)) => {
                let (a, _) = self.first_level(access, width);
                let (b, _) = self.first_level(lent, borrow.size);
                a.start < b.end && b.start < a.end
            }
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
