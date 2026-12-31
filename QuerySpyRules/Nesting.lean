/-!
# Which flush, and which savepoint, a statement belongs to

`_writes.py`, queryspy 0.14.0. A flush counts as one write however many statements it sends,
and a savepoint per row is a reason to write rows one at a time. Both are remembered in one
slot each: `_flushing` is set when a flush begins and cleared when any flush ends, and the
number of the newest savepoint stays on the connection after that savepoint has ended.
-/

namespace QuerySpy.Nesting

/-- What a program does: statements, one thing after another, and a numbered block, which is
a flush or a savepoint, around something. -/
inductive Work where
  | statement
  | andThen (first second : Work)
  | block (number : Nat) (inside : Work)

open Work

/-- The innermost block around each statement, in the order they are sent. -/
def owners : Work → Option Nat → List (Option Nat)
  | statement, around => [around]
  | andThen a b, around => owners a around ++ owners b around
  | block n a, _ => owners a (some n)

/-- What to do with the slot when a block ends: it is given what the slot held before the
block and what it holds now. -/
abbrev Ending := Option Nat → Option Nat → Option Nat

def clears : Ending := fun _ _ => none
def leaves : Ending := fun _ now => now
def restores : Ending := fun before _ => before

/-- What the slot says at each statement, and what it holds at the end. -/
def seen (ending : Ending) : Work → Option Nat → List (Option Nat) × Option Nat
  | statement, slot => ([slot], slot)
  | andThen a b, slot =>
    let (first, slot) := seen ending a slot
    let (second, slot) := seen ending b slot
    (first ++ second, slot)
  | block n a, slot =>
    let (inside, now) := seen ending a (some n)
    (inside, ending slot now)

/-- **The error with flushes.** Flush 1 sends a statement, a listener lets another session
flush, and flush 1 sends one more. That one no longer counts as a part of it. -/
theorem a_flush_inside_a_flush_is_forgotten :
    let w := block 1 (andThen statement (andThen (block 2 statement) statement))
    owners w none = [some 1, some 2, some 1] ∧ (seen clears w none).1 = [some 1, some 2, none] := by
  decide

/-- **The error with savepoints.** Two rows are written in savepoint 1, each after a savepoint
that has ended. They seem to have one savepoint each. -/
theorem a_savepoint_that_ended_is_still_named :
    let row n := andThen (block n statement) statement
    let w := block 1 (andThen (row 2) (row 3))
    owners w none = [some 2, some 1, some 3, some 1] ∧
      (seen leaves w none).1 = [some 2, some 2, some 3, some 3] := by
  decide

/-- **The fix is right.** Put back what the slot held, and every statement is given the
innermost block around it, however blocks are nested. -/
theorem restoring_is_right (w : Work) (slot : Option Nat) :
    seen restores w slot = (owners w slot, slot) := by
  induction w generalizing slot with
  | statement => rfl
  | andThen a b iha ihb => simp [seen, owners, iha, ihb]
  | block n a ih => simp [seen, owners, ih, restores]

def hasNoBlock : Work → Bool
  | statement => true
  | andThen a b => hasNoBlock a && hasNoBlock b
  | block _ _ => false

/-- Blocks one after the other, none in another. -/
def isFlat : Work → Bool
  | statement => true
  | andThen a b => isFlat a && isFlat b
  | block _ a => hasNoBlock a

theorem seen_of_hasNoBlock (e : Ending) (w : Work) (h : hasNoBlock w = true)
    (slot : Option Nat) : seen e w slot = (owners w slot, slot) := by
  induction w generalizing slot with
  | statement => rfl
  | andThen a b iha ihb =>
    simp only [hasNoBlock, Bool.and_eq_true] at h
    simp [seen, owners, iha h.1, ihb h.2]
  | block n a => simp [hasNoBlock] at h

/-- Clearing the slot is enough as long as no flush runs inside another. -/
theorem clearing_is_enough_without_nesting (w : Work) (h : isFlat w = true) :
    seen clears w none = (owners w none, none) := by
  induction w with
  | statement => rfl
  | andThen a b iha ihb =>
    simp only [isFlat, Bool.and_eq_true] at h
    simp [seen, owners, iha h.1, ihb h.2]
  | block n a => simp [seen, owners, seen_of_hasNoBlock clears a h, clears]

end QuerySpy.Nesting
