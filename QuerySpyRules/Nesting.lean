/-!
# Which flush, and which savepoint, a statement belongs to

`_writes.py`. A flush counts as one write however many statements it sends, and a savepoint per
row is a reason to write rows one at a time. A listener can flush a session of its own while
another one flushes, so each flush remembers the one that it runs in.

SQLAlchemy itself says which savepoint is open, and `owners` stands for that too. A flush that a
listener refuses to begin is not modelled.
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

/-- `_flush_around`: the first in the chain that still flushes, and is not of this session. -/
def around (me : Nat) (flushing chain : List Nat) : List Nat :=
  chain.dropWhile fun f => f == me || !flushing.contains f

/-- What queryspy says at each statement, and the chain that it is left with. `flushing` has the
sessions that flush at that moment, one flush each. -/
def seen : Work → (flushing chain : List Nat) → List (Option Nat) × List Nat
  | statement, _, chain => ([chain.head?], chain)
  | andThen a b, flushing, chain =>
    let (first, chain) := seen a flushing chain
    let (second, chain) := seen b flushing chain
    (first ++ second, chain)
  | block n a, flushing, chain =>
    let (inside, now) := seen a (n :: flushing) (n :: around n flushing chain)
    (inside, around n (n :: flushing) now)

/-- No session flushes again while it flushes. SQLAlchemy raises an error for that. -/
def isAllowed : Work → List Nat → Bool
  | statement, _ => true
  | andThen a b, flushing => isAllowed a flushing && isAllowed b flushing
  | block n a, flushing => !flushing.contains n && isAllowed a (n :: flushing)

/-- **Every statement is given the innermost flush around it**, however flushes are nested. -/
theorem each_statement_has_its_flush (w : Work) (flushing : List Nat)
    (h : isAllowed w flushing = true) :
    seen w flushing flushing = (owners w flushing.head?, flushing) := by
  have stays : ∀ (n : Nat) (more l : List Nat), n ∉ l →
      around n (more ++ l) l = l := by
    intro n more l hn
    cases l with
    | nil => rfl
    | cons f l =>
      have : f ≠ n := fun e => hn (by simp [e])
      simp [around, this]
  induction w generalizing flushing with
  | statement => rfl
  | andThen a b iha ihb =>
    simp only [isAllowed, Bool.and_eq_true] at h
    simp [seen, owners, iha _ h.1, ihb _ h.2]
  | block n a ih =>
    simp only [isAllowed, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    have h1 : around n flushing flushing = flushing := stays n [] _ h.1
    have h2 : around n (n :: flushing) (n :: flushing) = flushing := by
      have := stays n [n] _ h.1
      simpa [around, List.dropWhile_cons] using this
    simp only [seen, h1, ih _ h.2, h2, owners, List.head?_cons]

end QuerySpy.Nesting
