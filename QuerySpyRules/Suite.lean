/-!
# What no test reads

`uses` in `_loads.py` and `judge` in `_suite.py`. Each test notes what its
queries loaded and whether it was read. At the end of a whole run, what no test read is
reported.
-/

namespace QuerySpy.Suite

/-- What is judged: a relationship or a large column, by its label, and where it is loaded. -/
structure Thing where
  isRelationship : Bool
  label : Nat
  place : Nat
deriving DecidableEq

structure Load where
  thing : Thing
  /-- The labels of the relationships that had to be read to get to it. -/
  within : List Nat := []
  used : Bool
  /-- Whether it means anything that nobody read it. -/
  tells : Bool := true
deriving DecidableEq

abbrev Test := List Load

def loadsOf (t : Test) (x : Thing) : List Load := t.filter (·.thing = x)
def isUsed (t : Test) (x : Thing) : Bool := (loadsOf t x).any (·.used)

/-- A relationship that some place of the test loaded and never read. -/
def isUnread (t : Test) (label : Nat) : Bool :=
  t.any fun l => l.thing.isRelationship && l.thing.label == label && !isUsed t l.thing

/-- Whether the test says anything about `x`. What lies below a relationship that was not
read is left out, unless the test read it all the same. -/
def isNoted (t : Test) (x : Thing) : Bool :=
  let loads := loadsOf t x
  let isBelow := ((loads.head?.map (·.within)).getD []).any (isUnread t)
  loads.any (·.used) || (loads.any (·.tells) && !isBelow)

def isReported (tests : List Test) (x : Thing) : Bool :=
  tests.any (isNoted · x) && tests.all fun t => !(isNoted t x && isUsed t x)

/-- **No false alarm.** What is reported was read by no test. -/
theorem reported_is_read_by_no_test (tests : List Test) (x : Thing)
    (h : isReported tests x = true) : ∀ t ∈ tests, isUsed t x = false := by
  intro t ht
  simp only [isReported, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 t ht
  cases hu : isUsed t x with
  | false => rfl
  | true =>
    have hn : isNoted t x = true := by
      simp only [isUsed] at hu
      simp [isNoted, hu]
    simp [hn, hu] at this

/-- The order of the tests does not matter, and nor does which worker of `pytest-xdist` ran
which of them. -/
theorem order_does_not_matter (a b : List Test) (h : a.Perm b) (x : Thing) :
    isReported a x = isReported b x := by
  simp only [isReported, h.any_eq, h.all_eq]

theorem workers_do_not_matter (tests : List Test) (workers : List (List Test))
    (h : workers.flatten.Perm tests) (x : Thing) :
    isReported workers.flatten x = isReported tests x :=
  order_does_not_matter _ _ h x

end QuerySpy.Suite
