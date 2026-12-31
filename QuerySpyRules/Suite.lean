/-!
# What no test reads

`uses` in `_loads.py` and `judge` in `_suite.py`, queryspy 0.14.0. Each test notes what its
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
read is left out. With `fixed` that holds only for what was not used itself. -/
def isNoted (fixed : Bool) (t : Test) (x : Thing) : Bool :=
  let loads := loadsOf t x
  let isBelow := ((loads.head?.map (·.within)).getD []).any (isUnread t)
  if fixed then loads.any (·.used) || (loads.any (·.tells) && !isBelow)
  else loads.any (fun l => l.used || l.tells) && !isBelow

def isReported (fixed : Bool) (tests : List Test) (x : Thing) : Bool :=
  tests.any (isNoted fixed · x) && tests.all fun t => !(isNoted fixed t x && isUsed t x)

/-- `Customer.orders` is relationship 0, and `Order.note` a column below it. -/
def orders (place : Nat) : Thing := ⟨true, 0, place⟩
def note (place : Nat) : Thing := ⟨false, 0, place⟩

/-- **A false alarm.** The first test reads the note that place 1 loads. It also loads the
orders at place 2 and does not read them, and that makes its word about the note count for
nothing. The second test does not read the note, so it is reported as read by no test. -/
theorem a_column_that_was_read_is_reported :
    let first : Test := [⟨orders 2, [], false, true⟩, ⟨orders 1, [], true, true⟩,
      ⟨note 1, [0], true, true⟩]
    let second : Test := [⟨orders 1, [], true, true⟩, ⟨note 1, [0], false, true⟩]
    isUsed first (note 1) = true ∧ isReported false [first, second] (note 1) = true ∧
      isReported true [first, second] (note 1) = false := by decide

/-- **The fix is right.** What is reported was read by no test. -/
theorem reported_is_read_by_no_test (tests : List Test) (x : Thing)
    (h : isReported true tests x = true) : ∀ t ∈ tests, isUsed t x = false := by
  intro t ht
  simp only [isReported, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 t ht
  cases hu : isUsed t x with
  | false => rfl
  | true =>
    have hn : isNoted true t x = true := by
      simp only [isUsed] at hu
      simp [isNoted, hu]
    simp [hn, hu] at this

/-- **Nothing is lost.** The fix only takes back false alarms: a thing that no test read is
reported with it exactly when it was without it. -/
theorem fix_keeps_what_is_unread (tests : List Test) (x : Thing)
    (h : ∀ t ∈ tests, isUsed t x = false) :
    isReported true tests x = isReported false tests x := by
  have hn : ∀ t ∈ tests, isNoted true t x = isNoted false t x := by
    intro t ht
    have hu := h t ht
    simp only [isUsed, List.any_eq_false, Bool.not_eq_true] at hu
    have h1 : (loadsOf t x).any (·.used) = false := by simpa using hu
    have h2 : (loadsOf t x).any (fun l => l.used || l.tells) = (loadsOf t x).any (·.tells) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨l, hl, hp⟩ => ⟨l, hl, by simpa [hu l hl] using hp⟩,
        fun ⟨l, hl, hp⟩ => ⟨l, hl, by simp [hp]⟩⟩
    simp only [isNoted, h1, h2, Bool.false_or, ite_true, Bool.false_eq_true, ite_false]
  have ha : tests.any (isNoted true · x) = tests.any (isNoted false · x) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨t, ht, hp⟩ => ⟨t, ht, hn t ht ▸ hp⟩, fun ⟨t, ht, hp⟩ => ⟨t, ht, (hn t ht).symm ▸ hp⟩⟩
  have hb : ∀ fixed, (tests.all fun t => !(isNoted fixed t x && isUsed t x)) = true := by
    intro fixed; simp only [List.all_eq_true]; intro t ht; simp [h t ht]
  simp only [isReported, ha, hb]

/-- The order of the tests does not matter, and nor does which worker of `pytest-xdist` ran
which of them, with either rule. -/
theorem order_does_not_matter (fixed : Bool) (a b : List Test) (h : a.Perm b) (x : Thing) :
    isReported fixed a x = isReported fixed b x := by
  simp only [isReported, h.any_eq, h.all_eq]

theorem workers_do_not_matter (fixed : Bool) (tests : List Test) (workers : List (List Test))
    (h : workers.flatten.Perm tests) (x : Thing) :
    isReported fixed workers.flatten x = isReported fixed tests x :=
  order_does_not_matter fixed _ _ h x

end QuerySpy.Suite
