/-!
# Raising the threshold

`_Repeats.find` in `_detect.py`, queryspy 0.14.0. A lazy load is counted with those of its own
relationship first. Only if these are not enough for a finding does it count once more, with
every statement that has the same text.
-/

namespace QuerySpy.Threshold

structure Record where
  /-- The relationship that was loaded, for a lazy load. -/
  lazy : Option Nat
  sql : Nat
deriving DecidableEq

def lazyLoads (rs : List Record) (label : Nat) : Nat := rs.countP (·.lazy = some label)

/-- Whether a finding of the first kind has taken this record at the threshold `at'`. -/
def isClaimed (at' : Nat) (rs : List Record) (r : Record) : Bool :=
  match r.lazy with
  | none => false
  | some label => decide (at' ≤ lazyLoads rs label)

def reportsLazyLoad (threshold : Nat) (rs : List Record) (label : Nat) : Bool :=
  decide (threshold ≤ lazyLoads rs label)

/-- queryspy 0.14.0 has `claimAt = threshold`, and after 0.15.0 it is 2. -/
def reportsRepeat (claimAt threshold : Nat) (rs : List Record) (sql : Nat) : Bool :=
  decide (threshold ≤ rs.countP fun r => r.sql = sql && !isClaimed claimAt rs r)

/-- **The error.** The customer of three orders and of three invoices, loaded by one text.
With a threshold of 3 no statement is reported as repeated, and with 4 one is. -/
theorem a_higher_threshold_reports_more :
    let rs := List.replicate 3 ⟨some 0, 7⟩ ++ List.replicate 3 ⟨some 1, 7⟩
    reportsRepeat 3 3 rs 7 = false ∧ reportsRepeat 4 4 rs 7 = true := by decide

/-- **The fix is right.** Let what is claimed not depend on the threshold, and a higher one
never adds a finding of either kind. -/
theorem a_higher_threshold_reports_less (claimAt low high : Nat) (h : low ≤ high)
    (rs : List Record) (x : Nat) :
    (reportsRepeat claimAt high rs x = true → reportsRepeat claimAt low rs x = true) ∧
      (reportsLazyLoad high rs x = true → reportsLazyLoad low rs x = true) := by
  simp only [reportsRepeat, reportsLazyLoad, decide_eq_true_eq]
  omega

end QuerySpy.Threshold
