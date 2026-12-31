/-!
# Raising the threshold

`_Repeats.find` in `_detect.py`. A lazy load is counted with those of its own relationship first.
Only one that is alone there counts once more, with every statement that has the same text.
-/

namespace QuerySpy.Threshold

structure Record where
  /-- The relationship that was loaded, for a lazy load. -/
  lazy : Option Nat
  sql : Nat
deriving DecidableEq

def lazyLoads (rs : List Record) (label : Nat) : Nat := rs.countP (·.lazy = some label)

/-- Whether this record counts with its own relationship, so that nothing else may count it. Two
are enough for that, whatever the threshold. -/
def isClaimed (rs : List Record) (r : Record) : Bool :=
  match r.lazy with
  | none => false
  | some label => decide (2 ≤ lazyLoads rs label)

def reportsLazyLoad (threshold : Nat) (rs : List Record) (label : Nat) : Bool :=
  decide (threshold ≤ lazyLoads rs label)

def reportsRepeat (threshold : Nat) (rs : List Record) (sql : Nat) : Bool :=
  decide (threshold ≤ rs.countP fun r => r.sql = sql && !isClaimed rs r)

/-- **A higher threshold never adds a finding**, of either kind. -/
theorem a_higher_threshold_reports_less (low high : Nat) (h : low ≤ high)
    (rs : List Record) (x : Nat) :
    (reportsRepeat high rs x = true → reportsRepeat low rs x = true) ∧
      (reportsLazyLoad high rs x = true → reportsLazyLoad low rs x = true) := by
  simp only [reportsRepeat, reportsLazyLoad, decide_eq_true_eq]
  omega

end QuerySpy.Threshold
