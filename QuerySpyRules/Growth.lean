/-!
# More queries for more data

`grown` in `_growth.py`, behind `assert_constant_queries()`, queryspy 0.14.0. The code runs
twice, with `few` items and with `many`. Each statement is compared with itself.
-/

namespace QuerySpy.Growth

/-- How often a statement runs: `fixed` times, and `perItem` times for each item. -/
structure Cost where
  fixed : Nat
  perItem : Nat

def Cost.runs (c : Cost) (items : Nat) : Nat := c.fixed + c.perItem * items

/-- What `grown` asks of the two counts of one statement. -/
def isGrown (before after : Nat) : Bool := decide (max before 1 < after)

/-- **No false alarm** for a statement that does not depend on the number of items. -/
theorem a_constant_statement_is_quiet (c : Cost) (h : c.perItem = 0) (few many : Nat) :
    isGrown (c.runs few) (c.runs many) = false := by
  simp only [isGrown, Cost.runs, h, decide_eq_false_iff_not]; omega

/-- **No miss** for one that runs for each item, given one item or more at first. -/
theorem an_n_plus_one_is_found (c : Cost) (h : 1 ≤ c.perItem) (few many : Nat)
    (h1 : 1 ≤ few) (h2 : few < many) : isGrown (c.runs few) (c.runs many) = true := by
  have h3 : c.perItem * few + c.perItem ≤ c.perItem * many := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  have h4 : 1 ≤ c.perItem * few := Nat.mul_pos h h1
  exact decide_eq_true (by simp only [Cost.runs]; omega)

/-- From no item to two is enough as well. -/
theorem from_nothing_to_two_is_enough (c : Cost) (h : 1 ≤ c.perItem) (many : Nat)
    (h2 : 2 ≤ many) : isGrown (c.runs 0) (c.runs many) = true := by
  have : 2 ≤ c.perItem * many := Nat.le_trans h2 (Nat.le_mul_of_pos_left _ h)
  exact decide_eq_true (by simp only [Cost.runs]; omega)

/-- **The blind spot.** From no item to one, a statement per item is not found. -/
theorem from_nothing_to_one_is_not_enough :
    isGrown (Cost.runs ⟨0, 1⟩ 0) (Cost.runs ⟨0, 1⟩ 1) = false := by decide

/-- Why the two totals are not compared: a first run that fills a cache of three statements
hides three queries more for three items more. -/
theorem totals_would_hide_it :
    let filling := 3
    filling + Cost.runs ⟨0, 1⟩ 1 = Cost.runs ⟨0, 1⟩ 4 ∧
      isGrown (Cost.runs ⟨0, 1⟩ 1) (Cost.runs ⟨0, 1⟩ 4) = true := by decide

end QuerySpy.Growth
