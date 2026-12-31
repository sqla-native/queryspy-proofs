import QuerySpyRules.Splitting
/-!
# Paging in queryspy 0.15.0

`_is_walk` and `_is_walk_by_key` in `_batches.py`. The comparison says which way pages go, and a
loop over items whose values go the other way is no walk.
-/

namespace QuerySpy

/-- `way` is 1 after `id > 5`, -1 after `id < 5`, and 0 where that is not clear. -/
def isAgainst (c : List Int) (way : Int) : Bool :=
  let first := c.headD 0
  let last := c.getLastD 0
  if 0 < way then last < first else way < 0 && first < last

/-- `overItems` is what queryspy reads from the source: the loop goes over items. -/
def isWalkByKey (way : Int) (c : List Int) (size : Int) (perItem overItems : Bool) : Bool :=
  isCursor c size &&
    if isAgainst c way && overItems then
      (pairs c).all fun p => ((p.2 - p.1).natAbs : Int) = size
    else (pairs c).all (isPageApart size) || decide (50 ≤ size) || !perItem

/-- The rule of 0.15.0. `ways` has the way of each of the bounds. -/
def isWalkNow (perItem overItems : Bool) (ways : List Int) (runs : List Run) : Bool :=
  match (runs.map Run.limit).head? with
  | some (some size) =>
    if size < 2 then false
    else if !allEqual (runs.map Run.limit) || !allEqual (runs.map Run.lists) then false
    else if !allEqual (runs.map Run.offset) then
      allEqual (runs.map Run.bounds) &&
        ((offsetCursor (runs.map Run.offset)).map (isCursor · size)).getD false
    else
      match (ways.zip (columns (runs.map Run.bounds))).filter fun p => !allEqual p.2 with
      | [] => false
      | [(way, c)] => isWalkByKey way c size perItem overItems
      | moving =>
        ((runs.map Run.afterARow).headD false && movesOn (moving.map (·.2))) &&
          (decide (50 ≤ size) || !perItem)
  | _ => false

/-! ## One key -/

/-- **No false alarm.** A pager that goes on after the last key of each page is excused, also
where the source shows a loop over items. -/
theorem paging_by_key_is_excused_now (overItems : Bool) (keys : List Int) (size : Nat)
    (hkeys : keys.Pairwise (· < ·)) (fuel : Nat) (k : Int) :
    isWalkByKey 1 (cursors keys size fuel k) size false overItems = true := by
  obtain ⟨h1, h2⟩ := cursors_steps keys size hkeys fuel k
  have hup := (pairs_all_iff (fun p : Int × Int => decide (p.1 < p.2))
    (by simp; omega) _).1 (by simpa using h1)
  have ha : isAgainst (cursors keys size fuel k) 1 = false := by
    cases hc : cursors keys size fuel k with
    | nil => rfl
    | cons a l =>
      rw [hc] at hup
      have : a ≤ (a :: l).getLastD 0 := by
        cases l with
        | nil => simp
        | cons b l =>
          have hm : (b :: l).getLast (by simp) ∈ b :: l := List.getLast_mem _
          have := (List.pairwise_cons.1 hup).1 _ hm
          simp only [decide_eq_true_eq] at this
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
          simpa [List.getLast_cons] using Int.le_of_lt this
      show (if (0 : Int) < 1 then decide ((a :: l).getLastD 0 < a) else _) = false
      rw [ite_eq_left (by decide)]; exact decide_eq_false (by omega)
  simp [isWalkByKey, ha, isCursor, movesOneWay, fullPages, h1, h2]

/-- **The error that 0.15.0 fixed**, in short: what was the state at the end of each of three days?
The times are a day apart, more than a page, so 0.14.0 took them for pages. -/
theorem moments_are_no_pages :
    let days : List Int := [86400, 172800, 259200]
    isWalk true false (days.map (afterKey 41)) = true ∧
      isWalkByKey (-1) days 41 false true = false := by decide +kernel

end QuerySpy
