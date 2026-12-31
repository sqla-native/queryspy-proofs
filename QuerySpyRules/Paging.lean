import QuerySpyRules.Model
/-! # Paging: `isWalk` -/

namespace QuerySpy

def afterKey (size k : Int) : Run := { limit := some size, bounds := [k] }
def atOffset (size o : Int) : Run := { limit := some size, offset := some o }

/-- The next `size` keys after `k`. -/
def page (keys : List Int) (size : Nat) (k : Int) : List Int :=
  (keys.filter (k < ·)).take size

/-- The cursors of a loop that asks for the page after `k`, then for the one after its last
key, until a page is empty or the loop has run `fuel` times. -/
def cursors (keys : List Int) (size : Nat) : Nat → Int → List Int
  | 0, _ => []
  | fuel + 1, k => k :: match (page keys size k).getLast? with
    | none => []
    | some last => cursors keys size fuel last

/-! ## Lists of steps -/

@[simp] theorem pairs_nil {α : Type} : pairs ([] : List α) = [] := rfl
@[simp] theorem pairs_one {α : Type} (a : α) : pairs [a] = [] := rfl
@[simp] theorem pairs_cons {α : Type} (a b : α) (l : List α) :
    pairs (a :: b :: l) = (a, b) :: pairs (b :: l) := rfl

theorem allEqual_map_const {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (b : β) (l : List α)
    (h : ∀ a ∈ l, f a = b) : allEqual (l.map f) = true := by
  cases l with
  | nil => rfl
  | cons a l => simp_all [allEqual]

theorem allEqual_of_forall {α : Type} [BEq α] [LawfulBEq α] (b : α) (l : List α)
    (h : ∀ a ∈ l, a = b) : allEqual l = true := by
  simpa using allEqual_map_const id b l h

theorem filterMap_single {α : Type} (l : List α) :
    (l.map fun k => [k]).filterMap (·[0]?) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filterMap_cons]; simpa using ih

/-- The rule on pages by one key, in terms of the cursors alone. -/
theorem isWalk_afterKey (perItem overItems : Bool) (way size a b : Int) (l : List Int)
    (hs : 2 ≤ size) (hab : a ≠ b) :
    isWalk perItem overItems [way] ((a :: b :: l).map (afterKey size)) =
      isWalkByKey way (a :: b :: l) size perItem overItems := by
  have hl : allEqual (((a :: b :: l).map (afterKey size)).map Run.limit) = true := by
    rw [List.map_map]; exact allEqual_map_const _ (some size) _ (by simp [afterKey])
  have hi : allEqual (((a :: b :: l).map (afterKey size)).map Run.lists) = true := by
    rw [List.map_map]; exact allEqual_map_const _ [] _ (by simp [afterKey])
  have ho : allEqual (((a :: b :: l).map (afterKey size)).map Run.offset) = true := by
    rw [List.map_map]; exact allEqual_map_const _ none _ (by simp [afterKey])
  have hc : columns (((a :: b :: l).map (afterKey size)).map Run.bounds) = [a :: b :: l] := by
    have : ((a :: b :: l).map (afterKey size)).map Run.bounds
        = (a :: b :: l).map fun k => [k] := by simp [afterKey]
    rw [this]
    have h1 : (((a :: b :: l).map fun k => [k]).headD []).length = 1 := rfl
    unfold columns
    rw [h1]
    show [((a :: b :: l).map fun k => [k]).filterMap (·[0]?)] = _
    rw [filterMap_single]
  have hne : allEqual (a :: b :: l) = false := by simp [allEqual, Ne.symm hab]
  have hh : (((a :: b :: l).map (afterKey size)).map Run.limit).head? = some (some size) := rfl
  have h2 : ¬ size < 2 := by omega
  have hr : (((a :: b :: l).map (afterKey size)).map Run.afterARow).headD false = false := rfl
  unfold isWalk
  simp only [hh, h2, hl, hi, ho, hc, hr, ite_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true]
  have hrange : List.range [a :: b :: l].length = [0] := rfl
  rw [hrange]
  simp only [List.filter, List.getD_cons_zero, hne, Bool.not_false, Bool.false_and,
    Bool.false_eq_true, ite_false]

/-! ## Two items are always taken for pages -/

theorem mapM_some {α : Type} (l : List α) : (l.map some).mapM id = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem isCursor_two (a b size : Int) (h : a ≠ b) : isCursor [a, b] size = true := by
  simp only [isCursor, movesOneWay, fullPages, pairs_cons, pairs_one]
  simp; omega

/-- The source decides when the two keys are less than a page apart. -/
theorem two_items_are_reported (overItems : Bool) (way size a b : Int) (hs : 2 ≤ size)
    (h50 : size < 50) (h : a ≠ b) (hnear : ((b - a).natAbs : Int) < size) :
    isWalk true overItems [way] [afterKey size a, afterKey size b] = false := by
  have := isWalk_afterKey true overItems way size a b [] hs h
  rw [show [afterKey size a, afterKey size b] = [a, b].map (afterKey size) from rfl, this]
  have h1 : ¬ 50 ≤ size := by omega
  have h2 : ¬ size ≤ ((b - a).natAbs : Int) := by omega
  have h3 : ¬ ((b - a).natAbs : Int) = size := by omega
  simp [isWalkByKey, isPageApart, h1, h2, h3]

/-- With pages of 50 or more, two items are excused whatever the source says, if the second lies
where the next page would. -/
theorem two_items_with_large_pages_are_excused (perItem overItems : Bool) (way size a b : Int)
    (hs : 50 ≤ size) (h : a ≠ b) (hway : isAgainst [a, b] way = false) :
    isWalk perItem overItems [way] [afterKey size a, afterKey size b] = true := by
  have := isWalk_afterKey perItem overItems way size a b [] (by omega) h
  rw [show [afterKey size a, afterKey size b] = [a, b].map (afterKey size) from rfl, this]
  simp [isWalkByKey, isCursor_two a b size h, hs, hway]

/-- If it lies the other way, a loop over items is reported whatever the size of a page. Only
steps of exactly one page may be planned pages, read from the last one to the first. -/
theorem two_items_against_their_way_are_reported (perItem : Bool) (way size a b : Int)
    (hs : 2 ≤ size) (h : a ≠ b) (hway : isAgainst [a, b] way = true)
    (hstep : ((b - a).natAbs : Int) ≠ size) :
    isWalk perItem true [way] [afterKey size a, afterKey size b] = false := by
  have := isWalk_afterKey perItem true way size a b [] hs h
  rw [show [afterKey size a, afterKey size b] = [a, b].map (afterKey size) from rfl, this]
  simp [isWalkByKey, hway, hstep]

/-- **What this costs.** Starts that were worked out in advance, with a last one less
than a page after the one before, are paging too. The loop goes over them like over items. -/
theorem planned_pages_with_a_short_tail_are_reported :
    isWalk true true [1] ([0, 10, 20, 30, 40, 50, 53].map (afterKey 10)) = false := by
  decide +kernel

/-! ## Real paging is never reported -/

/-- Increasing whole numbers above `k` go up by one at least. -/
theorem add_length_le_getLast (k : Int) (l : List Int) (hl : l.Pairwise (· < ·))
    (hk : ∀ x ∈ l, k < x) (last : Int) (h : l.getLast? = some last) :
    k + l.length ≤ last := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have ha := hk a (by simp)
    cases l with
    | nil => simp at h ⊢; omega
    | cons b l =>
      rw [List.pairwise_cons] at hl
      have := ih a hl.2 hl.1 (by simpa [List.getLast?_cons_cons] using h)
      simp only [List.length_cons] at this ⊢
      omega

theorem page_last (keys : List Int) (size : Nat) (k last : Int) (hkeys : keys.Pairwise (· < ·))
    (h : (page keys size k).getLast? = some last) :
    k < last ∧ (page keys size last ≠ [] → k + size ≤ last) := by
  have hp : (page keys size k).Pairwise (· < ·) := (hkeys.filter _).take
  have hk : ∀ x ∈ page keys size k, k < x := by
    intro x hx
    have := List.mem_of_mem_take hx
    simpa using (List.mem_filter.1 this).2
  have hb := add_length_le_getLast k _ hp hk last h
  have hmem := List.mem_of_getLast? h
  refine ⟨hk last hmem, fun hne => ?_⟩
  -- A key after the last one of the page means that the page was full.
  by_cases hfull : size ≤ (keys.filter (k < ·)).length
  · have : (page keys size k).length = size := by simp [page, hfull]
    omega
  · exfalso
    have hall : page keys size k = keys.filter (k < ·) := by
      unfold page; exact List.take_of_length_le (by omega)
    apply hne
    have : keys.filter (last < ·) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hlt
      have hlt : last < x := by simpa using hlt
      have hxm : x ∈ page keys size k := by
        rw [hall]; exact List.mem_filter.2 ⟨hx, by simpa using Int.lt_trans (hk last hmem) hlt⟩
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h
      rw [hys] at hxm hp
      rcases List.mem_append.1 hxm with hxy | hxy
      · have := (List.pairwise_append.1 hp).2.2 x hxy last (by simp)
        omega
      · simp at hxy; omega
    simp [page, this]

theorem dropLast_cons_all {α : Type} (p : α → Bool) (x : α) (l : List α)
    (hx : l ≠ [] → p x = true) (hl : l.dropLast.all p = true) :
    (x :: l).dropLast.all p = true := by
  cases l with
  | nil => rfl
  | cons y l => simpa [List.dropLast] using ⟨hx (by simp), by simpa using hl⟩

theorem cursors_steps (keys : List Int) (size : Nat) (hkeys : keys.Pairwise (· < ·))
    (fuel : Nat) (k : Int) :
    (pairs (cursors keys size fuel k)).all (fun p => p.1 < p.2) = true ∧
      (pairs (cursors keys size fuel k)).dropLast.all (isPageApart size) = true := by
  induction fuel generalizing k with
  | zero => simp [cursors]
  | succ fuel ih =>
    cases h : (page keys size k).getLast? with
    | none => simp [cursors, h]
    | some last =>
      obtain ⟨hlt, hfull⟩ := page_last keys size k last hkeys h
      have ih := ih last
      cases fuel with
      | zero => simp [cursors, h]
      | succ fuel =>
        cases h' : (page keys size last).getLast? with
        | none => simp [cursors, h, h', hlt]
        | some next =>
          have hne : page keys size last ≠ [] := by
            intro h0; simp [h0] at h'
          have hstep : isPageApart size (k, last) = true := by
            have := hfull hne
            simp [isPageApart]; omega
          have e : cursors keys size (fuel + 2) k
              = k :: last :: (cursors keys size (fuel + 1) last).tail := by
            simp [cursors, h, h']
          have e' : last :: (cursors keys size (fuel + 1) last).tail
              = cursors keys size (fuel + 1) last := by simp [cursors, h']
          rw [e, pairs_cons, e']
          exact ⟨by simpa [hlt] using ih.1, dropLast_cons_all _ _ _ (fun _ => hstep) ih.2⟩

/-- Going up is going the way of `id > 5`. -/
theorem not_against_up (a : Int) (l : List Int) (h : (pairs (a :: l)).all (fun p => p.1 < p.2) = true) :
    isAgainst (a :: l) 1 = false := by
  have key : a ≤ (a :: l).getLastD 0 := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      rw [pairs_cons, List.all_cons, Bool.and_eq_true] at h
      have h1 : a < b := by simpa using h.1
      have := ih b h.2
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_cons, ← List.getLastD_eq_getLast?]
      omega
  show (if (0 : Int) < 1 then decide ((a :: l).getLastD 0 < a) else _) = false
  rw [ite_eq_left (by decide)]; exact decide_eq_false (by omega)

/-- **No false alarm.** Reading a table page by page, by a whole-number key without
duplicates, is not reported: whatever the gaps in the keys, wherever it starts, and
however early it stops. This needs the source not to show a query for each item of a list. -/
theorem paging_by_key_is_excused (overItems : Bool) (keys : List Int) (size : Nat)
    (hkeys : keys.Pairwise (· < ·)) (hs : 2 ≤ size) (fuel : Nat) (k : Int)
    (hmany : 2 ≤ (cursors keys size fuel k).length) :
    isWalk false overItems [1] ((cursors keys size fuel k).map (afterKey size)) = true := by
  obtain ⟨h1, h2⟩ := cursors_steps keys size hkeys fuel k
  match hc : cursors keys size fuel k with
  | [] => simp [hc] at hmany
  | [_] => simp [hc] at hmany
  | a :: b :: l =>
    rw [hc] at h1 h2
    have hab : a < b := by simpa using (List.all_eq_true.1 h1) (a, b) (by simp)
    rw [isWalk_afterKey false overItems 1 size a b l (by omega) (by omega)]
    simp only [isWalkByKey, isCursor, movesOneWay, fullPages, h1, h2, not_against_up _ _ h1]
    simp

/-- The offsets `start`, `start + size` and so on. -/
def offsets (size : Int) : Nat → Int → List Int
  | 0, _ => []
  | n + 1, start => start :: offsets size n (start + size)

theorem offsets_steps (size : Int) (n : Nat) (start : Int) :
    ∀ p ∈ pairs (offsets size n start), p.2 = p.1 + size := by
  induction n generalizing start with
  | zero => simp [offsets]
  | succ n ih =>
    cases n with
    | zero => simp [offsets]
    | succ n =>
      intro p hp
      have e : pairs (offsets size (n + 2) start)
          = (start, start + size) :: pairs (offsets size (n + 1) (start + size)) := rfl
      rw [e, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · exact ih _ p hp

/-- **No false alarm.** Pages by `OFFSET` are never reported, whatever the source says. -/
theorem paging_by_offset_is_excused (perItem overItems : Bool) (ways : List Int) (size : Int) (hs : 2 ≤ size)
    (n : Nat) (start : Int) :
    isWalk perItem overItems ways ((offsets size (n + 2) start).map (atOffset size)) = true := by
  have hst := offsets_steps size (n + 2) start
  have hcur : isCursor (offsets size (n + 2) start) size = true := by
    have h1 : (pairs (offsets size (n + 2) start)).all (fun p => p.1 < p.2) = true := by
      rw [List.all_eq_true]; intro p hp; have := hst p hp; simp; omega
    have h2 : (pairs (offsets size (n + 2) start)).dropLast.all (isPageApart size) = true := by
      rw [List.all_eq_true]; intro p hp
      have := hst p (List.mem_of_mem_take (List.dropLast_eq_take ▸ hp)); simp [isPageApart]; omega
    simp [isCursor, movesOneWay, fullPages, h1, h2]
  generalize hc : offsets size (n + 2) start = c at hcur
  obtain ⟨l, hl⟩ : ∃ l, c = start :: (start + size) :: l := ⟨_, hc.symm⟩
  subst hl
  generalize hcs : start :: (start + size) :: l = cs at hcur
  have hl : allEqual ((cs.map (atOffset size)).map Run.limit) = true := by
    rw [List.map_map]; exact allEqual_map_const _ (some size) _ (by simp [atOffset])
  have hi : allEqual ((cs.map (atOffset size)).map Run.lists) = true := by
    rw [List.map_map]; exact allEqual_map_const _ [] _ (by simp [atOffset])
  have hb : allEqual ((cs.map (atOffset size)).map Run.bounds) = true := by
    rw [List.map_map]; exact allEqual_map_const _ [] _ (by simp [atOffset])
  have hof : (cs.map (atOffset size)).map Run.offset = cs.map some := by simp [atOffset]
  have ho : allEqual (cs.map some) = false := by
    subst hcs; simp [allEqual]; omega
  have hoc : offsetCursor (cs.map some) = some cs := by
    have : (cs.map some).head? ≠ some none := by subst hcs; simp
    unfold offsetCursor
    rw [ite_eq_right this]
    exact mapM_some cs
  have hh : ((cs.map (atOffset size)).map Run.limit).head? = some (some size) := by
    subst hcs; rfl
  have h2 : ¬ size < 2 := by omega
  unfold isWalk
  simp only [hh, h2, hl, hi, hof, ho, hb, hoc, hcur, ite_false, ite_true, Bool.not_true,
    Bool.not_false, Bool.or_self, Bool.false_eq_true, Bool.true_and, Option.map_some,
    Option.getD_some]

/-- Any two different offsets are excused, less than a page apart as well. -/
theorem two_offsets_are_excused (perItem overItems : Bool) (ways : List Int) (size a b : Int)
    (hs : 2 ≤ size) (h : a ≠ b)  :
    isWalk perItem overItems ways [atOffset size a, atOffset size b] = true := by
  have h2 : ¬ size < 2 := by omega
  have h3 : (b == a) = false := by simpa using Ne.symm h
  simp [isWalk, allEqual, atOffset, offsetCursor, h2, h3, isCursor_two a b size h]

end QuerySpy
