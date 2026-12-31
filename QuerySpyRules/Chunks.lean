import QuerySpyRules.Paging
/-! # Pieces of one list, and ranges of one key: `isChunked` and `isSplitByKey` -/

namespace QuerySpy

def withList (keys : List Int) : Run := { lists := [keys] }

/-- A list cut into pieces of `size`, the last one being what is left. -/
def cut (size : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | fuel + 1, l => if l = [] then [] else l.take size :: cut size fuel (l.drop size)

/-! ## Counting distinct keys -/

theorem mem_distinct (l : List Int) (x : Int) : x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    by_cases h : a ∈ l
    · simp only [distinct, List.contains_iff_mem, h, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun hx => hx.elim (fun e => e ▸ h) id⟩
    · simp [distinct, h, ih]

theorem distinct_length_le (l : List Int) : (distinct l).length ≤ l.length := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih => unfold distinct; split <;> simp <;> omega

theorem distinct_length_lt_iff (l : List Int) :
    (distinct l).length < l.length ↔ ¬ l.Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    have := distinct_length_le l
    by_cases h : a ∈ l
    · simp [distinct, h]; omega
    · simp [distinct, h, ih]

/-! ## Two lists -/

theorem isChunked_withList (isSplit : Bool) (a b : List Int) (l : List (List Int))
    (h : a ≠ b) :
    isChunked isSplit ((a :: b :: l).map withList) =
      chunksOfOneList isSplit (a :: b :: l) := by
  have h1 : allEqual (((a :: b :: l).map withList).map
      fun r => (r.limit, r.offset, r.bounds)) = true := by
    rw [List.map_map]; exact allEqual_map_const _ (none, none, []) _ (by simp [withList])
  have h2 : columns (((a :: b :: l).map withList).map Run.lists) = [a :: b :: l] := by
    have e : ((a :: b :: l).map withList).map Run.lists = (a :: b :: l).map fun k => [k] := by
      simp [withList]
    rw [e]
    show [((a :: b :: l).map fun k => [k]).filterMap (·[0]?)] = _
    rw [filterMap_single]
  have h3 : allEqual (a :: b :: l) = false := by simp [allEqual, Ne.symm h]
  have h4 : distinct ([a :: b :: l].filter (!allEqual ·)) = [a :: b :: l] := by
    simp [h3, distinct]
  simp only [isChunked, h1, h2, h4, Bool.true_and]

/-- **The gap.** Two lists without a common key are excused as soon as one of them has 50
keys. The other may have any other length. -/
theorem two_lists_are_excused (isSplit : Bool) (a b : List Int)
    (hdistinct : (a ++ b).Nodup) (ha : 50 ≤ a.length) (hab : b.length ≤ a.length) :
    isChunked isSplit [withList a, withList b] = true := by
  have hne : a ≠ b := by
    intro e; subst e
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := a) (by omega)
    exact (List.nodup_append.1 hdistinct).2.2 x hx x hx rfl
  have := isChunked_withList isSplit a b [] hne
  rw [show [withList a, withList b] = [a, b].map withList from rfl, this]
  have hs : ([a, b].map List.length).mergeSort (· ≥ ·) = [a.length, b.length] := by
    apply List.mergeSort_of_pairwise; simp [hab]
  have hd : ¬ (distinct [a, b].flatten).length < [a, b].flatten.length := by
    rw [distinct_length_lt_iff]; simpa using hdistinct
  have h2 : ¬ a.length < 2 := by omega
  simp only [chunksOfOneList, hs, hd]
  simp [allEqual, ha, h2]

/-! ## A list cut into pieces -/

theorem flatten_cut (size : Nat) (hs : 0 < size) (fuel : Nat) (l : List Int)
    (hf : l.length ≤ fuel) : (cut size fuel l).flatten = l := by
  induction fuel generalizing l with
  | zero => simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hf), cut]
  | succ fuel ih =>
    unfold cut
    split
    · simp [*]
    · rename_i h
      have := List.length_pos_iff.2 h
      rw [List.flatten_cons, ih _ (by rw [List.length_drop]; omega), List.take_append_drop]

/-- Every piece but the last one has `size` keys, and the last has no more. -/
theorem lengths_cut (size : Nat) (fuel : Nat) (l : List Int) :
    (∀ n ∈ (cut size fuel l).map List.length, n ≤ size) ∧
      ∀ n ∈ ((cut size fuel l).map List.length).dropLast, n = size := by
  induction fuel generalizing l with
  | zero => simp [cut]
  | succ fuel ih =>
    unfold cut
    split
    · simp
    · obtain ⟨h1, h2⟩ := ih (l.drop size)
      refine ⟨?_, ?_⟩
      · intro n hn
        rw [List.map_cons, List.mem_cons] at hn
        rcases hn with rfl | hn
        · simp; omega
        · exact h1 n hn
      · intro n hn
        cases hc : (cut size fuel (l.drop size)).map List.length with
        | nil => simp [hc] at hn
        | cons m ms =>
          rw [List.map_cons, hc] at hn
          rw [hc] at h2
          simp only [List.dropLast_cons_cons, List.mem_cons] at hn
          rcases hn with rfl | hn
          · -- Something is left after this piece, so it is a full one.
            have : l.drop size ≠ [] := by
              intro h0
              cases fuel <;> simp [cut, h0] at hc
            have : size < l.length := by
              rcases Nat.lt_or_ge size l.length with h | h
              · exact h
              · exact absurd (List.drop_eq_nil_iff.2 h) this
            simp; omega
          · exact h2 n hn

theorem pairwise_ge_of_steps (size : Nat) (ns : List Nat) (h1 : ∀ n ∈ ns, n ≤ size)
    (h2 : ∀ n ∈ ns.dropLast, n = size) : ns.Pairwise (· ≥ ·) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    cases ns with
    | nil => simp
    | cons m ms =>
      rw [List.pairwise_cons]
      rw [List.dropLast_cons_cons] at h2
      refine ⟨fun k hk => ?_, ih (fun k hk => h1 k (by simp [hk])) fun k hk => h2 k (by simp [hk])⟩
      rw [h2 n (by simp)]; exact h1 k (by simp [hk])

/-- **No false alarm.** A list without duplicates, cut into pieces of 50 keys or more, is
never reported. Shorter pieces need the source to show the cut. -/
theorem pieces_are_excused (isSplit : Bool) (size : Nat) (l : List Int)
    (hl : l.Nodup) (hs : 2 ≤ size) (hlong : 50 ≤ size ∨ isSplit = true)
    (hmany : size < l.length) :
    isChunked isSplit ((cut size l.length l).map withList) = true := by
  have hflat := flatten_cut size (by omega) l.length l (Nat.le_refl _)
  obtain ⟨h1, h2⟩ := lengths_cut size l.length l
  match hc : cut size l.length l with
  | [] => rw [hc] at hflat; rw [← hflat] at hmany; simp at hmany
  | [a] =>
    rw [hc] at hflat h1
    have : a.length ≤ size := h1 _ (by simp)
    have : l.length = a.length := by rw [← hflat]; simp
    omega
  | a :: b :: r =>
    rw [hc] at hflat h1 h2
    have ha : a.length = size := h2 _ (by simp)
    have hne : a ≠ b := by
      intro e; subst e
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := a) (by omega)
      rw [← hflat, List.flatten_cons, List.flatten_cons] at hl
      exact (List.nodup_append.1 hl).2.2 x hx x (by simp [hx]) rfl
    rw [isChunked_withList isSplit a b r hne]
    have hsort : ((a :: b :: r).map List.length).mergeSort (· ≥ ·)
        = (a :: b :: r).map List.length := by
      apply List.mergeSort_of_pairwise
      simpa using pairwise_ge_of_steps size _ h1 h2
    have hd : ¬ (distinct (a :: b :: r).flatten).length < (a :: b :: r).flatten.length := by
      rw [distinct_length_lt_iff, hflat]; simpa using hl
    have he := allEqual_of_forall size _ h2
    have hh : ((a :: b :: r).map List.length).headD 0 = size := by simp [ha]
    have h0 : ¬ size < 2 := by omega
    simp only [chunksOfOneList, hsort, hh, he, hd, h0]
    rcases hlong with h | h <;> simp [h]

/-! ## Ranges of a key -/

def withRange (r : KeyRange) : Run := { range := some r }

theorem isSplitByKey_withRange (rs : List KeyRange) :
    isSplitByKey (rs.map withRange) = rangesOfOneKey rs := by
  have h1 : allEqual ((rs.map withRange).map fun r => (r.limit, r.offset, r.lists)) = true := by
    rw [List.map_map]; exact allEqual_map_const _ (none, none, []) _ (by simp [withRange])
  have h2 : (rs.map withRange).mapM Run.range = some rs := by
    rw [List.mapM_map]
    clear h1
    induction rs with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, withRange] at ih ⊢; simp [ih]
  simp only [isSplitByKey, h1, h2, Bool.true_and]

/-- The ranges of `size` keys from `start` on. -/
def rangesFrom (size : Int) : Nat → Int → List KeyRange
  | 0, _ => []
  | n + 1, start => { low := start, high := start + size } :: rangesFrom size n (start + size)

theorem upwards_rangesFrom (size : Int) (n : Nat) (start : Int) :
    upwards (rangesFrom size n start) = true := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have := ih (start + size)
      simp only [upwards] at this ⊢
      show ((_ : Bool) && _) = true
      rw [Bool.and_eq_true]
      exact ⟨by simp, this⟩

theorem size_rangesFrom (size : Int) (n : Nat) (start : Int) :
    ∀ r ∈ rangesFrom size n start, r.high - r.low = size := by
  induction n generalizing start with
  | zero => simp [rangesFrom]
  | succ n ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · show start + size - start = size; omega
    · exact ih _ r hr

/-- **No false alarm.** Reading a table by ranges of its primary key, upwards. -/
theorem ranges_upwards_are_excused (size : Int) (hs : 1 < size) (n : Nat)
    (start : Int) :
    isSplitByKey ((rangesFrom size (n + 1) start).map withRange) = true := by
  rw [isSplitByKey_withRange]
  have hsize := size_rangesFrom size (n + 1) start
  have hup := upwards_rangesFrom size (n + 1) start
  have heq : allEqual ((rangesFrom size (n + 1) start).map fun r => r.high - r.low).dropLast
      = true := by
    have : ∀ x ∈ ((rangesFrom size (n + 1) start).map fun r => r.high - r.low).dropLast,
        x = size := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take (List.dropLast_eq_take ▸ hx))
      exact hsize r hr
    exact allEqual_of_forall size _ this
  obtain ⟨last, hlast⟩ : ∃ last, (rangesFrom size (n + 1) start).getLast? = some last :=
    ⟨_, List.getLast?_eq_some_getLast (by simp [rangesFrom])⟩
  have hl := hsize last (List.mem_of_getLast? hlast)
  have hf : start + size - start = size := by omega
  rw [show rangesFrom size (n + 1) start
    = { low := start, high := start + size } :: rangesFrom size n (start + size) from rfl]
    at heq hlast hup ⊢
  simp only [rangesOfOneKey, hlast, heq, hup, hl, hf]
  simp [hs]

theorem pairs_append_two {α : Type} (l : List α) (a b : α) :
    pairs (l ++ [a, b]) = pairs (l ++ [a]) ++ [(a, b)] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa using ih

theorem downwards_reverse (rs : List KeyRange) (h : upwards rs = true) :
    downwards rs.reverse = true := by
  induction rs with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [upwards, pairs_cons, List.all_cons, Bool.and_eq_true] at h
      have ih := ih h.2
      simp only [downwards, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append] at ih ⊢
      rw [pairs_append_two, List.all_append, ih]
      simpa using (beq_iff_eq.1 h.1).symm

/-- **No false alarm.** The same ranges, read from the highest to the lowest. -/
theorem ranges_downwards_are_excused (size : Int) (hs : 1 < size) (n : Nat) (start : Int) :
    isSplitByKey ((rangesFrom size (n + 1) start).reverse.map withRange) = true := by
  rw [isSplitByKey_withRange]
  have hsize : ∀ r ∈ (rangesFrom size (n + 1) start).reverse, r.high - r.low = size :=
    fun r hr => size_rangesFrom size (n + 1) start r (List.mem_reverse.1 hr)
  have hpk : ∀ (n : Nat) (start : Int), ∀ r ∈ rangesFrom size n start, r.isPrimaryKey = true := by
    intro n
    induction n with
    | zero => simp [rangesFrom]
    | succ n ih =>
      intro start r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact ih _ r hr
  have hdown := downwards_reverse _ (upwards_rangesFrom size (n + 1) start)
  have hkey : ∀ r ∈ (rangesFrom size (n + 1) start).reverse, r.isPrimaryKey = true :=
    fun r hr => hpk _ _ r (List.mem_reverse.1 hr)
  have hne : (rangesFrom size (n + 1) start).reverse ≠ [] := by simp [rangesFrom]
  generalize (rangesFrom size (n + 1) start).reverse = rs at *
  match rs, hne with
  | first :: rest, _ =>
    have hlast : (first :: rest).getLast? = some ((first :: rest).getLast (by simp)) :=
      List.getLast?_eq_some_getLast _
    have hl := hsize _ (List.getLast_mem (l := first :: rest) (by simp))
    have hf := hsize first (by simp)
    have heq : allEqual ((first :: rest).map fun r => r.high - r.low).dropLast = true := by
      refine allEqual_of_forall size _ fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.dropLast_subset _ hx)
      exact hsize r hr
    simp only [rangesOfOneKey, hlast, heq, hdown, hl, hf, hkey first (by simp)]
    simp [hs]

end QuerySpy
