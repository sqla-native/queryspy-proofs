import QuerySpyRules.Splitting
/-!
# Paging by two columns

`(customer, line) > (5, 2)` is one position, and the rule judges its values together.
-/

namespace QuerySpy

abbrev Row := Int × Int

/-- `(a, b) > (:a, :b)`, or the same written with `OR`. -/
def afterRow (size : Int) (r : Row) : Run :=
  { limit := some size, bounds := [r.1, r.2], afterARow := true }

def isWalkByRow (size : Int) (perItem overItems : Bool) (rows : List Row) : Bool :=
  isWalk perItem overItems [0, 0] (rows.map (afterRow size))

theorem columns_rows (size : Int) (a : Row) (l : List Row) :
    columns (((a :: l).map (afterRow size)).map Run.bounds) =
      [(a :: l).map (·.1), (a :: l).map (·.2)] := by
  have h0 : ∀ l : List Row, ((l.map (afterRow size)).map Run.bounds).filterMap (·[0]?)
      = l.map (·.1) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.filterMap_cons, ih]; rfl
  have h1 : ∀ l : List Row, ((l.map (afterRow size)).map Run.bounds).filterMap (·[1]?)
      = l.map (·.2) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.filterMap_cons, ih]; rfl
  have : columns (((a :: l).map (afterRow size)).map Run.bounds) =
      [(((a :: l).map (afterRow size)).map Run.bounds).filterMap (·[0]?),
        (((a :: l).map (afterRow size)).map Run.bounds).filterMap (·[1]?)] := rfl
  rw [this, h0, h1]

/-- The rule on positions of two values. -/
theorem isWalkByRow_eq (size : Int) (hs : 2 ≤ size) (perItem overItems : Bool) (a : Row)
    (l : List Row) :
    isWalkByRow size perItem overItems (a :: l) =
      if allEqual ((a :: l).map (·.1)) then
        !allEqual ((a :: l).map (·.2)) &&
          isWalkByKey 0 ((a :: l).map (·.2)) size perItem overItems
      else movesOnAsRows ((a :: l).map fun r => [r.1, r.2]) size &&
        (decide (50 ≤ size) || !perItem) := by
  have hl : allEqual (((a :: l).map (afterRow size)).map Run.limit) = true := by
    rw [List.map_map]; exact allEqual_map_const _ (some size) _ (by simp [afterRow])
  have hi : allEqual (((a :: l).map (afterRow size)).map Run.lists) = true := by
    rw [List.map_map]; exact allEqual_map_const _ [] _ (by simp [afterRow])
  have ho : allEqual (((a :: l).map (afterRow size)).map Run.offset) = true := by
    rw [List.map_map]; exact allEqual_map_const _ none _ (by simp [afterRow])
  have hh : (((a :: l).map (afterRow size)).map Run.limit).head? = some (some size) := rfl
  have hr : (((a :: l).map (afterRow size)).map Run.afterARow).headD false = true := rfl
  have hrows : ((a :: l).map (afterRow size)).map (fun r => [0, 1].map fun i => r.bounds.getD i 0)
      = (a :: l).map fun r => [r.1, r.2] := by
    rw [List.map_map]; rfl
  have h2 : ¬ size < 2 := by omega
  unfold isWalkByRow isWalk
  simp only [hh, h2, hl, hi, ho, columns_rows, hr, ite_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true]
  have hrange : List.range [(a :: l).map (·.1), (a :: l).map (·.2)].length = [0, 1] := rfl
  rw [hrange]
  simp only [List.filter, List.getD_cons_zero, List.getD_cons_succ]
  cases h1 : allEqual ((a :: l).map (·.1)) <;> cases h2 : allEqual ((a :: l).map (·.2))
  · simp only [Bool.not_false, hrows]; simp
  · simp only [Bool.not_false, Bool.not_true]
    rw [ite_eq_left (by decide), hrows]; simp
  · simp only [Bool.not_false, Bool.not_true]
    rw [ite_eq_right (by decide)]; simp
  · simp

theorem pairs_map {α β : Type} (f : α → β) (l : List α) :
    pairs (l.map f) = (pairs l).map fun p => (f p.1, f p.2) := by
  rw [pairs, pairs, ← List.map_tail, List.zip_map]; rfl

/-- What the rule asks of neighbours: the first value moves one way or stays, no row comes twice,
and while the first stays, the second moves one way, a page or more before the last step. -/
def RowsMoveOn (size : Int) (rows : List Row) : Prop :=
  ((∀ p ∈ pairs rows, p.1.1 ≤ p.2.1) ∨ ∀ p ∈ pairs rows, p.2.1 ≤ p.1.1) ∧
    (∀ p ∈ pairs rows, p.1 ≠ p.2) ∧
    ((∀ p ∈ pairs rows, p.1.1 = p.2.1 → p.1.2 < p.2.2) ∨
      ∀ p ∈ pairs rows, p.1.1 = p.2.1 → ¬ p.1.2 < p.2.2) ∧
    ∀ p ∈ (pairs rows).dropLast, p.1.1 = p.2.1 → isPageApart size (p.1.2, p.2.2) = true

theorem movesOnAsRows_iff (size : Int) (rows : List Row) :
    movesOnAsRows (rows.map fun r => [r.1, r.2]) size = true ↔ RowsMoveOn size rows := by
  have hf : (rows.map fun r => [r.1, r.2]).map (·.headD 0) = rows.map (·.1) := by
    rw [List.map_map]; rfl
  unfold movesOnAsRows RowsMoveOn
  simp only [hf, pairs_map, ← List.map_dropLast]
  simp [-List.map_dropLast, staysWithin, lastValues, Prod.ext_iff, and_assoc,
    Decidable.imp_iff_not_or]

theorem allEqual_firsts (rows : List Row) (h : allEqual (rows.map (·.1)) = true) :
    ∀ p ∈ pairs rows, p.1.1 = p.2.1 := by
  cases rows with
  | nil => simp
  | cons a l =>
    have hall : ∀ r ∈ a :: l, r.1 = a.1 := by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · have := List.all_eq_true.1 h r.1 (List.mem_map_of_mem hr)
        simpa using this
    intro p hp
    have := mem_pairs _ p hp
    rw [hall _ (List.dropLast_subset _ this.1), hall _ this.2]

/-- **The rule on two columns**, in terms of the positions alone. -/
theorem isWalkByRow_iff (size : Int) (hs : 2 ≤ size) (perItem overItems : Bool) (a b : Row)
    (l : List Row) :
    isWalkByRow size perItem overItems (a :: b :: l) = true ↔
      RowsMoveOn size (a :: b :: l) ∧ (50 ≤ size ∨ perItem = false ∨
        (allEqual ((a :: b :: l).map (·.1)) = true ∧
          ∀ p ∈ pairs (a :: b :: l), isPageApart size (p.1.2, p.2.2) = true)) := by
  rw [isWalkByRow_eq size hs]
  by_cases h : allEqual ((a :: b :: l).map (·.1)) = true
  · have hstay := allEqual_firsts _ h
    have hw (c : List Int) : isWalkByKey 0 c size perItem overItems =
        (isCursor c size && ((pairs c).all (isPageApart size) || decide (50 ≤ size) || !perItem)) := by
      simp [isWalkByKey, isAgainst]
    have hne : isCursor ((a :: b :: l).map (·.2)) size = true →
        allEqual ((a :: b :: l).map (·.2)) = false := by
      intro hc
      have : a.2 ≠ b.2 := by
        intro he
        simp [isCursor, movesOneWay, he] at hc
      simp [allEqual, Ne.symm this]
    have hiff : isCursor ((a :: b :: l).map (·.2)) size = true ↔ RowsMoveOn size (a :: b :: l) := by
      have hd : ∀ p ∈ (pairs (a :: b :: l)).dropLast, p.1.1 = p.2.1 :=
        fun p hp => hstay p (List.dropLast_subset _ hp)
      simp only [isCursor, movesOneWay, fullPages, pairs_map, ← List.map_dropLast, RowsMoveOn,
        List.all_map, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Function.comp,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hdir, hfull⟩
        refine ⟨.inl fun p hp => by have := hstay p hp; omega, fun p hp he => ?_, ?_,
          fun p hp _ => hfull p hp⟩
        · rcases hdir with hdir | hdir <;> have := hdir p hp <;> rw [he] at this <;> omega
        · rcases hdir with hdir | hdir
          · exact .inl fun p hp _ => hdir p hp
          · exact .inr fun p hp _ => by have := hdir p hp; omega
      · rintro ⟨-, hdiff, hdir, hfull⟩
        refine ⟨?_, fun p hp => hfull p hp (hd p hp)⟩
        rcases hdir with hdir | hdir
        · exact .inl fun p hp => hdir p hp (hstay p hp)
        · refine .inr fun p hp => ?_
          have h1 := hdir p hp (hstay p hp)
          have h2 : p.1.2 ≠ p.2.2 := fun he => hdiff p hp (Prod.ext (hstay p hp) he)
          omega
    rw [ite_eq_left h, hw, ← hiff]
    cases hc : isCursor ((a :: b :: l).map (·.2)) size
    · simp
    · rw [hne hc]
      simp only [Bool.not_false, Bool.true_and, true_and, h, pairs_map, List.all_map,
        Bool.or_eq_true, List.all_eq_true, Function.comp, decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inr h)
        · exact .inl h
        · exact .inr (.inl h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl h)
  · rw [ite_eq_right h, Bool.and_eq_true, movesOnAsRows_iff]
    simp only [h, false_and, or_false, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.false_eq_true]

/-- **More queries hide nothing.** A loop that is reported stays so, however it goes on. -/
theorem a_longer_loop_by_two_columns_is_still_reported (size : Int) (hs : 2 ≤ size)
    (perItem overItems : Bool) (a b : Row) (l more : List Row)
    (h : isWalkByRow size perItem overItems (a :: b :: l) = false) :
    isWalkByRow size perItem overItems (a :: b :: l ++ more) = false := by
  rw [← Bool.not_eq_true] at h ⊢
  intro hw
  apply h
  rw [List.cons_append, List.cons_append, isWalkByRow_iff size hs] at hw
  rw [isWalkByRow_iff size hs]
  have h1 := pairs_prefix (a :: b :: l) more
  rw [List.cons_append, List.cons_append] at h1
  have hs1 := h1.subset
  have hs2 : (pairs (a :: b :: l)).dropLast ⊆ (pairs (a :: b :: (l ++ more))).dropLast :=
    (dropLast_sublist h1.sublist).subset
  obtain ⟨⟨m1, m2, m3, m4⟩, hrest⟩ := hw
  refine ⟨⟨m1.imp (fun m p q => m p (hs1 q)) (fun m p q => m p (hs1 q)), fun p q => m2 p (hs1 q),
    m3.imp (fun m p q => m p (hs1 q)) (fun m p q => m p (hs1 q)), fun p q => m4 p (hs2 q)⟩, ?_⟩
  rcases hrest with hr | hr | ⟨hr, hr'⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · refine .inr (.inr ⟨?_, fun p q => hr' p (hs1 q)⟩)
    simp only [allEqual, List.map_cons, List.map_append, List.all_cons, List.all_append,
      Bool.and_eq_true] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩

/-! ## A pager by two columns -/

/-- The order of `ORDER BY a, b`. -/
def rowLt (r s : Row) : Prop := r.1 < s.1 ∨ (r.1 = s.1 ∧ r.2 < s.2)
instance (r s : Row) : Decidable (rowLt r s) := inferInstanceAs (Decidable (_ ∨ _))

def rowPage (keys : List Row) (size : Nat) (k : Row) : List Row :=
  (keys.filter (rowLt k ·)).take size

def rowCursors (keys : List Row) (size : Nat) : Nat → Row → List Row
  | 0, _ => []
  | fuel + 1, k => k :: match (rowPage keys size k).getLast? with
    | none => []
    | some last => rowCursors keys size fuel last

theorem rowPage_last (keys : List Row) (size : Nat) (k last : Row) (hkeys : keys.Pairwise rowLt)
    (h : (rowPage keys size k).getLast? = some last) :
    rowLt k last ∧ (rowPage keys size last ≠ [] → k.1 = last.1 → k.2 + size ≤ last.2) := by
  have hp : (rowPage keys size k).Pairwise rowLt := (hkeys.filter _).take
  have hk : ∀ x ∈ rowPage keys size k, rowLt k x := by
    intro x hx
    simpa using (List.mem_filter.1 (List.mem_of_mem_take hx)).2
  have hmem := List.mem_of_getLast? h
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h
  have hle : ∀ x ∈ rowPage keys size k, x = last ∨ rowLt x last := by
    intro x hx
    rw [hys] at hx hp
    rcases List.mem_append.1 hx with hx | hx
    · exact .inr ((List.pairwise_append.1 hp).2.2 x hx last (by simp))
    · exact .inl (by simpa using hx)
  refine ⟨hk last hmem, fun hne hsame => ?_⟩
  by_cases hfull : size ≤ (keys.filter (rowLt k ·)).length
  · have hlen : (rowPage keys size k).length = size := by simp [rowPage, hfull]
    have hone : ∀ x ∈ rowPage keys size k, x.1 = k.1 := by
      intro x hx
      have h1 := hk x hx
      rcases hle x hx with rfl | h2
      · exact hsame.symm
      · unfold rowLt at h1 h2; omega
    have hsec : ((rowPage keys size k).map (·.2)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hp.imp_of_mem fun {x y} hx hy hxy => ?_
      have := hone x hx; have := hone y hy; unfold rowLt at hxy; omega
    have := add_length_le_getLast k.2 _ hsec (by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have := hone x hx; have := hk x hx; unfold rowLt at this; omega) last.2 (by simp [h])
    simpa [hlen] using this
  · exfalso
    have hall : rowPage keys size k = keys.filter (rowLt k ·) := by
      unfold rowPage; exact List.take_of_length_le (by omega)
    apply hne
    have : keys.filter (rowLt last ·) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hlt
      have hlt : rowLt last x := by simpa using hlt
      have h1 := hk last hmem
      have hxm : x ∈ rowPage keys size k := by
        rw [hall]
        refine List.mem_filter.2 ⟨hx, ?_⟩
        simp only [decide_eq_true_eq]
        unfold rowLt at *; omega
      rcases hle x hxm with rfl | h2 <;> unfold rowLt at * <;> omega
    simp [rowPage, this]

theorem rowCursors_steps (keys : List Row) (size : Nat) (hkeys : keys.Pairwise rowLt)
    (fuel : Nat) (k : Row) :
    (pairs (rowCursors keys size fuel k)).all (fun p => rowLt p.1 p.2) = true ∧
      (pairs (rowCursors keys size fuel k)).dropLast.all
        (fun p => p.1.1 != p.2.1 || isPageApart size (p.1.2, p.2.2)) = true := by
  induction fuel generalizing k with
  | zero => simp [rowCursors]
  | succ fuel ih =>
    cases h : (rowPage keys size k).getLast? with
    | none => simp [rowCursors, h]
    | some last =>
      obtain ⟨hlt, hfull⟩ := rowPage_last keys size k last hkeys h
      have ih := ih last
      cases fuel with
      | zero => simp [rowCursors, h]
      | succ fuel =>
        cases h' : (rowPage keys size last).getLast? with
        | none => simp [rowCursors, h, h', hlt]
        | some next =>
          have hne : rowPage keys size last ≠ [] := by intro h0; simp [h0] at h'
          have hstep : (k.1 != last.1 || isPageApart size (k.2, last.2)) = true := by
            by_cases he : k.1 = last.1
            · have := hfull hne he
              simp [isPageApart, he]; omega
            · simp [he]
          have e : rowCursors keys size (fuel + 2) k
              = k :: last :: (rowCursors keys size (fuel + 1) last).tail := by
            simp [rowCursors, h, h']
          have e' : last :: (rowCursors keys size (fuel + 1) last).tail
              = rowCursors keys size (fuel + 1) last := by simp [rowCursors, h']
          rw [e, pairs_cons, e']
          exact ⟨by simpa [hlt] using ih.1, dropLast_cons_all _ _ _ (fun _ => hstep) ih.2⟩

/-- **No false alarm.** Reading a table page by page by two whole-number columns is never
reported: whatever the rows, wherever it starts, and however early it stops. -/
theorem paging_by_two_columns_is_excused (overItems : Bool) (keys : List Row) (size : Nat)
    (hkeys : keys.Pairwise rowLt) (hs : 2 ≤ size) (fuel : Nat) (k : Row)
    (hmany : 2 ≤ (rowCursors keys size fuel k).length) :
    isWalkByRow size false overItems (rowCursors keys size fuel k) = true := by
  obtain ⟨h1, h2⟩ := rowCursors_steps keys size hkeys fuel k
  match hc : rowCursors keys size fuel k with
  | [] => simp [hc] at hmany
  | [_] => simp [hc] at hmany
  | a :: b :: l =>
    rw [hc] at h1 h2
    rw [isWalkByRow_iff size (by omega)]
    have h1 : ∀ p ∈ pairs (a :: b :: l), rowLt p.1 p.2 := by
      intro p hp; simpa using List.all_eq_true.1 h1 p hp
    refine ⟨⟨.inl fun p hp => ?_, fun p hp he => ?_, .inl fun p hp he => ?_, fun p hp he => ?_⟩,
      .inr (.inl rfl)⟩
    · have := h1 p hp; unfold rowLt at this; omega
    · have := h1 p hp; rw [he] at this; unfold rowLt at this; omega
    · have := h1 p hp; unfold rowLt at this; omega
    · simpa [he] using List.all_eq_true.1 h2 p hp

end QuerySpy
