import QuerySpyRules.Chunks
/-!
# Splitting a group

queryspy counts repeats within each step of a test, and apart for each request and task. That can
miss a finding. For it never to add one, whatever excuses a group has to excuse each part of it too.
A longer run is the same question the other way round: what came first is a part of it.
-/

namespace QuerySpy

variable {α : Type}

theorem pairs_dropLast : ∀ l : List α, (pairs l).dropLast = pairs l.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have ih := pairs_dropLast (b :: c :: l)
    simp only [pairs_cons, List.dropLast_cons_cons] at ih ⊢
    rw [ih]

theorem mem_pairs : ∀ (l : List α) (p : α × α), p ∈ pairs l → p.1 ∈ l.dropLast ∧ p.2 ∈ l
  | [], p, h => by simp at h
  | [_], p, h => by simp at h
  | a :: b :: l, p, h => by
    rw [pairs_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_pairs (b :: l) p h
      exact ⟨by simp [this.1], by simp [this.2]⟩

/-- A relation between neighbours holds between all, if it is transitive. -/
theorem pairs_all_iff (r : α × α → Bool)
    (trans : ∀ a b c, r (a, b) = true → r (b, c) = true → r (a, c) = true) :
    ∀ l : List α, (pairs l).all r = true ↔ l.Pairwise fun a b => r (a, b) = true
  | [] => by simp
  | [_] => by simp
  | a :: b :: l => by
    have ih := pairs_all_iff r trans (b :: l)
    rw [pairs_cons, List.all_cons, Bool.and_eq_true, ih, List.pairwise_cons (a := a)]
    constructor
    · rintro ⟨hab, hl⟩
      refine ⟨fun x hx => ?_, hl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact trans a b x hab ((List.pairwise_cons.1 hl).1 x hx)
    · rintro ⟨ha, hl⟩; exact ⟨ha b (by simp), hl⟩

theorem all_sublist (r : α × α → Bool)
    (trans : ∀ a b c, r (a, b) = true → r (b, c) = true → r (a, c) = true)
    {part whole : List α} (h : part.Sublist whole) (hw : (pairs whole).all r = true) :
    (pairs part).all r = true :=
  (pairs_all_iff r trans _).2 (((pairs_all_iff r trans _).1 hw).sublist h)

theorem dropLast_sublist {part whole : List α} (h : part.Sublist whole) :
    part.dropLast.Sublist whole.dropLast := by
  have := h.reverse.tail
  rw [List.tail_reverse, List.tail_reverse] at this
  exact List.reverse_sublist.1 this

theorem pairs_prefix (part rest : List α) : pairs part <+: pairs (part ++ rest) := by
  induction part with
  | nil => simp
  | cons x part ih =>
    cases part with
    | nil => simp
    | cons y part => simpa using ih

/-! ## Pages -/

def goesUp (size : Int) (p : Int × Int) : Bool := p.1 < p.2 && p.1 + size ≤ p.2
def goesDown (size : Int) (p : Int × Int) : Bool := p.1 > p.2 && p.2 + size ≤ p.1

theorem all_and (r s : α × α → Bool) (l : List (α × α)) :
    l.all (fun p => r p && s p) = (l.all r && l.all s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, ih]; cases r a <;> cases s a <;> simp

theorem apart_up (size : Int) (l : List Int) (h : (pairs l).all (fun p => p.1 < p.2) = true) :
    (pairs l).all (isPageApart size) = (pairs l).all (goesUp size) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  rw [List.all_eq_true] at h
  constructor <;> intro H p hp <;> have h1 := h p hp <;> have h2 := H p hp <;>
    simp [isPageApart, goesUp] at h1 h2 ⊢ <;> omega

theorem apart_down (size : Int) (l : List Int) (h : (pairs l).all (fun p => p.1 > p.2) = true) :
    (pairs l).all (isPageApart size) = (pairs l).all (goesDown size) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  rw [List.all_eq_true] at h
  constructor <;> intro H p hp <;> have h1 := h p hp <;> have h2 := H p hp <;>
    simp [isPageApart, goesDown] at h1 h2 ⊢ <;> omega

/-- The steps of a walk, all of them or all but the last, are a page apart in each part too. -/
theorem apart_sublist (size : Int) {part whole : List Int}
    (h : part.Sublist whole) (h1 : movesOneWay whole = true)
    (h2 : (pairs whole).all (isPageApart size) = true) :
    (pairs part).all (isPageApart size) = true := by
  simp only [movesOneWay, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [apart_up size _ h1] at h2
    have := all_sublist _ (by simp [goesUp]; omega) h h2
    rw [apart_up size _ (all_sublist _ (by simp; omega) h h1)]; exact this
  · rw [apart_down size _ h1] at h2
    have := all_sublist _ (by simp [goesDown]; omega) h h2
    rw [apart_down size _ (all_sublist _ (by simp; omega) h h1)]; exact this

theorem oneWay_sublist {part whole : List Int} (h : part.Sublist whole)
    (h1 : movesOneWay whole = true) : movesOneWay part = true := by
  simp only [movesOneWay, Bool.or_eq_true] at h1 ⊢
  exact h1.imp (all_sublist _ (by simp; omega) h) (all_sublist _ (by simp; omega) h)

theorem isCursor_sublist (size : Int) {part whole : List Int}
    (h : part.Sublist whole) (hw : isCursor whole size = true) : isCursor part size = true := by
  simp only [isCursor, Bool.and_eq_true, fullPages, pairs_dropLast] at hw ⊢
  exact ⟨oneWay_sublist h hw.1, apart_sublist size (dropLast_sublist h)
    (oneWay_sublist (List.dropLast_sublist _) hw.1) hw.2⟩

theorem up_ends (a b : Int) (l : List Int)
    (h : (pairs (a :: b :: l)).all (fun p => p.1 < p.2) = true) : a < (a :: b :: l).getLastD 0 := by
  rw [pairs_all_iff _ (by simp; omega)] at h
  have := (List.pairwise_cons.1 h).1 _ (List.getLast_mem (l := b :: l) (by simp))
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
  simpa [List.getLast_cons] using this

theorem down_ends (a b : Int) (l : List Int)
    (h : (pairs (a :: b :: l)).all (fun p => p.1 > p.2) = true) : (a :: b :: l).getLastD 0 < a := by
  rw [pairs_all_iff _ (by simp; omega)] at h
  have := (List.pairwise_cons.1 h).1 _ (List.getLast_mem (l := b :: l) (by simp))
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
  simpa [List.getLast_cons] using this

theorem isAgainst_iff (a : Int) (l : List Int) (way : Int) : isAgainst (a :: l) way = true ↔
    (0 < way ∧ (a :: l).getLastD 0 < a) ∨ (way < 0 ∧ a < (a :: l).getLastD 0) := by
  unfold isAgainst
  show (if 0 < way then decide ((a :: l).getLastD 0 < a)
    else (decide (way < 0) && decide (a < (a :: l).getLastD 0))) = true ↔ _
  by_cases h : 0 < way
  · rw [ite_eq_left h, decide_eq_true_eq]; omega
  · rw [ite_eq_right h, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega

/-- A part goes the same way as the whole. -/
theorem isAgainst_sublist (way a b a' b' : Int) (l l' : List Int)
    (h : (a' :: b' :: l').Sublist (a :: b :: l)) (hone : movesOneWay (a :: b :: l) = true)
    (hp : isAgainst (a' :: b' :: l') way = true) : isAgainst (a :: b :: l) way = true := by
  simp only [movesOneWay, Bool.or_eq_true] at hone
  rw [isAgainst_iff] at hp ⊢
  rcases hone with hup | hdown
  · have h1 := up_ends _ _ _ hup
    have h2 := up_ends _ _ _ (all_sublist _ (by simp; omega) h hup)
    omega
  · have h1 := down_ends _ _ _ hdown
    have h2 := down_ends _ _ _ (all_sublist _ (by simp; omega) h hdown)
    omega

theorem ne_of_oneWay (a b : Int) (l : List Int) (h : movesOneWay (a :: b :: l) = true) : a ≠ b := by
  simp [movesOneWay] at h; omega

/-- **Pages can be split.** Any two or more of the pages that are excused together are
excused on their own, if they do not go against their own comparison. -/
theorem a_part_of_the_pages_is_excused (perItem overItems : Bool) (way size a b a' b' : Int)
    (l l' : List Int) (hs : 2 ≤ size) (hab : a ≠ b)
    (h : (a' :: b' :: l').Sublist (a :: b :: l))
    (hway : (isAgainst (a :: b :: l) way && overItems) = false)
    (hw : isWalk perItem overItems [way] ((a :: b :: l).map (afterKey size)) = true) :
    isWalk perItem overItems [way] ((a' :: b' :: l').map (afterKey size)) = true := by
  rw [isWalk_afterKey perItem overItems way size a b l hs hab, isWalkByKey, hway] at hw
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hw
  have hc := isCursor_sublist size h hw.1
  have hone : movesOneWay (a :: b :: l) = true := by
    have := hw.1; simp only [isCursor, Bool.and_eq_true] at this; exact this.1
  have hway' : (isAgainst (a' :: b' :: l') way && overItems) = false := by
    cases ho : overItems
    · simp
    · rw [Bool.and_true]
      rw [ho, Bool.and_true] at hway
      exact Bool.eq_false_iff.2 fun hp =>
        Bool.eq_false_iff.1 hway (isAgainst_sublist way a b a' b' l l' h hone hp)
  rw [isWalk_afterKey perItem overItems way size a' b' l' hs
    (ne_of_oneWay _ _ _ (oneWay_sublist h hone)), isWalkByKey, hway', hc, Bool.true_and]
  have h2 := hw.2
  simp only [Bool.or_eq_true, Bool.false_eq_true, ite_false] at h2 ⊢
  exact h2.imp (Or.imp (apart_sublist size h hone) id) id

/-- **The exception.** Planned pages read from the last one to the first are excused. Every other
one of them is not: they are two pages apart, and only steps of one page are taken for planned. -/
theorem a_part_of_planned_pages_is_reported :
    let pages (starts : List Int) := isWalk true true [1] (starts.map (afterKey 100))
    pages [300, 200, 100, 0] = true ∧ pages [300, 100] = false ∧ pages [200, 0] = false := by
  decide +kernel

/-- **More pages hide nothing.** A loop by one key that is reported stays reported however
much longer it runs. -/
theorem a_longer_loop_is_still_reported (perItem overItems : Bool) (way size a b : Int)
    (l more : List Int) (hs : 2 ≤ size) (hab : a ≠ b)
    (h : isWalk perItem overItems [way] ((a :: b :: l).map (afterKey size)) = false) :
    isWalk perItem overItems [way] ((a :: b :: (l ++ more)).map (afterKey size)) = false := by
  rw [Bool.eq_false_iff] at h ⊢
  intro hw
  apply h
  have hsub : (a :: b :: l).Sublist (a :: b :: (l ++ more)) := by simp
  by_cases hway : (isAgainst (a :: b :: (l ++ more)) way && overItems) = false
  · exact a_part_of_the_pages_is_excused perItem overItems way size a b a b _ l hs hab hsub hway hw
  · rw [Bool.not_eq_false] at hway
    rw [isWalk_afterKey _ _ _ _ _ _ _ hs hab, isWalkByKey] at hw ⊢
    simp only [hway, ite_true, Bool.and_eq_true] at hw
    have hall : (pairs (a :: b :: l)).all
        (fun p => decide (((p.2 - p.1).natAbs : Int) = size)) = true := by
      rw [List.all_eq_true]
      exact fun p hp => List.all_eq_true.1 hw.2 p ((pairs_prefix _ more).subset hp)
    have hapart : (pairs (a :: b :: l)).all (isPageApart size) = true := by
      rw [List.all_eq_true] at hall ⊢
      intro p hp
      have := hall p hp
      simp only [decide_eq_true_eq] at this
      simp [isPageApart, this]
    rw [isCursor_sublist size hsub hw.1, hapart, hall]
    simp

/-! ## Pieces of a list -/

/-- What sorting is for in the rule: every piece has `m` keys, except for one with fewer. -/
theorem sizes_iff (sizes : List Nat) (h2 : 2 ≤ sizes.length) (m : Nat) :
    let sorted := sizes.mergeSort (· ≥ ·)
    (sorted.headD 0 = m ∧ allEqual sorted.dropLast = true) ↔
      (∀ x ∈ sizes, x ≤ m) ∧ sizes.countP (· ≠ m) ≤ 1 := by
  intro sorted
  have hp : sorted.Perm sizes := List.mergeSort_perm _ _
  have hs : sorted.Pairwise fun a b => b ≤ a := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≥ b))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) sizes
    exact this.imp (by simp)
  have hm : (∀ x ∈ sizes, x ≤ m) ↔ ∀ x ∈ sorted, x ≤ m :=
    ⟨fun h x hx => h x (hp.mem_iff.1 hx), fun h x hx => h x (hp.mem_iff.2 hx)⟩
  rw [hm, ← hp.countP_eq]
  have hlen : 2 ≤ sorted.length := hp.length_eq ▸ h2
  clear hm hp h2
  generalize sorted = l at hs hlen
  match l, hlen with
  | a :: b :: t, _ =>
    have e := List.dropLast_concat_getLast (l := a :: b :: t) (by simp)
    generalize hz : (a :: b :: t).getLast (by simp) = z at e
    have hd : (a :: b :: t).dropLast = a :: (b :: t).dropLast := rfl
    generalize (b :: t).dropLast = init at hd
    rw [hd] at e ⊢
    rw [← e] at hs ⊢
    simp only [List.cons_append, List.headD_cons]
    rw [List.pairwise_append] at hs
    constructor
    · rintro ⟨rfl, hall⟩
      simp only [allEqual, List.all_eq_true, beq_iff_eq] at hall
      constructor
      · intro x hx
        rw [← List.cons_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_of_eq (hall x hx)
        · exact hs.2.2 a (by simp) x (by simp)
      · have : init.countP (· ≠ a) = 0 := by
          rw [List.countP_eq_zero]; intro x hx; simp [hall x hx]
        rw [List.countP_cons, List.countP_append, this]
        simp only [ne_eq, not_true_eq_false, decide_false, List.countP_singleton]
        split <;> simp
    · rintro ⟨hle, hc⟩
      have key : ∀ x ∈ a :: init, x = m := by
        intro x hx
        refine Classical.byContradiction fun hne => ?_
        have h1 := hle x (by rw [← List.cons_append]; exact List.mem_append_left _ hx)
        have h2 := hs.2.2 x hx z (by simp)
        have hzne : z ≠ m := by omega
        have h3 : 0 < (a :: init).countP (· ≠ m) :=
          List.countP_pos_iff.2 ⟨x, hx, by simpa using hne⟩
        rw [← List.cons_append, List.countP_append] at hc
        have h4 : [z].countP (· ≠ m) = 1 := by simp [hzne]
        omega
      refine ⟨key a (by simp), ?_⟩
      exact allEqual_of_forall m _ key

theorem flatten_sublist {part whole : List (List α)} (h : part.Sublist whole) :
    part.flatten.Sublist whole.flatten := by
  induction h with
  | slnil => exact .refl _
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => exact ih.append_left a

/-- **Pieces can be split.** Any two or more of the pieces that are excused together are
excused on their own. -/
theorem a_part_of_the_pieces_is_excused (isSplit : Bool) {part whole : List (List Int)}
    (h : part.Sublist whole) (h2 : 2 ≤ part.length)
    (hw : chunksOfOneList isSplit whole = true) :
    chunksOfOneList isSplit part = true := by
  have h2' : 2 ≤ whole.length := Nat.le_trans h2 h.length_le
  have hsize := h.map List.length
  have iw := sizes_iff (whole.map List.length) (by simpa using h2')
  have ip := sizes_iff (part.map List.length) (by simpa using h2)
  simp only at iw ip
  simp only [chunksOfOneList] at hw ⊢
  generalize ((whole.map List.length).mergeSort (· ≥ ·)) = sw at hw iw
  generalize ((part.map List.length).mergeSort (· ≥ ·)) = sp at ip ⊢
  by_cases hbig : sw.headD 0 < 2
  · simp only [hbig, decide_true, Bool.true_or, ite_true] at hw; cases hw
  by_cases heq : allEqual sw.dropLast = true
  · obtain ⟨hle, hc⟩ := (iw (sw.headD 0)).1 ⟨rfl, heq⟩
    obtain ⟨e1, e2⟩ := (ip (sw.headD 0)).2
      ⟨fun x hx => hle x (hsize.subset hx), Nat.le_trans (hsize.countP_le) hc⟩
    rw [e1, e2]
    simp only [heq, hbig] at hw ⊢
    by_cases hdup : whole.flatten.Nodup
    · have hp : part.flatten.Nodup := hdup.sublist (flatten_sublist h)
      simp only [distinct_length_lt_iff, hdup, hp, not_true_eq_false, ite_false] at hw ⊢
      exact hw
    · simp only [distinct_length_lt_iff, hdup, not_false_eq_true, ite_true] at hw
      simp only [decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false,
        Bool.and_eq_true] at hw
      simp only [hw.1, hw.2, Bool.true_and, Bool.true_or, decide_false,
        Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, ite_self]
  · simp only [Bool.not_eq_true] at heq
    simp only [heq, Bool.not_false, Bool.or_true, ite_true] at hw; cases hw

/-! ## Ranges of a key -/

/-- **The limit.** Four ranges are excused. Two workers take every other one, and what each
of them asks for is reported. -/
theorem a_part_of_the_ranges_is_reported :
    let ranges := (rangesFrom 100 4 0).map withRange
    isSplitByKey ranges = true ∧
      isSplitByKey [ranges[0], ranges[2]] = false ∧
      isSplitByKey [ranges[1], ranges[3]] = false := by
  decide +kernel

def KeyRange.size (r : KeyRange) : Int := r.high - r.low

/-- The next range begins a whole number of ranges further on. -/
def isAbove (size : Int) (p : KeyRange × KeyRange) : Bool :=
  p.1.low ≤ p.1.high && p.1.high ≤ p.2.low && decide (size ∣ p.2.low - p.1.low)

/-- The same downwards, where it is the upper ends that are a whole number apart. -/
def isBelow (size : Int) (p : KeyRange × KeyRange) : Bool :=
  p.2.low ≤ p.2.high && p.2.high ≤ p.1.low && decide (size ∣ p.1.high - p.2.high)

/-- What would do away with it: ranges of one size, except for a shorter last one, with gaps allowed. -/
def isPartition (rs : List KeyRange) : Bool :=
  match rs with
  | [] => false
  | first :: _ =>
    decide (1 < first.size) && rs.all (·.isPrimaryKey) &&
      rs.dropLast.all (·.size = first.size) && rs.all (·.size ≤ first.size) &&
      ((pairs rs).all (isAbove first.size) || (pairs rs).all (isBelow first.size))

theorem isAbove_trans (s : Int) (a b c : KeyRange) (h1 : isAbove s (a, b) = true)
    (h2 : isAbove s (b, c) = true) : isAbove s (a, c) = true := by
  simp only [isAbove, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  refine ⟨⟨h1.1.1, by omega⟩, ?_⟩
  have := Int.dvd_add h1.2 h2.2
  rwa [show b.low - a.low + (c.low - b.low) = c.low - a.low by omega] at this

theorem isBelow_trans (s : Int) (a b c : KeyRange) (h1 : isBelow s (a, b) = true)
    (h2 : isBelow s (b, c) = true) : isBelow s (a, c) = true := by
  simp only [isBelow, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  refine ⟨⟨h2.1.1, by omega⟩, ?_⟩
  have := Int.dvd_add h1.2 h2.2
  rwa [show a.high - b.high + (b.high - c.high) = a.high - c.high by omega] at this

/-- **The fix is right.** Any two or more of the ranges are excused if all of them are. -/
theorem a_part_of_a_partition_is_one {part whole : List KeyRange} (h : part.Sublist whole)
    (h2 : 2 ≤ part.length) (hw : isPartition whole = true) : isPartition part = true := by
  match part, whole, h, h2 with
  | a' :: b' :: l', first :: rest, h, _ =>
    simp only [isPartition, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at hw ⊢
    obtain ⟨⟨⟨⟨hs, hpk⟩, heq⟩, hle⟩, hstep⟩ := hw
    have hd := dropLast_sublist h
    have hsize : a'.size = first.size := heq a' (hd.subset (by simp))
    rw [hsize]
    refine ⟨⟨⟨⟨hs, fun r hr => hpk r (h.subset hr)⟩, fun r hr => heq r (hd.subset hr)⟩,
      fun r hr => hle r (h.subset hr)⟩, ?_⟩
    have up := all_sublist (isAbove first.size) (isAbove_trans _) h
    have down := all_sublist (isBelow first.size) (isBelow_trans _) h
    simp only [List.all_eq_true] at up down
    exact hstep.imp up down

/-- **Nothing is lost.** What queryspy excuses is still excused, for ranges that are not upside
down. -/
theorem a_partition_covers_the_rule (rs : List KeyRange) (h2 : 2 ≤ rs.length)
    (hpk : ∀ r ∈ rs, r.isPrimaryKey = true) (hr : ∀ r ∈ rs, r.low ≤ r.high)
    (h : rangesOfOneKey rs = true) : isPartition rs = true := by
  match rs, h2 with
  | a :: b :: l, _ =>
    have hlast : (a :: b :: l).getLast? = some ((a :: b :: l).getLast (by simp)) :=
      List.getLast?_eq_some_getLast _
    simp only [rangesOfOneKey, hlast, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨-, hs⟩, heq⟩, hle⟩, hstep⟩ := h
    have hd : ∀ r ∈ (a :: b :: l).dropLast, r.size = a.size := by
      intro r hr
      rw [← List.map_dropLast] at heq
      simp only [List.dropLast_cons_cons, List.map_cons, allEqual, List.all_eq_true,
        beq_iff_eq] at heq hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact heq _ (List.mem_map_of_mem hr)
    have hall : ∀ r ∈ a :: b :: l, r.size ≤ a.size := by
      intro r hr
      rw [← List.dropLast_concat_getLast (l := a :: b :: l) (by simp), List.mem_append] at hr
      rcases hr with hr | hr
      · exact Int.le_of_eq (hd r hr)
      · rw [List.mem_singleton.1 hr]; exact hle
    simp only [isPartition, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true]
    refine ⟨⟨⟨⟨hs, hpk⟩, hd⟩, hall⟩, ?_⟩
    simp only [upwards, downwards, List.all_eq_true, beq_iff_eq] at hstep
    refine hstep.imp (fun H p hp => ?_) (fun H p hp => ?_)
    all_goals
      have hm := mem_pairs _ p hp
      have e := H p hp
      have s1 := hd _ hm.1
      have o1 := hr _ ((List.dropLast_sublist _).subset hm.1)
      have o2 := hr _ hm.2
      simp only [KeyRange.size] at s1
      simp only [isAbove, isBelow, Bool.and_eq_true, decide_eq_true_eq, KeyRange.size]
      refine ⟨⟨by omega, by omega⟩, decide_eq_true ⟨1, by omega⟩⟩

end QuerySpy
