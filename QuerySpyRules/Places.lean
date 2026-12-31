/-!
# One finding for each place

`_Repeats._by_place` in `_detect.py`. A group of queries that repeats can come from several places
in the code. Each that repeats enough on its own is a finding, and the rest goes with the largest.
A place is a number here, and a group is the place of each of its queries.
-/

namespace QuerySpy.Places

def distinct : List Nat → List Nat
  | [] => []
  | p :: ps => p :: (distinct ps).filter (· != p)

/-- The place with the most queries, the first of them if there are several. -/
def largest (group : List Nat) : List Nat → Nat
  | [] => 0
  | [p] => p
  | p :: q :: ps =>
    let rest := largest group (q :: ps)
    if group.count rest ≤ group.count p then p else rest

/-- The places that repeat enough. -/
def enough (threshold : Nat) (group : List Nat) : List Nat :=
  (distinct group).filter fun p => threshold ≤ group.count p

/-- Each finding, by its place and the number of queries in it. -/
def findings (threshold : Nat) (group : List Nat) : List (Nat × Nat) :=
  let most := largest group (distinct group)
  match enough threshold group with
  | [] => [(most, group.length)]
  | places => places.map fun p =>
      (p, group.count p + if p = most then group.countP (!places.contains ·) else 0)

theorem mem_distinct (l : List Nat) (p : Nat) : p ∈ distinct l ↔ p ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    simp only [distinct, List.mem_cons, List.mem_filter, ih, bne_iff_ne]
    by_cases h : p = a <;> simp [h]

theorem nodup_distinct (l : List Nat) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih => simp only [distinct, List.nodup_cons]; exact ⟨by simp, ih.filter _⟩

theorem largest_spec (group : List Nat) (ps : List Nat) (h : ps ≠ []) :
    largest group ps ∈ ps ∧ ∀ p ∈ ps, group.count p ≤ group.count (largest group ps) := by
  induction ps with
  | nil => exact absurd rfl h
  | cons p ps ih =>
    cases ps with
    | nil => simp [largest]
    | cons q ps =>
      obtain ⟨h1, h2⟩ := ih (by simp)
      unfold largest
      dsimp only
      split
      · rename_i hle
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (h2 x hx) hle
      · rename_i hle
        refine ⟨List.mem_cons_of_mem _ h1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h2 x hx

/-- The queries of some places, counted place by place. -/
theorem sum_counts (group places : List Nat) (h : places.Nodup) :
    (places.map (group.count ·)).sum = group.countP (places.contains ·) := by
  induction places with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    clear ih
    induction group with
    | nil => simp
    | cons g group ih =>
      simp only [List.count_cons, List.countP_cons] at ih ⊢
      by_cases hg : g = p
      · subst hg; simp [h.1] at ih ⊢; omega
      · by_cases hm : g ∈ ps <;> simp [hg, hm] at ih ⊢ <;> omega

theorem sum_with_rest (f : Nat → Nat) (most rest : Nat) (places : List Nat) (h : places.Nodup)
    (hm : most ∈ places) :
    (places.map fun p => f p + if p = most then rest else 0).sum = (places.map f).sum + rest := by
  induction places with
  | nil => simp at hm
  | cons p ps ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : p = most
    · have : (ps.map fun q => f q + if q = most then rest else 0) = ps.map f := by
        apply List.map_congr_left
        intro q hq
        have : q ≠ most := fun e => h.1 (hp ▸ e ▸ hq)
        simp [this]
      rw [this, ite_eq_left hp]; omega
    · rw [ih h.2 (by simpa [Ne.symm hp] using hm), ite_eq_right hp]; omega

theorem mem_enough (threshold : Nat) (group : List Nat) (p : Nat) :
    p ∈ enough threshold group ↔ p ∈ group ∧ threshold ≤ group.count p := by
  simp [enough, mem_distinct]

theorem most_is_enough (threshold : Nat) (group : List Nat) (h : enough threshold group ≠ []) :
    largest group (distinct group) ∈ enough threshold group := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
  rw [mem_enough] at hp
  have hd : p ∈ distinct group := (mem_distinct _ _).2 hp.1
  obtain ⟨h1, h2⟩ := largest_spec group (distinct group) (List.ne_nil_of_mem hd)
  exact (mem_enough _ _ _).2 ⟨(mem_distinct _ _).1 h1, Nat.le_trans hp.2 (h2 p hd)⟩

/-- **No query is lost, and none counts twice.** -/
theorem every_query_counts_once (threshold : Nat) (group : List Nat) :
    ((findings threshold group).map (·.2)).sum = group.length := by
  unfold findings
  dsimp only
  split
  · simp
  · rename_i hne
    have hnodup : (enough threshold group).Nodup := (nodup_distinct group).filter _
    have hm := most_is_enough threshold group (by simpa using hne)
    rw [List.map_map]
    show ((enough threshold group).map fun p => group.count p +
      if p = largest group (distinct group) then
        group.countP (!(enough threshold group).contains ·) else 0).sum = _
    rw [sum_with_rest _ _ _ _ hnodup hm, sum_counts group _ hnodup,
      List.length_eq_countP_add_countP (fun x => (enough threshold group).contains x)]
    simp

/-- **No finding is below the threshold**, if the whole group was not. -/
theorem every_finding_repeats_enough (threshold : Nat) (group : List Nat)
    (h : threshold ≤ group.length) : ∀ f ∈ findings threshold group, threshold ≤ f.2 := by
  unfold findings
  dsimp only
  split
  · simpa using h
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    have := ((mem_enough _ _ _).1 hp).2
    dsimp only; omega

end QuerySpy.Places
