/-!
# Collections joined side by side

`_siblings` in `_cartesian.py`. Two collections joined into one query multiply each other's rows,
unless one is inside the other. Each is known by its path from the entity that the query is for.
-/

namespace QuerySpy.Joins

abbrev Path := List Nat

/-- `other` is further down the same path. -/
def isBelow (path other : Path) : Bool := path.isPrefixOf other && other != path

def below (path : Path) (paths : List Path) : List Path := paths.filter (isBelow path)
def top (paths : List Path) : List Path := paths.filter fun p => !paths.any (isBelow · p)

/-- `fuel` is for Lean alone: the number of paths is enough. -/
def siblings : Nat → List Path → List Path
  | 0, _ => []
  | fuel + 1, paths =>
    match top paths with
    | [only] => siblings fuel (below only paths)
    | several => several

/-- Two collections of which neither is inside the other. -/
def SideBySide (paths : List Path) : Prop :=
  ∃ a ∈ paths, ∃ b ∈ paths, ¬ a <+: b ∧ ¬ b <+: a

theorem isBelow_iff (p q : Path) : isBelow p q = true ↔ p <+: q ∧ q ≠ p := by
  simp [isBelow]

/-- Every path has one of the topmost at its start. -/
theorem exists_top (paths : List Path) (n : Nat) (p : Path) (hp : p ∈ paths) (hn : p.length ≤ n) :
    ∃ t ∈ top paths, t <+: p := by
  induction n generalizing p with
  | zero =>
    refine ⟨p, ?_, List.prefix_refl p⟩
    have h0 : p = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [top, List.mem_filter, hp, true_and, Bool.not_eq_true', List.any_eq_false, isBelow_iff]
    rintro q - ⟨h1, h2⟩
    subst h0
    exact h2 (List.prefix_nil.1 h1).symm
  | succ n ih =>
    by_cases h : paths.any (isBelow · p) = true
    · obtain ⟨q, hq, hqp⟩ := List.any_eq_true.1 h
      rw [isBelow_iff] at hqp
      have hlt : q.length < p.length := by
        rcases Nat.lt_or_ge q.length p.length with h | h
        · exact h
        · exact absurd (hqp.1.eq_of_length_le h).symm hqp.2
      obtain ⟨t, ht, htq⟩ := ih q hq (by omega)
      exact ⟨t, ht, htq.trans hqp.1⟩
    · exact ⟨p, by simp only [top, List.mem_filter, hp, true_and]; simpa using h, List.prefix_refl p⟩

/-- **The rule is exact.** It reports a query if, and only if, two of the collections that the query
joins are side by side. -/
theorem reported_iff_side_by_side (paths : List Path) (hdistinct : paths.Nodup) (fuel : Nat)
    (hfuel : paths.length ≤ fuel) : siblings fuel paths ≠ [] ↔ SideBySide paths := by
  induction fuel generalizing paths with
  | zero =>
    have : paths = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [siblings, SideBySide]
  | succ fuel ih =>
    unfold siblings
    have hsub : ∀ t ∈ top paths, t ∈ paths := fun t ht => (List.mem_filter.1 ht).1
    split
    · rename_i only htop
      have honly : only ∈ paths := hsub _ (by simp [htop])
      have hall : ∀ p ∈ paths, only <+: p := by
        intro p hp
        obtain ⟨t, ht, htp⟩ := exists_top paths _ p hp (Nat.le_refl _)
        rw [htop, List.mem_singleton] at ht
        exact ht ▸ htp
      have hlen : (below only paths).length < paths.length := by
        unfold below
        rcases Nat.lt_or_ge (paths.filter (isBelow only)).length paths.length with h | h
        · exact h
        · have := List.filter_sublist.eq_of_length_le h
          have hm : only ∈ paths.filter (isBelow only) := by rw [this]; exact honly
          have := (isBelow_iff _ _).1 (List.mem_filter.1 hm).2
          exact absurd rfl this.2
      rw [ih (below only paths) (hdistinct.filter _) (by omega)]
      constructor
      · rintro ⟨a, ha, b, hb, h⟩
        exact ⟨a, (List.mem_filter.1 ha).1, b, (List.mem_filter.1 hb).1, h⟩
      · rintro ⟨a, ha, b, hb, h1, h2⟩
        have hne : ∀ x y, y ∈ paths → ¬ x <+: y → x ≠ only :=
          fun x y hy h e => h (e ▸ hall y hy)
        exact ⟨a, List.mem_filter.2 ⟨ha, (isBelow_iff _ _).2 ⟨hall a ha, hne a b hb h1⟩⟩,
          b, List.mem_filter.2 ⟨hb, (isBelow_iff _ _).2 ⟨hall b hb, hne b a ha h2⟩⟩, h1, h2⟩
    · rename_i hnot
      have hnodup : (top paths).Nodup := hdistinct.filter _
      constructor
      · intro hne
        match htop : top paths with
        | [] => exact absurd htop hne
        | [only] => exact absurd htop (hnot only)
        | a :: b :: l =>
          have ha : a ∈ top paths := by simp [htop]
          have hb : b ∈ top paths := by simp [htop]
          have hab : a ≠ b := by rw [htop] at hnodup; simp at hnodup; exact hnodup.1.1
          have key : ∀ x y, x ∈ top paths → y ∈ top paths → x ≠ y → ¬ x <+: y := by
            intro x y hx hy hxy hpre
            have := (List.mem_filter.1 hy).2
            simp only [Bool.not_eq_true', List.any_eq_false] at this
            exact this x (hsub x hx) ((isBelow_iff _ _).2 ⟨hpre, hxy.symm⟩)
          exact ⟨a, hsub a ha, b, hsub b hb, key a b ha hb hab, key b a hb ha hab.symm⟩
      · rintro ⟨a, ha, -⟩ hnil
        obtain ⟨t, ht, -⟩ := exists_top paths _ a ha (Nat.le_refl _)
        rw [hnil] at ht; simp at ht

end QuerySpy.Joins
