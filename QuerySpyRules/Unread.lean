import QuerySpyRules.Suite

/-!
# What is above it

`uses` in `_loads.py`, on the model in `Suite.lean`. What a test loads and never reads is noted, but
not when it is below a relationship that is never read either: only the topmost is worth a word.
0.16.0 asks that of all places in the code at once.
-/

namespace QuerySpy.Suite

/-- A relationship that this place loads and nobody reads. -/
def isUnreadAt (t : Test) (place label : Nat) : Bool :=
  !(loadsOf t ⟨true, label, place⟩).isEmpty && !isUsed t ⟨true, label, place⟩

/-- Whether to note something unread, if each place is looked at by itself, and each load. -/
def isNotedHere (t : Test) (x : Thing) : Bool :=
  !isUsed t x && (loadsOf t x).any fun load =>
    load.tells && !load.within.any (isUnreadAt t x.place)

/-! ## An error in 0.16.0 -/

/-- **One place hides what another loads for nothing.** Place 0 loads the orders (0) and their items
(1), and reads the orders alone. Place 1 loads the orders and reads nothing. The items are not
noted, and are when place 1 does not run. -/
theorem another_place_hides_it :
    let orders : Load := { thing := ⟨true, 0, 0⟩, used := true }
    let items : Load := { thing := ⟨true, 1, 0⟩, within := [0], used := false }
    let elsewhere : Load := { thing := ⟨true, 0, 1⟩, used := false }
    isNoted [orders, items, elsewhere] ⟨true, 1, 0⟩ = false ∧
      isNoted [orders, items] ⟨true, 1, 0⟩ = true ∧
      isNotedHere [orders, items, elsewhere] ⟨true, 1, 0⟩ = true := by decide

/-! ## With each place by itself -/

theorem loadsOf_place (t : Test) (x : Thing) :
    loadsOf (t.filter (·.thing.place = x.place)) x = loadsOf t x := by
  simp only [loadsOf, List.filter_filter]
  apply List.filter_congr
  intro l _
  by_cases h : l.thing = x <;> simp [h]

/-- **What is noted about a place depends on that place alone.** -/
theorem other_places_do_not_matter (t : Test) (x : Thing) :
    isNotedHere (t.filter (·.thing.place = x.place)) x = isNotedHere t x := by
  have hu : ∀ l, isUnreadAt (t.filter (·.thing.place = x.place)) x.place l =
      isUnreadAt t x.place l := by
    intro l
    have := loadsOf_place t ⟨true, l, x.place⟩
    simp only [isUnreadAt, isUsed, this]
  simp only [isNotedHere, isUsed, loadsOf_place, funext hu]

/-- What is above a load was loaded with it, by the same place, had something, and has less above
it. -/
def Chained (t : Test) : Prop :=
  ∀ x ∈ t, ∀ outer ∈ x.within, ∃ y ∈ t, y.thing = ⟨true, outer, x.thing.place⟩ ∧
    y.tells = true ∧ y.within.length < x.within.length ∧ ∀ o ∈ y.within, o ∈ x.within

/-- **Nothing unread goes without a word**: it is noted, or a relationship above it is, at the same
place. -/
theorem an_unread_load_is_explained (t : Test) (hchained : Chained t) (n : Nat) (x : Load)
    (hx : x ∈ t) (hn : x.within.length ≤ n) (htells : x.tells = true)
    (hunread : isUsed t x.thing = false) :
    isNotedHere t x.thing = true ∨
      ∃ outer ∈ x.within, isNotedHere t ⟨true, outer, x.thing.place⟩ = true := by
  induction n generalizing x with
  | zero =>
    have h0 : x.within = [] := List.length_eq_zero_iff.1 (by omega)
    refine .inl ?_
    rw [isNotedHere, hunread, Bool.not_false, Bool.true_and, List.any_eq_true]
    exact ⟨x, by simp [loadsOf, hx], by simp [htells, h0]⟩
  | succ n ih =>
    by_cases h : x.within.any (isUnreadAt t x.thing.place) = true
    · obtain ⟨outer, ho, hu⟩ := List.any_eq_true.1 h
      obtain ⟨y, hy, hthing, ht, hlen, hsub⟩ := hchained x hx outer ho
      simp only [isUnreadAt, Bool.and_eq_true, Bool.not_eq_true'] at hu
      rcases ih y hy (by omega) ht (by rw [hthing]; exact hu.2) with h | ⟨o, h1, h2⟩
      · exact .inr ⟨outer, ho, hthing ▸ h⟩
      · rw [hthing] at h2
        exact .inr ⟨o, hsub o h1, h2⟩
    · refine .inl ?_
      rw [isNotedHere, hunread, Bool.not_false, Bool.true_and, List.any_eq_true]
      exact ⟨x, by simp [loadsOf, hx], by simp [htells, h]⟩

end QuerySpy.Suite
