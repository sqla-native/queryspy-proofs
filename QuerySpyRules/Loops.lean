/-!
# Whether a place in a function is inside a loop

`_loops.py`. queryspy reads this from the bytecode of a function, to tell a loop of the
application from one of the test. The instructions are numbers in the order they lie in, and an
edge `(a, b)` says that `b` can run right after `a`. Exceptions are no edges.

For every jump back, from `last` to `start`, all that can run after `start` and still reach `last`
is in a loop.
-/

namespace QuerySpy.Loops

abbrev Edges := List (Nat × Nat)

/-! ## The rule -/

/-- `_between`: from the end of a loop backwards, and not beyond its start. -/
inductive Between (edges : Edges) (start last : Nat) : Nat → Prop
  | start : Between edges start last start
  | last : Between edges start last last
  | before {a b : Nat} : (a, b) ∈ edges → b ≠ start → Between edges start last b →
      Between edges start last a

/-- `jumps` are the jumps back that count: not those of an `await` while it waits. -/
def InLoop (edges jumps : Edges) (n : Nat) : Prop :=
  ∃ last start, (last, start) ∈ jumps ∧ Between edges start last n

/-! ## Control flow -/

/-- `b` can run after `a`, one step later or more. -/
inductive Reaches (edges : Edges) : Nat → Nat → Prop
  | one {a b : Nat} : (a, b) ∈ edges → Reaches edges a b
  | more {a b c : Nat} : (a, b) ∈ edges → Reaches edges b c → Reaches edges a c

theorem Reaches.trans {edges : Edges} {a b c : Nat} (h : Reaches edges a b)
    (h' : Reaches edges b c) : Reaches edges a c := by
  induction h with
  | one e => exact .more e h'
  | more e _ ih => exact .more e (ih h')

theorem Reaches.mono {edges more : Edges} (h : ∀ e ∈ edges, e ∈ more) {a b : Nat}
    (r : Reaches edges a b) : Reaches more a b := by
  induction r with
  | one e => exact .one (h _ e)
  | more e _ ih => exact .more (h _ e) ih

/-- The way back to `n` first goes back in one jump that crosses it, or lands on it. -/
theorem crosses (edges flow : Edges) (hflow : ∀ e ∈ flow, e ∈ edges) (n m : Nat)
    (h : Reaches flow m n) (hm : n ≤ m) :
    ∃ last start, (last, start) ∈ flow ∧ start ≤ n ∧ n ≤ last ∧ Between edges start last m := by
  induction h with
  | one e => exact ⟨_, _, e, Nat.le_refl _, hm, .last⟩
  | @more a b c e _ ih =>
    by_cases hb : b ≤ c
    · exact ⟨a, b, e, hb, hm, .last⟩
    · obtain ⟨last, start, h1, h2, h3, h4⟩ := ih (by omega)
      exact ⟨last, start, h1, h2, h3, .before (hflow _ e) (by omega) h4⟩

/-- **No loop is missed.** Whatever runs again after itself is in a loop, for any control flow, if
every jump back in it counts. `flow` can leave out the jumps of an `await` that waits. -/
theorem what_runs_again_is_in_a_loop (edges jumps flow : Edges) (hflow : ∀ e ∈ flow, e ∈ edges)
    (hjumps : ∀ last start, (last, start) ∈ flow → start ≤ last → (last, start) ∈ jumps)
    (n : Nat) (h : Reaches flow n n) : InLoop edges jumps n := by
  obtain ⟨last, start, h1, h2, h3, h4⟩ := crosses edges flow hflow n n h (Nat.le_refl _)
  exact ⟨last, start, hjumps _ _ h1 (by omega), h4⟩

theorem Between.reaches {edges : Edges} {start last n : Nat} (h : Between edges start last n) :
    n = start ∨ n = last ∨ Reaches edges n last := by
  induction h with
  | start => exact .inl rfl
  | last => exact .inr (.inl rfl)
  | before e hne _ ih =>
    rcases ih with h | h | h
    · exact absurd h hne
    · exact .inr (.inr (.one (h ▸ e)))
    · exact .inr (.inr (.more e h))

/-- What is called a loop is one, if its start can get to its end again and to all in between.
`all` has the exceptions too. -/
theorem what_is_in_a_loop_runs_again (edges all : Edges) (hall : ∀ e ∈ edges, e ∈ all)
    (last start n : Nat) (hjump : (last, start) ∈ all) (h : Between edges start last n)
    (hback : Reaches all start last) (hin : n = start ∨ Reaches all start n) :
    Reaches all n n := by
  have hstart : Reaches all start start := hback.trans (.one hjump)
  rcases h.reaches with rfl | rfl | h
  · exact hstart
  · rcases hin with rfl | hin
    · exact hstart
    · exact .more hjump hin
  · rcases hin with rfl | hin
    · exact hstart
    · exact ((h.mono hall).trans (.one hjump)).trans hin

/-! ## Which jumps back are loops -/

/-- A way from one place to another, both included, that does not pass `start`. -/
inductive Without (edges : Edges) (start : Nat) : Nat → Nat → Prop
  | here {a : Nat} : a ≠ start → Without edges start a a
  | step {a b c : Nat} : a ≠ start → (a, b) ∈ edges → Without edges start b c →
      Without edges start a c

theorem Without.trans {edges : Edges} {start a b c : Nat} (h : Without edges start a b)
    (h' : Without edges start b c) : Without edges start a c := by
  induction h with
  | here _ => exact h'
  | step ha e _ ih => exact .step ha e (ih h')

theorem Between.without {edges all : Edges} (hall : ∀ e ∈ edges, e ∈ all) {start last n : Nat}
    (h : Between edges start last n) : n = start ∨ Without all start n last := by
  induction h with
  | start => exact .inl rfl
  | last => exact (Decidable.em (last = start)).imp id .here
  | @before a b e hne _ ih =>
    rcases ih with h | h
    · exact absurd h hne
    · exact (Decidable.em (a = start)).imp id fun ha => .step ha (hall _ e) h

/-- A way passes `start` or does not. -/
theorem passes_or_not {edges : Edges} (start : Nat) {a b : Nat} (h : Reaches edges a b) :
    Without edges start a b ∨ b = start ∨ Reaches edges start b := by
  induction h with
  | @one a b e =>
    by_cases hb : b = start
    · exact .inr (.inl hb)
    · by_cases ha : a = start
      · exact .inr (.inr (.one (ha ▸ e)))
      · exact .inl (.step ha e (.here hb))
  | @more a b c e h ih =>
    rcases ih with ih | ih
    · by_cases ha : a = start
      · exact .inr (.inr (ha ▸ .more e h))
      · exact .inl (.step ha e ih)
    · exact .inr ih

/-- **What is called a loop is one.** A jump back counts if the function cannot get to it without
passing what it goes back to. `all` has the exceptions, `first` is where the function starts, and
`n` can run at all. -/
theorem a_jump_back_that_counts_is_a_loop (edges all : Edges) (hall : ∀ e ∈ edges, e ∈ all)
    (first last start n : Nat) (hjump : (last, start) ∈ all)
    (honly : ¬ Without all start first last) (hlast : Reaches all first last)
    (hn : Reaches all first n) (h : Between edges start last n) : Reaches all n n := by
  refine what_is_in_a_loop_runs_again edges all hall last start n hjump h ?_ ?_
  · rcases passes_or_not start hlast with h | h | h
    · exact absurd h honly
    · exact .one (h ▸ hjump)
    · exact h
  · rcases passes_or_not start hn with h' | h' | h'
    · rcases h.without hall with e | w
      · exact .inl e
      · exact absurd (h'.trans w) honly
    · exact .inl h'
    · exact .inr h'

/-! ## A program for it -/

/-- One step of the search: what runs before something found, other than the start. -/
def grow (edges : Edges) (start : Nat) (found : List Nat) : List Nat :=
  edges.foldl (fun found e =>
    if e.2 != start && found.contains e.2 && !found.contains e.1 then e.1 :: found else found) found

def search (edges : Edges) (start : Nat) : Nat → List Nat → List Nat
  | 0, found => found
  | fuel + 1, found => search edges start fuel (grow edges start found)

def isClosed (edges : Edges) (start : Nat) (found : List Nat) : Bool :=
  edges.all fun e => e.2 == start || !found.contains e.2 || found.contains e.1

def between (edges : Edges) (start last fuel : Nat) : List Nat :=
  search edges start fuel [start, last]

theorem grow_sound (edges : Edges) (start last : Nat) (found : List Nat)
    (h : ∀ n ∈ found, Between edges start last n) :
    ∀ n ∈ grow edges start found, Between edges start last n := by
  unfold grow
  suffices ∀ (part : Edges) (found : List Nat), (∀ e ∈ part, e ∈ edges) →
      (∀ n ∈ found, Between edges start last n) →
      ∀ n ∈ part.foldl (fun found e =>
        if e.2 != start && found.contains e.2 && !found.contains e.1 then e.1 :: found
        else found) found, Between edges start last n from this edges found (fun _ h => h) h
  intro part
  induction part with
  | nil => intro found _ h; exact h
  | cons e part ih =>
    intro found hp h
    refine ih _ (fun x hx => hp x (by simp [hx])) ?_
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hc
      intro n hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact .before (b := e.2) (hp e (by simp)) hc.1.1 (h _ hc.1.2)
      · exact h n hn
    · exact h

theorem grow_keeps (edges : Edges) (start : Nat) (found : List Nat) (n : Nat) (h : n ∈ found) :
    n ∈ grow edges start found := by
  unfold grow
  induction edges generalizing found with
  | nil => exact h
  | cons e part ih =>
    refine ih _ ?_
    dsimp only
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

/-- **The program is right** whenever nothing is left to be found, which it can tell itself. -/
theorem mem_between (edges : Edges) (start last fuel n : Nat)
    (hclosed : isClosed edges start (between edges start last fuel) = true) :
    n ∈ between edges start last fuel ↔ Between edges start last n := by
  have sound : ∀ (fuel : Nat) (found : List Nat), (∀ n ∈ found, Between edges start last n) →
      ∀ n ∈ search edges start fuel found, Between edges start last n := by
    intro fuel
    induction fuel with
    | zero => exact fun _ h => h
    | succ fuel ih => exact fun found h => ih _ (grow_sound edges start last found h)
  have keeps : ∀ (fuel : Nat) (found : List Nat), ∀ n ∈ found, n ∈ search edges start fuel found := by
    intro fuel
    induction fuel with
    | zero => exact fun _ _ h => h
    | succ fuel ih => exact fun found n h => ih _ n (grow_keeps edges start found n h)
  constructor
  · refine sound fuel _ (fun n hn => ?_) n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact .start
    · exact .last
  · intro h
    induction h with
    | start => exact keeps fuel _ _ (by simp)
    | last => exact keeps fuel _ _ (by simp)
    | before e hne _ ih =>
      have := List.all_eq_true.1 hclosed _ e
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at this
      rcases this with (h | h) | h
      · exact absurd h hne
      · rw [← Bool.not_eq_true, List.contains_iff_mem] at h; exact absurd ih h
      · exact h

/-- Every place in a loop, or `none` if the fuel did not do. -/
def inLoops (edges jumps : Edges) (fuel : Nat) : Option (List Nat) :=
  let found := jumps.map fun j => (j.2, between edges j.2 j.1 fuel)
  if found.all fun f => isClosed edges f.1 f.2 then some (found.flatMap (·.2)) else none

theorem mem_inLoops (edges jumps : Edges) (fuel : Nat) (found : List Nat)
    (h : inLoops edges jumps fuel = some found) (n : Nat) :
    n ∈ found ↔ InLoop edges jumps n := by
  simp only [inLoops, Option.ite_none_right_eq_some, List.all_map, List.all_eq_true,
    Function.comp, Option.some.injEq] at h
  obtain ⟨hc, rfl⟩ := h
  simp only [List.mem_flatMap, List.mem_map, InLoop]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hn⟩
    exact ⟨j.1, j.2, hj, (mem_between _ _ _ _ _ (hc j hj)).1 hn⟩
  · rintro ⟨last, start, hj, hb⟩
    exact ⟨_, ⟨_, hj, rfl⟩, (mem_between _ _ _ _ _ (hc _ hj)).2 hb⟩

/-! ## Two errors in 0.16.0 -/

/-- **A false alarm**, from Python 3.12 on. `try: a() / except E: query()` and then `b()`: 0 is
`a()`, 1 is `b()`, 2 returns, and 3 is `query()`, which Python puts last. It jumps back to `b()`, and
that is taken for a loop, with or without the exception `(0, 3)`. Nothing here runs again. -/
theorem an_except_is_taken_for_a_loop :
    let edges := [(0, 1), (1, 2), (3, 1)]
    (inLoops edges [(3, 1)] 5).map (·.contains 3) = some true ∧
      ¬ Reaches ((0, 3) :: edges) 3 3 := by
  refine ⟨by decide, fun h => ?_⟩
  have key : ∀ a b, Reaches [(0, 3), (0, 1), (1, 2), (3, 1)] a b → a ≠ 0 → b = 1 ∨ b = 2 := by
    intro a b h
    induction h with
    | one e => intro ha; simp at e; omega
    | more e _ ih => intro ha; simp at e; exact ih (by omega)
  have := key 3 3 h (by decide)
  omega

/-- **A miss.** `for x in xs: query(); async for y in ys: pass`: 0 starts the loop, 1 is `query()`,
2 asks for the next `y` and 3 follows the last one, and jumps back. The `async for` ends by an
exception, so there is no edge `(2, 3)`, and what comes before it seems to be in no loop. -/
theorem before_an_async_for_is_no_loop :
    let edges := [(0, 1), (1, 2), (3, 0)]
    (inLoops edges [(3, 0)] 5).map (·.contains 1) = some false ∧
      (inLoops ((2, 3) :: edges) [(3, 0)] 5).map (·.contains 1) = some true ∧
      Reaches ((2, 3) :: edges) 1 1 :=
  ⟨by decide, by decide, .more (b := 2) (by decide) (.more (b := 3) (by decide)
    (.more (b := 0) (by decide) (.one (by decide))))⟩

end QuerySpy.Loops
