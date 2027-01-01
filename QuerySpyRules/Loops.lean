/-!
# Whether a place in a function is inside a loop

`_loops.py`. queryspy reads this from the bytecode of a function, to tell a loop of the
application from one of the test. The instructions are numbers in the order they lie in, and an
edge `(a, b)` says that `b` can run right after `a`. `edges` has no exceptions, other than the one
that ends an `async for`. `all` has them too.

A jump back, from `last` to `start`, is that of a loop if the function cannot get to `last` without
passing `start`. All that can run after `start` and still reach `last` is in the loop.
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

/-! ## Control flow -/

/-- `b` can run after `a`, one step later or more. -/
inductive Reaches (edges : Edges) : Nat → Nat → Prop
  | one {a b : Nat} : (a, b) ∈ edges → Reaches edges a b
  | more {a b c : Nat} : (a, b) ∈ edges → Reaches edges b c → Reaches edges a c

/-- A way from one place to another, both included, that does not pass `start`. -/
inductive Without (edges : Edges) (start : Nat) : Nat → Nat → Prop
  | here {a : Nat} : a ≠ start → Without edges start a a
  | step {a b c : Nat} : a ≠ start → (a, b) ∈ edges → Without edges start b c →
      Without edges start a c

/-- Whether a jump back is that of a loop: it can come back to itself, and the function, which starts
at `first`, does not get to it without passing `start`. -/
def Counts (all : Edges) (first last start : Nat) : Prop :=
  ¬ Without all start first last ∧ (last = start ∨ Reaches all start last)

/-- `jumps` are the jumps back, without those of an `await` while it waits. -/
def InLoop (edges all jumps : Edges) (first n : Nat) : Prop :=
  ∃ last start, (last, start) ∈ jumps ∧ Counts all first last start ∧ Between edges start last n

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

/-- **No loop is missed.** Whatever runs again after itself is in a loop, for any control flow in
which a jump back leads to where its loop begins, with no other way in. `flow` can leave out the
jumps of an `await` that waits. -/
theorem what_runs_again_is_in_a_loop (edges all jumps flow : Edges) (first : Nat)
    (hflow : ∀ e ∈ flow, e ∈ edges)
    (hjumps : ∀ last start, (last, start) ∈ flow → start ≤ last →
      (last, start) ∈ jumps ∧ Counts all first last start)
    (n : Nat) (h : Reaches flow n n) : InLoop edges all jumps first n := by
  obtain ⟨last, start, h1, h2, h3, h4⟩ := crosses edges flow hflow n n h (Nat.le_refl _)
  obtain ⟨h5, h6⟩ := hjumps _ _ h1 (by omega)
  exact ⟨last, start, h5, h6, h4⟩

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

/-- **What is called a loop is one**, if it can run at all. -/
theorem what_is_in_a_loop_comes_back (edges all jumps : Edges) (hall : ∀ e ∈ edges, e ∈ all)
    (hjumps : ∀ e ∈ jumps, e ∈ all) (first n : Nat) (hn : n = first ∨ Reaches all first n)
    (h : InLoop edges all jumps first n) : Reaches all n n := by
  obtain ⟨last, start, hj, ⟨honly, hback⟩, h⟩ := h
  have hjump := hjumps _ hj
  refine what_is_in_a_loop_runs_again edges all hall last start n hjump h
    (hback.elim (fun e => .one (e ▸ hjump)) id) ?_
  rcases h.without hall with e | w
  · exact .inl e
  · rcases hn with rfl | hn
    · exact absurd w honly
    · rcases passes_or_not start hn with h' | h' | h'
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

theorem Without.starts {edges : Edges} {start a b : Nat} (h : Without edges start a b) :
    a ≠ start := by
  cases h <;> assumption

theorem between_iff_without (all : Edges) (start last n : Nat) (hn : n ≠ start) :
    Between all start last n ↔ last ≠ start ∧ Without all start n last ∨ n = last := by
  constructor
  · intro h
    by_cases hl : last = start
    · induction h with
      | start => exact absurd rfl hn
      | last => exact .inr rfl
      | before e hne h ih =>
        rcases ih hne with h | h
        · exact absurd hl h.1
        · exact absurd (h.trans hl) hne
    · exact .inl ⟨hl, (h.without fun _ h => h).resolve_left hn⟩
  · rintro (⟨-, h⟩ | rfl)
    · induction h with
      | here _ => exact .last
      | step _ e h ih => exact .before e h.starts (ih h.starts)
    · exact .last

/-- Whether a jump back counts, from what can run before it. -/
def counts (all : Edges) (first last start : Nat) (before : List Nat) : Bool :=
  !before.contains first &&
    (last == start || all.any fun e => e.1 == start && e.2 != start && before.contains e.2)

theorem Without.reaches {edges : Edges} {start a b : Nat} (h : Without edges start a b) :
    a = b ∨ Reaches edges a b := by
  induction h with
  | here _ => exact .inl rfl
  | step _ e _ ih =>
    rcases ih with rfl | ih
    · exact .inr (.one e)
    · exact .inr (.more e ih)

/-- The last way out of `start` does not come back to it. -/
theorem leaves {edges : Edges} {start last : Nat} (hl : last ≠ start) {a : Nat}
    (h : Reaches edges a last) :
    Without edges start a last ∨ ∃ b, (start, b) ∈ edges ∧ Without edges start b last := by
  induction h with
  | @one a b e =>
    by_cases ha : a = start
    · exact .inr ⟨b, ha ▸ e, .here hl⟩
    · exact .inl (.step ha e (.here hl))
  | @more a b c e _ ih =>
    rcases ih hl with ih | ih
    · by_cases ha : a = start
      · exact .inr ⟨b, ha ▸ e, ih⟩
      · exact .inl (.step ha e ih)
    · exact .inr ih

theorem counts_iff (all : Edges) (first last start : Nat) (before : List Nat)
    (h : ∀ n, n ∈ before ↔ Between all start last n) :
    counts all first last start before = true ↔ first ≠ start ∧ first ≠ last ∧
      Counts all first last start := by
  simp only [counts, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem,
    h, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne]
  by_cases hf : first = start
  · subst hf; simp [Between.start]
  by_cases hfl : first = last
  · subst hfl; simp [Between.last]
  rw [between_iff_without _ _ _ _ hf]
  by_cases hl : last = start
  · subst hl
    have : ¬ Without all last first last := by
      intro w
      have : ∀ a b, Without all last a b → b ≠ last := by
        intro a b w; induction w with
        | here h => exact h
        | step _ _ _ ih => exact ih
      exact this _ _ w rfl
    simp [hf, Counts, this]
  · simp only [hl, ne_eq, not_false_eq_true, true_and, hfl, or_false, false_or, hf, Counts]
    refine and_congr_right fun _ => ⟨?_, fun hr => ?_⟩
    · rintro ⟨⟨a, b⟩, he, ⟨rfl, hb⟩, hb'⟩
      rcases (between_iff_without _ _ _ _ hb).1 hb' with ⟨-, w⟩ | rfl
      · rcases w.reaches with rfl | w
        · exact .one he
        · exact .more he w
      · exact .one he
    · rcases leaves hl hr with w | ⟨b, he, w⟩
      · exact absurd rfl w.starts
      · exact ⟨(start, b), he, ⟨rfl, w.starts⟩, (between_iff_without _ _ _ _ w.starts).2 (.inl ⟨hl, w⟩)⟩

/-- Every place in a loop, or `none` if the fuel did not do. Python starts a function with an
instruction that nothing jumps from or to, so `first` is never in one. -/
def inLoops (edges all jumps : Edges) (first fuel : Nat) : Option (List Nat) :=
  let found := jumps.map fun j => (j, between all j.2 j.1 fuel, between edges j.2 j.1 fuel)
  if found.all fun f => isClosed all f.1.2 f.2.1 && isClosed edges f.1.2 f.2.2 then
    some ((found.filter fun f => counts all first f.1.1 f.1.2 f.2.1).flatMap (·.2.2))
  else none

/-- **The program is right.** -/
theorem mem_inLoops (edges all jumps : Edges) (first fuel : Nat) (found : List Nat)
    (hfirst : ∀ j ∈ jumps, first ≠ j.1 ∧ first ≠ j.2)
    (h : inLoops edges all jumps first fuel = some found) (n : Nat) :
    n ∈ found ↔ InLoop edges all jumps first n := by
  simp only [inLoops, Option.ite_none_right_eq_some, List.all_map, List.all_eq_true,
    Function.comp, Option.some.injEq, Bool.and_eq_true] at h
  obtain ⟨hc, rfl⟩ := h
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, InLoop]
  constructor
  · rintro ⟨_, ⟨⟨j, hj, rfl⟩, hcount⟩, hn⟩
    have := (counts_iff _ _ _ _ _ fun n => mem_between _ _ _ _ n (hc j hj).1).1 hcount
    exact ⟨j.1, j.2, hj, this.2.2, (mem_between _ _ _ _ _ (hc j hj).2).1 hn⟩
  · rintro ⟨last, start, hj, hcount, hb⟩
    exact ⟨_, ⟨⟨_, hj, rfl⟩, (counts_iff _ _ _ _ _ fun n => mem_between _ _ _ _ n (hc _ hj).1).2
      ⟨(hfirst _ hj).2, (hfirst _ hj).1, hcount⟩⟩, (mem_between _ _ _ _ _ (hc _ hj).2).2 hb⟩

/-- From Python 3.12 on, `try: a() / except E: query()` and then `b()` has a jump back that is no
loop: 0 starts the function, 1 is `a()`, 2 is `b()`, 3 returns, and 4 is `query()`, which Python puts
last. Up to 0.16.0 it was taken for one. -/
theorem an_except_is_no_loop :
    let edges := [(0, 1), (1, 2), (2, 3), (4, 2)]
    inLoops edges ((1, 4) :: edges) [(4, 2)] 0 6 = some [] := by decide

/-- `for _ in tries: try: return query() / except E: undo()` runs `query()` again after an error, and
still it is in no loop: 0 starts the function, 1 is the head of the loop, 2 is `query()`, 3 returns,
4 is `undo()` and 5 is the end. The loop is 1 and 4. -/
theorem a_retry_is_no_loop :
    let edges := [(0, 1), (1, 2), (1, 5), (2, 3), (4, 1)]
    Reaches ((2, 4) :: edges) 2 2 ∧
      (inLoops edges ((2, 4) :: edges) [(4, 1)] 0 6).map (fun l => (l.contains 2, l.contains 4)) =
        some (false, true) :=
  ⟨.more (b := 4) (by decide) (.more (b := 1) (by decide) (.one (by decide))), by decide⟩

end QuerySpy.Loops
