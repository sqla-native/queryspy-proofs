/-!
# Which `ignore()` blocks a thread sees

`push_ignore` and `pop_ignore` in `src/queryspy/_windows.py`, queryspy 0.14.0. Each task has
its own open blocks. A thread cannot see those, so the window keeps one list for all of them.
Newest first here; Python keeps the newest last.
-/

namespace QuerySpy.Ignores

variable {Block : Type}

inductive Step (Block : Type) where
  | opens (task : Nat) (block : Block)
  | closes (task : Nat)

structure State (Block : Type) where
  /-- What is open in truth, and whose it is. -/
  opened : List (Nat × Block) := []
  /-- What a thread is told. -/
  shared : List Block := []

def ofTask (t : Nat) (p : Nat × Block) : Bool := p.1 == t

/-- With `fixed` the block that closes is taken out, and without it the newest one. -/
def step [BEq Block] (fixed : Bool) (s : State Block) : Step Block → State Block
  | .opens t b => ⟨(t, b) :: s.opened, b :: s.shared⟩
  | .closes t =>
    match s.opened.find? (ofTask t) with
    | none => s
    | some p => ⟨s.opened.eraseP (ofTask t), if fixed then s.shared.erase p.2 else s.shared.tail⟩

def run [BEq Block] (fixed : Bool) (steps : List (Step Block)) : State Block :=
  steps.foldl (step fixed) {}

/-- **The error.** Two tasks open a block each, `0` and `1`. The first one closes, and a
thread is told that it is the one still open. -/
theorem the_wrong_block_is_dropped :
    let s := run false [.opens 0 0, .opens 1 1, .closes 0]
    s.opened = [(1, 1)] ∧ s.shared = [0] := by decide

theorem perm_cons_eraseP (p : Nat × Block) (t : Nat) (l : List (Nat × Block))
    (h : l.find? (ofTask t) = some p) : l.Perm (p :: l.eraseP (ofTask t)) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : ofTask t a = true
    · simp [ha] at h; subst h; simp [ha]
    · simp only [Bool.not_eq_true] at ha
      simp only [List.find?_cons, ha] at h
      simp only [List.eraseP_cons, ha]
      exact ((ih h).cons a).trans (.swap ..)

theorem step_keeps [BEq Block] [LawfulBEq Block] (s : State Block) (e : Step Block)
    (h : s.shared.Perm (s.opened.map (·.2))) :
    (step true s e).shared.Perm ((step true s e).opened.map (·.2)) := by
  cases e with
  | opens t b => exact h.cons b
  | closes t =>
    cases hf : s.opened.find? (ofTask t) with
    | none => simpa [step, hf] using h
    | some p =>
      have := (h.trans ((perm_cons_eraseP p t _ hf).map (·.2))).erase p.2
      simpa [step, hf] using this

/-- **The fix is right.** Whatever tasks open and close, in whatever order, a thread is told
of the blocks that are open, each as often as it is. -/
theorem threads_see_what_is_open [BEq Block] [LawfulBEq Block] (steps : List (Step Block)) :
    (run true steps).shared.Perm ((run true steps).opened.map (·.2)) := by
  suffices ∀ s : State Block, s.shared.Perm (s.opened.map (·.2)) →
      (steps.foldl (step true) s).shared.Perm ((steps.foldl (step true) s).opened.map (·.2)) from
    this {} (.refl _)
  induction steps with
  | nil => exact fun _ h => h
  | cons e l ih => exact fun s h => ih _ (step_keeps s e h)

theorem a_block_is_seen_iff_open [BEq Block] [LawfulBEq Block] (steps : List (Step Block))
    (b : Block) : b ∈ (run true steps).shared ↔ ∃ t, (t, b) ∈ (run true steps).opened := by
  rw [(threads_see_what_is_open steps).mem_iff]; simp

def isBy (t : Nat) : Step Block → Prop
  | .opens t' _ => t' = t
  | .closes t' => t' = t

/-- Why tests with one task never saw it: without a second one, both ways are the same. -/
theorem one_task_is_safe [BEq Block] (t : Nat) (steps : List (Step Block))
    (h : ∀ e ∈ steps, isBy t e) :
    (run false steps).shared = (run false steps).opened.map (·.2) := by
  suffices ∀ s : State Block, s.shared = s.opened.map (·.2) → (∀ p ∈ s.opened, p.1 = t) →
      (steps.foldl (step false) s).shared = (steps.foldl (step false) s).opened.map (·.2) from
    this {} rfl (by simp)
  induction steps with
  | nil => exact fun _ h _ => h
  | cons e l ih =>
    intro s hs ho
    have he := h e (by simp)
    apply ih (fun e he => h e (by simp [he]))
    · cases e with
      | opens t' b => simp [step, hs]
      | closes t' =>
        cases he
        cases hop : s.opened with
        | nil => simp [step, hop, hs]
        | cons p ps =>
          have hp : ofTask t p = true := by simp [ofTask, ho p (by simp [hop])]
          simp [step, hop, hs, hp]
    · cases e with
      | opens t' b =>
        intro p hp
        rcases List.mem_cons.1 (show p ∈ (t', b) :: s.opened from hp) with rfl | hp
        · exact he
        · exact ho p hp
      | closes t' =>
        cases hf : s.opened.find? (ofTask t') with
        | none => simpa [step, hf] using ho
        | some q =>
          simp only [step, hf]
          exact fun p hp => ho p (List.mem_of_mem_eraseP hp)

end QuerySpy.Ignores
