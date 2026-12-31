/-!
# Which `ignore()` blocks a thread sees

`ignoring` in `src/queryspy/_windows.py`. Each task has its own open blocks. A thread cannot see those, so the window keeps one list for all of them.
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

/-- The block that closes is taken out by its value: Python's `list.remove`. -/
def step [BEq Block] (s : State Block) : Step Block → State Block
  | .opens t b => ⟨(t, b) :: s.opened, b :: s.shared⟩
  | .closes t =>
    match s.opened.find? (ofTask t) with
    | none => s
    | some p => ⟨s.opened.eraseP (ofTask t), s.shared.erase p.2⟩

def run [BEq Block] (steps : List (Step Block)) : State Block :=
  steps.foldl step {}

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
    (step s e).shared.Perm ((step s e).opened.map (·.2)) := by
  cases e with
  | opens t b => exact h.cons b
  | closes t =>
    cases hf : s.opened.find? (ofTask t) with
    | none => simpa [step, hf] using h
    | some p =>
      have := (h.trans ((perm_cons_eraseP p t _ hf).map (·.2))).erase p.2
      simpa [step, hf] using this

/-- **A thread sees what is open.** Whatever tasks open and close, in whatever order, a thread is told
of the blocks that are open, each as often as it is. -/
theorem threads_see_what_is_open [BEq Block] [LawfulBEq Block] (steps : List (Step Block)) :
    (run steps).shared.Perm ((run steps).opened.map (·.2)) := by
  suffices ∀ s : State Block, s.shared.Perm (s.opened.map (·.2)) →
      (steps.foldl step s).shared.Perm ((steps.foldl step s).opened.map (·.2)) from
    this {} (.refl _)
  induction steps with
  | nil => exact fun _ h => h
  | cons e l ih => exact fun s h => ih _ (step_keeps s e h)

theorem a_block_is_seen_iff_open [BEq Block] [LawfulBEq Block] (steps : List (Step Block))
    (b : Block) : b ∈ (run steps).shared ↔ ∃ t, (t, b) ∈ (run steps).opened := by
  rw [(threads_see_what_is_open steps).mem_iff]; simp

end QuerySpy.Ignores
