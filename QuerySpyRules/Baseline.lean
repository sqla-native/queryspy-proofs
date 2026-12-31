/-!
# The baseline

`split`, `stale`, `prune` and the update, in `_baseline.py` and `pytest_plugin.py`, queryspy
0.14.0. `what` stands for the kind, label, file and function together. An entry without a loop
stands for any loop, and so does a finding whose loop is not known.
-/

namespace QuerySpy.Baseline

variable {What Loop : Type} [DecidableEq What] [DecidableEq Loop]

structure Entry (What Loop : Type) where
  what : What
  loop : Option Loop
deriving DecidableEq

/-- `_Known.__contains__`. -/
def isKnown (entries : List (Entry What Loop)) (e : Entry What Loop) : Bool :=
  match e.loop with
  | none => entries.any (·.what = e.what)
  | some _ => entries.contains e || entries.contains ⟨e.what, none⟩

/-- What a run fails for. -/
def new (baseline found : List (Entry What Loop)) := found.filter (!isKnown baseline ·)
/-- What a run says no longer occurs. -/
def stale (baseline found : List (Entry What Loop)) := baseline.filter (!isKnown found ·)
def prune (baseline found : List (Entry What Loop)) := baseline.filter (isKnown found ·)
/-- An update by a run of the whole suite that passed, and by any other. -/
def updateWhole (_baseline found : List (Entry What Loop)) := found
def updatePart (baseline found : List (Entry What Loop)) := baseline ++ new baseline found

/-- Whether two entries can be one: the same, or one of them does not say which loop. -/
def Fits (a b : Entry What Loop) : Prop :=
  a.what = b.what ∧ (a.loop = b.loop ∨ a.loop = none ∨ b.loop = none)

omit [DecidableEq What] [DecidableEq Loop] in
theorem Fits.symm {a b : Entry What Loop} (h : Fits a b) : Fits b a :=
  ⟨h.1.symm, h.2.elim (fun e => .inl e.symm) (fun e => .inr e.symm)⟩

omit [DecidableEq What] [DecidableEq Loop] in
theorem Fits.refl (a : Entry What Loop) : Fits a a := ⟨rfl, .inl rfl⟩

theorem isKnown_iff (l : List (Entry What Loop)) (e : Entry What Loop) :
    isKnown l e = true ↔ ∃ x ∈ l, Fits x e := by
  obtain ⟨w, lp⟩ := e
  cases lp with
  | none => simp [isKnown, Fits]
  | some n =>
    simp only [isKnown, Bool.or_eq_true, List.contains_iff_mem, Fits]
    constructor
    · rintro (h | h)
      · exact ⟨_, h, rfl, .inl rfl⟩
      · exact ⟨_, h, rfl, .inr (.inl rfl)⟩
    · rintro ⟨⟨w', lp'⟩, hx, rfl, h⟩
      rcases h with h | h | h
      · exact .inl (by simpa [← h] using hx)
      · exact .inr (by simpa [← h] using hx)
      · cases h

/-- After an update by the whole suite, the same run finds nothing new and nothing gone. -/
theorem whole_update_settles (b f : List (Entry What Loop)) :
    new (updateWhole b f) f = [] ∧ stale (updateWhole b f) f = [] := by
  constructor <;>
  · simp only [new, stale, updateWhole, List.filter_eq_nil_iff]
    intro e he
    simpa using (isKnown_iff f e).2 ⟨e, he, Fits.refl e⟩

/-- Any part of that run, such as a single test, finds nothing new either. -/
theorem a_part_finds_nothing_new (b f part : List (Entry What Loop)) (h : ∀ e ∈ part, e ∈ f) :
    new (updateWhole b f) part = [] := by
  simp only [new, updateWhole, List.filter_eq_nil_iff]
  intro e he
  simpa using (isKnown_iff f e).2 ⟨e, h e he, Fits.refl e⟩

/-- An update by a part of the suite keeps every entry, and accepts all it found. -/
theorem part_update_settles (b f : List (Entry What Loop)) :
    (∀ e ∈ b, e ∈ updatePart b f) ∧ new (updatePart b f) f = [] := by
  refine ⟨fun e he => by simp [updatePart, he], ?_⟩
  simp only [new, List.filter_eq_nil_iff]
  intro e he
  suffices isKnown (updatePart b f) e = true by simpa using this
  by_cases h : isKnown b e = true
  · obtain ⟨x, hx, hf⟩ := (isKnown_iff b e).1 h
    exact (isKnown_iff _ e).2 ⟨x, by simp [updatePart, hx], hf⟩
  · exact (isKnown_iff _ e).2 ⟨e, by simp [updatePart, new, he, h], Fits.refl e⟩

/-- **Pruning is safe.** It takes out nothing that a finding of the run relied on. -/
theorem pruning_makes_nothing_new (b f : List (Entry What Loop)) :
    new (prune b f) f = new b f := by
  apply List.filter_congr
  intro e he
  congr 1
  rw [Bool.eq_iff_iff, isKnown_iff, isKnown_iff]
  constructor
  · rintro ⟨x, hx, hf⟩; exact ⟨x, (List.mem_filter.1 hx).1, hf⟩
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, List.mem_filter.2 ⟨hx, (isKnown_iff f x).2 ⟨e, he, hf.symm⟩⟩, hf⟩

theorem pruning_is_complete (b f : List (Entry What Loop)) : stale (prune b f) f = [] := by
  simp [stale, prune, List.filter_filter]

/-- A new loop over a known place is new where the file names the loops of that place. -/
theorem a_new_loop_is_new (b : List (Entry What Loop)) (w : What) (n : Loop)
    (h : ∀ e ∈ b, e.what = w → ∃ m, e.loop = some m ∧ m ≠ n) : isKnown b ⟨w, some n⟩ = false := by
  rw [Bool.eq_false_iff, Ne, isKnown_iff]
  rintro ⟨x, hx, hw, hl⟩
  obtain ⟨m, hm, hne⟩ := h x hx hw
  simp [hm, hne] at hl

/-- One entry without a loop hides every new loop of its place, also next to entries that
name theirs. An update by a part of the suite keeps such an entry. -/
theorem an_entry_without_a_loop_hides_new_loops (b f : List (Entry What Loop)) (w : What)
    (n : Loop) (h : ⟨w, none⟩ ∈ b) : isKnown (updatePart b f) ⟨w, some n⟩ = true :=
  (isKnown_iff _ _).2 ⟨_, (part_update_settles b f).1 _ h, rfl, .inr (.inl rfl)⟩

end QuerySpy.Baseline
