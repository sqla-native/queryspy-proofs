/-!
# What no rule can tell from the outside

A program asks queries one after the other, and may use each answer to choose the next.
What queryspy could see at best is every query with its answer. For any program and any
data, a loop over fixed items shows exactly the same.
-/

namespace QuerySpy

inductive Program (Query Answer : Type) where
  | done
  | ask (query : Query) (next : Answer → Program Query Answer)

variable {Query Answer : Type}

/-- Every query with its answer, on data that answers with `db`. -/
def Program.trace (db : Query → Answer) : Program Query Answer → List (Query × Answer)
  | .done => []
  | .ask q next => (q, db q) :: (next (db q)).trace db

/-- One query for each item, whatever the answers are: the N+1. -/
def forEach : List Query → Program Query Answer
  | [] => .done
  | q :: qs => .ask q fun _ => forEach qs

theorem trace_forEach (db : Query → Answer) (qs : List Query) :
    (forEach qs).trace db = qs.map fun q => (q, db q) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [forEach, Program.trace, ih]

/-- Any program looks like a loop over items on the same data. -/
theorem exists_forEach_same_trace (db : Query → Answer) (p : Program Query Answer) :
    ∃ items, (forEach items).trace db = p.trace db := by
  refine ⟨(p.trace db).map Prod.fst, ?_⟩
  rw [trace_forEach, List.map_map]
  induction p with
  | done => rfl
  | ask q next ih => simp [Program.trace, ih]

/-- So a rule that excuses some run by its queries and answers alone also excuses an N+1. -/
theorem excuses_an_n_plus_one (db : Query → Answer) (excuses : List (Query × Answer) → Bool)
    (p : Program Query Answer) (h : excuses (p.trace db) = true) :
    ∃ items, excuses ((forEach items).trace db) = true := by
  obtain ⟨items, same⟩ := exists_forEach_same_trace db p
  exact ⟨items, same ▸ h⟩

end QuerySpy
