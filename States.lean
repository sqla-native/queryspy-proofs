import QuerySpyRules
open QuerySpy

/-- Reads one case a line, as `evidence/compare_states.py` writes them, and prints what the
models of queryspy 0.14.0 say. -/
abbrev P := StateT (List String) Option

def tok : P String := fun s => match s with | [] => none | t :: ts => some (t, ts)
def nat : P Nat := do (← tok).toNat?
def opt : P (Option Nat) := do
  let t ← tok
  if t == "n" then pure none else some <$> (t.toNat? : Option Nat)
def many {α : Type} (p : P α) : P (List α) := do (List.replicate (← nat) ()).mapM fun _ => p
def flag : P Bool := do return (← tok) == "1"
def bits (l : List Bool) := String.join (l.map fun b => if b then "1" else "0")

def ignoresCase : P String := do
  let steps ← many do
    let t ← nat
    return match ← opt with
    | some b => Ignores.Step.opens t b
    | none => .closes t
  return " ".intercalate ((Ignores.run false steps).shared.map toString)

def baselineCase : P String := do
  let entry : P (Baseline.Entry Nat Nat) := do return ⟨← nat, ← opt⟩
  let known ← many entry
  let found ← many entry
  return bits (found.map (!Baseline.isKnown known ·)) ++ " " ++
    bits (known.map (!Baseline.isKnown found ·))

def suiteCase : P String := do
  let thing : P Suite.Thing := do return ⟨← flag, ← nat, ← nat⟩
  let tests ← many (many do
    return ({ thing := ← thing, within := ← many nat, used := ← flag,
              tells := ← flag } : Suite.Load))
  let things ← many thing
  return bits (things.map (Suite.isReported false tests))

def thresholdCase : P String := do
  let t ← nat
  let rs ← many do return (⟨← opt, ← nat⟩ : Threshold.Record)
  return bits ((List.range 3).map (Threshold.reportsLazyLoad t rs)) ++ " " ++
    bits ((List.range 3).map (Threshold.reportsRepeat t t rs))

/-- Statements and blocks one after the other, up to the end of the block they are in. -/
partial def work : P Nesting.Work := do
  let one : P Nesting.Work := do
    match ← tok with
    | "b" => return .block (← nat) (← work)
    | _ => return .statement
  let first ← one
  match ← tok with
  | "+" => return .andThen first (← work)
  | _ => return first

def nestingCase : P String := do
  let w ← work
  let say (l : List (Option Nat)) := " ".intercalate (l.map fun
    | none => "n"
    | some n => toString n)
  return say (Nesting.seen Nesting.clears w none).1 ++ " | " ++
    say (Nesting.seen Nesting.leaves w none).1

def oneCase : P String := do
  match ← tok with
  | "I" => ignoresCase
  | "B" => baselineCase
  | "S" => suiteCase
  | "T" => thresholdCase
  | _ => nestingCase

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line != "" then
      match oneCase.run ((line.splitOn " ").filter (· != "")) with
      | some (out, []) => IO.println out
      | _ => IO.println "bad line"
