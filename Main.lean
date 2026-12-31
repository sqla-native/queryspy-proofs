import QuerySpyRules
open QuerySpy

/-- Reads one case a line, as `evidence/compare.py` writes them, and prints the verdict of
each rule. -/
abbrev P := StateT (List String) Option

def tok : P String := fun s => match s with | [] => none | t :: ts => some (t, ts)
def int : P Int := do (← tok).toInt?
def nat : P Nat := do (← tok).toNat?
def opt : P (Option Int) := do
  let t ← tok
  if t == "n" then pure none else some <$> (t.toInt? : Option Int)
def many {α : Type} (p : P α) : P (List α) := do (List.replicate (← nat) ()).mapM fun _ => p
def flag : P Bool := do return (← tok) == "1"
def run : P Run := do
  let limit ← opt
  let offset ← opt
  let bounds ← many int
  let lists ← many (many int)
  let range ← if ← flag then pure (some ⟨← flag, ← int, ← int⟩) else pure none
  return { limit, offset, bounds, lists, range, afterARow := ← flag }
def oneCase : P String := do
  let fixed ← flag; let perItem ← flag; let isSplit ← flag; let overItems ← flag
  let ways ← many int
  let runs ← many run
  let bit (b : Bool) := if b then "1" else "0"
  return bit (isWalk fixed perItem runs) ++ bit (isWalkNow perItem overItems ways runs) ++
    bit (isChunked fixed isSplit runs) ++ bit (isSplitByKey fixed runs)

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line != "" then
      match oneCase.run ((line.splitOn " ").filter (· != "")) with
      | some (out, []) => IO.println out
      | _ => IO.println "bad line"
