/-!
# The rules of queryspy that excuse a repeated query

`isWalk`, `isChunked` and `isSplitByKey` follow the functions of the same names in
`src/queryspy/_batches.py` before queryspy 0.14.0 (commit `99d7e8e`). With `fixed := true`
they follow queryspy 0.14.0, which has the patch in `evidence/fix.patch`. `Rows.lean` has the
paging rule of a later one.

Values are integers, and every run has the same number of them. Text keys and values
that cannot be compared are not modelled.
-/

namespace QuerySpy

/-- A range of keys, `high` being the first value that is no longer in it. -/
structure KeyRange where
  isPrimaryKey : Bool := true
  low : Int
  high : Int
deriving DecidableEq, Repr

/-- The values of one run of a statement, by the part they play. -/
structure Run where
  limit : Option Int := none
  offset : Option Int := none
  bounds : List Int := []
  lists : List (List Int) := []
  range : Option KeyRange := none
  afterARow : Bool := false
deriving DecidableEq, Repr

variable {α : Type}

def allEqual [BEq α] : List α → Bool
  | [] => true
  | x :: xs => xs.all (· == x)

/-- Neighbours in a list: Python's `itertools.pairwise`. -/
def pairs (l : List α) : List (α × α) := l.zip l.tail

/-- The values at each position, over all runs: Python's `zip(*rows)`. -/
def columns (rows : List (List α)) : List (List α) :=
  (List.range (rows.headD []).length).map fun i => rows.filterMap (·[i]?)

def movesOneWay (c : List Int) : Bool :=
  (pairs c).all (fun p => p.1 < p.2) || (pairs c).all (fun p => p.1 > p.2)

def isPageApart (size : Int) (p : Int × Int) : Bool := size ≤ ((p.2 - p.1).natAbs : Int)

/-- Each step skips a page or more. The last one is not looked at. -/
def fullPages (c : List Int) (size : Int) : Bool := (pairs c).dropLast.all (isPageApart size)

def isCursor (c : List Int) (size : Int) : Bool := movesOneWay c && fullPages c size

/-- Several values are the last row of the page before: the first of them moves one way
or stays, and no page comes twice. -/
def movesOn (moving : List (List Int)) : Bool :=
  let first := moving.headD []
  ((pairs first).all (fun p => p.1 ≤ p.2) || (pairs first).all (fun p => p.1 ≥ p.2)) &&
    (pairs (columns moving)).all fun p => p.1 != p.2

/-- An offset may be missing on the first page only. -/
def offsetCursor (offsets : List (Option Int)) : Option (List Int) :=
  (if offsets.head? = some none then offsets.tail else offsets).mapM id

/-- `perItem` is what queryspy reads from the source: the loop goes over items and
compares with one of them in its own body. -/
def isWalk (fixed perItem : Bool) (runs : List Run) : Bool :=
  match (runs.map Run.limit).head? with
  | some (some size) =>
    if size < 2 then false
    else if !allEqual (runs.map Run.limit) || !allEqual (runs.map Run.lists) then false
    else if !allEqual (runs.map Run.offset) then
      allEqual (runs.map Run.bounds) &&
        ((offsetCursor (runs.map Run.offset)).map (isCursor · size)).getD false
    else
      match (columns (runs.map Run.bounds)).filter (!allEqual ·) with
      | [] => false
      | [c] =>
        let counts := !fixed || (pairs c).all (isPageApart size)
        isCursor c size && (counts || decide (50 ≤ size) || !perItem)
      | moving =>
        ((runs.map Run.afterARow).headD false && movesOn moving) &&
          (decide (50 ≤ size) || !perItem)
  | _ => false

def distinct [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then distinct xs else x :: distinct xs

/-- `isSplit` is what queryspy reads from the source: the loop cuts a list. -/
def chunksOfOneList (fixed isSplit : Bool) (chunks : List (List Int)) : Bool :=
  let sizes := (chunks.map List.length).mergeSort (· ≥ ·)
  let largest := sizes.headD 0
  if largest < 2 || !allEqual sizes.dropLast then false
  else if (distinct chunks.flatten).length < chunks.flatten.length then
    fixed && decide (50 ≤ largest) && isSplit
  else decide (50 ≤ largest) || isSplit

def isChunked (fixed isSplit : Bool) (runs : List Run) : Bool :=
  allEqual (runs.map fun r => (r.limit, r.offset, r.bounds)) &&
    match distinct ((columns (runs.map Run.lists)).filter (!allEqual ·)) with
    | [chunks] => chunksOfOneList fixed isSplit chunks
    | _ => false

def upwards (rs : List KeyRange) : Bool := (pairs rs).all fun p => p.1.high == p.2.low
def downwards (rs : List KeyRange) : Bool := (pairs rs).all fun p => p.1.low == p.2.high

def rangesOfOneKey (fixed : Bool) (rs : List KeyRange) : Bool :=
  match rs, rs.getLast? with
  | first :: _, some last =>
    first.isPrimaryKey && decide (1 < first.high - first.low) &&
      allEqual (rs.map fun r => r.high - r.low).dropLast &&
      decide (last.high - last.low ≤ first.high - first.low) &&
      (upwards rs || (fixed && downwards rs))
  | _, _ => false

def isSplitByKey (fixed : Bool) (runs : List Run) : Bool :=
  allEqual (runs.map fun r => (r.limit, r.offset, r.lists)) &&
    match runs.mapM Run.range with
    | some rs => rangesOfOneKey fixed rs
    | none => false

/-- Whether queryspy says nothing about these runs of one statement. -/
def isExcused (fixed perItem isSplit : Bool) (runs : List Run) : Bool :=
  isWalk fixed perItem runs || isChunked fixed isSplit runs || isSplitByKey fixed runs

end QuerySpy
