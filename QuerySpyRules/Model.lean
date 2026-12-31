/-!
# The rules of queryspy that excuse a repeated query

`isWalk`, `isChunked` and `isSplitByKey` follow `_is_walk`, `_is_chunked` and `_is_split_by_key`
in `src/queryspy/_batches.py`.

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

/-- `way` is 1 after `id > 5`, -1 after `id < 5`, and 0 where that is not clear. -/
def isAgainst (c : List Int) (way : Int) : Bool :=
  let first := c.headD 0
  let last := c.getLastD 0
  if 0 < way then last < first else way < 0 && first < last

/-- The rule on one key. For `perItem` and `overItems` see `isWalk`. -/
def isWalkByKey (way : Int) (c : List Int) (size : Int) (perItem overItems : Bool) : Bool :=
  isCursor c size &&
    if isAgainst c way && overItems then
      (pairs c).all fun p => ((p.2 - p.1).natAbs : Int) = size
    else (pairs c).all (isPageApart size) || decide (50 ≤ size) || !perItem

/-- Only the last value moves from one row to the next. -/
def staysWithin (p : List Int × List Int) : Bool := p.1.dropLast == p.2.dropLast
def lastValues (p : List Int × List Int) : Int × Int := (p.1.getLastD 0, p.2.getLastD 0)

def movesOnAsRows (rows : List (List Int)) (size : Int) : Bool :=
  let first := rows.map (·.headD 0)
  let within := ((pairs rows).filter staysWithin).map lastValues
  ((pairs first).all (fun p => p.1 ≤ p.2) || (pairs first).all (fun p => p.1 ≥ p.2)) &&
    (pairs rows).all (fun p => p.1 != p.2) &&
    (within.all (fun p => p.1 < p.2) || within.all (fun p => !decide (p.1 < p.2))) &&
    (((pairs rows).dropLast.filter staysWithin).map lastValues).all (isPageApart size)

/-- An offset may be missing on the first page only. -/
def offsetCursor (offsets : List (Option Int)) : Option (List Int) :=
  (if offsets.head? = some none then offsets.tail else offsets).mapM id

/-- `perItem` and `overItems` are what queryspy reads from the source: that the loop asks from
each item of a list, and that it goes over a list at all. `ways` has the way of each bound. -/
def isWalk (perItem overItems : Bool) (ways : List Int) (runs : List Run) : Bool :=
  match (runs.map Run.limit).head? with
  | some (some size) =>
    if size < 2 then false
    else if !allEqual (runs.map Run.limit) || !allEqual (runs.map Run.lists) then false
    else if !allEqual (runs.map Run.offset) then
      allEqual (runs.map Run.bounds) &&
        ((offsetCursor (runs.map Run.offset)).map (isCursor · size)).getD false
    else
      let bounds := columns (runs.map Run.bounds)
      let afterARow := (runs.map Run.afterARow).headD false
      let asRows (places : List Nat) :=
        afterARow &&
          movesOnAsRows (runs.map fun r => places.map fun i => r.bounds.getD i 0) size &&
          (decide (50 ≤ size) || !perItem)
      match (List.range bounds.length).filter fun i => !allEqual (bounds.getD i []) with
      | [] => false
      | [i] =>
        if afterARow && ways.getD i 0 == 0 && (ways.drop (i + 1)).contains 0 then
          asRows [i, i + 1]
        else isWalkByKey (ways.getD i 0) (bounds.getD i []) size perItem overItems
      | places => asRows places
  | _ => false

def distinct [BEq α] : List α → List α
  | [] => []
  | x :: xs => if xs.contains x then distinct xs else x :: distinct xs

/-- `isSplit` is what queryspy reads from the source: the loop cuts a list. -/
def chunksOfOneList (isSplit : Bool) (chunks : List (List Int)) : Bool :=
  let sizes := (chunks.map List.length).mergeSort (· ≥ ·)
  let largest := sizes.headD 0
  if largest < 2 || !allEqual sizes.dropLast then false
  else if (distinct chunks.flatten).length < chunks.flatten.length then
    decide (50 ≤ largest) && isSplit
  else decide (50 ≤ largest) || isSplit

def isChunked (isSplit : Bool) (runs : List Run) : Bool :=
  allEqual (runs.map fun r => (r.limit, r.offset, r.bounds)) &&
    match distinct ((columns (runs.map Run.lists)).filter (!allEqual ·)) with
    | [chunks] => chunksOfOneList isSplit chunks
    | _ => false

def upwards (rs : List KeyRange) : Bool := (pairs rs).all fun p => p.1.high == p.2.low
def downwards (rs : List KeyRange) : Bool := (pairs rs).all fun p => p.1.low == p.2.high

def rangesOfOneKey (rs : List KeyRange) : Bool :=
  match rs, rs.getLast? with
  | first :: _, some last =>
    first.isPrimaryKey && decide (1 < first.high - first.low) &&
      allEqual (rs.map fun r => r.high - r.low).dropLast &&
      decide (last.high - last.low ≤ first.high - first.low) &&
      (upwards rs || downwards rs)
  | _, _ => false

def isSplitByKey (runs : List Run) : Bool :=
  allEqual (runs.map fun r => (r.limit, r.offset, r.lists)) &&
    match runs.mapM Run.range with
    | some rs => rangesOfOneKey rs
    | none => false

/-- Whether queryspy says nothing about these runs of one statement. -/
def isExcused (perItem overItems isSplit : Bool) (ways : List Int) (runs : List Run) : Bool :=
  isWalk perItem overItems ways runs || isChunked isSplit runs || isSplitByKey runs

end QuerySpy
