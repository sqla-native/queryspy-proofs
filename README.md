# The excuse rules of queryspy, in Lean

queryspy does not report a repeated query when it looks like paging, pieces of one list, or
ranges of one key. This folder models those three rules (`src/queryspy/_batches.py`, commit
`99d7e8e`) and proves what they get right and wrong. Local notes, not published.

## What is proved

| Theorem | Says |
|---|---|
| `excuses_an_n_plus_one` | Any rule that sees only queries and answers excuses some N+1 too |
| `two_items_are_excused` | Two runs with any two different keys always pass as paging |
| `two_lists_are_excused` | Two lists without a common key pass as pieces once one has 50 keys |
| `pieces_with_a_duplicate_are_reported` | One duplicate key gets a list cut in pieces reported |
| `ranges_downwards_are_reported` | Ranges read from high to low are always reported |
| `paging_by_two_columns_is_reported` | One example of paging by two columns that is reported |
| `paging_by_key_is_excused`, `paging_by_offset_is_excused` | Real paging by a whole number is never reported |
| `pieces_are_excused`, `ranges_upwards_are_excused` | Nor are pieces without duplicates, or ranges going up |
| `two_items_are_reported_with_patch` | With the patch, the source decides about two close keys |

`fixed := true` in the model stands for `evidence/fix.patch`.

## What is not

- Values are integers. Text keys, dates and values that cannot be compared are left out.
- How values are read from a statement, and how the source of a loop is read (`_purpose.py`:
  polling, sleeping loops, list cutters), are not modelled. The source's answer is an input.
- The model is compared with the Python functions on random runs, not proved equal to them.

## Checks

    lake build
    PYTHONPATH=<queryspy>/src python evidence/compare.py .lake/build/bin/rules 0
    PYTHONPATH=<queryspy>/src python evidence/cases.py

Use `1` instead of `0` for a queryspy with the patch.
