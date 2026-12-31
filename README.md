# queryspy-proofs

The excuse rules of [queryspy](https://github.com/sqla-native/queryspy), modelled in Lean 4.

**Status: open to challenge.** The theorems are checked by Lean, but they are about a model of
the code. Whether the model is faithful, and which cases should count as an N+1, can be wrong.
A counterexample that runs is the best kind of issue.

queryspy does not report a repeated query when it looks like paging, pieces of one list, or
ranges of one key. This repository models those three rules (`src/queryspy/_batches.py`), before
and after queryspy 0.14.0, and proves what they get right and wrong.

"The patch" below is what 0.14.0 changed in them, also in `evidence/fix.patch`. Theorems that
do not name it hold with and without it, except where the table says "before 0.14.0".

## What is proved

| Theorem | Says |
|---|---|
| `excuses_an_n_plus_one` | Any rule that sees only queries and answers excuses some N+1 too |
| `two_items_are_excused` | Before 0.14.0, two runs with any two different keys always passed as paging |
| `two_lists_are_excused` | Two lists without a common key pass as pieces once one has 50 keys |
| `pieces_with_a_duplicate_are_reported` | Before 0.14.0, one duplicate key got a list cut in pieces reported |
| `ranges_downwards_are_reported` | Before 0.14.0, ranges read from high to low were always reported |
| `paging_by_two_columns_is_reported` | One example of paging by two columns that is reported |
| `paging_by_key_is_excused`, `paging_by_offset_is_excused` | Paging by `OFFSET`, or by a whole-number key without duplicates, is never reported |
| `pieces_are_excused`, `ranges_upwards_are_excused` | Nor are ranges going up, or pieces of a list without duplicates when they have 50 keys or the source shows the cut |
| `two_items_are_reported_with_patch` | With the patch, the source decides about two keys less than a page apart, for pages under 50 rows |
| `two_items_with_large_pages_are_excused` | The patch changes nothing for pages of 50 rows or more |
| `two_offsets_are_excused` | Nor for two different offsets |
| `planned_pages_with_a_short_tail_are_reported_with_patch` | What the patch costs: one example of paging that it starts to report |

In the model, `fixed := false` is queryspy before 0.14.0 and `fixed := true` is 0.14.0.
`evidence/cases.out` has the verdicts of 0.14.0 on code that runs.

## What is not

- Values are integers. Text keys, dates and values that cannot be compared are left out.
- How values are read from a statement, and how the source of a loop is read (`_purpose.py`:
  polling, sleeping loops, list cutters), are not modelled. The source's answer is an input.
- The model is compared with the Python functions on random runs, not proved equal to them.

## Checks

    lake build
    PYTHONPATH=<queryspy>/src python evidence/compare.py .lake/build/bin/rules 0
    PYTHONPATH=<queryspy>/src python evidence/cases.py

Use `0` for a queryspy before 0.14.0 and `1` for 0.14.0.

queryspy does not need any of this to be installed or used.

## License

MIT, like queryspy.
