# queryspy-proofs

Parts of [queryspy](https://github.com/sqla-native/queryspy) that are easy to get wrong, modelled
in Lean 4: when it excuses a repeated query, and what it keeps in mind between queries.

**Version 0.15.0 is about queryspy 0.15.0. It does not prove queryspy 0.15.0 correct.** Most of
queryspy is not covered: only the rules below are modelled, a few functions out of its 40 or so
modules. How it hooks into SQLAlchemy, reads SQL and source code, detects each kind of finding and
writes its reports is not. See [What is not proved](#what-is-not-proved).

**Status: open to challenge.** The theorems are checked by Lean, but they are about a model of
the code. Whether the model is faithful, and which cases should count as an N+1, can be wrong.
A counterexample that runs is the best kind of issue.

queryspy does not report a repeated query when it looks like paging, pieces of one list, or
ranges of one key. This repository models those three rules (`src/queryspy/_batches.py`), before
and after queryspy 0.14.0, and proves what they get right and wrong.

"The patch" below is what 0.14.0 changed in them, also in `evidence/fix.patch`. Theorems that
do not name it hold with and without it, except where the table says "before 0.14.0".

## The excuse rules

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

queryspy 0.15.0 changed the rule on paging by one key (`QuerySpyRules/Ways.lean`): it also looks at
which way the comparison goes. The theorems on paging above and below are about the rule of 0.14.0;
for 0.15.0 only these two are proved. The rules on pieces and ranges, and what is kept between
queries, are the same in both.

| Theorem | Says |
|---|---|
| `paging_by_key_is_excused_now` | Paging by a whole-number key without duplicates is still never reported |
| `moments_are_no_pages` | One example of a loop that 0.14.0 took for pages and 0.15.0 reports |

In the model, `fixed := false` is queryspy before 0.14.0 and `fixed := true` is 0.14.0.
`evidence/cases.out` has the verdicts of 0.14.0 on code that runs.

## Splitting and growing a group

`_steps.py` says that telling queries apart "may miss a finding, and cannot invent one".

| Theorem | Says |
|---|---|
| `a_part_of_the_pages_is_excused`, `a_part_of_the_pieces_is_excused` | True for pages by one key, and for pieces of a list |
| `a_part_of_the_ranges_is_reported` | **Not true** for ranges of a key: every other one of four excused ranges is reported |
| `a_part_of_a_partition_is_one`, `a_partition_covers_the_rule` | A rule that allows gaps makes it true, and still excuses all that 0.14.0 does |
| `a_longer_loop_is_still_reported` | A loop by one key that is reported stays so however much longer it runs |
| `two_columns_can_hide_a_loop` | **Not true** by two columns: a fourth query can hide the first three |

## What is kept between queries

Each error is a small case that Lean checks, and each fix is proved for all cases. Except for
the ranges above, the errors were also seen in queryspy 0.14.0 itself, with a real database.

| Part | The error in 0.14.0 | What is proved |
|---|---|---|
| `ignore()` blocks of several tasks, for threads | `the_wrong_block_is_dropped` | `threads_see_what_is_open`: with the fix, in any order of opening and closing |
| A flush inside a flush | `a_flush_inside_a_flush_is_forgotten` | `restoring_is_right`: with the fix, however blocks are nested |
| A savepoint that has ended | `a_savepoint_that_ended_is_still_named` | The same |
| What no test reads | `a_column_that_was_read_is_reported` | `reported_is_read_by_no_test`, and `fix_keeps_what_is_unread`: the fix loses no report. `workers_do_not_matter`: nor does it matter which worker ran which test |
| The threshold | `a_higher_threshold_reports_more` | `a_higher_threshold_reports_less`, with the fix |
| The baseline | None found | `whole_update_settles`, `part_update_settles`, `pruning_makes_nothing_new`, `pruning_is_complete`, `a_new_loop_is_new` |
| `assert_constant_queries()` | None. From no item to one, a query per item is not found | `an_n_plus_one_is_found`, `a_constant_statement_is_quiet` |

## What is not proved

- Values are integers. Text keys, dates and values that cannot be compared are left out.
- How values are read from a statement, and how the source of a loop is read (`_purpose.py`:
  polling, sleeping loops, list cutters), are not modelled. The source's answer is an input.
- The models are compared with the Python functions on random cases, not proved equal to them.
  `isPartition` and the fixes of the second table are proposals, and not in queryspy 0.15.0. The
  model of `assert_constant_queries()` is not compared: it is one line.

## Checks

    lake build
    PYTHONPATH=<queryspy>/src python evidence/compare.py .lake/build/bin/rules 0
    PYTHONPATH=<queryspy>/src python evidence/cases.py
    PYTHONPATH=<queryspy>/src python evidence/compare_states.py .lake/build/bin/states

Use `0` for a queryspy before 0.14.0, `1` for 0.14.0 and `2` for 0.15.0. `compare_states.py` is
for the last two.

queryspy does not need any of this to be installed or used.

## License

MIT, like queryspy.
