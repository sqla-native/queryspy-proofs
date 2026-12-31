# queryspy-proofs

Parts of [queryspy](https://github.com/sqla-native/queryspy) that are easy to get wrong, modelled
in Lean 4: when it excuses a repeated query, what it keeps in mind between queries, and how it tells
a loop.

## What this does not say

**It does not say that queryspy is correct. Most of queryspy is not covered.** A few functions out
of its 40 or so modules are modelled. These are not:

- how it hooks into SQLAlchemy, and how it reads SQL, values and the source of a loop;
- how it detects lazy loads, write loops, unused loads and transactions held open. Only what is
  listed below is modelled of these;
- its excuses for polling, retries and loops in batches (`_purpose.py`);
- the pytest plugin, the command line, snapshots and reports.

What is covered is proved about a model of the code, not about the code. The model is compared with
the Python functions on random cases, and can still be wrong, or answer the wrong question. A
counterexample that runs is the best kind of issue.

## Versions

A tag here has the number of the queryspy it is about: the proofs in `v0.16.0` are about queryspy
0.16.0. A version of queryspy without a tag was not checked. If proofs are added for the same
queryspy, the tag gets a suffix, as in `v0.16.0-2`.

`main` is about queryspy 0.16.0.

## When a repeated query is excused

queryspy does not report a repeated query when it looks like paging, pieces of one list, or
ranges of one key (`src/queryspy/_batches.py`). "Never reported" below is about these three rules,
for whole numbers, and "the source" is what queryspy reads from the code around the query.

| Theorem | Says |
|---|---|
| `paging_by_offset_is_excused` | Paging by `OFFSET` is never reported |
| `paging_by_key_is_excused`, `paging_by_two_columns_is_excused` | Nor is paging by a key of one or two columns, unless the source shows a query for each item of a list |
| `pieces_are_excused` | Nor are pieces of a list without duplicates, when they have 50 keys or the source shows the cut |
| `ranges_upwards_are_excused`, `ranges_downwards_are_excused` | Nor are ranges of a primary key, read in either direction |
| `a_longer_loop_is_still_reported`, `a_longer_loop_by_two_columns_is_still_reported` | A loop by a key that is reported stays so however much longer it runs |
| `two_items_are_reported` | Two keys less than a page apart are reported when the source shows a query for each item, for pages under 50 rows |
| `two_items_against_their_way_are_reported` | So are two keys that go against their comparison in a loop over a list, unless they are exactly one page apart |

What the rules get wrong, or cannot know:

| Theorem | Says |
|---|---|
| `excuses_an_n_plus_one` | Any rule that sees only queries and answers excuses some N+1 too |
| `two_items_with_large_pages_are_excused` | Any two keys pass for pages of 50 rows or more, if the second lies where the next page would |
| `two_offsets_are_excused` | So do any two offsets |
| `two_lists_are_excused` | Two lists without a common key pass as pieces once one has 50 keys |
| `planned_pages_with_a_short_tail_are_reported` | One example of paging that is reported |

`evidence/cases.out` has the verdicts of queryspy on code that runs.

## Splitting a group

queryspy counts apart what runs in different steps, requests and tasks. That can miss a finding.
Whether it can add one depends on the rules above.

| Theorem | Says |
|---|---|
| `a_part_of_the_pages_is_excused`, `a_part_of_the_pieces_is_excused` | It adds none for pages by one key that go the way of their comparison, nor for pieces of a list |
| `a_part_of_the_ranges_is_reported`, `a_part_of_planned_pages_is_reported` | It can for ranges of a key, and for planned pages read from the last to the first: every other one is reported |
| `a_part_of_a_partition_is_one`, `a_partition_covers_the_rule` | A rule for ranges that allows gaps would never add one, and would excuse all that queryspy does. queryspy documents the limit instead |

## What is kept between queries

| Part | Theorem | Says |
|---|---|---|
| `ignore()` blocks of several tasks, for threads | `threads_see_what_is_open` | A thread is told of the blocks that are open, in whatever order they open and close |
| Flushes | `each_statement_has_its_flush` | Each statement counts with the innermost flush around it, however flushes are nested |
| What no test reads | `reported_is_read_by_no_test`, `workers_do_not_matter` | What is reported was read by no test, and it does not matter which worker ran which test |
| The threshold | `a_higher_threshold_reports_less` | A higher threshold never adds a finding |
| The baseline | `whole_update_settles`, `part_update_settles`, `pruning_makes_nothing_new`, `pruning_is_complete`, `a_new_loop_is_new` | After an update the same run finds nothing new, pruning takes out what is gone and nothing that the run needs, and a new loop is found where the file names the loops of that place |
| `assert_constant_queries()` | `an_n_plus_one_is_found`, `a_constant_statement_is_quiet`, `from_nothing_to_one_is_not_enough` | From one item to more, a query per item is found, and from none to one it is not |

## Loops, places and joins

| Part | Theorem | Says |
|---|---|---|
| Whether a place in a function is in a loop (`_loops.py`) | `what_runs_again_is_in_a_loop` | No loop is missed, for any control flow without exceptions, if every jump back in it counts |
| | `what_is_in_a_loop_runs_again` | What is called a loop is one, if the place that a jump goes back to can reach the jump and all in between |
| | `an_except_is_taken_for_a_loop`, `before_an_async_for_is_no_loop` | Two errors in 0.16.0, where exceptions break these conditions |
| | `a_jump_back_that_counts_is_a_loop` | A rule without the first error: a jump back counts if the function cannot get to it without passing what it goes back to |
| One finding for each place in the code | `every_query_counts_once`, `every_finding_repeats_enough` | Splitting a group by place loses no query and counts none twice, and no finding is below the threshold |
| Collections joined side by side (`_cartesian.py`) | `reported_iff_side_by_side` | A query is reported if, and only if, it joins two collections of which neither is inside the other |

## What is loaded for nothing

queryspy leaves out what lies below a relationship that nobody read. 0.16.0 gets that wrong
(`another_place_hides_it`). These are about the rule that looks at each place in the code by itself:

| Theorem | Says |
|---|---|
| `other_places_do_not_matter` | What is noted about a place depends on that place alone |
| `an_unread_load_is_explained` | Whatever is not read is noted, or a relationship above it is |

## Errors found in queryspy

Each is a theorem in the tag of the last version that has the error. The first three are in 0.16.0,
and the others are fixed there.

| Error | Theorem | In |
|---|---|---|
| An `except` that goes on to later code is taken for a loop, mostly on Python 3.12, so a test's own loop over it can be reported | `an_except_is_taken_for_a_loop` | 0.16.0 |
| In a loop, what comes before an `async for` seems to be in no loop, so it can be missed | `before_an_async_for_is_no_loop` | 0.16.0 |
| A relationship that one function loads for nothing hides what another loads below it for nothing | `another_place_hides_it` | 0.16.0 |
| Two items always passed for pages | `two_items_are_excused` | before 0.14.0, in tag [`v0.14.0`](https://github.com/sqla-native/queryspy-proofs/tree/v0.14.0) |
| One key that comes twice got the pieces of a list reported | `pieces_with_a_duplicate_are_reported` | the same |
| Ranges read downwards were reported | `ranges_downwards_are_reported` | the same |
| A loop over moments a day apart passed for pages | `moments_are_no_pages` | 0.14.0, in tag [`v0.15.0`](https://github.com/sqla-native/queryspy-proofs/tree/v0.15.0) |
| Pages by two columns that end alike were reported | `paging_by_two_columns_is_reported` | [`v0.15.0`](https://github.com/sqla-native/queryspy-proofs/tree/v0.15.0) |
| One more query could hide a loop by two columns | `two_columns_can_hide_a_loop` | the same |
| Threads went by the wrong `ignore()` block | `the_wrong_block_is_dropped` | the same |
| A flush inside a flush ended the outer one | `a_flush_inside_a_flush_is_forgotten` | the same |
| A savepoint that had ended still excused writes | `a_savepoint_that_ended_is_still_named` | the same |
| A column that a test read was reported as unused | `a_column_that_was_read_is_reported` | the same |
| A higher threshold could add a finding | `a_higher_threshold_reports_more` | the same |

## Limits of the models

- Values are integers. Text keys, dates and values that cannot be compared are left out.
- What queryspy reads from the source of a loop is an input: whether that is right is not checked.
- A flush that a listener refuses to begin is left out. Which savepoint is open is taken from
  SQLAlchemy.
- The model of loops starts from the jumps and the order of the bytecode as queryspy reads them. The
  comparison, on functions of the standard library, is of what queryspy concludes from them.
- The model of `assert_constant_queries()` is not compared with the code: it is one line.

## Checks

    lake build
    PYTHONPATH=<queryspy>/src python evidence/compare.py .lake/build/bin/rules
    PYTHONPATH=<queryspy>/src python evidence/compare_states.py .lake/build/bin/states
    PYTHONPATH=<queryspy>/src python evidence/cases.py

queryspy does not need any of this to be installed or used.

## License

MIT, like queryspy.
