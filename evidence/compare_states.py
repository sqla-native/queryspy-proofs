"""Compare the models of what queryspy keeps in mind with queryspy, on random cases.

    PYTHONPATH=<queryspy/src> python compare_states.py <path of the states binary>

It knows queryspy 0.14.0, and the one after 0.15.0, which has the fixes.
"""

import contextvars
import random
import subprocess
import sys

from queryspy import _baseline
from queryspy import _windows as windows
from queryspy import _writes as writes
from queryspy._detect import Finding, detect
from queryspy._frames import AppFrame
from queryspy._loads import uses
from queryspy._reads import Load
from queryspy._recorder import QueryRecord
from queryspy._suite import Note, judge

R = random.Random(20261231)
FIXED = not hasattr(windows, "push_ignore")


def bits(values):
    return "".join("1" if value else "0" for value in values)


def many(values, say=str):
    return " ".join([str(len(values)), *map(say, values)])


def or_n(value):
    return "n" if value is None else str(value)


class Window:
    def __init__(self):
        self.entered = {}


def ignores():
    """What a thread is told of the ignore() blocks of three tasks, newest first."""
    steps, depth = [], [0, 0, 0]
    for _ in range(R.randrange(10)):
        task = R.randrange(3)
        if depth[task] and R.random() < 0.5:
            steps.append((task, None))
            depth[task] -= 1
        else:
            steps.append((task, R.randrange(4)))
            depth[task] += 1

    def python():
        window = Window()
        windows.open_window(window)
        with windows.adopting_threads(window):
            tasks = [contextvars.copy_context() for _ in range(3)]
            before = [[], [], []]
            for task, line in steps:
                if FIXED and line is None:
                    tasks[task].run(before[task].pop().__exit__, None, None, None)
                elif FIXED:
                    block = windows.Ignore(frozenset({"lazy_load"}), AppFrame("a.py", line, "f"))
                    before[task].append(windows.ignoring(block))
                    tasks[task].run(before[task][-1].__enter__)
                elif line is None:
                    tasks[task].run(windows.pop_ignore, before[task].pop())
                else:
                    block = windows.Ignore(frozenset({"lazy_load"}), AppFrame("a.py", line, "f"))
                    before[task].append(tasks[task].run(windows.push_ignore, block))
            shared = windows._adopters[-1].ignores
            lines = [block.frame.lineno for block in reversed(shared)]
            # Two blocks that are alike can be told apart by nobody, so the order is free.
            return " ".join(map(str, sorted(lines) if FIXED else lines))

    line = "I " + many(steps, lambda step: f"{step[0]} {or_n(step[1])}")
    return line, contextvars.copy_context().run(python)


def _finding(entry):
    what, loop = entry
    return Finding(
        kind="lazy_load",
        label=f"M.r{what}",
        count=2,
        sql="",
        frame=AppFrame("/r/a.py", 1, "f"),
        loop=None if loop is None else AppFrame("/r/b.py", 1, f"g{loop}"),
    )


def baseline():
    """What is new, and what is gone."""

    def entries():
        return [(R.randrange(3), R.choice([None, 0, 1, 2])) for _ in range(R.randrange(5))]

    known, found = entries(), entries()
    kept = {_baseline.entry_for(_finding(entry), root="/r") for entry in known}
    findings = [_finding(entry) for entry in found]
    new, _ = _baseline.split(findings, kept, root="/r")
    gone = _baseline.stale(kept, findings, root="/r")

    def say(entry):
        return f"{entry[0]} {or_n(entry[1])}"

    return (
        f"B {many(known, say)} {many(found, say)}",
        bits(finding in new for finding in findings)
        + " "
        + bits(_baseline.entry_for(_finding(entry), root="/r") in gone for entry in known),
    )


def _load(is_relationship, label, place, within, used, tells):
    kind = "unused_eager_load" if is_relationship else "unused_column"
    return type("Any", (Load,), {"kind": kind, "tells": tells})(
        label=str(label),
        key="k",
        statement=None,
        frame=AppFrame("a.py", 1, str(place)),
        within=tuple(map(str, within)),
        used=used,
    )


def suite():
    """What is reported as read by no test."""

    def load():
        return (
            R.random() < 0.5,
            R.randrange(2),
            R.randrange(2),
            R.sample([0, 1], R.randrange(3)),
            R.random() < 0.4,
            R.random() < 0.7,
        )

    tests = [[load() for _ in range(R.randrange(5))] for _ in range(R.randrange(1, 4))]
    things = [(kind, label, place) for kind in (True, False) for label in (0, 1) for place in (0, 1)]
    notes = [
        # ``notes_from()`` would write the statement out, and there is none.
        Note(Finding(use.kind, use.label, use.count, "", use.frame), use.used)
        for test in tests
        for use in uses(_load(*loaded) for loaded in test)
    ]
    reported = {
        (f.kind == "unused_eager_load", int(f.label), int(f.frame.function)) for f in judge(notes)
    }

    def say(loaded):
        kind, label, place, within, used, tells = loaded
        return f"{bits([kind])} {label} {place} {many(within)} {bits([used])} {bits([tells])}"

    return (
        f"S {many(tests, lambda test: many(test, say))} "
        + many(things, lambda thing: f"{bits(thing[:1])} {thing[1]} {thing[2]}"),
        bits(thing in reported for thing in things),
    )


def threshold():
    """What is reported of each relationship, and of each statement."""
    limit = R.randrange(2, 7)
    records = [
        (R.choice([None, 0, 1, 2]), R.choice([0, 0, 1, 2])) for _ in range(R.randrange(12))
    ]
    text = [f"SELECT a FROM t{letter}" for letter in "xyz"]
    found = detect(
        [
            QueryRecord(
                statement=text[sql],
                is_lazy_load=lazy is not None,
                is_column_load=False,
                entity=None,
                path=None if lazy is None else f"M.r{lazy}",
                uselist=None,
                frame=None,
            )
            for lazy, sql in records
        ],
        threshold=limit,
    )
    reported = {(finding.kind, finding.label) for finding in found}
    return (
        f"T {limit} " + many(records, lambda record: f"{or_n(record[0])} {record[1]}"),
        bits(("lazy_load", f"M.r{label}") in reported for label in range(3))
        + " "
        + bits(("repeated_statement", sql) in reported for sql in text),
    )


class Session:
    _flushing = True


class Connection:
    def __init__(self):
        self.info = {}
        self.open = []

    def in_nested_transaction(self):
        return bool(self.open)

    def get_nested_transaction(self):
        return type("Any", (), {"_savepoint": self.open[-1]})


def savepoint_at(connection):
    if FIXED:
        return writes.open_savepoint(connection)
    return connection.info.get(writes._SAVEPOINT_KEY)


def nesting():
    """Which flush, and which savepoint, each statement of a program is given."""
    blocks = 0
    flush_names, savepoint_names = {}, {}
    flushes, savepoints = [], []
    connection = Connection()

    def work(depth):
        nonlocal blocks
        parts = []
        for _ in range(R.randrange(1, 4)):
            if depth < 3 and R.random() < 0.4:
                blocks += 1
                name = blocks
                session = Session()
                writes.on_before_flush(session, None, None)
                flush_names[writes._flushing.get().number] = name
                connection.open.append(f"sa_savepoint_{name}")
                if not FIXED:
                    writes.on_savepoint(connection, "")
                savepoint_names[savepoint_at(connection)] = name
                parts.append(f"b {name} {work(depth + 1)}")
                writes.on_flush_end(session, None)
                connection.open.pop()
            else:
                flushes.append(flush_names.get(writes.flush_writing("INSERT INTO t VALUES (1)")))
                savepoints.append(savepoint_names.get(savepoint_at(connection)))
                parts.append("s")
        return " + ".join(parts) + " ."

    line = "N " + contextvars.copy_context().run(work, 0)
    return line, " ".join(map(or_n, flushes)) + " | " + " ".join(map(or_n, savepoints))


differences = 0
for case in (ignores, baseline, suite, threshold, nesting):
    cases = [case() for _ in range(20_000)]
    lean = subprocess.run(
        [sys.argv[1], *["fixed"] * FIXED],
        input="\n".join(line for line, _ in cases),
        text=True,
        capture_output=True,
        check=True,
    ).stdout.split("\n")[:-1]
    assert len(lean) == len(cases)
    wrong = [(line, python, said) for (line, python), said in zip(cases, lean) if python != said]
    answers = len({python for _, python in cases})
    print(f"{case.__name__}: cases={len(cases):_} answers={answers:_} differences={len(wrong)}")
    for line, python, said in wrong[:3]:
        print(f"  {line}\n    python: {python}\n    lean:   {said}")
    differences += len(wrong)
sys.exit(bool(differences))
