# Verification status

All runs were private, on Georgia Tech PACE Phoenix (x86-64 Linux, free Embers
queue), with the pinned Lean 4.35.0 toolchain and Mathlib `56a0058`.
The Lean sources are identical in every run and in this repository. The private
job script, which carries cluster account details, is not included here.

| Check | Job | Result |
| --- | --- | --- |
| Source requirements (module header, line cap) | 17217566 | Passed for 1,105 Lean files |
| Clean build of `Challenge` and `Solution` | 17217566 | Passed, 3,910 Lake jobs, 33 m 49 s on 24 cores, about 12 CPU hours |
| Exact type of the Solution theorem | 17219399 | Passed against a literal restatement, importing Solution alone |
| Axioms of the Solution theorem | 17219399 | `propext`, `Classical.choice`, `Quot.sound` only |
| Challenge placeholder alone | 17219399 | Reports `sorryAx`, as it must |
| Bundled Comparator | 17217566 | **No verdict.** It rebuilt and exported the Solution, then con-ron ran 7 h 24 min on about 16 cores until the 8 hour job limit. NanoDa and the Lean replay inside Comparator did not start |

Job 17217566 used the tree of the first private commit. Job 17219399 used the
same tree with an inspection mode added to the private job script, and
restored the objects of an earlier complete build (job 17217172).

## What this does and does not establish

Lean 4.35.0 elaborated and kernel-checked every declaration during the clean
build, and the theorem depends on the three standard axioms only. The original
Lean 4.33.1 development, from which these files were converted by script,
separately passed a whole-project `leanchecker` replay of 1,105 modules.

There is no Comparator acceptance, no second-kernel acceptance and no Palomar
registration. Peak memory during the build was 186 GB with 24 parallel jobs.
Palomar's standard runner has 16 CPUs, 32 GiB, a 5.5 hour budget and a one hour
cap for con-ron, so this package is expected to need a larger profile there.
All mathematical review so far is by AI agents.
