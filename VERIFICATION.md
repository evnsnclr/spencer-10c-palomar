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
| `leanchecker` replay of every package module | 17235517 | Passed: exit 0, 1,104 of 1,104 modules replayed (1,103 under `Spencer/` plus `Solution`), 41 m 52 s on 24 cores, about 15 CPU hours, peak 215 GB |
| Bundled Comparator | 17217566 | **No verdict.** It rebuilt and exported the Solution, then con-ron ran 7 h 24 min on about 16 cores until the 8 hour job limit. NanoDa and the Lean replay inside Comparator did not start |
| NanoDa 0.4.19 on the Solution export, in 40 shards | 17276066, 17277548, 17277549 | All 40 shards accepted ("Checked 50265 declarations with no typechecker errors", 17 to 27 minutes each, about 15 CPU hours in total). Closing coverage check passed over 38,037 theorem records. A shard with one corrupted proof was rejected. **Not a single NanoDa run and not a Comparator pass**; see below |
| con-ron alone on the Solution export | 17246024, 17245341 | **Failed**: out of memory at 64 GB and at 128 GB |

Job 17217566 used the tree of the first private commit. Job 17219399 used the
same tree with an inspection mode added to the private job script, and
restored the objects of an earlier complete build (job 17217172). Job 17235517
used the same Lean sources (identical by SHA-256) and the same restored
objects, which Lake accepted without recompiling anything.

## What this does and does not establish

Lean 4.35.0 elaborated and kernel-checked every declaration during the clean
build, the theorem depends on the three standard axioms only, and a separate
`leanchecker` run replayed all 1,104 modules of this package in the Lean
4.35.0 kernel. The replay does not cover `Challenge` and prints no axioms; the
axiom list is from job 17219399 on the same sources. The original
Lean 4.33.1 development, from which these files were converted by script,
separately passed a whole-project `leanchecker` replay of 1,105 modules.

There is no Comparator acceptance and no Palomar registration. Comparator needs
con-ron, which ran out of memory on this proof at 64 GB and at 128 GB; a
Comparator pass is not expected for the proof as written.

## The sharded NanoDa run

NanoDa is a kernel independent of Lean's. One run over the whole Solution
export (315,546,710 bytes, SHA-256
`5f2b34621c3dcfe9bef5a6cd3efa375107799088c0e870785f54bc590862ae17`) did not
finish inside the queue's limits, so the export was checked in 40 pieces.
Shard `k` is the full export in which every project theorem outside group `k`
is rewritten in place as an axiom with the same name, universe parameters and
type; twelve shards keep 267 and twenty-eight keep 266 of the 10,652 project
theorems with their proofs, each theorem in exactly one shard.
A separate script compares each shard with the full export line by line, and a
closing script requires that every one of the 38,037 theorem records keeps its
proof in at least one accepted shard, that the full export has no axioms other
than `propext`, `Classical.choice` and `Quot.sound`, and that
`Spencer10c.upper_bound_1349321_div_500000` is present. What this shows,
precisely: every declaration of the export is well-typed according to NanoDa in
an environment no stronger than the real one, by induction on file order.
NanoDa can unfold a theorem's proof when comparing terms but cannot unfold an
axiom, so replacing earlier theorems by axioms of the same type only removes
reductions; it can make a shard fail, never accept more. It is not the
observation "NanoDa accepts the whole file in one run".

Limits, stated plainly:

- It is a 40-shard run, not one NanoDa run. Its conclusion rests on the
  argument above and on the three scripts being correct.
- The generator, the line-by-line verifier and the closing check were written
  by one AI agent. A second AI agent then reviewed them and found no way for
  them to accept a wrong proof. The scripts were tightened after that review,
  the 40 shards were regenerated with identical SHA-256 hashes and the
  tightened closing check passed (job 17282413), and a shard with a corrupted
  proof of a heavy lemma was rejected. The tightened scripts have not been
  reviewed again, and no human has reviewed any of them. They are not in this
  repository because they carry cluster account details.
- The method was first tried on a different export that has a single-run
  NanoDa acceptance. A submission error in that trial and in the first wave
  here (a truncated prefix list, which left private theorems in every shard)
  made those runs weaker tests than intended; the run reported above was made
  after the fix.
- The shards ran with NanoDa's `unsafe_permit_all_axioms` option, so that a
  shard has no axiom beyond the three standard ones and the rewritten theorems
  rests on the line-by-line verifier alone.
- It is not a Comparator pass.

Peak memory was 186 GB during the build with 24 parallel jobs and 215 GB
during the replay.
Palomar's standard runner has 16 CPUs, 32 GiB, a 5.5 hour budget and a one hour
cap for con-ron, so this package is expected to need a larger profile there.
All mathematical review so far is by AI agents.
