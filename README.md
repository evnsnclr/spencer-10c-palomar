# An upper bound for the Spencer discrepancy constant

For every order $n$ and every real $n\times n$ matrix $A$ with entries in
$[-1,1]$ there is a sign vector $x\in\{-1,1\}^n$ with

$$\|Ax\|_\infty \le \frac{1349321}{500000}\sqrt n .$$

So constant [10c](https://teorth.github.io/optimizationproblems/constants/10c.html)
of the optimization constants collection is at most $2.698642$.
Nothing here concerns the lower bound or the exact value.

[Challenge](Challenge.lean) states the target with Mathlib notions only and
one comparison placeholder. [Solution](Solution.lean) proves
`Spencer10c.upper_bound_1349321_div_500000` without importing Challenge.
The 1,103 modules under [Spencer](Spencer) hold the proof.
[PORT.sha256](PORT.sha256) pairs each of them with the hash of its source
in the original Lean 4.33.1 development.

## The argument

The proof follows the variational strategy of
[Reis and Song](https://arxiv.org/abs/2609.34471) and the coordinate function,
descent and weighted rounding of
[Alex Gu](https://github.com/teorth/optimizationproblems/pull/843).
A fractional point descends along a moving potential while the mean row
potential stays negative. The coordinate function is $(1-x^2)P(x^2)$ with $P$
of degree nine. The early descent prices three empirical row moments on 305
panels. A compact terminal estimate covers the end of the descent with 124
scans. A tilted weighting of the cube vertices then rounds the stopping point.
Every numerical step is an exact integer or rational computation decided in
Lean's kernel. The same argument gives the bound for every width and for
rounding to a fractional target, which this package does not export.

## Credit

Evan Sinclair Smith directed the research. OpenAI Codex agents developed and
formalized the proof and reviewed it. Anthropic Claude ported it to Lean
4.35.0 and the module system and prepared this package. All review so far
is by AI agents. There is no external referee.
The earlier results used are listed in [formalization.yaml](formalization.yaml)
and [NOTICE](NOTICE). The statement is written as the last conjunct of G. Du's
registered `C10c.c10c_spencer_upper_bound`
([PALOMAR-2026-12-12-000035](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000035&version=1))
with a smaller constant.

## Port

The Lean 4.33.1 sources were converted mechanically. Each file gained the
`module` keyword, public imports and one exposed public section. Five
edits were needed for the newer Mathlib and Lean. Four replace the lemmas
`Finset.prod_le_prod` and `Finset.prod_le_one` by their new names
`Finset.prod_le_prod₀` and `Finset.prod_le_one₀`. One raises the elaboration
budget of an integer table in `Spencer/Global/BivarResidual.lean`.

## Reproduction

Use the pinned Lean 4.35.0 toolchain and manifest on Linux with bubblewrap.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution
bash scripts/verify-comparator.sh
```

The build takes about 13 CPU hours and its peak memory with 24 parallel
jobs was 186 GB. Most of this is the 305 `Scan` modules.
See [VERIFICATION.md](VERIFICATION.md) for the runs that have completed and
their limits. A local source check or direct compilation alone does not
establish a registry verification result.

## License

Copyright 2026 Evan Sinclair Smith. Original contributions are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [third-party licenses](licenses/README.md)
for upstream credit and terms.
