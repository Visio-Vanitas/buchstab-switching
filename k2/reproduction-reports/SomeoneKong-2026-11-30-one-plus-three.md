# Build report: finite `1 + 3` certificate and the pure-GRH all-even `1 + 3` assembly

- Reporter: GitHub user `SomeoneKong`
- Date: 2026-11-30
- Base commit of this repository: `ea6997f5cf977e0df64c56f74587603fff5afe68` (`k2/`; `k2/lakefile.toml` and
  `BuchstabSwitchingK2/AllEvenOnePlusTwo.lean` are unchanged on `main` at `9ec62da`)
- Toolchain: Lean 4.36.0 (commit `611c117bfaf7`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Machine: Linux 7.0 x86_64, AMD EPYC 9T24, 32 vCPU, 123 GiB RAM

## What was built

A from-scratch build of `k2/` at the base commit (`lake exe cache get`, `lake build Challenge BuchstabSwitchingK2`),
followed by the files of this pull request:

| Step | Command | Result | Wall time | Peak RSS of one process |
| :--- | :--- | :--- | ---: | ---: |
| Finite certificate | `lake build FiniteG3.Main` | success (1,773 modules) | about 38 min with 10 Lean workers | 16.9 GiB |
| Assembly | `lake build BuchstabSwitchingK2.AllEvenOnePlusThree` | success | under 1 min | — |
| Axioms | `lake env lean AxiomsCheckOnePlusThree.lean` | see below | seconds | — |
| Kernel replay | `lake env leanchecker BuchstabSwitchingK2.AllEvenOnePlusThree FiniteG3.Main` | exit 0 | seconds | — |

The twelve files `FiniteG3/Row29/P00.lean` … `P11.lean` (and the corresponding sieve slices of the other rows to a
lesser degree) are the memory-heavy ones: each needs about 16 GiB. With a 100 GiB memory limit and 10 workers two of
them were killed by the limit in the first pass and compiled on the second pass; with at most 4 workers on these
files, or 6 GiB reserved per worker elsewhere, the build goes through in one pass. `MALLOC_ARENA_MAX=1` was set.
`leanchecker` replays the declarations of the two named modules only, not their whole import closure.

## Axioms

```
'FiniteG3.finiteGoldbachThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.finite_one_plus_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.all_even_one_plus_three_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `native_decide`, `sorry`, `axiom`, `unsafe`, `implemented_by` or `extern` occurs in the added files. The
certificate uses `decide` only through the kernel (`decide +kernel` and plain `decide`).

## Statements

```lean
theorem FiniteG3.finiteGoldbachThree :
    ∀ n : ℕ, 4 ≤ n → Even n → n ≤ 25910617308802087430 →
      ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 3

theorem BuchstabSwitchingK2.all_even_one_plus_three_pure_grh
    (hGRH : External.DirichletLNonvanishingRightOfHalf) :
    AllEvenPrimePlusAlmostPrime 3
```

`FiniteG3` imports only Mathlib. The assembly imports `BuchstabSwitchingK2.AllEvenOnePlusTwo` and `FiniteG3.Main`
and does not use `External.SmallEvenPremise`.

## A further check, not part of this pull request

In the same build tree the hypothesis `External.DirichletLNonvanishingRightOfHalf` was discharged with
`LFunction_ne_zero_of_half_lt_re` from the Lean proof of GRH for Dirichlet `L`-functions (Alpöge, with Claude;
the Lean 4.36 adaptation of `lsernau/grh-lean`, about 800 modules, built in about 37 minutes). The resulting
hypothesis-free statements `AllEvenPrimePlusAlmostPrime 3` and `AllEvenPrimePlusAlmostPrime 4` also depend only on
`propext`, `Classical.choice` and `Quot.sound`. That GRH proof is a third-party development that has not been
peer reviewed; it is mentioned here as a consistency check of the interface and is not included in this pull request.
