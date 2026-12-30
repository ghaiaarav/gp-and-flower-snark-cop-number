# Generalized Petersen graphs with cop number two, and the cop number of the flower snarks

Companion Lean 4 formalisation and computational verification scripts for the paper:

> Aarav Ghai, *Generalized Petersen graphs with cop number two, and the cop number of the flower snarks* (`arXiv:2611.18787`, v2).

## Contents

- `lean/` — Lean 4 (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` / commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) formal verification of:
  - `GPet.GP_three_le` and `GPet.GP_copNumber_ge`: for all `k >= 2`, `2k < n`, and `(n, k) ∉ {(6,2), (8,2), (9,3), (12,3)}`, every winning team on `GP(n, k)` has at least 3 cops, hence `copNumber (GP n k) >= 3`. Includes the uniform safe-set proofs for `GP(3k, k)` (`k >= 5`) and `GP(4k, k)` (`k >= 4`), the Aigner–Fromme girth ≥ 5 case, and kernel evaluation (`decide +kernel`, no `native_decide`) of the `GP(12, 4)` certificate.
  - `Flower.copNumber_J`: for all `n >= 5`, `copNumber (J n) = 3` (ordinary cop number; the lazy-cop bound is not formalised in Lean).
  - The matching upper bounds `c = 2` for `GP(n,1)` and the four exceptional graphs are cited from Ball et al. (2017) and are not formalised in Lean.
- `code/` — Independent Python verification scripts and reference logs:
  - `jn_verify.py`, `snark_capture.py`, `snark_verify.py`: independent exact solvers for flower snarks (`n <= 41`, Table 1) and `GP(n,k)` 3-cop checks (`k <= 20`).
  - `lazy_cops.py`, `structural_checks.py`: lazy cop numbers for `J_3, J_5, J_7, J_9`, girths, and `c(J_3) = 2`.
  - `strategies/uniform_barricade.py`, `strategy_checker.py`, `strategy_search_barricade_indep.py`: two independent checkers verifying the rolling-wall strategy (starting with all three cops at `a_0`) and exact worst-case capture time `4n - 4` (`3 <= n <= 10` and odd `n <= 151` / `101`).
  - `gp_cops.py`, `gp_verify.py`: independent solvers checking `GP(3k,k)` and `GP(4k,k)` for `k <= 40` (up to 320 vertices) and the four `c = 2` exceptions.
  - `gp_robber_explore.py`, `gp_robber_g12_4.py`, `gp_robber_invariant.py`, `gp_robber_replay.py`: verification of the safe sets `S` and `S_12`, replay of the robber's reply rule (`k <= 30`), and the `GP(12, 4)` certificate (all 300 cop placements × 24 robber vertices).

## Reproducing the Lean 4 proof

Requires [elan](https://github.com/leanprover/elan) (the toolchain file selects `leanprover/lean4:v4.35.0`).

```sh
cd lean
lake build
lake env lean CheckAxioms.lean
lake env lean CheckAxiomsGP.lean
```

Expected axiom output:

```text
'Flower.copNumber_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPet.GP_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPet.GP_copNumber_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no `sorry`, `admit`, custom axioms, or `native_decide` declarations.

## Reproducing the Python checks

Requires Python 3 with `numpy` (and `networkx` for `cops_fast.py`, `gp_cops.py`, `lazy_cops.py`, and isomorphism checks in `snark_verify.py`). Example runs from the repository root:

```sh
python code/strategy_search_barricade_indep.py 3 4 5 6 7 8 9 10 11 13 15 17 19 21 23 25 27 29 31 33 35 37 39 41 43 45 47 49 51 53 55 57 59 61 75 101 151
python code/strategy_checker.py code/strategies/uniform_barricade.py 3 4 5 6 7 9 11 13 15 17 19 21 23 25 31 41 51 75 101
python code/gp_robber_g12_4.py
python code/gp_verify.py 40
python code/jn_verify.py jn 41
```

Reference outputs from the verified runs are stored in the accompanying `*.log` files.
