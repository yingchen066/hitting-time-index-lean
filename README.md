# Exact Wiener–Transmission Decomposition and Complete Tree Extremality for the Random-Walk Hitting Time Index (Lean 4 Formalization)

**Author:** Ying Chen (Independent Researcher, Wuhan, Hubei, China; `yingchen066@gmail.com`; ORCID `0009-0006-1483-7524`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib4  
**Axiom Audit:** `0 sorry`, `0` custom axioms, `0 native_decide` (`{propext, Classical.choice, Quot.sound}` only)  
**Repository:** https://github.com/yingchen066/hitting-time-index-lean  
**Palomar Registry:** [PALOMAR-2026-11-29-000007](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000007)  
**Zenodo Archive DOI:** [10.5281/zenodo.24574394](https://doi.org/10.5281/zenodo.24574394)

## Overview

This standalone Lean 4 + Mathlib repository provides a complete, unconditional, machine-checked resolution of the open **Path-Maximizer Conjecture** on trees (together with self-contained first-principles formal proofs of the tree Wiener–Transmission Gini decomposition, star minimization, and exact path closed forms) for the random-walk hitting time index

$$HT(G) = \sum_{\{u, v\} \subset V(G)} \max\bigl(\mathbb{E}_u T_v,\, \mathbb{E}_v T_u\bigr)$$

introduced by Palacios (*MATCH Commun. Math. Comput. Chem.* **93**, 2025, 499–507) and studied in He, Mao, Furtula, and Zhang (*J. Math. Chem.* **64**, 2026, Art. 7), Orlić, Palacios, and Petojević (*AppliedMath* **6**(6), 2026, 93), Palacios and Petojević (*Mathematics* **14**(14), 2026, 2525), Tamura, Palacios, and Petojević (`arXiv:2610.05663`, Oct 2026 — priority for the Kirchhoff–asymmetry decomposition, star minimization on trees, and path closed forms), and Palacios, Tamura, Wiberg, and Petojević (`arXiv:2611.34295`, Nov 2026).

### Main Formalized Results

| Paper Result | Lean 4 Declaration | File |
|---|---|---|
| First-step Markov hitting-time uniqueness | `HittingTimeIndex.IsMarkovHittingTime.unique` | `HittingTimeIndex/Basic.lean` |
| Exact tree hitting-time formula $\mathbb{E}_u T_v = (n - 1) d_T(u,v) + \pi_T(v) - \pi_T(u)$ | `HittingTimeIndex.hittingTime_tree_eq` | `HittingTimeIndex/Basic.lean` |
| **Theorem 1** (Wiener–Transmission Gini Decomposition $HT(T) = (n-1)W(T) + G(\pi_T)$) | `HittingTimeIndex.hittingTimeIndex_eq_wiener_add_transmissionGini` | `HittingTimeIndex/Basic.lean` |
| Closed form $HT(S_n) = (n-1)(n^2 - n - 1)$ | `HittingTimeIndex.hittingTimeIndex_starGraph` | `HittingTimeIndex/StarMin.lean` |
| **Theorem 2** (Star-Minimizer Theorem: $HT(S_n) \le HT(T)$ with equality iff $T \cong S_n$) | `HittingTimeIndex.hittingTimeIndex_ge_star`, `HittingTimeIndex.hittingTimeIndex_eq_star_iff` | `HittingTimeIndex/StarMin.lean` |
| Universal piecewise-linear merge bound $f(z) \ge -pq\lvert r - p - q - 2\rvert$ | `HittingTimeIndex.mergeDiscrepancy_ge_neg_universal` | `HittingTimeIndex/MergeAlgebra.lean` |
| Strict merge positivity $\Delta HT > 0$ across all centroid regimes | `HittingTimeIndex.totalMergeDeltaHT_pos` | `HittingTimeIndex/MergeAlgebra.lean` |
| Tree surgical pendant-path merge & exact $\Delta HT$ identity | `HittingTimeIndex.PendantPair.isTree_merged`, `HittingTimeIndex.PendantPair.hittingTimeIndex_merged_sub` | `HittingTimeIndex/PendantMerge.lean` |
| **Theorem 3** (Path-Maximizer Conjecture: $HT(T) \le HT(P_n)$ with equality iff $T \cong P_n$) | `HittingTimeIndex.hittingTimeIndex_le_path`, `HittingTimeIndex.hittingTimeIndex_eq_path_iff` | `HittingTimeIndex/PathMax.lean` |
| Combined Tree Extremality Theorem | `HittingTimeIndex.tree_hittingTimeIndex_extremality` | `HittingTimeIndex/PathMax.lean` |
| Endpoint-peeling recurrence & exact quartic closed forms for $W(P_n)$, $G(\pi_{P_n})$, and $HT(P_n)$ | `HittingTimeIndex.six_mul_wienerIndex_pathGraph`, `HittingTimeIndex.transmissionGini_pathGraph_add_two`, `HittingTimeIndex.hittingTimeIndex_pathGraph_even`, `HittingTimeIndex.hittingTimeIndex_pathGraph_odd` | `HittingTimeIndex/PathClosedForm.lean` |

## Building and Auditing

```bash
lake build
lake env lean HittingTimeIndex/AxiomAudit.lean
```

Every theorem prints:
```text
'HittingTimeIndex.tree_hittingTimeIndex_extremality' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## Palomar Formalization Registry

Verified and archived on the Palomar Registry at <https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000007> (packaged with `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`).
