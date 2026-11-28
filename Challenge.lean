/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Challenge Surface: Complete Tree Extremality for the Random-Walk Hitting Time Index

For a finite connected undirected simple graph $G = (V, E)$, let $\mathbb{E}_u T_v$ denote the
expected number of steps for a simple random walk started at $u \in V$ to hit $v \in V$ for the
first time, uniquely determined by the first-step Markov harmonic system
$\mathbb{E}_v T_v = 0$ and $\deg_G(u)\,\mathbb{E}_u T_v = \deg_G(u) + \sum_{w \sim u} \mathbb{E}_w T_v$
($u \neq v$). Palacios (*MATCH Commun. Math. Comput. Chem.* **93**, 2025, 499–507) introduced the
**hitting time index**
$$HT(G) := \sum_{\{u, v\} \subseteq V} \max\bigl(\mathbb{E}_u T_v,\, \mathbb{E}_v T_u\bigr)
  = \frac{1}{2} \sum_{u \in V} \sum_{v \in V} \max\bigl(\mathbb{E}_u T_v,\, \mathbb{E}_v T_u\bigr),$$
and subsequent works (He, Mao, Furtula, and Zhang, *J. Math. Chem.* **64**, 2026; Orlić, Palacios,
and Petojević, *AppliedMath* **6**, 2026; Palacios and Petojević, *Mathematics* **14**, 2026;
Palacios, Tamura, Wiberg, and Petojević, `arXiv:2611.34295`, 2026) left open the characterization
of the extremal trees minimizing and maximizing $HT(T)$ over all $n$-vertex trees $T$.

This `Challenge` module states the five principal results proved unconditionally in `Solution.lean`
using only standard Mathlib graph definitions (`SimpleGraph.IsTree`, `SimpleGraph.starGraph`,
`SimpleGraph.pathGraph`, `SimpleGraph.dist`, and graph isomorphism `≃g`):
1. `existsUnique_isMarkovHittingTime_of_isTree`: existence and uniqueness of the first-step Markov
   expected hitting-time family on every finite tree.
2. `hittingTimeIndex_eq_wiener_add_transmissionGini`: exact decomposition
   $HT(T) = (|V| - 1)\,W(T) + G(\pi_T)$ into the Wiener index and the Gini mean difference of
   vertex transmissions.
3. `tree_hittingTimeIndex_extremality`: complete resolution of both open tree-extremality
   conjectures — for every finite tree $T$ on $n = |V|$ vertices and every $r \in \mathrm{Fin}\,n$,
   $HT(S_n) \le HT(T) \le HT(P_n)$, with $HT(T) = HT(S_n) \iff T \cong S_n$ and
   $HT(T) = HT(P_n) \iff T \cong P_n$.
4. `hittingTimeIndex_pathGraph_even` and `hittingTimeIndex_pathGraph_odd`: exact quartic closed-form
   polynomials for $HT(P_{2m})$ and $HT(P_{2m+1})$.
-/

@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeChallenge

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First-step Markov harmonic equations characterizing expected hitting times $H(u, v) = \mathbb{E}_u T_v$
of the simple random walk on $G$: $H(v, v) = 0$ for all $v$, and
$\deg_G(u)\,H(u, v) = \deg_G(u) + \sum_{w \in N_G(u)} H(w, v)$ for all $u \neq v$. -/
def IsMarkovHittingTime (H : V → V → ℝ) : Prop :=
  (∀ v : V, H v v = 0) ∧
  (∀ u v : V, u ≠ v →
    (G.degree u : ℝ) * H u v = (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v)

/-- Vertex transmission (status / distance sum) $\pi_G(u) = \sum_{x \in V} d_G(u, x)$. -/
noncomputable def transmission (u : V) : ℕ :=
  ∑ x : V, G.dist u x

/-- The Wiener index $W(G) = \sum_{\{u, v\} \subseteq V} d_G(u, v)$ summed over unordered distinct
vertex pairs. -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
    Sym2.lift ⟨fun u v => G.dist u v, fun _ _ => G.dist_comm⟩ s

/-- The unnormalized Gini mean difference of vertex transmissions,
$G(\pi_G) = \frac{1}{2} \sum_{u, v \in V} |\pi_G(u) - \pi_G(v)|
= \sum_{\{u, v\} \subseteq V} |\pi_G(u) - \pi_G(v)|$. -/
noncomputable def transmissionGini : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(transmission G u : ℝ) - (transmission G v : ℝ)|

/-- The expected hitting time $\mathbb{E}_u T_v$ on $G$, defined as the unique solution to
`IsMarkovHittingTime G` whenever one exists (and $0$ otherwise). -/
noncomputable def hittingTime : V → V → ℝ :=
  open Classical in
  if h : ∃ H : V → V → ℝ, IsMarkovHittingTime G H then Classical.choose h else fun _ _ => 0

/-- Palacios's random-walk hitting time index
$HT(G) = \frac{1}{2} \sum_{u, v \in V} \max(\mathbb{E}_u T_v, \mathbb{E}_v T_u)
= \sum_{\{u, v\} \subseteq V} \max(\mathbb{E}_u T_v, \mathbb{E}_v T_u)$. -/
noncomputable def hittingTimeIndex : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, max (hittingTime G u v) (hittingTime G v u)

/-- Canonical `DecidableRel` instance on `SimpleGraph.pathGraph n`. -/
instance instDecidableRelPathGraphAdj (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b => decidable_of_iff (a.val + 1 = b.val ∨ b.val + 1 = a.val) pathGraph_adj.symm

end Definitions

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **First-Principles Existence and Uniqueness**: every finite tree $T$ admits a unique real-valued
family $H : V \to V \to \mathbb{R}$ satisfying the first-step Markov hitting-time equations. -/
theorem existsUnique_isMarkovHittingTime_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃! H : V → V → ℝ, IsMarkovHittingTime T H := by
  sorry

/-- **Theorem 1 (Exact Wiener–Transmission Gini Decomposition)**: for every finite tree $T$ on
$n = |V|$ vertices, $HT(T) = (n - 1)\,W(T) + G(\pi_T)$. -/
theorem hittingTimeIndex_eq_wiener_add_transmissionGini {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    hittingTimeIndex T =
      ((Fintype.card V : ℝ) - 1) * (wienerIndex T : ℝ) + transmissionGini T := by
  sorry

/-- **Theorems 2 & 3 (Resolution of Both Open Tree-Extremality Conjectures)**: for every finite tree
$T$ on $n = |V|$ vertices and every center index $r \in \mathrm{Fin}\,n$,
$$HT(S_n) \le HT(T) \le HT(P_n),$$
with left equality if and only if $T \cong S_n$ (`starGraph r`) and right equality if and only if
$T \cong P_n$ (`pathGraph n`). -/
theorem tree_hittingTimeIndex_extremality {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin (Fintype.card V)) :
    (hittingTimeIndex (starGraph r) ≤ hittingTimeIndex T ∧
      (hittingTimeIndex T = hittingTimeIndex (starGraph r) ↔ Nonempty (T ≃g starGraph r))) ∧
    (hittingTimeIndex T ≤ hittingTimeIndex (pathGraph (Fintype.card V)) ∧
      (hittingTimeIndex T = hittingTimeIndex (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V)))) := by
  sorry

/-- **Corollary (Quartic Closed Form on Even Paths)**: for every $m \in \mathbb{N}$ ($n = 2m$),
$HT(P_{2m}) = \frac{n(5n^3 - 4n^2 - 8n + 4)}{24}$. -/
theorem hittingTimeIndex_pathGraph_even (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m)) =
      (2 * (m : ℝ)) * (5 * (2 * (m : ℝ)) ^ 3 - 4 * (2 * (m : ℝ)) ^ 2 -
        8 * (2 * (m : ℝ)) + 4) / 24 := by
  sorry

/-- **Corollary (Quartic Closed Form on Odd Paths)**: for every $m \in \mathbb{N}$ ($n = 2m + 1$),
$HT(P_{2m+1}) = \frac{(n^2 - 1)(5n^2 - 4n - 3)}{24}$. -/
theorem hittingTimeIndex_pathGraph_odd (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m + 1)) =
      ((2 * (m : ℝ) + 1) ^ 2 - 1) *
        (5 * (2 * (m : ℝ) + 1) ^ 2 - 4 * (2 * (m : ℝ) + 1) - 3) / 24 := by
  sorry

end MainTheorems

end HittingTimeChallenge
