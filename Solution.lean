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
public import HittingTimeIndex

/-!
# Verified Solution for `Challenge.lean`

Supplies machine-checked proofs for all five headline theorems in `Challenge.lean` from the
substantive development in `HittingTimeIndex`, using only standard Lean axioms
`[propext, Quot.sound, Classical.choice]`.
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

section Bridge

private lemma isMarkovHittingTime_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : V → V → ℝ) :
    IsMarkovHittingTime G H ↔ HittingTimeIndex.IsMarkovHittingTime G H :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.diag, h.step⟩⟩

private lemma hittingTime_eq_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (i₁ i₂ : DecidableRel T.Adj) (hT : T.IsTree) :
    @hittingTime V _ T i₁ = @HittingTimeIndex.hittingTime V _ T i₂ := by
  have hsub : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hsub
  let _ : DecidableRel T.Adj := i₁
  obtain ⟨H₀, hH₀, huniq⟩ := HittingTimeIndex.existsUnique_isMarkovHittingTime_of_isTree hT
  have hex₁ : ∃ H : V → V → ℝ, IsMarkovHittingTime T H :=
    ⟨H₀, (isMarkovHittingTime_iff T H₀).mpr hH₀⟩
  have hex₂ : ∃ H : V → V → ℝ, HittingTimeIndex.IsMarkovHittingTime T H := ⟨H₀, hH₀⟩
  have h₁ : hittingTime T = Classical.choose hex₁ := by simp [hittingTime, hex₁]
  have h₂ : HittingTimeIndex.hittingTime T = Classical.choose hex₂ := by
    simp [HittingTimeIndex.hittingTime, hex₂]
  rw [h₁, h₂]
  have hc₁ : HittingTimeIndex.IsMarkovHittingTime T (Classical.choose hex₁) :=
    (isMarkovHittingTime_iff T _).mp (Classical.choose_spec hex₁)
  have hc₂ : HittingTimeIndex.IsMarkovHittingTime T (Classical.choose hex₂) :=
    Classical.choose_spec hex₂
  exact (huniq _ hc₁).trans (huniq _ hc₂).symm

private lemma hittingTimeIndex_eq_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (i₁ i₂ : DecidableRel T.Adj) (hT : T.IsTree) :
    @hittingTimeIndex V _ T i₁ = @HittingTimeIndex.hittingTimeIndex V _ T i₂ := by
  unfold hittingTimeIndex HittingTimeIndex.hittingTimeIndex
  rw [hittingTime_eq_of_isTree i₁ i₂ hT]

end Bridge

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem existsUnique_isMarkovHittingTime_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃! H : V → V → ℝ, IsMarkovHittingTime T H := by
  simp_rw [isMarkovHittingTime_iff]
  exact HittingTimeIndex.existsUnique_isMarkovHittingTime_of_isTree hT

theorem hittingTimeIndex_eq_wiener_add_transmissionGini {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    hittingTimeIndex T =
      ((Fintype.card V : ℝ) - 1) * (wienerIndex T : ℝ) + transmissionGini T := by
  rw [hittingTimeIndex_eq_of_isTree _ _ hT]
  exact HittingTimeIndex.hittingTimeIndex_eq_wiener_add_transmissionGini hT

theorem tree_hittingTimeIndex_extremality {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin (Fintype.card V)) :
    (hittingTimeIndex (starGraph r) ≤ hittingTimeIndex T ∧
      (hittingTimeIndex T = hittingTimeIndex (starGraph r) ↔ Nonempty (T ≃g starGraph r))) ∧
    (hittingTimeIndex T ≤ hittingTimeIndex (pathGraph (Fintype.card V)) ∧
      (hittingTimeIndex T = hittingTimeIndex (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V)))) := by
  have h1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ r))
  rw [hittingTimeIndex_eq_of_isTree _ _ hT,
      hittingTimeIndex_eq_of_isTree _ _ (isTree_starGraph r),
      hittingTimeIndex_eq_of_isTree _ _ (HittingTimeIndex.isTree_pathGraph h1)]
  exact HittingTimeIndex.tree_hittingTimeIndex_extremality hT r

theorem hittingTimeIndex_pathGraph_even (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m)) =
      (2 * (m : ℝ)) * (5 * (2 * (m : ℝ)) ^ 3 - 4 * (2 * (m : ℝ)) ^ 2 -
        8 * (2 * (m : ℝ)) + 4) / 24 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hittingTimeIndex]
  · have h1 : 1 ≤ 2 * m := by omega
    rw [hittingTimeIndex_eq_of_isTree _ _ (HittingTimeIndex.isTree_pathGraph h1)]
    exact HittingTimeIndex.hittingTimeIndex_pathGraph_even m

theorem hittingTimeIndex_pathGraph_odd (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m + 1)) =
      ((2 * (m : ℝ) + 1) ^ 2 - 1) *
        (5 * (2 * (m : ℝ) + 1) ^ 2 - 4 * (2 * (m : ℝ) + 1) - 3) / 24 := by
  have h1 : 1 ≤ 2 * m + 1 := by omega
  rw [hittingTimeIndex_eq_of_isTree _ _ (HittingTimeIndex.isTree_pathGraph h1)]
  exact HittingTimeIndex.hittingTimeIndex_pathGraph_odd m

end MainTheorems

end HittingTimeChallenge
