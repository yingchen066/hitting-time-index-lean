/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# Random-Walk Hitting Time Index and Exact Wiener–Transmission Gini Decomposition

This file formalizes the first-step Markov harmonic equations for expected hitting times `E_u T_v`
of simple random walks on finite undirected graphs, proves existence and uniqueness of the hitting
time family on all finite trees from first principles (without any external probability axioms),
establishes the exact closed-form formula

`E_u T_v = (|V| - 1) * d_T(u, v) + π_T(v) - π_T(u)`

where `π_T(u) = ∑ x, d_T(u, x)` is vertex transmission, and derives **Theorem 1**: for every finite
tree `T`, Palacios's hitting time index `HT(T) = ∑_{u < v} max(E_u T_v, E_v T_u)` decomposes
identically as

`HT(T) = (|V| - 1) * W(T) + G(π_T)`,

where `W(T)` is the Wiener index and `G(π_T) = ∑_{u < v} |π_T(u) - π_T(v)|` is the unnormalized
Gini mean difference of vertex transmissions.
-/


@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeIndex

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First-step Markov harmonic characterization of expected hitting times `H u v = E_u T_v` for the
simple random walk on `G`: `E_v T_v = 0`, and for `u ≠ v`,
`deg(u) * E_u T_v = deg(u) + ∑_{w ~ u} E_w T_v`. -/
structure IsMarkovHittingTime (H : V → V → ℝ) : Prop where
  diag : ∀ v : V, H v v = 0
  step : ∀ u v : V, u ≠ v →
    (G.degree u : ℝ) * H u v = (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v

omit [DecidableEq V] in
/-- On any connected graph, `IsMarkovHittingTime` is equivalent to the normalized transition-matrix
equation `E_u T_v = 1 + (1 / deg(u)) * ∑_{w ~ u} E_w T_v` for all `u ≠ v`. -/
theorem IsMarkovHittingTime.eq_one_add_inv_degree_mul_sum {H : V → V → ℝ}
    (hH : IsMarkovHittingTime G H) (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    H u v = 1 + (G.degree u : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset u, H w v := by
  obtain ⟨p⟩ := hconn u v
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne huv
  have hadj : G.Adj u p.snd := p.adj_snd hnotnil
  have hdeg_pos : 0 < G.degree u :=
    Finset.card_pos.mpr ⟨p.snd, (G.mem_neighborFinset u p.snd).mpr hadj⟩
  have hdeg_ne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hstep := hH.step u v huv
  calc
    H u v = (G.degree u : ℝ)⁻¹ * ((G.degree u : ℝ) * H u v) := by
      rw [← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul]
    _ = (G.degree u : ℝ)⁻¹ * ((G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, H w v) := by
      rw [hstep]
    _ = 1 + (G.degree u : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset u, H w v := by
      rw [mul_add, inv_mul_cancel₀ hdeg_ne]

/-- The transmission (distance sum / status) `π_G(u) = ∑_{x ∈ V} d_G(u, x)` of vertex `u`. -/
noncomputable def transmission (u : V) : ℕ :=
  ∑ x : V, G.dist u x

/-- Twice the Wiener index `2 W(G) = ∑_{u, v ∈ V} d_G(u, v)`. -/
noncomputable def twiceWiener (G : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, G.dist u v

/-- The Wiener index `W(G) = ∑_{{u, v}} d_G(u, v)` as a natural number. -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
    Sym2.lift ⟨fun u v => G.dist u v, fun _ _ => G.dist_comm⟩ s

/-- The Transmission Gini index `G(π_G) = (1 / 2) ∑_{u, v} |π_G(u) - π_G(v)|`. -/
noncomputable def transmissionGini : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, |(transmission G u : ℝ) - (transmission G v : ℝ)|

/-- The expected hitting time `E_u T_v` on `G`, chosen canonically from `IsMarkovHittingTime` when
a solution exists (which is unique on every connected graph). -/
noncomputable def hittingTime : V → V → ℝ :=
  open Classical in
  if h : ∃ H : V → V → ℝ, IsMarkovHittingTime G H then Classical.choose h else fun _ _ => 0

/-- Palacios's hitting time index `HT(G) = (1 / 2) ∑_{u, v} max(E_u T_v, E_v T_u)
= ∑_{{u, v}} max(E_u T_v, E_v T_u)`. -/
noncomputable def hittingTimeIndex : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, max (hittingTime G u v) (hittingTime G v u)

end Definitions

section UniquenessAndSym2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma IsMarkovHittingTime.sub_nonpos_of_connected {H₁ H₂ : V → V → ℝ}
    (hconn : G.Connected) (h₁ : IsMarkovHittingTime G H₁) (h₂ : IsMarkovHittingTime G H₂)
    (v : V) : ∀ u : V, H₁ u v - H₂ u v ≤ 0 := by
  let δ : V → ℝ := fun u => H₁ u v - H₂ u v
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ δ huniv
  have hmax_nonpos : δ u₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hstep_eq : ∀ x : V, δ x = δ u₀ → ∀ w ∈ G.neighborFinset x, δ w = δ u₀ := by
      intro x hx w hw
      have hxv : x ≠ v := by
        intro hEq
        subst hEq
        have hzero : δ x = 0 := by simp [δ, h₁.diag, h₂.diag]
        linarith
      have hdiff : (G.degree x : ℝ) * δ x = ∑ z ∈ G.neighborFinset x, δ z := by
        have s1 := h₁.step x v hxv
        have s2 := h₂.step x v hxv
        calc
          (G.degree x : ℝ) * (H₁ x v - H₂ x v)
              = (G.degree x : ℝ) * H₁ x v - (G.degree x : ℝ) * H₂ x v := mul_sub _ _ _
          _ = ((G.degree x : ℝ) + ∑ z ∈ G.neighborFinset x, H₁ z v) -
                ((G.degree x : ℝ) + ∑ z ∈ G.neighborFinset x, H₂ z v) := by rw [s1, s2]
          _ = ∑ z ∈ G.neighborFinset x, H₁ z v - ∑ z ∈ G.neighborFinset x, H₂ z v := by ring
          _ = ∑ z ∈ G.neighborFinset x, δ z := (Finset.sum_sub_distrib _ _).symm
      have hsum_zero : ∑ z ∈ G.neighborFinset x, (δ u₀ - δ z) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((G.neighborFinset x).card : ℝ) = (G.degree x : ℝ) := rfl
        rw [hcard, ← hx, hdiff, sub_self]
      have hnonneg : ∀ z ∈ G.neighborFinset x, 0 ≤ δ u₀ - δ z := by
        intro z _
        linarith [hu₀ z (Finset.mem_univ z)]
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero w hw
      linarith
    have hwalk : ∀ {a b : V} (p : G.Walk a b), δ a = δ u₀ → δ b = δ u₀ := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a c b hadj q ih =>
        intro ha
        exact ih (hstep_eq a ha c ((G.mem_neighborFinset a c).mpr hadj))
    obtain ⟨p⟩ := hconn u₀ v
    have hv_eq : δ v = δ u₀ := hwalk p rfl
    have hv_zero : δ v = 0 := by simp [δ, h₁.diag, h₂.diag]
    linarith
  intro u
  exact (hu₀ u (Finset.mem_univ u)).trans hmax_nonpos

omit [DecidableEq V] in
/-- **Maximum-Principle Uniqueness**: On any finite connected graph, the Markov hitting-time
equations admit at most one solution. -/
theorem IsMarkovHittingTime.unique {H₁ H₂ : V → V → ℝ}
    (hconn : G.Connected) (h₁ : IsMarkovHittingTime G H₁) (h₂ : IsMarkovHittingTime G H₂) :
    H₁ = H₂ := by
  ext u v
  have hle1 := h₁.sub_nonpos_of_connected hconn h₂ v u
  have hle2 := h₂.sub_nonpos_of_connected hconn h₁ v u
  linarith

omit [DecidableEq V] in
/-- Whenever `H` satisfies `IsMarkovHittingTime G H` on a connected graph `G`, `hittingTime G = H`. -/
theorem hittingTime_eq_of_isMarkovHittingTime {H : V → V → ℝ}
    (hconn : G.Connected) (hH : IsMarkovHittingTime G H) :
    hittingTime G = H := by
  classical
  have hex : ∃ H' : V → V → ℝ, IsMarkovHittingTime G H' := ⟨H, hH⟩
  have hchoose : hittingTime G = Classical.choose hex := by simp [hittingTime, hex]
  rw [hchoose]
  exact (Classical.choose_spec hex).unique hconn hH

/-- Symmetric off-diagonal double sums over `V × V` equal twice the sum over unordered pairs
`{u, v} ∈ Sym2 V` with `u ≠ v`, whenever the diagonal vanishes. -/
theorem sum_sym2_offDiag_eq_half_double_sum {f : V → V → ℝ}
    (hcomm : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
        Sym2.lift ⟨f, hcomm⟩ s =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v := by
  let off : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  have hdouble : ∑ u : V, ∑ v : V, f u v = ∑ p ∈ off, f p.1 p.2 := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p _ hpnot
    have heq : p.1 = p.2 := by
      have hp' : ¬p.1 ≠ p.2 := by
        intro hne
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
      push Not at hp'
      exact hp'
    rw [heq, hdiag]
  rw [hdouble]
  let S : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag)
  have hmap : ∀ p ∈ off, s(p.1, p.2) ∈ S := by
    intro p hp
    simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [S, Sym2.mk_isDiag_iff, hp]
  have hfiber : ∑ p ∈ off, f p.1 p.2 =
      ∑ s ∈ S, ∑ p ∈ off.filter (fun p => s(p.1, p.2) = s), f p.1 p.2 :=
    (Finset.sum_fiberwise_of_maps_to hmap _).symm
  have hpair : ∀ s ∈ S,
      ∑ p ∈ off.filter (fun p => s(p.1, p.2) = s), f p.1 p.2 = 2 * Sym2.lift ⟨f, hcomm⟩ s := by
    intro s hs
    rcases s with ⟨u, v⟩
    have huv : u ≠ v := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hs
      exact hs
    have hset : off.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [off, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair]
    · simp only [Sym2.lift_mk]
      rw [hcomm v u]
      ring
    · intro heq
      exact huv (Prod.mk.inj heq).1
  rw [hfiber, Finset.sum_congr rfl hpair, ← Finset.mul_sum]
  ring

/-- `hittingTimeIndex G` equals the unordered-pair sum `∑_{{u, v}, u ≠ v} max(E_u T_v, E_v T_u)`
provided `E_v T_v = 0` for all `v` (which holds whenever `IsMarkovHittingTime` is solvable). -/
theorem hittingTimeIndex_eq_sum_sym2 (hdiag : ∀ v : V, hittingTime G v v = 0) :
    hittingTimeIndex G =
      ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s => ¬s.IsDiag),
        Sym2.lift ⟨fun u v => max (hittingTime G u v) (hittingTime G v u),
          fun _ _ => max_comm _ _⟩ s := by
  symm
  exact sum_sym2_offDiag_eq_half_double_sum
    (fun _ _ => max_comm _ _)
    (fun v => by simp [hdiag v])

/-- Real-valued Wiener index identity: `(wienerIndex G : ℝ) = (1 / 2) ∑ u, ∑ v, d_G(u, v)`. -/
theorem wienerIndex_cast_eq_half_sum (G : SimpleGraph V) :
    (wienerIndex G : ℝ) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
  unfold wienerIndex
  rw [Nat.cast_sum]
  have hcommR : ∀ a b : V, (G.dist a b : ℝ) = (G.dist b a : ℝ) :=
    fun a b => congrArg Nat.cast (G.dist_comm (u := a) (v := b))
  have hlift : ∀ s : Sym2 V,
      ((Sym2.lift ⟨fun u v => G.dist u v, fun _ _ => G.dist_comm⟩ s : ℕ) : ℝ) =
        Sym2.lift ⟨fun u v => (G.dist u v : ℝ), hcommR⟩ s := by
    intro s
    rcases s with ⟨u, v⟩
    rfl
  simp_rw [hlift]
  exact sum_sym2_offDiag_eq_half_double_sum hcommR (fun v => by simp)

/-- Natural-number identity `2 * wienerIndex G = ∑ u, ∑ v, G.dist u v`. -/
theorem two_mul_wienerIndex_eq_sum (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u : V, ∑ v : V, G.dist u v := by
  have hR : ((2 * wienerIndex G : ℕ) : ℝ) = ((∑ u : V, ∑ v : V, G.dist u v : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, wienerIndex_cast_eq_half_sum]
    ring
  exact Nat.cast_injective hR

end UniquenessAndSym2

/-- On a tree, the distance between two vertices equals the length of any simple path between them. -/
theorem dist_eq_length_of_isPath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    T.dist x y = p.length := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist x y
  rw [← hlen, (hT.existsUnique_path x y).unique hq hp]

section TreeDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- **Unique First-Step Lemma on Trees**: For any `u ≠ v` in a tree `T`, there is a unique neighbor
`w₀` of `u` satisfying `d_T(w₀, v) + 1 = d_T(u, v)`, and every other neighbor `w ≠ w₀` of `u`
satisfies `d_T(w, v) = d_T(u, v) + 1`. -/
theorem exists_neighbor_dist_sub_one_and_others_add_one (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    ∃ w₀ ∈ T.neighborFinset u,
      T.dist w₀ v + 1 = T.dist u v ∧
      ∀ w ∈ T.neighborFinset u, w ≠ w₀ → T.dist w v = T.dist u v + 1 := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne huv
  let w₀ := p.snd
  have hadj₀ : T.Adj u w₀ := p.adj_snd hnotnil
  have hw₀_mem : w₀ ∈ T.neighborFinset u := (T.mem_neighborFinset u w₀).mpr hadj₀
  have hw₀_dist : T.dist w₀ v + 1 = T.dist u v := by
    have htail_dist : T.dist w₀ v = p.tail.length := dist_eq_length_of_isPath hT hp.tail
    rw [htail_dist, p.length_tail_add_one hnotnil, hlen]
  refine ⟨w₀, hw₀_mem, hw₀_dist, ?_⟩
  intro w hw hw_ne
  have hadj : T.Adj u w := (T.mem_neighborFinset u w).mp hw
  have hstep := hT.dist_eq_dist_add_one_of_adj v hadj
  rw [T.dist_comm (u := v) (v := u), T.dist_comm (u := v) (v := w)] at hstep
  rcases hstep with hsub | hadd
  · exfalso
    obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist w v
    have hu_not_mem : u ∉ q.support := by
      intro hu_mem
      have happ := Walk.take_spec q hu_mem
      have hlen_app := congrArg Walk.length happ
      rw [Walk.length_append] at hlen_app
      have hle : T.dist u v ≤ (q.dropUntil u hu_mem).length := T.dist_le _
      omega
    have hcons_path : (Walk.cons hadj q).IsPath := (Walk.cons_isPath_iff hadj q).mpr ⟨hq, hu_not_mem⟩
    have heq : Walk.cons hadj q = p := (hT.existsUnique_path u v).unique hcons_path hp
    have hsnd : w = w₀ := by simpa [w₀] using congrArg Walk.snd heq
    exact hw_ne hsnd
  · exact hadd

/-- Neighbor distance-difference sum on a tree: for `u ≠ x`,
`∑_{w ~ u} (d_T(w, x) - d_T(u, x)) = deg(u) - 2`. -/
theorem sum_neighbor_dist_sub_of_ne (hT : T.IsTree) {u x : V} (hux : u ≠ x) :
    ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) =
      (T.degree u : ℝ) - 2 := by
  obtain ⟨w₀, hw₀_mem, hw₀_dist, hothers⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hux
  rw [← Finset.add_sum_erase _ _ hw₀_mem]
  have hw₀_val : (T.dist w₀ x : ℝ) - (T.dist u x : ℝ) = -1 := by
    have hcast : (T.dist w₀ x : ℝ) + 1 = (T.dist u x : ℝ) := by exact_mod_cast hw₀_dist
    linarith
  have hrest : ∀ w ∈ (T.neighborFinset u).erase w₀,
      (T.dist w x : ℝ) - (T.dist u x : ℝ) = 1 := by
    intro w hw
    have hw_ne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    have hw_mem : w ∈ T.neighborFinset u := (Finset.mem_erase.mp hw).2
    have hcast : (T.dist w x : ℝ) = (T.dist u x : ℝ) + 1 := by
      exact_mod_cast hothers w hw_mem hw_ne
    linarith
  rw [hw₀_val, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdeg_pos : 1 ≤ T.degree u := Finset.one_le_card.mpr ⟨w₀, hw₀_mem⟩
  have hcard_erase : (((T.neighborFinset u).erase w₀).card : ℝ) = (T.degree u : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hw₀_mem]
    change ((T.degree u - 1 : ℕ) : ℝ) = (T.degree u : ℝ) - 1
    rw [Nat.cast_sub hdeg_pos, Nat.cast_one]
  rw [hcard_erase]
  ring

/-- Closed-form hitting time formula on a tree:
`E_u T_v = (|V| - 1) * d_T(u, v) + π_T(v) - π_T(u)`. -/
noncomputable def treeHittingFormula (T : SimpleGraph V) (u v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T v : ℝ) - (transmission T u : ℝ)

/-- `treeHittingFormula T` satisfies the first-step Markov harmonic equations on every finite tree. -/
theorem isMarkovHittingTime_treeHittingFormula (hT : T.IsTree) :
    IsMarkovHittingTime T (treeHittingFormula T) where
  diag v := by simp [treeHittingFormula]
  step u v huv := by
    suffices hdiff : ∑ w ∈ T.neighborFinset u, (treeHittingFormula T w v - treeHittingFormula T u v) =
        -(T.degree u : ℝ) by
      have hsum : ∑ w ∈ T.neighborFinset u, treeHittingFormula T w v -
          (T.degree u : ℝ) * treeHittingFormula T u v = -(T.degree u : ℝ) := by
        simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hdiff
      linarith
    have hterm : ∀ w : V, treeHittingFormula T w v - treeHittingFormula T u v =
        ((Fintype.card V : ℝ) - 1) * ((T.dist w v : ℝ) - (T.dist u v : ℝ)) -
          ∑ x : V, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) := by
      intro w
      simp only [treeHittingFormula, transmission, Nat.cast_sum]
      rw [Finset.sum_sub_distrib]
      ring
    rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_neighbor_dist_sub_of_ne hT huv, Finset.sum_comm]
    have hsplit : ∑ x : V, ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) =
        (∑ w ∈ T.neighborFinset u, ((T.dist w u : ℝ) - (T.dist u u : ℝ))) +
          ∑ x ∈ (Finset.univ : Finset V).erase u,
            ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    rw [hsplit]
    have hself : ∑ w ∈ T.neighborFinset u, ((T.dist w u : ℝ) - (T.dist u u : ℝ)) =
        (T.degree u : ℝ) := by
      have h1 : ∀ w ∈ T.neighborFinset u, (T.dist w u : ℝ) - (T.dist u u : ℝ) = 1 := by
        intro w hw
        have hadj : T.Adj w u := ((T.mem_neighborFinset u w).mp hw).symm
        rw [T.dist_eq_one_iff_adj.mpr hadj, T.dist_self]
        norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hother : ∀ x ∈ (Finset.univ : Finset V).erase u,
        ∑ w ∈ T.neighborFinset u, ((T.dist w x : ℝ) - (T.dist u x : ℝ)) = (T.degree u : ℝ) - 2 := by
      intro x hx
      exact sum_neighbor_dist_sub_of_ne hT (Finset.ne_of_mem_erase hx).symm
    rw [hself, Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    have hcard_erase : (((Finset.univ : Finset V).erase u).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hcard_erase]
    ring

/-- Existence and uniqueness of the Markov hitting-time family on any finite tree. -/
theorem existsUnique_isMarkovHittingTime_of_isTree (hT : T.IsTree) :
    ∃! H : V → V → ℝ, IsMarkovHittingTime T H :=
  ⟨treeHittingFormula T, isMarkovHittingTime_treeHittingFormula hT,
    fun _ hH => hH.unique hT.connected (isMarkovHittingTime_treeHittingFormula hT)⟩

/-- On any finite tree `T`, `hittingTime T` is given explicitly by
`E_u T_v = (|V| - 1) * d_T(u, v) + π_T(v) - π_T(u)`. -/
theorem hittingTime_tree_eq (hT : T.IsTree) (u v : V) :
    hittingTime T u v =
      ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) + (transmission T v : ℝ) -
        (transmission T u : ℝ) := by
  rw [hittingTime_eq_of_isMarkovHittingTime hT.connected (isMarkovHittingTime_treeHittingFormula hT)]
  rfl

/-- Pairwise maximum of hitting times on a tree:
`max(E_u T_v, E_v T_u) = (|V| - 1) * d_T(u, v) + |π_T(u) - π_T(v)|`. -/
theorem max_hittingTime_tree_eq (hT : T.IsTree) (u v : V) :
    max (hittingTime T u v) (hittingTime T v u) =
      ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ) +
        |(transmission T u : ℝ) - (transmission T v : ℝ)| := by
  rw [hittingTime_tree_eq hT u v, hittingTime_tree_eq hT v u, T.dist_comm (u := v) (v := u)]
  set A : ℝ := ((Fintype.card V : ℝ) - 1) * (T.dist u v : ℝ)
  set Δ : ℝ := (transmission T u : ℝ) - (transmission T v : ℝ)
  have h1 : A + (transmission T v : ℝ) - (transmission T u : ℝ) = A - Δ := by ring
  have h2 : A + (transmission T u : ℝ) - (transmission T v : ℝ) = A + Δ := by ring
  rw [h1, h2]
  rcases le_total 0 Δ with hΔ | hΔ
  · rw [abs_of_nonneg hΔ, max_eq_right (by linarith)]
  · rw [abs_of_nonpos hΔ, max_eq_left (by linarith)]
    ring

/-- **Theorem 1 (Exact Wiener–Transmission Gini Decomposition)**:
For every finite tree `T` on `n = |V|` vertices,
`HT(T) = (n - 1) * W(T) + G(π_T)`. -/
theorem hittingTimeIndex_eq_wiener_add_transmissionGini (hT : T.IsTree) :
    hittingTimeIndex T =
      ((Fintype.card V : ℝ) - 1) * (wienerIndex T : ℝ) + transmissionGini T := by
  unfold hittingTimeIndex transmissionGini
  simp_rw [max_hittingTime_tree_eq hT, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [wienerIndex_cast_eq_half_sum]
  ring

end TreeDecomposition

section IsoInvariance

/-- Graph isomorphisms preserve shortest-path distance `SimpleGraph.dist`. -/
theorem iso_dist_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (u v : V) : G'.dist (e u) (e v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : G'.Reachable (e u) (e v) := by
      obtain ⟨p⟩ := hr
      exact ⟨p.map e.toHom⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
    apply le_antisymm
    · calc
        G'.dist (e u) (e v) ≤ (p.map e.toHom).length := G'.dist_le _
        _ = p.length := Walk.length_map _ _
        _ = G.dist u v := hp
    · calc
        G.dist u v ≤
            ((q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)).length :=
          G.dist_le _
        _ = q.length := by rw [Walk.length_copy, Walk.length_map]
        _ = G'.dist (e u) (e v) := hq
  · have hr' : ¬G'.Reachable (e u) (e v) := by
      intro ⟨q⟩
      exact hr ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
    rw [G.dist_eq_zero_of_not_reachable hr, G'.dist_eq_zero_of_not_reachable hr']

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- Graph isomorphisms preserve vertex transmission `π_G`. -/
theorem iso_transmission_eq (e : G ≃g G') (u : V) :
    transmission G' (e u) = transmission G u := by
  unfold transmission
  rw [← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun x _ => iso_dist_eq e u x

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- Graph isomorphisms preserve the Wiener index `W(G)`. -/
theorem iso_wienerIndex_eq (e : G ≃g G') : wienerIndex G' = wienerIndex G := by
  have h2 : 2 * wienerIndex G' = 2 * wienerIndex G := by
    rw [two_mul_wienerIndex_eq_sum, two_mul_wienerIndex_eq_sum, ← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← e.toEquiv.sum_comp]
    exact Finset.sum_congr rfl fun v _ => iso_dist_eq e u v
  omega

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- Graph isomorphisms preserve the Transmission Gini index `G(π_G)`. -/
theorem iso_transmissionGini_eq (e : G ≃g G') : transmissionGini G' = transmissionGini G := by
  unfold transmissionGini
  congr 1
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu := iso_transmission_eq e u
  have hv := iso_transmission_eq e v
  change |(transmission G' (e u) : ℝ) - (transmission G' (e v) : ℝ)| =
    |(transmission G u : ℝ) - (transmission G v : ℝ)|
  rw [hu, hv]

/-- Graph isomorphisms preserve the hitting time index `HT(T)` on trees. -/
theorem iso_hittingTimeIndex_tree_eq (e : G ≃g G') (hG : G.IsTree) :
    hittingTimeIndex G' = hittingTimeIndex G := by
  have hG' : G'.IsTree := e.isTree_iff.mp hG
  rw [hittingTimeIndex_eq_wiener_add_transmissionGini hG,
    hittingTimeIndex_eq_wiener_add_transmissionGini hG',
    Fintype.card_congr e.toEquiv, iso_wienerIndex_eq e, iso_transmissionGini_eq e]

end IsoInvariance

end HittingTimeIndex
