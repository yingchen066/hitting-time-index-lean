/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import HittingTimeIndex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
/-!
# Resolution of the Star-Minimizer Conjecture for the Hitting Time Index of Trees

This file proves **Theorem 2**: among all finite trees `T` on `n = |V| ≥ 1` vertices, Palacios's
hitting time index `HT(T)` is minimized by the star graph `S_n = SimpleGraph.starGraph r`, with
equality if and only if `T` is isomorphic to `S_n` (equivalently, `T` possesses a universal vertex
of degree `n - 1`). For `n ≥ 2`,

`HT(S_n) = (n - 1) * (n^2 - n - 1)`,

and every non-star tree `T` (which necessarily has `n ≥ 4`) satisfies the strict gap

`HT(T) ≥ HT(S_n) + (n - 3) > HT(S_n)`.
-/


@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeIndex

section StarClosedForm

/-- Distances on `starGraph r`: `0` on the diagonal, `1` if adjacent to `r`, and `2` between
distinct leaves. -/
theorem dist_starGraph_of_ne_center {V : Type*} {r x y : V}
    (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    (starGraph r).dist x y = 2 := by
  have hadj₁ : (starGraph r).Adj x r := starGraph_center_adj' hx.symm
  have hadj₂ : (starGraph r).Adj r y := starGraph_center_adj hy.symm
  let p : (starGraph r).Walk x y := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [hy.symm]⟩
    · simp [hx, hxy]
  exact dist_eq_length_of_isPath (isTree_starGraph r) hp

/-- Any bijection `e : V ≃ W` induces an isomorphism `starGraph r ≃g starGraph (e r)`. -/
def starGraphIsoOfEquiv {V W : Type*} (e : V ≃ W) (r : V) :
    starGraph r ≃g starGraph (e r) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [starGraph_adj, e.injective.eq_iff]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transmission of the center vertex `r` in `starGraph r` is `|V| - 1`. -/
theorem transmission_starGraph_center (r : V) :
    transmission (starGraph r) r = Fintype.card V - 1 := by
  unfold transmission
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), dist_self, zero_add]
  have h1 : ∀ x ∈ (Finset.univ : Finset V).erase r, (starGraph r).dist r x = 1 := by
    intro x hx
    exact (starGraph r).dist_eq_one_iff_adj.mpr
      (starGraph_center_adj (Finset.ne_of_mem_erase hx).symm)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- Transmission of any leaf `x ≠ r` in `starGraph r` is `2 * |V| - 3`. -/
theorem transmission_starGraph_of_ne_center {r x : V} (hx : x ≠ r) :
    transmission (starGraph r) x = 2 * Fintype.card V - 3 := by
  unfold transmission
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hxr : (starGraph r).dist x r = 1 :=
    (starGraph r).dist_eq_one_iff_adj.mpr (starGraph_center_adj' hx.symm)
  have hx_mem : x ∈ (Finset.univ : Finset V).erase r :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rw [← Finset.add_sum_erase _ _ hx_mem, dist_self, zero_add]
  have h2 : ∀ y ∈ ((Finset.univ : Finset V).erase r).erase x, (starGraph r).dist x y = 2 := by
    intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyr : y ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    exact dist_starGraph_of_ne_center hx hyr hyx.symm
  rw [hxr, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ]
  have hcard : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨x, r, hx⟩
  omega

/-- Wiener index of `starGraph r`: `W(S_n) = (n - 1)^2` for all `n = |V| ≥ 1`. -/
theorem wienerIndex_starGraph (r : V) :
    wienerIndex (starGraph r) = (Fintype.card V - 1) ^ 2 := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have h2 : 2 * wienerIndex (starGraph r) = 2 * (Fintype.card V - 1) ^ 2 := by
    rw [two_mul_wienerIndex_eq_sum]
    change ∑ u : V, transmission (starGraph r) u = 2 * (Fintype.card V - 1) ^ 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), transmission_starGraph_center]
    rcases eq_or_lt_of_le hcard_pos with h1 | h2le
    · have hempty : ((Finset.univ : Finset V).erase r) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        omega
      rw [hempty, Finset.sum_empty, ← h1]
      rfl
    · have hleaf : ∀ x ∈ (Finset.univ : Finset V).erase r,
          transmission (starGraph r) x = 2 * Fintype.card V - 3 :=
        fun x hx => transmission_starGraph_of_ne_center (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hleaf, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      zify [hcard_pos, (by omega : 3 ≤ 2 * Fintype.card V)]
      ring
  omega

/-- Transmission Gini index of `starGraph r` for `|V| ≥ 2`: `G(π_{S_n}) = (n - 1) * (n - 2)`. -/
theorem transmissionGini_starGraph (r : V) (h2 : 2 ≤ Fintype.card V) :
    transmissionGini (starGraph r) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
  unfold transmissionGini
  have hleaf_diff : ∀ x : V, x ≠ r →
      |(transmission (starGraph r) x : ℝ) - (transmission (starGraph r) r : ℝ)| =
        (Fintype.card V : ℝ) - 2 := by
    intro x hx
    rw [transmission_starGraph_of_ne_center hx, transmission_starGraph_center]
    have h3 : 3 ≤ 2 * Fintype.card V := by omega
    have h1 : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_sub h3, Nat.cast_sub h1, Nat.cast_mul]
    norm_num
    have hge : 0 ≤ (2 : ℝ) * (Fintype.card V : ℝ) - 3 - ((Fintype.card V : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
      linarith
    rw [abs_of_nonneg hge]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hcenter_row : ∑ v : V,
      |(transmission (starGraph r) r : ℝ) - (transmission (starGraph r) v : ℝ)| =
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), sub_self, abs_zero, zero_add]
    have hterm : ∀ v ∈ (Finset.univ : Finset V).erase r,
        |(transmission (starGraph r) r : ℝ) - (transmission (starGraph r) v : ℝ)| =
          (Fintype.card V : ℝ) - 2 := by
      intro v hv
      rw [abs_sub_comm]
      exact hleaf_diff v (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hleaf_rows : ∀ u ∈ (Finset.univ : Finset V).erase r,
      ∑ v : V, |(transmission (starGraph r) u : ℝ) - (transmission (starGraph r) v : ℝ)| =
        (Fintype.card V : ℝ) - 2 := by
    intro u hu
    have hur : u ≠ r := Finset.ne_of_mem_erase hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hleaf_diff u hur]
    have hzero : ∀ v ∈ (Finset.univ : Finset V).erase r,
        |(transmission (starGraph r) u : ℝ) - (transmission (starGraph r) v : ℝ)| = 0 := by
      intro v hv
      rw [transmission_starGraph_of_ne_center hur,
        transmission_starGraph_of_ne_center (Finset.ne_of_mem_erase hv), sub_self, abs_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, add_zero]
  rw [hcenter_row, Finset.sum_congr rfl hleaf_rows, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  ring

/-- Closed form of the hitting time index of `starGraph r` for `|V| ≥ 2`:
`HT(S_n) = (n - 1) * (n^2 - n - 1)`. -/
theorem hittingTimeIndex_starGraph (r : V) (h2 : 2 ≤ Fintype.card V) :
    hittingTimeIndex (starGraph r) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) - 1) := by
  rw [hittingTimeIndex_eq_wiener_add_transmissionGini (isTree_starGraph r),
    wienerIndex_starGraph, transmissionGini_starGraph r h2]
  have h1 : 1 ≤ Fintype.card V := by omega
  push_cast [Nat.cast_sub h1]
  ring

/-- Any tree `T` with a vertex `c` of degree `|V| - 1` equals `starGraph c`. -/
theorem eq_starGraph_of_degree_eq_card_sub_one {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {c : V} (hc : T.degree c = Fintype.card V - 1) :
    T = starGraph c := by
  have hsub : T.neighborFinset c ⊆ (Finset.univ : Finset V).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨((T.mem_neighborFinset c x).mp hx).ne', Finset.mem_univ x⟩
  have hcard_le : ((Finset.univ : Finset V).erase c).card ≤ (T.neighborFinset c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    exact hc.symm.le
  have hneigh : T.neighborFinset c = (Finset.univ : Finset V).erase c :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hadj_c : ∀ x : V, x ≠ c → T.Adj c x := by
    intro x hx
    exact (T.mem_neighborFinset c x).mp (hneigh ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  ext x y
  rw [starGraph_adj]
  constructor
  · intro hxy
    refine ⟨hxy.ne, ?_⟩
    by_contra hnot
    push Not at hnot
    have hxc : T.dist c x = 1 := T.dist_eq_one_iff_adj.mpr (hadj_c x hnot.1)
    have hyc : T.dist c y = 1 := T.dist_eq_one_iff_adj.mpr (hadj_c y hnot.2)
    have hne := hT.dist_ne_of_adj c hxy
    omega
  · rintro ⟨hne, (rfl | rfl)⟩
    · exact hadj_c y hne.symm
    · exact (hadj_c x hne).symm

end StarClosedForm

section NonStarLowerBound

/-- Elementary quadratic-sum bound: if nonnegative integers `(x w)_{w ∈ S}` satisfy
`∑ w ∈ S, x w = K` (`2 ≤ K`) and `∀ w ∈ S, x w ≤ K - 1`, then
`∑ w ∈ S, x w * x w ≤ (K - 1)^2 + 1`. -/
private lemma sum_sq_le_of_sum_eq_of_le_sub_one {α : Type*} [DecidableEq α] (S : Finset α)
    (x : α → ℕ) {K : ℕ} (hK : 2 ≤ K) (hsum : ∑ w ∈ S, x w = K)
    (hmax : ∀ w ∈ S, x w ≤ K - 1) :
    ∑ w ∈ S, x w * x w ≤ (K - 1) * (K - 1) + 1 := by
  by_cases hex : ∃ w₀ ∈ S, x w₀ = K - 1
  · obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hex
    have hrest_sum : ∑ w ∈ S.erase w₀, x w = 1 := by
      have htot := Finset.add_sum_erase S x hw₀_mem
      omega
    have hrest_le : ∀ w ∈ S.erase w₀, x w ≤ 1 := by
      intro w hw
      have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hw
      omega
    have hrest_sq : ∑ w ∈ S.erase w₀, x w * x w ≤ ∑ w ∈ S.erase w₀, x w := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hw01 : x w = 0 ∨ x w = 1 := by have := hrest_le w hw; omega
      rcases hw01 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [← Finset.add_sum_erase _ _ hw₀_mem, hw₀_eq]
    omega
  · push Not at hex
    have hmax2 : ∀ w ∈ S, x w ≤ K - 2 := by
      intro w hw
      have hle := hmax w hw
      have hne := hex w hw
      omega
    calc
      ∑ w ∈ S, x w * x w ≤ ∑ w ∈ S, (K - 2) * x w :=
        Finset.sum_le_sum fun w hw => Nat.mul_le_mul_right (x w) (hmax2 w hw)
      _ = (K - 2) * ∑ w ∈ S, x w := (Finset.mul_sum _ _ _).symm
      _ = (K - 2) * K := by rw [hsum]
      _ ≤ (K - 1) * (K - 1) + 1 := by
        zify [(by omega : 2 ≤ K), (by omega : 1 ≤ K)]
        nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

omit [DecidableEq V] in
/-- Any tree without a vertex of degree `|V| - 1` has at least `4` vertices and maximum degree at
most `|V| - 2`. -/
private lemma four_le_card_and_deg_le_of_not_star (hT : T.IsTree)
    (hnot_star : ¬∃ c : V, T.degree c = Fintype.card V - 1) :
    4 ≤ Fintype.card V ∧ ∀ v : V, T.degree v ≤ Fintype.card V - 2 := by
  push Not at hnot_star
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hdeg_lt : ∀ v : V, T.degree v < Fintype.card V - 1 := by
    intro v
    have hle : T.degree v ≤ Fintype.card V - 1 := T.degree_lt_card_verts v |> Nat.le_sub_one_of_lt
    exact lt_of_le_of_ne hle (hnot_star v)
  have h4 : 4 ≤ Fintype.card V := by
    by_contra hlt4
    have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
    rcases hcases with hcard | hcard | hcard
    · obtain ⟨v₀⟩ := hT.connected.nonempty
      have := hdeg_lt v₀
      omega
    · have hsum : ∑ v : V, T.degree v = 2 := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have he := hT.card_edgeFinset
        omega
      have hall0 : ∀ v : V, T.degree v = 0 := by
        intro v
        have := hdeg_lt v
        omega
      simp [hall0] at hsum
    · have hsum : ∑ v : V, T.degree v = 4 := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have he := hT.card_edgeFinset
        omega
      have hall1 : ∀ v : V, T.degree v ≤ 1 := by
        intro v
        have := hdeg_lt v
        omega
      have hle3 : ∑ v : V, T.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => hall1 v
      simp [hcard] at hle3
      omega
  refine ⟨h4, fun v => ?_⟩
  have := hdeg_lt v
  omega

/-- For any non-star tree `T` on `n ≥ 4` vertices, `W(T) ≥ (n - 1)^2 + (n - 3)`. -/
theorem wienerIndex_ge_of_not_star (hT : T.IsTree)
    (hnot_star : ¬∃ c : V, T.degree c = Fintype.card V - 1) :
    (Fintype.card V - 1) ^ 2 + (Fintype.card V - 3) ≤ wienerIndex T := by
  obtain ⟨h4, hdeg_le⟩ := four_le_card_and_deg_le_of_not_star hT hnot_star
  set n := Fintype.card V
  let D₀ : Finset (V × V) := Finset.univ.filter (fun p => T.dist p.1 p.2 = 0)
  let D₁ : Finset (V × V) := Finset.univ.filter (fun p => T.dist p.1 p.2 = 1)
  let D₂ : Finset (V × V) := Finset.univ.filter (fun p => T.dist p.1 p.2 = 2)
  let D₃ : Finset (V × V) := Finset.univ.filter (fun p => 3 ≤ T.dist p.1 p.2)
  have hD₀_card : D₀.card = n := by
    have hbij : D₀ = Finset.univ.image (fun u : V => (u, u)) := by
      ext ⟨u, v⟩
      simp [D₀, hT.connected.dist_eq_zero_iff, eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
  have hD₁_card : D₁.card = 2 * (n - 1) := by
    have hD₁_adj : D₁ = Finset.univ.filter (fun p : V × V => T.Adj p.1 p.2) := by
      ext p
      simp [D₁]
    have hfib : D₁.card = ∑ u : V, T.degree u := by
      rw [hD₁_adj, Finset.card_eq_sum_ones, ← Finset.univ_product_univ, Finset.sum_filter,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      rw [← T.neighborFinset_eq_filter]
      rfl
    rw [hfib, T.sum_degrees_eq_twice_card_edges]
    have he := hT.card_edgeFinset
    omega
  have hunion : ((D₀ ∪ D₁) ∪ D₂) ∪ D₃ = Finset.univ := by
    ext p
    simp only [D₀, D₁, D₂, D₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hd01 : Disjoint D₀ D₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint (D₀ ∪ D₁) D₂ := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  have hd0123 : Disjoint ((D₀ ∪ D₁) ∪ D₂) D₃ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_filter.mpr fun _ _ h0 h3 => by omega,
            Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega⟩,
           Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega⟩
  have hpart_card : D₀.card + D₁.card + D₂.card + D₃.card = n * n := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01, Finset.card_univ, Fintype.card_prod] at hc
    exact hc
  have hsum_dist : D₁.card + 2 * D₂.card + 3 * D₃.card ≤ 2 * wienerIndex T := by
    rw [two_mul_wienerIndex_eq_sum, ← Finset.sum_product']
    conv_rhs => rw [Finset.univ_product_univ, ← hunion]
    rw [Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
    have hs1 : D₁.card ≤ ∑ p ∈ D₁, T.dist p.1 p.2 := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun p hp => by simp only [D₁, Finset.mem_filter] at hp; omega
    have hs2 : 2 * D₂.card ≤ ∑ p ∈ D₂, T.dist p.1 p.2 := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => by simp only [D₂, Finset.mem_filter] at hp; omega
    have hs3 : 3 * D₃.card ≤ ∑ p ∈ D₃, T.dist p.1 p.2 := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    omega
  have hD₂_le_wedges : D₂.card ≤ ∑ w : V, T.degree w * (T.degree w - 1) := by
    have hsub : D₂ ⊆ Finset.univ.biUnion (fun w : V => (T.neighborFinset w).offDiag) := by
      intro ⟨u, v⟩ hp
      simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨q, _, hqlen⟩ := hT.connected.exists_path_of_dist u v
      have hnotnil : ¬q.Nil := by
        intro hnil
        rw [Walk.Nil.length_eq_zero hnil] at hqlen
        omega
      let w := q.snd
      have huw : T.Adj u w := q.adj_snd hnotnil
      have htail_len : q.tail.length = 1 := by
        have hlen1 := q.length_tail_add_one hnotnil
        omega
      have hwv : T.Adj w v := q.tail.adj_of_length_eq_one htail_len
      have huv : u ≠ v := by
        intro heq
        subst heq
        simp at hp
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_offDiag.mpr ?_⟩
      exact ⟨(T.mem_neighborFinset w u).mpr huw.symm, (T.mem_neighborFinset w v).mpr hwv, huv⟩
    calc
      D₂.card ≤ (Finset.univ.biUnion (fun w : V => (T.neighborFinset w).offDiag)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ w : V, ((T.neighborFinset w).offDiag).card := Finset.card_biUnion_le
      _ = ∑ w : V, T.degree w * (T.degree w - 1) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.offDiag_card]
        change T.degree w * T.degree w - T.degree w = T.degree w * (T.degree w - 1)
        cases T.degree w with
        | zero => simp
        | succ d => simp [Nat.mul_succ]
  have hdeg_pos : ∀ w : V, 1 ≤ T.degree w := by
    intro w
    have ⟨u₀, v₀, hne⟩ : ∃ u₀ v₀ : V, u₀ ≠ v₀ := Fintype.one_lt_card_iff.mp (by omega)
    by_cases hwu : w = u₀
    · subst hwu
      obtain ⟨p⟩ := hT.connected w v₀
      exact Finset.one_le_card.mpr
        ⟨p.snd, (T.mem_neighborFinset w p.snd).mpr (p.adj_snd (Walk.not_nil_of_ne hne))⟩
    · obtain ⟨p⟩ := hT.connected w u₀
      exact Finset.one_le_card.mpr
        ⟨p.snd, (T.mem_neighborFinset w p.snd).mpr (p.adj_snd (Walk.not_nil_of_ne hwu))⟩
  let x : V → ℕ := fun w => T.degree w - 1
  have hx_sum : ∑ w : V, x w = n - 2 := by
    have hadd : ∑ w : V, (x w + 1) = ∑ w : V, T.degree w :=
      Finset.sum_congr rfl fun w _ => Nat.sub_add_cancel (hdeg_pos w)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      T.sum_degrees_eq_twice_card_edges] at hadd
    have he := hT.card_edgeFinset
    omega
  have hx_le : ∀ w : V, x w ≤ (n - 2) - 1 := by
    intro w
    have := hdeg_le w
    dsimp [x]
    omega
  have hx_sq := sum_sq_le_of_sum_eq_of_le_sub_one Finset.univ x (by omega : 2 ≤ n - 2) hx_sum
    (fun w _ => hx_le w)
  have hwedges_eq : ∑ w : V, T.degree w * (T.degree w - 1) =
      (∑ w : V, x w * x w) + ∑ w : V, x w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw1 := hdeg_pos w
    dsimp [x]
    zify [hw1]
    ring
  have hD₂_bound : D₂.card ≤ (n - 3) * (n - 3) + 1 + (n - 2) := by
    have hsub3 : (n - 2) - 1 = n - 3 := by omega
    rw [hsub3] at hx_sq
    omega
  zify [(by omega : 1 ≤ n), (by omega : 2 ≤ n), (by omega : 3 ≤ n)] at hD₀_card hD₁_card hpart_card hsum_dist hD₂_bound ⊢
  nlinarith

/-- Across any leaf edge `l ~ p` (`deg(l) = 1`) of a tree `T` on `n ≥ 2` vertices,
`π_T(l) + 1 = π_T(p) + (n - 1)`. -/
theorem transmission_leaf_eq_add (hT : T.IsTree) {l p : V}
    (hdeg : T.degree l = 1) (hadj : T.Adj l p) :
    transmission T l + 1 = transmission T p + (Fintype.card V - 1) := by
  have hneigh : T.neighborFinset l = {p} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdeg
    have hp_mem : p ∈ T.neighborFinset l := (T.mem_neighborFinset l p).mpr hadj
    rw [hw] at hp_mem
    rw [hw, Finset.mem_singleton.mp hp_mem]
  have hdist_other : ∀ x ∈ (Finset.univ : Finset V).erase l, T.dist p x + 1 = T.dist l x := by
    intro x hx
    have hxl : l ≠ x := (Finset.ne_of_mem_erase hx).symm
    obtain ⟨w₀, hw₀_mem, hw₀_dist, _⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hxl
    rw [hneigh, Finset.mem_singleton] at hw₀_mem
    rwa [← hw₀_mem]
  unfold transmission
  rw [← Finset.add_sum_erase _ (fun x => T.dist l x) (Finset.mem_univ l),
    ← Finset.add_sum_erase _ (fun x => T.dist p x) (Finset.mem_univ l),
    T.dist_self, zero_add, T.dist_eq_one_iff_adj.mpr hadj.symm]
  have hsum_eq : ∑ x ∈ (Finset.univ : Finset V).erase l, T.dist l x =
      (∑ x ∈ (Finset.univ : Finset V).erase l, T.dist p x) + (Fintype.card V - 1) := by
    have hcongr : ∑ x ∈ (Finset.univ : Finset V).erase l, T.dist l x =
        ∑ x ∈ (Finset.univ : Finset V).erase l, (T.dist p x + 1) :=
      Finset.sum_congr rfl fun x hx => (hdist_other x hx).symm
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
  omega

/-- Every tree on `n ≥ 4` vertices satisfies `G(π_T) ≥ 2 * (n - 2)`. -/
theorem transmissionGini_ge_two_mul_card_sub_two (hT : T.IsTree) (h4 : 4 ≤ Fintype.card V) :
    2 * ((Fintype.card V : ℝ) - 2) ≤ transmissionGini T := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l₁, l₂, hl_ne, hdeg₁, hdeg₂⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp hdeg₁
  obtain ⟨p₂, hp₂_eq⟩ := Finset.card_eq_one.mp hdeg₂
  have hadj₁ : T.Adj l₁ p₁ :=
    (T.mem_neighborFinset l₁ p₁).mp (hp₁_eq ▸ Finset.mem_singleton_self p₁)
  have hadj₂ : T.Adj l₂ p₂ :=
    (T.mem_neighborFinset l₂ p₂).mp (hp₂_eq ▸ Finset.mem_singleton_self p₂)
  have hnot_mutual : ¬(p₁ = l₂ ∧ p₂ = l₁) := by
    rintro ⟨hp1, hp2⟩
    have hrem : ((Finset.univ : Finset V) \ ({l₁, l₂} : Finset V)).Nonempty := by
      rw [← Finset.card_pos]
      have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) ({l₁, l₂} : Finset V)
      have hinter : (Finset.univ : Finset V) ∩ ({l₁, l₂} : Finset V) = {l₁, l₂} :=
        Finset.inter_eq_right.mpr (Finset.subset_univ _)
      rw [hinter, Finset.card_pair hl_ne, Finset.card_univ] at hc
      omega
    obtain ⟨z, hz⟩ := hrem
    have htrap : ∀ {a b : V} (q : T.Walk a b), a ∈ ({l₁, l₂} : Finset V) →
        b ∈ ({l₁, l₂} : Finset V) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hadj r ih =>
        intro ha
        apply ih
        rcases Finset.mem_insert.mp ha with rfl | hp
        · have hc_mem : c ∈ T.neighborFinset a := (T.mem_neighborFinset a c).mpr hadj
          rw [hp₁_eq, hp1, Finset.mem_singleton] at hc_mem
          subst hc_mem
          simp
        · have hal2 : a = l₂ := Finset.mem_singleton.mp hp
          subst hal2
          have hc_mem : c ∈ T.neighborFinset a := (T.mem_neighborFinset a c).mpr hadj
          rw [hp₂_eq, hp2, Finset.mem_singleton] at hc_mem
          subst hc_mem
          simp
    obtain ⟨q⟩ := hT.connected l₁ z
    have hz_in := htrap q (by simp)
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  let P : Finset (V × V) := {(l₁, p₁), (p₁, l₁), (l₂, p₂), (p₂, l₂)}
  have hP_card : P.card = 4 := by
    have hne1 : (l₁, p₁) ≠ (p₁, l₁) := fun h => hadj₁.ne (Prod.mk.inj h).1
    have hne2 : (l₁, p₁) ≠ (l₂, p₂) := fun h => hl_ne (Prod.mk.inj h).1
    have hne3 : (l₁, p₁) ≠ (p₂, l₂) := fun h => hnot_mutual ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1.symm⟩
    have hne4 : (p₁, l₁) ≠ (l₂, p₂) := fun h => hnot_mutual ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2.symm⟩
    have hne5 : (p₁, l₁) ≠ (p₂, l₂) := fun h => hl_ne (Prod.mk.inj h).2
    have hne6 : (l₂, p₂) ≠ (p₂, l₂) := fun h => hadj₂.ne (Prod.mk.inj h).1
    simp [P, hne1, hne2, hne3, hne4, hne5, hne6]
  have hval₁ : |(transmission T l₁ : ℝ) - (transmission T p₁ : ℝ)| = (Fintype.card V : ℝ) - 2 := by
    have h := transmission_leaf_eq_add hT hdeg₁ hadj₁
    have h1 : 1 ≤ Fintype.card V := by omega
    have hcast : (transmission T l₁ : ℝ) + 1 =
        (transmission T p₁ : ℝ) + ((Fintype.card V : ℝ) - 1) := by
      zify [h1] at h
      exact_mod_cast h
    have hdiff : (transmission T l₁ : ℝ) - (transmission T p₁ : ℝ) = (Fintype.card V : ℝ) - 2 := by
      linarith
    have hge : 0 ≤ (Fintype.card V : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
      linarith
    rw [hdiff, abs_of_nonneg hge]
  have hval₂ : |(transmission T l₂ : ℝ) - (transmission T p₂ : ℝ)| = (Fintype.card V : ℝ) - 2 := by
    have h := transmission_leaf_eq_add hT hdeg₂ hadj₂
    have h1 : 1 ≤ Fintype.card V := by omega
    have hcast : (transmission T l₂ : ℝ) + 1 =
        (transmission T p₂ : ℝ) + ((Fintype.card V : ℝ) - 1) := by
      zify [h1] at h
      exact_mod_cast h
    have hdiff : (transmission T l₂ : ℝ) - (transmission T p₂ : ℝ) = (Fintype.card V : ℝ) - 2 := by
      linarith
    have hge : 0 ≤ (Fintype.card V : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
      linarith
    rw [hdiff, abs_of_nonneg hge]
  unfold transmissionGini
  rw [← Finset.sum_product']
  have hsub_sum : ∑ q ∈ P, |(transmission T q.1 : ℝ) - (transmission T q.2 : ℝ)| ≤
      ∑ q ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        |(transmission T q.1 : ℝ) - (transmission T q.2 : ℝ)| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro q _ _; exact abs_nonneg _
  have hP_eval : ∀ q ∈ P, |(transmission T q.1 : ℝ) - (transmission T q.2 : ℝ)| =
      (Fintype.card V : ℝ) - 2 := by
    intro q hq
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hval₁
    · rw [abs_sub_comm]; exact hval₁
    · exact hval₂
    · rw [abs_sub_comm]; exact hval₂
  rw [Finset.sum_congr rfl hP_eval, Finset.sum_const, hP_card, nsmul_eq_mul] at hsub_sum
  norm_num at hsub_sum
  rw [Finset.univ_product_univ]
  linarith

/-- Strict lower bound for non-star trees: every non-star tree `T` satisfies
`HT(T) ≥ (n - 1) * (n^2 - n - 1) + (n - 3)`. -/
theorem hittingTimeIndex_ge_star_add_gap_of_not_star (hT : T.IsTree)
    (hnot_star : ¬∃ c : V, T.degree c = Fintype.card V - 1) :
    ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) - 1) +
        ((Fintype.card V : ℝ) - 3) ≤
      hittingTimeIndex T := by
  obtain ⟨h4, _⟩ := four_le_card_and_deg_le_of_not_star hT hnot_star
  have hW := wienerIndex_ge_of_not_star hT hnot_star
  have hW_R : ((Fintype.card V : ℝ) - 1) ^ 2 + ((Fintype.card V : ℝ) - 3) ≤ (wienerIndex T : ℝ) := by
    have h1 : 1 ≤ Fintype.card V := by omega
    have h3 : 3 ≤ Fintype.card V := by omega
    have hcast : (((Fintype.card V - 1) ^ 2 + (Fintype.card V - 3) : ℕ) : ℝ) ≤ (wienerIndex T : ℝ) :=
      Nat.cast_le.mpr hW
    simpa [Nat.cast_sub h1, Nat.cast_sub h3] using hcast
  have hG := transmissionGini_ge_two_mul_card_sub_two hT h4
  have hn1 : 0 ≤ (Fintype.card V : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
    linarith
  rw [hittingTimeIndex_eq_wiener_add_transmissionGini hT]
  nlinarith

/-- **Theorem 2a (Star-Minimizer Conjecture — Inequality)**:
For every finite tree `T` on `n = |V|` vertices and every center `r : Fin n`,
`HT(starGraph r) ≤ HT(T)`. -/
theorem hittingTimeIndex_ge_star (hT : T.IsTree) (r : Fin (Fintype.card V)) :
    hittingTimeIndex (starGraph r) ≤ hittingTimeIndex T := by
  by_cases hstar : ∃ c : V, T.degree c = Fintype.card V - 1
  · obtain ⟨c, hc⟩ := hstar
    have hEq := eq_starGraph_of_degree_eq_card_sub_one hT hc
    let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let e : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 c) r)
    have hec : e c = r := by simp [e]
    let iso : T ≃g starGraph r :=
      hEq ▸ hec ▸ starGraphIsoOfEquiv e c
    rw [iso_hittingTimeIndex_tree_eq iso hT]
  · obtain ⟨h4, _⟩ := four_le_card_and_deg_le_of_not_star hT hstar
    have hgap := hittingTimeIndex_ge_star_add_gap_of_not_star hT hstar
    have hS := hittingTimeIndex_starGraph r (by simp [Fintype.card_fin]; omega)
    simp only [Fintype.card_fin] at hS
    have h4R : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
    linarith

/-- **Theorem 2b (Star-Minimizer Conjecture — Equality Characterization)**:
For every finite tree `T` on `n = |V|` vertices and every center `r : Fin n`,
`HT(T) = HT(starGraph r) ↔ Nonempty (T ≃g starGraph r)`. -/
theorem hittingTimeIndex_eq_star_iff (hT : T.IsTree) (r : Fin (Fintype.card V)) :
    hittingTimeIndex T = hittingTimeIndex (starGraph r) ↔
      Nonempty (T ≃g starGraph r) := by
  constructor
  · intro heq
    by_cases hstar : ∃ c : V, T.degree c = Fintype.card V - 1
    · obtain ⟨c, hc⟩ := hstar
      have hEq := eq_starGraph_of_degree_eq_card_sub_one hT hc
      let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let e : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 c) r)
      have hec : e c = r := by simp [e]
      exact ⟨hEq ▸ hec ▸ starGraphIsoOfEquiv e c⟩
    · exfalso
      obtain ⟨h4, _⟩ := four_le_card_and_deg_le_of_not_star hT hstar
      have hgap := hittingTimeIndex_ge_star_add_gap_of_not_star hT hstar
      have hS := hittingTimeIndex_starGraph r (by simp [Fintype.card_fin]; omega)
      simp only [Fintype.card_fin] at hS
      have h4R : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
      linarith
  · rintro ⟨iso⟩
    exact (iso_hittingTimeIndex_tree_eq iso hT).symm

end NonStarLowerBound

end HittingTimeIndex
