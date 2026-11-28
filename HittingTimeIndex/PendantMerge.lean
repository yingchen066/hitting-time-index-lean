/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import HittingTimeIndex.Basic
public import HittingTimeIndex.MergeAlgebra
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
/-!
# Graph-Theoretic Pendant-Path Merging on Trees

This module formalizes the pendant-path merge operation on finite trees `T : SimpleGraph V`:
given two disjoint pendant paths `armA : Fin p → V` and `armB : Fin q → V` (`1 ≤ q ≤ p`) attached
at a branching vertex `v : V` (`3 ≤ T.degree v`), deleting the edge `s(v, armB 0)` and adding the
edge `s(armA (p - 1), armB 0)` produces a tree `T'` on the same vertex type `V` such that:

1. `T'.IsTree`;
2. `branchExcess T' + 1 = branchExcess T`, where `branchExcess G = ∑ u, (G.degree u - 2)`;
3. `hittingTimeIndex T' - hittingTimeIndex T = totalMergeDeltaHT R z n p q r`.
-/


@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeIndex

section SinglePendantArm

/-- `IsPendantArm G v m arm` states that `arm : Fin m → V` (`1 ≤ m`) is an induced simple pendant
path `v — arm 0 — arm 1 — ⋯ — arm (m - 1)` in `G` whose only edge to `V \ range(arm)` is
`v — arm 0`. -/
structure IsPendantArm {V : Type*} (G : SimpleGraph V) (v : V) (m : ℕ) (arm : Fin m → V) :
    Prop where
  pos : 1 ≤ m
  inj : Function.Injective arm
  ne_root : ∀ i : Fin m, arm i ≠ v
  adj_iff : ∀ (i : Fin m) (x : V), G.Adj (arm i) x ↔
    (i.val = 0 ∧ x = v) ∨
    (∃ i' : Fin m, i'.val + 1 = i.val ∧ x = arm i') ∨
    (∃ i' : Fin m, i.val + 1 = i'.val ∧ x = arm i')

namespace IsPendantArm

variable {V : Type*} {G : SimpleGraph V} {v : V} {m : ℕ} {arm : Fin m → V}

lemma adj_root_zero (h : IsPendantArm G v m arm) : G.Adj v (arm ⟨0, h.pos⟩) :=
  ((h.adj_iff ⟨0, h.pos⟩ v).mpr (Or.inl ⟨rfl, rfl⟩)).symm

lemma adj_succ (h : IsPendantArm G v m arm) {t : ℕ} (ht : t + 1 < m) :
    G.Adj (arm ⟨t, Nat.lt_of_succ_lt ht⟩) (arm ⟨t + 1, ht⟩) :=
  (h.adj_iff ⟨t, Nat.lt_of_succ_lt ht⟩ (arm ⟨t + 1, ht⟩)).mpr
    (Or.inr (Or.inr ⟨⟨t + 1, ht⟩, rfl, rfl⟩))

/-- Explicit walk `v — arm 0 — ⋯ — arm t` of length `t + 1`. -/
def armWalkAux (h : IsPendantArm G v m arm) :
    (t : ℕ) → (ht : t < m) → G.Walk v (arm ⟨t, ht⟩)
  | 0, _ht => Walk.cons h.adj_root_zero Walk.nil
  | t + 1, ht => (h.armWalkAux t (Nat.lt_of_succ_lt ht)).concat (h.adj_succ ht)

/-- Explicit walk `v — arm 0 — ⋯ — arm k` for `k : Fin m`. -/
def armWalk (h : IsPendantArm G v m arm) (k : Fin m) : G.Walk v (arm k) :=
  h.armWalkAux k.val k.isLt

lemma armWalkAux_length (h : IsPendantArm G v m arm) (t : ℕ) (ht : t < m) :
    (h.armWalkAux t ht).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [armWalkAux, Walk.length_concat, ih (Nat.lt_of_succ_lt ht)]

lemma armWalk_length (h : IsPendantArm G v m arm) (k : Fin m) :
    (h.armWalk k).length = k.val + 1 :=
  h.armWalkAux_length k.val k.isLt

lemma armWalkAux_support_mem (h : IsPendantArm G v m arm) (t : ℕ) (ht : t < m) (x : V) :
    x ∈ (h.armWalkAux t ht).support ↔
      x = v ∨ ∃ i : Fin m, i.val ≤ t ∧ x = arm i := by
  induction t with
  | zero =>
    simp only [armWalkAux, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, ht⟩, le_rfl, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · right
        congr 1
        ext
        simp only
        omega
  | succ t ih =>
    simp only [armWalkAux, Walk.support_concat, List.mem_append, List.mem_singleton]
    rw [ih (Nat.lt_of_succ_lt ht)]
    constructor
    · rintro ((rfl | ⟨i, hi, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Nat.le_succ_of_le hi, rfl⟩
      · exact Or.inr ⟨⟨t + 1, ht⟩, le_rfl, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases eq_or_lt_of_le hi with heq | hlt
        · right
          congr 1
          ext
          simp only
          exact heq
        · exact Or.inl (Or.inr ⟨i, Nat.le_of_lt_succ hlt, rfl⟩)

lemma armWalkAux_support_nodup (h : IsPendantArm G v m arm) (t : ℕ) (ht : t < m) :
    (h.armWalkAux t ht).support.Nodup := by
  induction t with
  | zero =>
    simp [armWalkAux, (h.ne_root ⟨0, ht⟩).symm]
  | succ t ih =>
    rw [armWalkAux, Walk.support_concat, List.nodup_append]
    refine ⟨ih (Nat.lt_of_succ_lt ht), List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_singleton] at hb
    subst hb
    rw [h.armWalkAux_support_mem] at ha
    rcases ha with heq | ⟨i, hi, heq⟩
    · exact h.ne_root ⟨t + 1, ht⟩ heq
    · have hij : (⟨t + 1, ht⟩ : Fin m) = i := h.inj heq
      have hval : t + 1 = i.val := congrArg Fin.val hij
      omega

lemma armWalk_isPath (h : IsPendantArm G v m arm) (k : Fin m) :
    (h.armWalk k).IsPath :=
  Walk.IsPath.mk' (h.armWalkAux_support_nodup k.val k.isLt)

/-- Subwalk `arm i — ⋯ — arm (i + d)` along the arm, of length `d`. -/
def armSubwalkAux (h : IsPendantArm G v m arm) (i : ℕ) :
    (d : ℕ) → (hd : i + d < m) → G.Walk (arm ⟨i, by omega⟩) (arm ⟨i + d, hd⟩)
  | 0, _hd => Walk.nil
  | d + 1, hd =>
    (h.armSubwalkAux i d (Nat.lt_of_succ_lt hd)).concat (h.adj_succ hd)

lemma armSubwalkAux_length (h : IsPendantArm G v m arm) (i d : ℕ) (hd : i + d < m) :
    (h.armSubwalkAux i d hd).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [armSubwalkAux, Walk.length_concat, ih (Nat.lt_of_succ_lt hd)]

/-- **Path Avoidance Lemma**: In a tree `G`, for any vertex `x` outside `range(arm)`, the unique
simple path from `x` to `v` is completely disjoint from `range(arm)`. -/
lemma not_mem_arm_of_isPath_to_root [DecidableEq V] (hG : G.IsTree)
    (h : IsPendantArm G v m arm) {x : V} (hx : ∀ i : Fin m, x ≠ arm i)
    {q : G.Walk x v} (hq : q.IsPath) :
    ∀ i : Fin m, arm i ∉ q.support := by
  by_contra hex
  push Not at hex
  let S : Finset (Fin m) := Finset.univ.filter (fun i => arm i ∈ q.support)
  have hS_nonempty : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hex
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : Fin m := S.max' hS_nonempty
  have hk_S : k ∈ S := Finset.max'_mem S hS_nonempty
  have hk_mem : arm k ∈ q.support := (Finset.mem_filter.mp hk_S).2
  let q₁ : G.Walk x (arm k) := q.takeUntil (arm k) hk_mem
  let q₂ : G.Walk (arm k) v := q.dropUntil (arm k) hk_mem
  have happ : q₁.append q₂ = q := Walk.take_spec q hk_mem
  have hq₂_path : q₂.IsPath := hq.dropUntil hk_mem
  have hq₂_eq : q₂ = (h.armWalk k).reverse :=
    (hG.existsUnique_path (arm k) v).unique hq₂_path (h.armWalk_isPath k).reverse
  have hnotnil : ¬q₁.reverse.Nil := Walk.not_nil_of_ne (hx k).symm
  let u : V := q₁.reverse.snd
  have hadj_ku : G.Adj (arm k) u := q₁.reverse.adj_snd hnotnil
  have hu_ne_ak : u ≠ arm k := hadj_ku.ne'
  have hu_mem_q₁ : u ∈ q₁.support := by
    have hmem_rev : u ∈ q₁.reverse.support := q₁.reverse.getVert_mem_support 1
    rwa [Walk.support_reverse, List.mem_reverse] at hmem_rev
  have hu_not_tail : u ∉ q₂.support.tail := by
    have hnodup : (q₁.append q₂).support.Nodup :=
      Eq.mp (congrArg (fun w => w.support.Nodup) happ.symm) hq.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnodup
    exact fun htail => hnodup.2.2 u hu_mem_q₁ u htail rfl
  rcases (h.adj_iff k u).mp hadj_ku with ⟨_, h_uv⟩ | ⟨i', hi', h_ui⟩ | ⟨i', hi', h_ui⟩
  · have hv_mem : u ∈ q₂.support := by rw [h_uv]; exact q₂.end_mem_support
    rw [← Walk.cons_tail_support q₂, List.mem_cons] at hv_mem
    exact hu_not_tail (hv_mem.resolve_left hu_ne_ak)
  · have hi'_mem_arm : arm i' ∈ (h.armWalk k).support := by
      unfold armWalk
      rw [h.armWalkAux_support_mem]
      exact Or.inr ⟨i', by omega, rfl⟩
    have hi'_mem_q₂ : u ∈ q₂.support := by
      rw [h_ui, hq₂_eq, Walk.support_reverse, List.mem_reverse]
      exact hi'_mem_arm
    rw [← Walk.cons_tail_support q₂, List.mem_cons] at hi'_mem_q₂
    exact hu_not_tail (hi'_mem_q₂.resolve_left hu_ne_ak)
  · have hi'_in_q : arm i' ∈ q.support := by
      rw [← h_ui, ← happ, Walk.support_append, List.mem_append]
      exact Or.inl hu_mem_q₁
    have hi'_S : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'_in_q⟩
    have hle : i' ≤ k := Finset.le_max' S i' hi'_S
    have hle_val : i'.val ≤ k.val := hle
    omega

/-- Distance from any vertex `x ∉ range(arm)` to `arm k` equals `G.dist x v + (k + 1)`. -/
lemma dist_outside_arm [DecidableEq V] (hG : G.IsTree) (h : IsPendantArm G v m arm)
    {x : V} (hx : ∀ i : Fin m, x ≠ arm i) (k : Fin m) :
    G.dist x (arm k) = G.dist x v + (k.val + 1) := by
  obtain ⟨q, hq, hqlen⟩ := hG.connected.exists_path_of_dist x v
  have hdisj_arm := h.not_mem_arm_of_isPath_to_root hG hx hq
  let w := q.append (h.armWalk k)
  have hw_nodup : w.support.Nodup := by
    rw [Walk.support_append, List.nodup_append]
    refine ⟨hq.support_nodup, (h.armWalk_isPath k).support_nodup.tail, ?_⟩
    intro a ha b hb hab
    subst hab
    have htail_mem : a ∈ (h.armWalk k).support := List.mem_of_mem_tail hb
    unfold armWalk at htail_mem
    have hcons : (h.armWalkAux k.val k.isLt).support =
        v :: (h.armWalkAux k.val k.isLt).support.tail := (Walk.cons_tail_support _).symm
    have hnodup_arm := h.armWalkAux_support_nodup k.val k.isLt
    rw [hcons, List.nodup_cons] at hnodup_arm
    have ha_ne_v : a ≠ v := fun heq => hnodup_arm.1 (heq ▸ hb)
    rcases (h.armWalkAux_support_mem k.val k.isLt a).mp htail_mem with rfl | ⟨i, _, rfl⟩
    · exact ha_ne_v rfl
    · exact hdisj_arm i ha
  have hw_path : w.IsPath := Walk.IsPath.mk' hw_nodup
  rw [dist_eq_length_of_isPath hG hw_path, Walk.length_append, hqlen, h.armWalk_length]

/-- Distance from root `v` to `arm k` is `k + 1`. -/
lemma dist_root_arm (hG : G.IsTree) (h : IsPendantArm G v m arm) (k : Fin m) :
    G.dist v (arm k) = k.val + 1 :=
  dist_eq_length_of_isPath hG (h.armWalk_isPath k) ▸ h.armWalk_length k

/-- Distance between `arm i` and `arm j` (`i ≤ j`) is `j - i`. -/
lemma dist_arm_of_le (hG : G.IsTree) (h : IsPendantArm G v m arm) {i j : Fin m}
    (hij : i.val ≤ j.val) :
    G.dist (arm i) (arm j) = j.val - i.val := by
  apply le_antisymm
  · have hadd : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    have hd : i.val + (j.val - i.val) < m := hadd.symm ▸ j.isLt
    let w := (h.armSubwalkAux i.val (j.val - i.val) hd).copy
      (congrArg arm (Fin.ext rfl)) (congrArg arm (Fin.ext hadd))
    calc
      G.dist (arm i) (arm j) ≤ w.length := G.dist_le w
      _ = j.val - i.val := by rw [Walk.length_copy, h.armSubwalkAux_length]
  · have htri : G.dist v (arm j) ≤ G.dist v (arm i) + G.dist (arm i) (arm j) :=
      hG.connected.dist_triangle
    rw [h.dist_root_arm hG i, h.dist_root_arm hG j] at htri
    omega

/-- Exact transmission along any pendant arm:
`(π_G(arm k) : ℝ) = (π_G(v) : ℝ) + alphaVal |V| m (k + 1)`. -/
theorem transmission_arm_eq [Fintype V] [DecidableEq V] (hG : G.IsTree)
    (h : IsPendantArm G v m arm) (k : Fin m) :
    (transmission G (arm k) : ℝ) =
      (transmission G v : ℝ) + alphaVal (Fintype.card V) m (k.val + 1) := by
  let Aset : Finset V := Finset.univ.image arm
  let Rset : Finset V := Finset.univ \ Aset
  have hA_card : Aset.card = m := by
    rw [Finset.card_image_of_injective _ h.inj, Finset.card_univ, Fintype.card_fin]
  have hm_le_card : m ≤ Fintype.card V := by
    rw [← hA_card]
    exact Finset.card_le_univ Aset
  have hunion : Rset ∪ Aset = Finset.univ := by
    ext u
    by_cases hu : u ∈ Aset <;> simp [Rset, hu]
  have hdisj : Disjoint Rset Aset := Finset.sdiff_disjoint
  have hR_card : Rset.card = Fintype.card V - m := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hA_card, Finset.card_univ] at hc
    omega
  have hpart : ∀ u : V, (transmission G u : ℝ) =
      (∑ x ∈ Rset, (G.dist u x : ℝ)) + ∑ i : Fin m, (G.dist u (arm i) : ℝ) := by
    intro u
    unfold transmission
    rw [Nat.cast_sum, ← hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ heq => h.inj heq)]
  rw [hpart (arm k), hpart v]
  have hR_sum : ∑ x ∈ Rset, (G.dist (arm k) x : ℝ) =
      (∑ x ∈ Rset, (G.dist v x : ℝ)) + ((Fintype.card V : ℝ) - (m : ℝ)) * ((k.val : ℝ) + 1) := by
    have hterm : ∀ x ∈ Rset, (G.dist (arm k) x : ℝ) = (G.dist v x : ℝ) + ((k.val : ℝ) + 1) := by
      intro x hx
      have hx_not : ∀ i : Fin m, x ≠ arm i := by
        intro i hxeq
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxeq.symm⟩)
      rw [G.dist_comm (u := arm k) (v := x), G.dist_comm (u := v) (v := x),
        h.dist_outside_arm hG hx_not k]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hR_card,
      nsmul_eq_mul, Nat.cast_sub hm_le_card]
  have hA_diff : ∑ i : Fin m, ((G.dist (arm k) (arm i) : ℝ) - (G.dist v (arm i) : ℝ)) =
      -((k.val : ℝ) + 1) - ((m : ℝ) - ((k.val : ℝ) + 1)) * ((k.val : ℝ) + 1) := by
    have hbij : ∑ i : Fin m, ((G.dist (arm k) (arm i) : ℝ) - (G.dist v (arm i) : ℝ)) =
        ∑ t ∈ Finset.range m,
          if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.dist_root_arm hG i]
      by_cases hik : i.val ≤ k.val
      · simp only [hik, ↓reduceIte]
        rw [G.dist_comm (u := arm k) (v := arm i), h.dist_arm_of_le hG hik, Nat.cast_sub hik]
        push_cast
        ring
      · have hki : k.val ≤ i.val := by omega
        simp only [hik, ↓reduceIte]
        rw [h.dist_arm_of_le hG hki, Nat.cast_sub hki]
        push_cast
        ring
    rw [hbij]
    have hrange_split : Finset.range (k.val + 1) ∪ Finset.Ico (k.val + 1) m = Finset.range m := by
      ext t
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have hklt := k.isLt
      omega
    have hdisj_rk : Disjoint (Finset.range (k.val + 1)) (Finset.Ico (k.val + 1) m) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [← hrange_split, Finset.sum_union hdisj_rk]
    have hlow : ∑ t ∈ Finset.range (k.val + 1),
        (if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1)) =
          -((k.val : ℝ) + 1) := by
      have h1 : ∀ t ∈ Finset.range (k.val + 1),
          (if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1)) =
            (k.val : ℝ) - 2 * (t : ℝ) - 1 := by
        intro t ht
        have htle : t ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
        simp [htle]
      rw [Finset.sum_congr rfl h1]
      set K := k.val
      suffices h2 : 2 * ∑ t ∈ Finset.range (K + 1), ((K : ℝ) - 2 * (t : ℝ) - 1) =
          -2 * ((K : ℝ) + 1) by linarith
      have hgauss : ∀ N : ℕ, 2 * ∑ t ∈ Finset.range N, (t : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          push_cast
          ring
      have hgK := hgauss (K + 1)
      have hlin : ∑ t ∈ Finset.range (K + 1), ((K : ℝ) - 2 * (t : ℝ) - 1) =
          ((K : ℝ) + 1) * ((K : ℝ) - 1) - 2 * ∑ t ∈ Finset.range (K + 1), (t : ℝ) := by
        have hrew : ∀ t : ℕ, (K : ℝ) - 2 * (t : ℝ) - 1 = ((K : ℝ) - 1) - 2 * (t : ℝ) :=
          fun _ => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      rw [hlin]
      push_cast at hgK
      linarith [show 2 * (((K : ℝ) + 1) * ((K : ℝ) - 1) - ((K : ℝ) + 1) * ((K : ℝ) + 1 - 1)) =
        -2 * ((K : ℝ) + 1) by ring]
    have hhigh : ∑ t ∈ Finset.Ico (k.val + 1) m,
        (if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1)) =
          -((m : ℝ) - ((k.val : ℝ) + 1)) * ((k.val : ℝ) + 1) := by
      have h1 : ∀ t ∈ Finset.Ico (k.val + 1) m,
          (if t ≤ k.val then ((k.val : ℝ) - 2 * (t : ℝ) - 1) else -((k.val : ℝ) + 1)) =
            -((k.val : ℝ) + 1) := by
        intro t ht
        have hgt : ¬t ≤ k.val := by have := (Finset.mem_Ico.mp ht).1; omega
        simp [hgt]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (Nat.succ_le_of_lt k.isLt)]
      push_cast
      ring
    rw [hlow, hhigh]
    ring
  unfold alphaVal
  have hsum_sub : (∑ i : Fin m, (G.dist (arm k) (arm i) : ℝ)) -
      (∑ i : Fin m, (G.dist v (arm i) : ℝ)) =
      ∑ i : Fin m, ((G.dist (arm k) (arm i) : ℝ) - (G.dist v (arm i) : ℝ)) :=
    (Finset.sum_sub_distrib _ _).symm
  push_cast
  linarith [show ((Fintype.card V : ℝ) - (m : ℝ)) * ((k.val : ℝ) + 1) +
      (-((k.val : ℝ) + 1) - ((m : ℝ) - ((k.val : ℝ) + 1)) * ((k.val : ℝ) + 1)) =
    ((k.val : ℝ) + 1) * ((Fintype.card V : ℝ) - 2 * (m : ℝ) - 1) + ((k.val : ℝ) + 1) ^ 2 by ring]

end IsPendantArm

end SinglePendantArm

section MergeTwoArms

/-- Two disjoint pendant arms `armA` (length `p`) and `armB` (length `q`, `1 ≤ q ≤ p`) attached at
the same branching vertex `v` (`3 ≤ T.degree v`). -/
structure PendantPair {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] where
  v : V
  p : ℕ
  q : ℕ
  hq : 1 ≤ q
  hqp : q ≤ p
  hv_deg : 3 ≤ T.degree v
  armA : Fin p → V
  armB : Fin q → V
  hA : IsPendantArm T v p armA
  hB : IsPendantArm T v q armB
  disj : ∀ (i : Fin p) (j : Fin q), armA i ≠ armB j

namespace PendantPair

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Leaf `armA (p - 1)` of the `p`-arm. -/
def aLast (P : PendantPair T) : V :=
  P.armA ⟨P.p - 1, Nat.sub_lt P.hA.pos Nat.zero_lt_one⟩

/-- First vertex `armB 0` of the `q`-arm. -/
def bFirst (P : PendantPair T) : V :=
  P.armB ⟨0, P.hB.pos⟩

/-- The merged graph `T' = (T \ {v, bFirst}) ∪ {aLast, bFirst}`. -/
def mergedGraph (P : PendantPair T) : SimpleGraph V :=
  T.deleteEdges {s(P.v, P.bFirst)} ⊔ SimpleGraph.edge P.aLast P.bFirst

instance (P : PendantPair T) : DecidableRel P.mergedGraph.Adj := by
  unfold mergedGraph
  infer_instance

/-- Concatenated arm `armC : Fin (p + q) → V`. -/
def armC (P : PendantPair T) (k : Fin (P.p + P.q)) : V :=
  if hk : k.val < P.p then P.armA ⟨k.val, hk⟩
  else P.armB ⟨k.val - P.p, by omega⟩

/-- Complement vertex set `R = V \ (range(armA) ∪ range(armB))`. -/
def compFinset (P : PendantPair T) : Finset V :=
  Finset.univ \ ((Finset.univ.image P.armA) ∪ (Finset.univ.image P.armB))

/-- Excess branching degree `∑ u, (deg(u) - 2)`, which equals `0` iff `∀ u, deg(u) ≤ 2`. -/
def branchExcess {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] : ℕ :=
  ∑ u : W, (G.degree u - 2)

lemma aLast_ne_v (P : PendantPair T) : P.aLast ≠ P.v :=
  P.hA.ne_root _

lemma bFirst_ne_v (P : PendantPair T) : P.bFirst ≠ P.v :=
  P.hB.ne_root _

lemma aLast_ne_bFirst (P : PendantPair T) : P.aLast ≠ P.bFirst :=
  P.disj _ _

lemma not_adj_aLast_bFirst (P : PendantPair T) : ¬T.Adj P.aLast P.bFirst := by
  intro hadj
  rcases (P.hA.adj_iff _ P.bFirst).mp hadj with ⟨_, heq⟩ | ⟨i', _, heq⟩ | ⟨i', _, heq⟩
  · exact P.bFirst_ne_v heq
  · exact P.disj i' _ heq.symm
  · exact P.disj i' _ heq.symm

lemma armC_of_lt (P : PendantPair T) (k : Fin (P.p + P.q)) (hk : k.val < P.p) :
    P.armC k = P.armA ⟨k.val, hk⟩ := by
  simp [armC, hk]

lemma armC_of_ge (P : PendantPair T) (k : Fin (P.p + P.q)) (hk : ¬k.val < P.p) :
    P.armC k = P.armB ⟨k.val - P.p, by omega⟩ := by
  simp [armC, hk]

/-- `armC` is a valid pendant arm of length `p + q` attached at `v` in `P.mergedGraph`. -/
theorem isPendantArm_merged (P : PendantPair T) :
    IsPendantArm P.mergedGraph P.v (P.p + P.q) P.armC where
  pos := by have := P.hA.pos; omega
  inj := by
    intro k₁ k₂ heq
    by_cases hk1 : k₁.val < P.p <;> by_cases hk2 : k₂.val < P.p
    · rw [P.armC_of_lt k₁ hk1, P.armC_of_lt k₂ hk2] at heq
      have hfin := congrArg Fin.val (P.hA.inj heq)
      simp only at hfin
      exact Fin.ext hfin
    · rw [P.armC_of_lt k₁ hk1, P.armC_of_ge k₂ hk2] at heq
      exfalso; exact P.disj _ _ heq
    · rw [P.armC_of_ge k₁ hk1, P.armC_of_lt k₂ hk2] at heq
      exfalso; exact P.disj _ _ heq.symm
    · rw [P.armC_of_ge k₁ hk1, P.armC_of_ge k₂ hk2] at heq
      have hfin := P.hB.inj heq
      have hv : k₁.val - P.p = k₂.val - P.p := congrArg Fin.val hfin
      ext; omega
  ne_root := by
    intro k
    by_cases hk : k.val < P.p
    · rw [P.armC_of_lt k hk]; exact P.hA.ne_root _
    · rw [P.armC_of_ge k hk]; exact P.hB.ne_root _
  adj_iff := by
    intro k x
    have hp1 : 1 ≤ P.p := P.hA.pos
    have hq1 : 1 ≤ P.q := P.hq
    constructor
    · intro hadj
      unfold mergedGraph at hadj
      simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj] at hadj
      by_cases hk : k.val < P.p
      · rw [P.armC_of_lt k hk] at hadj
        rcases hadj with ⟨hadjT, _⟩ | ⟨⟨hk_eq, rfl⟩ | ⟨hk_eq, _⟩, _⟩
        · rcases (P.hA.adj_iff ⟨k.val, hk⟩ x).mp hadjT with
            ⟨hk0, rfl⟩ | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
          · exact Or.inl ⟨hk0, rfl⟩
          · exact Or.inr (Or.inl ⟨⟨i'.val, by omega⟩, hi', by
              simpa using (P.armC_of_lt ⟨i'.val, by omega⟩ i'.isLt).symm⟩)
          · exact Or.inr (Or.inr ⟨⟨i'.val, by omega⟩, hi', by
              simpa using (P.armC_of_lt ⟨i'.val, by omega⟩ i'.isLt).symm⟩)
        · have hk_val : k.val = P.p - 1 := congrArg Fin.val (P.hA.inj hk_eq)
          refine Or.inr (Or.inr ⟨⟨P.p, by omega⟩, by simp only; omega, ?_⟩)
          rw [P.armC_of_ge _ (by simp only; omega)]
          unfold bFirst
          congr 1; ext; simp
        · exfalso; exact P.disj ⟨k.val, hk⟩ ⟨0, hq1⟩ hk_eq
      · rw [P.armC_of_ge k hk] at hadj
        rcases hadj with ⟨hadjT, hnot_del⟩ | ⟨⟨hk_eq, _⟩ | ⟨hk_eq, rfl⟩, _⟩
        · rcases (P.hB.adj_iff ⟨k.val - P.p, by omega⟩ x).mp hadjT with
            ⟨hk0, rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
          · exfalso
            apply hnot_del
            right
            refine ⟨?_, rfl⟩
            unfold bFirst
            congr 1; ext; exact hk0
          · have hj_val : j'.val + 1 = k.val - P.p := hj'
            refine Or.inr (Or.inl ⟨⟨P.p + j'.val, by omega⟩, by simp only; omega, ?_⟩)
            rw [P.armC_of_ge _ (by simp only; omega)]
            congr 1; ext; simp only; omega
          · have hj_val : k.val - P.p + 1 = j'.val := hj'
            refine Or.inr (Or.inr ⟨⟨P.p + j'.val, by omega⟩, by simp only; omega, ?_⟩)
            rw [P.armC_of_ge _ (by simp only; omega)]
            congr 1; ext; simp only; omega
        · exfalso; exact P.disj _ _ hk_eq.symm
        · have hk_val : k.val - P.p = 0 := congrArg Fin.val (P.hB.inj hk_eq)
          refine Or.inr (Or.inl ⟨⟨P.p - 1, by omega⟩, by simp only; omega, ?_⟩)
          rw [P.armC_of_lt _ (by simp only; omega)]
          rfl
    · intro hcond
      unfold mergedGraph
      simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj]
      rcases hcond with ⟨hk0, rfl⟩ | ⟨k', hk', rfl⟩ | ⟨k', hk', rfl⟩
      · left
        have hk_lt : k.val < P.p := by omega
        rw [P.armC_of_lt k hk_lt]
        refine ⟨(P.hA.adj_iff ⟨k.val, hk_lt⟩ P.v).mpr (Or.inl ⟨hk0, rfl⟩), ?_⟩
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact P.hA.ne_root _ h1
        · exact P.disj _ _ h2
      · by_cases hk_lt : k.val < P.p
        · have hk'_lt : k'.val < P.p := by omega
          rw [P.armC_of_lt k hk_lt, P.armC_of_lt k' hk'_lt]
          left
          refine ⟨(P.hA.adj_iff ⟨k.val, hk_lt⟩ _).mpr
            (Or.inr (Or.inl ⟨⟨k'.val, hk'_lt⟩, hk', rfl⟩)), ?_⟩
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact P.hA.ne_root _ h1
          · exact P.disj _ _ h2
        · by_cases hk_eq : k.val = P.p
          · have hk'_lt : k'.val < P.p := by omega
            rw [P.armC_of_ge k hk_lt, P.armC_of_lt k' hk'_lt]
            right
            have hb_eq : P.armB ⟨k.val - P.p, by omega⟩ = P.bFirst := by
              unfold bFirst; congr 1; ext; simp only; omega
            have ha_eq : P.armA ⟨k'.val, hk'_lt⟩ = P.aLast := by
              unfold aLast; congr 1; ext; simp only; omega
            rw [hb_eq, ha_eq]
            exact ⟨Or.inr ⟨rfl, rfl⟩, P.aLast_ne_bFirst.symm⟩
          · have hk'_nlt : ¬k'.val < P.p := by omega
            rw [P.armC_of_ge k hk_lt, P.armC_of_ge k' hk'_nlt]
            left
            refine ⟨(P.hB.adj_iff ⟨k.val - P.p, by omega⟩ _).mpr
              (Or.inr (Or.inl ⟨⟨k'.val - P.p, by omega⟩, by simp only; omega, rfl⟩)), ?_⟩
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact P.hB.ne_root _ h1
            · exact P.hB.ne_root _ h2
      · by_cases hk'_lt : k'.val < P.p
        · have hk_lt : k.val < P.p := by omega
          rw [P.armC_of_lt k hk_lt, P.armC_of_lt k' hk'_lt]
          left
          refine ⟨(P.hA.adj_iff ⟨k.val, hk_lt⟩ _).mpr
            (Or.inr (Or.inr ⟨⟨k'.val, hk'_lt⟩, hk', rfl⟩)), ?_⟩
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact P.hA.ne_root _ h1
          · exact P.disj _ _ h2
        · by_cases hk'_eq : k'.val = P.p
          · have hk_lt : k.val < P.p := by omega
            rw [P.armC_of_lt k hk_lt, P.armC_of_ge k' hk'_lt]
            right
            have ha_eq : P.armA ⟨k.val, hk_lt⟩ = P.aLast := by
              unfold aLast; congr 1; ext; simp only; omega
            have hb_eq : P.armB ⟨k'.val - P.p, by omega⟩ = P.bFirst := by
              unfold bFirst; congr 1; ext; simp only; omega
            rw [ha_eq, hb_eq]
            exact ⟨Or.inl ⟨rfl, rfl⟩, P.aLast_ne_bFirst⟩
          · have hk_nlt : ¬k.val < P.p := by omega
            rw [P.armC_of_ge k hk_nlt, P.armC_of_ge k' hk'_lt]
            left
            refine ⟨(P.hB.adj_iff ⟨k.val - P.p, by omega⟩ _).mpr
              (Or.inr (Or.inr ⟨⟨k'.val - P.p, by omega⟩, by simp only; omega, rfl⟩)), ?_⟩
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact P.hB.ne_root _ h1
            · exact P.hB.ne_root _ h2

/-- `P.mergedGraph` is a tree whenever `T` is a tree. -/
theorem isTree_merged (P : PendantPair T) (hT : T.IsTree) : P.mergedGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hC := P.isPendantArm_merged
  have hreach_del : P.mergedGraph.Reachable P.v P.bFirst := by
    let kp : Fin (P.p + P.q) := ⟨P.p, by have := P.hq; omega⟩
    have hkp : P.armC kp = P.bFirst := by
      rw [P.armC_of_ge kp (by simp [kp])]
      unfold bFirst; congr 1; ext; simp [kp]
    exact hkp ▸ (hC.armWalk kp).reachable
  have hconn' : P.mergedGraph.Connected := by
    have : Nonempty V := hT.connected.nonempty
    refine Connected.mk fun x y => ?_
    obtain ⟨w⟩ := hT.connected x y
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hadj r ih =>
      refine Reachable.trans ?_ ih
      by_cases hdel : s(a, b) = s(P.v, P.bFirst)
      · rw [Sym2.eq_iff] at hdel
        rcases hdel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_del
        · exact hreach_del.symm
      · refine Adj.reachable ?_
        unfold mergedGraph
        rw [sup_adj, deleteEdges_adj]
        exact Or.inl ⟨hadj, by simpa using hdel⟩
  refine ⟨hconn', ?_⟩
  rw [Nat.card_eq_fintype_card, ← P.mergedGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, ← hT.card_edgeFinset]
  congr 1
  have he_del_mem : s(P.v, P.bFirst) ∈ T.edgeFinset :=
    T.mem_edgeFinset.mpr P.hB.adj_root_zero
  have he_add_not : s(P.aLast, P.bFirst) ∉ T.edgeFinset := by
    rw [T.mem_edgeFinset]
    exact P.not_adj_aLast_bFirst
  have hset : P.mergedGraph.edgeFinset =
      insert s(P.aLast, P.bFirst) (T.edgeFinset.erase s(P.v, P.bFirst)) := by
    ext e
    rcases e with ⟨x, y⟩
    rw [P.mergedGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase, T.mem_edgeFinset]
    change P.mergedGraph.Adj x y ↔
      s(x, y) = s(P.aLast, P.bFirst) ∨ (s(x, y) ≠ s(P.v, P.bFirst) ∧ T.Adj x y)
    unfold mergedGraph
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
    constructor
    · rintro (⟨hadj, hne_del⟩ | ⟨heq, _⟩)
      · exact Or.inr ⟨hne_del, hadj⟩
      · exact Or.inl (Sym2.eq_iff.mpr heq)
    · rintro (heq | ⟨hne_del, hadj⟩)
      · right
        refine ⟨Sym2.eq_iff.mp heq, ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact P.aLast_ne_bFirst
        · exact P.aLast_ne_bFirst.symm
      · exact Or.inl ⟨hadj, hne_del⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_erase_of_mem he_del_mem]
  · have hpos : 1 ≤ T.edgeFinset.card := Finset.one_le_card.mpr ⟨_, he_del_mem⟩
    omega
  · rw [Finset.mem_erase]
    exact fun h => he_add_not h.2

/-- Leaf `aLast` has degree `1` in `T`. -/
lemma degree_aLast_eq_one (P : PendantPair T) : T.degree P.aLast = 1 := by
  have hp1 : 1 ≤ P.p := P.hA.pos
  by_cases hp_eq : P.p = 1
  · have hset : T.neighborFinset P.aLast = {P.v} := by
      ext x
      rw [T.mem_neighborFinset, Finset.mem_singleton]
      unfold aLast
      rw [P.hA.adj_iff]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨i', hi', _⟩ | ⟨i', hi', _⟩)
        · rfl
        · simp only [hp_eq, Nat.sub_self] at hi'; omega
        · have := i'.isLt; simp only [hp_eq, Nat.sub_self] at hi'; omega
      · rintro rfl
        exact Or.inl ⟨by simp [hp_eq], rfl⟩
    rw [SimpleGraph.degree, hset, Finset.card_singleton]
  · let prev : Fin P.p := ⟨P.p - 2, by omega⟩
    have hset : T.neighborFinset P.aLast = {P.armA prev} := by
      ext x
      rw [T.mem_neighborFinset, Finset.mem_singleton]
      unfold aLast
      rw [P.hA.adj_iff]
      constructor
      · rintro (⟨h0, _⟩ | ⟨i', hi', rfl⟩ | ⟨i', hi', _⟩)
        · simp only at h0; omega
        · simp only at hi'
          congr 1; ext; dsimp [prev]; omega
        · have := i'.isLt; simp only at hi'; omega
      · rintro rfl
        exact Or.inr (Or.inl ⟨prev, by simp only [prev]; omega, rfl⟩)
    rw [SimpleGraph.degree, hset, Finset.card_singleton]

/-- Merging two pendant arms strictly reduces `branchExcess` by `1`. -/
theorem branchExcess_merged (P : PendantPair T) :
    branchExcess P.mergedGraph + 1 = branchExcess T := by
  have hnv : P.mergedGraph.neighborFinset P.v = (T.neighborFinset P.v).erase P.bFirst := by
    ext x
    rw [P.mergedGraph.mem_neighborFinset, Finset.mem_erase, T.mem_neighborFinset]
    unfold mergedGraph
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj]
    constructor
    · rintro (⟨hadj, hnot⟩ | ⟨heq, _⟩)
      · exact ⟨fun h => hnot (Or.inl ⟨trivial, h⟩), hadj⟩
      · exfalso
        rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact P.aLast_ne_v h1.symm
        · exact P.bFirst_ne_v h2.symm
    · rintro ⟨hne, hadj⟩
      refine Or.inl ⟨hadj, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact hne rfl
      · exact P.bFirst_ne_v h1.symm
  have hna : P.mergedGraph.neighborFinset P.aLast = insert P.bFirst (T.neighborFinset P.aLast) := by
    ext x
    rw [P.mergedGraph.mem_neighborFinset, Finset.mem_insert, T.mem_neighborFinset]
    unfold mergedGraph
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hadj
      · rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact Or.inl rfl
        · exfalso; exact P.aLast_ne_bFirst h1
    · rintro (rfl | hadj)
      · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, P.aLast_ne_bFirst⟩
      · refine Or.inl ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact P.aLast_ne_v h1
        · exact P.aLast_ne_bFirst h2
  have hnb : P.mergedGraph.neighborFinset P.bFirst =
      insert P.aLast ((T.neighborFinset P.bFirst).erase P.v) := by
    ext x
    rw [P.mergedGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, T.mem_neighborFinset]
    unfold mergedGraph
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj]
    constructor
    · rintro (⟨hadj, hnot⟩ | ⟨heq, _⟩)
      · exact Or.inr ⟨fun h => hnot (Or.inr ⟨trivial, h⟩), hadj⟩
      · rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exfalso; exact P.aLast_ne_bFirst h1.symm
        · exact Or.inl rfl
    · rintro (rfl | ⟨hne, hadj⟩)
      · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, P.aLast_ne_bFirst.symm⟩
      · refine Or.inl ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact P.bFirst_ne_v h1
        · exact hne rfl
  have hn_other : ∀ u : V, u ≠ P.v → u ≠ P.aLast → u ≠ P.bFirst →
      P.mergedGraph.neighborFinset u = T.neighborFinset u := by
    intro u huv hua hub
    ext x
    rw [P.mergedGraph.mem_neighborFinset, T.mem_neighborFinset]
    unfold mergedGraph
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, edge_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩)
      · exact hadj
      · exfalso; exact hua rfl
      · exfalso; exact hub rfl
    · intro hadj
      refine Or.inl ⟨hadj, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact huv rfl
      · exact hub rfl
  have hdeg_v : P.mergedGraph.degree P.v + 1 = T.degree P.v := by
    have hb_mem : P.bFirst ∈ T.neighborFinset P.v := (T.mem_neighborFinset _ _).mpr P.hB.adj_root_zero
    rw [SimpleGraph.degree, hnv, Finset.card_erase_of_mem hb_mem]
    have hpos : 1 ≤ T.degree P.v := by have := P.hv_deg; omega
    exact Nat.sub_add_cancel hpos
  have hdeg_a : P.mergedGraph.degree P.aLast = 2 := by
    have hb_not : P.bFirst ∉ T.neighborFinset P.aLast := by
      rw [T.mem_neighborFinset]; exact P.not_adj_aLast_bFirst
    rw [SimpleGraph.degree, hna, Finset.card_insert_of_notMem hb_not]
    exact congrArg (· + 1) P.degree_aLast_eq_one
  have hdeg_b : P.mergedGraph.degree P.bFirst = T.degree P.bFirst := by
    have hv_mem : P.v ∈ T.neighborFinset P.bFirst :=
      (T.mem_neighborFinset _ _).mpr P.hB.adj_root_zero.symm
    have ha_not : P.aLast ∉ (T.neighborFinset P.bFirst).erase P.v := by
      rw [Finset.mem_erase, T.mem_neighborFinset]
      exact fun h => P.not_adj_aLast_bFirst h.2.symm
    rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem ha_not,
      Finset.card_erase_of_mem hv_mem]
    have hpos : 1 ≤ T.degree P.bFirst := Finset.one_le_card.mpr ⟨_, hv_mem⟩
    exact Nat.sub_add_cancel hpos
  unfold branchExcess
  rw [← Finset.add_sum_erase _ (fun u => P.mergedGraph.degree u - 2) (Finset.mem_univ P.v),
    ← Finset.add_sum_erase _ (fun u => T.degree u - 2) (Finset.mem_univ P.v)]
  have hrest_eq : ∀ u ∈ (Finset.univ : Finset V).erase P.v,
      P.mergedGraph.degree u - 2 = T.degree u - 2 := by
    intro u hu
    have huv : u ≠ P.v := Finset.ne_of_mem_erase hu
    by_cases hua : u = P.aLast
    · subst hua
      rw [hdeg_a, P.degree_aLast_eq_one]
    · by_cases hub : u = P.bFirst
      · subst hub
        rw [hdeg_b]
      · have hfn := hn_other u huv hua hub
        have hd : P.mergedGraph.degree u = T.degree u := congrArg Finset.card hfn
        rw [hd]
  rw [Finset.sum_congr rfl hrest_eq]
  have hv3 := P.hv_deg
  omega

/-- On `R = P.compFinset`, transmissions increase uniformly by `p * q`. -/
theorem transmission_merged_on_comp (P : PendantPair T) (hT : T.IsTree)
    {x : V} (hx : x ∈ P.compFinset) :
    transmission P.mergedGraph x = transmission T x + P.p * P.q := by
  have hT' : P.mergedGraph.IsTree := P.isTree_merged hT
  have hC := P.isPendantArm_merged
  have hnotA : ∀ y ∈ P.compFinset, ∀ i : Fin P.p, y ≠ P.armA i := by
    intro y hy i heq
    exact (Finset.mem_sdiff.mp hy).2
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
  have hnotB : ∀ y ∈ P.compFinset, ∀ j : Fin P.q, y ≠ P.armB j := by
    intro y hy j heq
    exact (Finset.mem_sdiff.mp hy).2
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩))
  have hnotC : ∀ y ∈ P.compFinset, ∀ k : Fin (P.p + P.q), y ≠ P.armC k := by
    intro y hy k
    by_cases hk : k.val < P.p
    · rw [P.armC_of_lt k hk]; exact hnotA y hy ⟨k.val, hk⟩
    · rw [P.armC_of_ge k hk]; exact hnotB y hy ⟨k.val - P.p, by omega⟩
  let kp : Fin (P.p + P.q) := ⟨P.p, by have := P.hq; omega⟩
  have hkp : P.armC kp = P.bFirst := by
    rw [P.armC_of_ge kp (by simp [kp])]
    unfold bFirst; congr 1; ext; simp [kp]
  have hdist_R_to_v : ∀ y ∈ P.compFinset, P.mergedGraph.dist y P.v = T.dist y P.v := by
    intro y hy
    apply le_antisymm
    · obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist y P.v
      have hnoB := P.hB.not_mem_arm_of_isPath_to_root hT (hnotB y hy) hq ⟨0, P.hB.pos⟩
      have hedges : ∀ e ∈ q.edges, e ∈ P.mergedGraph.edgeSet := by
        intro e he
        have hadj_e : e ∈ T.edgeSet := q.edges_subset_edgeSet he
        rcases e with ⟨a, b⟩
        simp only [mem_edgeSet, mergedGraph, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
          Sym2.eq_iff] at hadj_e ⊢
        left
        refine ⟨hadj_e, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
        · exact hnoB (q.snd_mem_support_of_mem_edges he)
        · exact hnoB (q.fst_mem_support_of_mem_edges he)
      calc
        P.mergedGraph.dist y P.v ≤ (q.transfer P.mergedGraph hedges).length :=
          P.mergedGraph.dist_le _
        _ = T.dist y P.v := by rw [Walk.length_transfer, hqlen]
    · obtain ⟨q', hq', hq'len⟩ := hT'.connected.exists_path_of_dist y P.v
      have hnoB' : P.bFirst ∉ q'.support := hkp ▸ hC.not_mem_arm_of_isPath_to_root hT' (hnotC y hy) hq' kp
      have hedges : ∀ e ∈ q'.edges, e ∈ T.edgeSet := by
        intro e he
        have hadj_e : e ∈ P.mergedGraph.edgeSet := q'.edges_subset_edgeSet he
        rcases e with ⟨a, b⟩
        simp only [mem_edgeSet, mergedGraph, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
          edge_adj] at hadj_e ⊢
        rcases hadj_e with ⟨hadjT, _⟩ | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩
        · exact hadjT
        · exfalso; exact hnoB' (q'.snd_mem_support_of_mem_edges he)
        · exfalso; exact hnoB' (q'.fst_mem_support_of_mem_edges he)
      calc
        T.dist y P.v ≤ (q'.transfer T hedges).length := T.dist_le _
        _ = P.mergedGraph.dist y P.v := by rw [Walk.length_transfer, hq'len]
  have hdist_R_R : ∀ y ∈ P.compFinset, P.mergedGraph.dist x y = T.dist x y := by
    intro y hy
    apply le_antisymm
    · obtain ⟨qx, hqx, _⟩ := hT.connected.exists_path_of_dist x P.v
      obtain ⟨qy, hqy, _⟩ := hT.connected.exists_path_of_dist y P.v
      let r := (qx.append qy.reverse).toPath
      have hr_len : r.val.length = T.dist x y := (dist_eq_length_of_isPath hT r.isPath).symm
      have hnoB_x := P.hB.not_mem_arm_of_isPath_to_root hT (hnotB x hx) hqx ⟨0, P.hB.pos⟩
      have hnoB_y := P.hB.not_mem_arm_of_isPath_to_root hT (hnotB y hy) hqy ⟨0, P.hB.pos⟩
      have hnoB_r : P.bFirst ∉ r.val.support := by
        intro hmem
        have hsub := Walk.support_toPath_subset_support (qx.append qy.reverse) hmem
        rw [Walk.support_append, List.mem_append] at hsub
        rcases hsub with h1 | h2
        · exact hnoB_x h1
        · have h2' := List.mem_of_mem_tail h2
          rw [Walk.support_reverse, List.mem_reverse] at h2'
          exact hnoB_y h2'
      have hedges : ∀ e ∈ r.val.edges, e ∈ P.mergedGraph.edgeSet := by
        intro e he
        have hadj_e : e ∈ T.edgeSet := r.val.edges_subset_edgeSet he
        rcases e with ⟨a, b⟩
        simp only [mem_edgeSet, mergedGraph, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
          Sym2.eq_iff] at hadj_e ⊢
        left
        refine ⟨hadj_e, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
        · exact hnoB_r (r.val.snd_mem_support_of_mem_edges he)
        · exact hnoB_r (r.val.fst_mem_support_of_mem_edges he)
      calc
        P.mergedGraph.dist x y ≤ (r.val.transfer P.mergedGraph hedges).length :=
          P.mergedGraph.dist_le _
        _ = T.dist x y := by rw [Walk.length_transfer, hr_len]
    · obtain ⟨qx', hqx', _⟩ := hT'.connected.exists_path_of_dist x P.v
      obtain ⟨qy', hqy', _⟩ := hT'.connected.exists_path_of_dist y P.v
      let r' := (qx'.append qy'.reverse).toPath
      have hr'_len : r'.val.length = P.mergedGraph.dist x y :=
        (dist_eq_length_of_isPath hT' r'.isPath).symm
      have hnoB_x : P.bFirst ∉ qx'.support :=
        hkp ▸ hC.not_mem_arm_of_isPath_to_root hT' (hnotC x hx) hqx' kp
      have hnoB_y : P.bFirst ∉ qy'.support :=
        hkp ▸ hC.not_mem_arm_of_isPath_to_root hT' (hnotC y hy) hqy' kp
      have hnoB_r : P.bFirst ∉ r'.val.support := by
        intro hmem
        have hsub := Walk.support_toPath_subset_support (qx'.append qy'.reverse) hmem
        rw [Walk.support_append, List.mem_append] at hsub
        rcases hsub with h1 | h2
        · exact hnoB_x h1
        · have h2' := List.mem_of_mem_tail h2
          rw [Walk.support_reverse, List.mem_reverse] at h2'
          exact hnoB_y h2'
      have hedges : ∀ e ∈ r'.val.edges, e ∈ T.edgeSet := by
        intro e he
        have hadj_e : e ∈ P.mergedGraph.edgeSet := r'.val.edges_subset_edgeSet he
        rcases e with ⟨a, b⟩
        simp only [mem_edgeSet, mergedGraph, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
          edge_adj] at hadj_e ⊢
        rcases hadj_e with ⟨hadjT, _⟩ | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩
        · exact hadjT
        · exfalso; exact hnoB_r (r'.val.snd_mem_support_of_mem_edges he)
        · exfalso; exact hnoB_r (r'.val.fst_mem_support_of_mem_edges he)
      calc
        T.dist x y ≤ (r'.val.transfer T hedges).length := T.dist_le _
        _ = P.mergedGraph.dist x y := by rw [Walk.length_transfer, hr'_len]
  let Aset : Finset V := Finset.univ.image P.armA
  let Bset : Finset V := Finset.univ.image P.armB
  have hdisj_AB : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp huB
    exact P.disj i j heq.symm
  have hunion : P.compFinset ∪ (Aset ∪ Bset) = Finset.univ := by
    ext u
    by_cases hu : u ∈ Aset ∪ Bset <;> simp [compFinset, Aset, Bset, hu]
  have hdisj_R : Disjoint P.compFinset (Aset ∪ Bset) := Finset.sdiff_disjoint
  unfold transmission
  rw [← hunion, Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB,
    Finset.sum_union hdisj_R, Finset.sum_union hdisj_AB,
    Finset.sum_congr rfl (fun y hy => hdist_R_R y hy),
    Finset.sum_image (fun _ _ _ _ h => P.hA.inj h),
    Finset.sum_image (fun _ _ _ _ h => P.hA.inj h),
    Finset.sum_image (fun _ _ _ _ h => P.hB.inj h),
    Finset.sum_image (fun _ _ _ _ h => P.hB.inj h)]
  have hsumA : ∑ i : Fin P.p, P.mergedGraph.dist x (P.armA i) =
      ∑ i : Fin P.p, T.dist x (P.armA i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let ki : Fin (P.p + P.q) := ⟨i.val, by omega⟩
    have hki : P.armC ki = P.armA i := P.armC_of_lt ki i.isLt
    conv_lhs => rw [← hki]
    rw [hC.dist_outside_arm hT' (hnotC x hx) ki, hdist_R_to_v x hx,
      P.hA.dist_outside_arm hT (hnotA x hx) i]
  have hsumB : ∑ j : Fin P.q, P.mergedGraph.dist x (P.armB j) =
      (∑ j : Fin P.q, T.dist x (P.armB j)) + P.p * P.q := by
    have hterm : ∀ j : Fin P.q, P.mergedGraph.dist x (P.armB j) =
        T.dist x (P.armB j) + P.p := by
      intro j
      let kj : Fin (P.p + P.q) := ⟨P.p + j.val, by omega⟩
      have hkj : P.armC kj = P.armB j := by
        rw [P.armC_of_ge kj (by simp only [kj]; omega)]
        congr 1; ext; simp [kj]
      conv_lhs => rw [← hkj]
      rw [hC.dist_outside_arm hT' (hnotC x hx) kj, hdist_R_to_v x hx,
        P.hB.dist_outside_arm hT (hnotB x hx) j]
      dsimp [kj]
      omega
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm P.q P.p]
  rw [hsumA, hsumB]
  ring

/-- Exact identity for the change in `hittingTimeIndex` under pendant-path merging:
`HT(P.mergedGraph) - HT(T) = totalMergeDeltaHT P.compFinset z |V| P.p P.q P.compFinset.card`,
where `z x = π_T(x) - π_T(v)`. -/
theorem hittingTimeIndex_merged_sub (P : PendantPair T) (hT : T.IsTree) :
    let z : V → ℝ := fun x => (transmission T x : ℝ) - (transmission T P.v : ℝ)
    hittingTimeIndex P.mergedGraph - hittingTimeIndex T =
      totalMergeDeltaHT P.compFinset z (Fintype.card V) P.p P.q P.compFinset.card := by
  intro z
  have hT' : P.mergedGraph.IsTree := P.isTree_merged hT
  have hC := P.isPendantArm_merged
  set n := Fintype.card V
  set r := P.compFinset.card
  let Aset : Finset V := Finset.univ.image P.armA
  let Bset : Finset V := Finset.univ.image P.armB
  let Mset : Finset V := Aset ∪ Bset
  have hdisj_AB : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp huB
    exact P.disj i j heq.symm
  have hunion : P.compFinset ∪ Mset = Finset.univ := by
    ext u
    by_cases hu : u ∈ Mset <;> simp [compFinset, Mset, Aset, Bset, hu]
  have hdisj_R : Disjoint P.compFinset Mset := Finset.sdiff_disjoint
  have huniv_split : ∀ g : V → ℝ,
      ∑ u : V, g u = (∑ x ∈ P.compFinset, g x) + ∑ u ∈ Mset, g u := by
    intro g
    rw [← hunion, Finset.sum_union hdisj_R]
  have hA_card : Aset.card = P.p := by
    rw [Finset.card_image_of_injective _ P.hA.inj, Finset.card_univ, Fintype.card_fin]
  have hB_card : Bset.card = P.q := by
    rw [Finset.card_image_of_injective _ P.hB.inj, Finset.card_univ, Fintype.card_fin]
  have hM_card : Mset.card = P.p + P.q := by
    rw [Finset.card_union_of_disjoint hdisj_AB, hA_card, hB_card]
  have hn_eq : n = r + P.p + P.q := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_R, hM_card, Finset.card_univ] at hc
    omega
  have hv_in_R : P.v ∈ P.compFinset := by
    rw [compFinset, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ P.v, ?_⟩
    rw [Finset.mem_union]
    rintro (hA | hB)
    · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hA
      exact P.hA.ne_root i heq
    · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hB
      exact P.hB.ne_root j heq
  have hM_eq_C : Finset.univ.image P.armC = Mset := by
    ext u
    simp only [Mset, Aset, Bset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val < P.p
      · rw [P.armC_of_lt k hk]; exact Or.inl ⟨⟨k.val, hk⟩, rfl⟩
      · rw [P.armC_of_ge k hk]; exact Or.inr ⟨⟨k.val - P.p, by omega⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨⟨i.val, by omega⟩, P.armC_of_lt _ i.isLt⟩
      · refine ⟨⟨P.p + j.val, by omega⟩, ?_⟩
        rw [P.armC_of_ge _ (by simp only; omega)]
        congr 1; ext; simp
  have sum_fin_eq_Icc : ∀ (m : ℕ) (g : ℕ → ℝ),
      ∑ i : Fin m, g (i.val + 1) = ∑ t ∈ Finset.Icc 1 m, g t := by
    intro m g
    rw [Fin.sum_univ_eq_sum_range (fun t => g (t + 1))]
    have himg : (Finset.range m).image (· + 1) = Finset.Icc 1 m := by
      ext t
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨s, hs, rfl⟩; omega
      · rintro ⟨ht1, htm⟩; exact ⟨t - 1, by omega, by omega⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
  let φ : V → ℝ := fun u => (transmission T u : ℝ) - (transmission T P.v : ℝ)
  let ψ : V → ℝ := fun u => (transmission P.mergedGraph u : ℝ) - (transmission P.mergedGraph P.v : ℝ)
  have hψ_on_R : ∀ x ∈ P.compFinset, ψ x = z x := by
    intro x hx
    dsimp [ψ, z]
    rw [P.transmission_merged_on_comp hT hx, P.transmission_merged_on_comp hT hv_in_R]
    push_cast
    ring
  have hφ_on_A : ∀ i : Fin P.p, φ (P.armA i) = alphaVal n P.p (i.val + 1) := by
    intro i
    dsimp [φ]
    rw [P.hA.transmission_arm_eq hT i]
    ring
  have hφ_on_B : ∀ j : Fin P.q, φ (P.armB j) = betaVal n P.q (j.val + 1) := by
    intro j
    dsimp [φ]
    rw [P.hB.transmission_arm_eq hT j]
    unfold alphaVal betaVal
    ring
  have hψ_on_C : ∀ k : Fin (P.p + P.q), ψ (P.armC k) = gammaVal n P.p P.q (k.val + 1) := by
    intro k
    dsimp [ψ]
    rw [hC.transmission_arm_eq hT' k]
    unfold alphaVal gammaVal
    push_cast
    ring
  -- Step 1: Exact Wiener change
  have hW_diff : (wienerIndex P.mergedGraph : ℝ) - (wienerIndex T : ℝ) =
      ((r : ℝ) - 1) * (P.p : ℝ) * (P.q : ℝ) := by
    have h2W : 2 * ((wienerIndex P.mergedGraph : ℝ) - (wienerIndex T : ℝ)) =
        (∑ u : V, ((transmission P.mergedGraph u : ℝ) - (transmission T u : ℝ))) := by
      have hw1 : 2 * (wienerIndex P.mergedGraph : ℝ) = ∑ u : V, (transmission P.mergedGraph u : ℝ) := by
        exact_mod_cast two_mul_wienerIndex_eq_sum P.mergedGraph
      have hw2 : 2 * (wienerIndex T : ℝ) = ∑ u : V, (transmission T u : ℝ) := by
        exact_mod_cast two_mul_wienerIndex_eq_sum T
      rw [Finset.sum_sub_distrib]
      linarith
    rw [huniv_split (fun u => (transmission P.mergedGraph u : ℝ) - (transmission T u : ℝ))] at h2W
    have hR_part : ∑ x ∈ P.compFinset, ((transmission P.mergedGraph x : ℝ) - (transmission T x : ℝ)) =
        (r : ℝ) * (P.p : ℝ) * (P.q : ℝ) := by
      have ht : ∀ x ∈ P.compFinset,
          (transmission P.mergedGraph x : ℝ) - (transmission T x : ℝ) = (P.p : ℝ) * (P.q : ℝ) := by
        intro x hx
        rw [P.transmission_merged_on_comp hT hx]
        push_cast; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      ring
    have hM_part : ∑ u ∈ Mset, ((transmission P.mergedGraph u : ℝ) - (transmission T u : ℝ)) =
        ((P.p : ℝ) + (P.q : ℝ)) * ((P.p : ℝ) * (P.q : ℝ)) +
          ((∑ k ∈ Finset.Icc 1 (P.p + P.q), gammaVal n P.p P.q k) -
            (∑ i ∈ Finset.Icc 1 P.p, alphaVal n P.p i) -
            (∑ j ∈ Finset.Icc 1 P.q, betaVal n P.q j)) := by
      rw [Finset.sum_sub_distrib]
      have hM1 : ∑ u ∈ Mset, (transmission P.mergedGraph u : ℝ) =
          ((P.p : ℝ) + (P.q : ℝ)) * ((transmission T P.v : ℝ) + (P.p : ℝ) * (P.q : ℝ)) +
            ∑ k ∈ Finset.Icc 1 (P.p + P.q), gammaVal n P.p P.q k := by
        rw [← hM_eq_C, Finset.sum_image (fun _ _ _ _ h => hC.inj h)]
        have ht : ∀ k : Fin (P.p + P.q), (transmission P.mergedGraph (P.armC k) : ℝ) =
            ((transmission T P.v : ℝ) + (P.p : ℝ) * (P.q : ℝ)) + gammaVal n P.p P.q (k.val + 1) := by
          intro k
          have hc := hψ_on_C k
          dsimp [ψ] at hc
          rw [P.transmission_merged_on_comp hT hv_in_R] at hc
          push_cast at hc
          linarith
        rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, sum_fin_eq_Icc]
      have hM2 : ∑ u ∈ Mset, (transmission T u : ℝ) =
          ((P.p : ℝ) + (P.q : ℝ)) * (transmission T P.v : ℝ) +
            (∑ i ∈ Finset.Icc 1 P.p, alphaVal n P.p i) +
            (∑ j ∈ Finset.Icc 1 P.q, betaVal n P.q j) := by
        rw [Finset.sum_union hdisj_AB,
          Finset.sum_image (fun _ _ _ _ h => P.hA.inj h),
          Finset.sum_image (fun _ _ _ _ h => P.hB.inj h)]
        have hA1 : ∀ i : Fin P.p, (transmission T (P.armA i) : ℝ) =
            (transmission T P.v : ℝ) + alphaVal n P.p (i.val + 1) := by
          intro i; have := hφ_on_A i; dsimp [φ] at this; linarith
        have hB1 : ∀ j : Fin P.q, (transmission T (P.armB j) : ℝ) =
            (transmission T P.v : ℝ) + betaVal n P.q (j.val + 1) := by
          intro j; have := hφ_on_B j; dsimp [φ] at this; linarith
        rw [Finset.sum_congr rfl fun i _ => hA1 i, Finset.sum_congr rfl fun j _ => hB1 j,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, sum_fin_eq_Icc, sum_fin_eq_Icc]
        ring
      rw [hM1, hM2]
      ring
    have hpoly := sum_gamma_sub_alpha_beta (p := P.p) (q := P.q) (r := r) hn_eq
    rw [hR_part, hM_part, hpoly] at h2W
    linarith [
      show (r : ℝ) * (P.p : ℝ) * (P.q : ℝ) +
          (((P.p : ℝ) + (P.q : ℝ)) * ((P.p : ℝ) * (P.q : ℝ)) +
            (P.p : ℝ) * (P.q : ℝ) * ((r : ℝ) - (P.p : ℝ) - (P.q : ℝ) - 2)) =
        2 * (((r : ℝ) - 1) * (P.p : ℝ) * (P.q : ℝ)) by ring]
  -- Step 2: Exact Gini change
  have hM_disc : ∀ w : ℝ,
      (∑ u ∈ Mset, |w - ψ u|) - (∑ u ∈ Mset, |w - φ u|) = mergeDiscrepancy n P.p P.q w := by
    intro w
    have h1 : ∑ u ∈ Mset, |w - ψ u| = ∑ k ∈ Finset.Icc 1 (P.p + P.q), |w - gammaVal n P.p P.q k| := by
      rw [← hM_eq_C, Finset.sum_image (fun _ _ _ _ h => hC.inj h)]
      simp_rw [hψ_on_C]
      exact sum_fin_eq_Icc (P.p + P.q) (fun t => |w - gammaVal n P.p P.q t|)
    have h2 : ∑ u ∈ Mset, |w - φ u| =
        (∑ i ∈ Finset.Icc 1 P.p, |w - alphaVal n P.p i|) +
          (∑ j ∈ Finset.Icc 1 P.q, |w - betaVal n P.q j|) := by
      rw [Finset.sum_union hdisj_AB,
        Finset.sum_image (fun _ _ _ _ h => P.hA.inj h),
        Finset.sum_image (fun _ _ _ _ h => P.hB.inj h)]
      simp_rw [hφ_on_A, hφ_on_B]
      rw [sum_fin_eq_Icc P.p (fun t => |w - alphaVal n P.p t|),
        sum_fin_eq_Icc P.q (fun t => |w - betaVal n P.q t|)]
    rw [h1, h2]
    unfold mergeDiscrepancy
    ring
  have hG_diff : transmissionGini P.mergedGraph - transmissionGini T =
      (∑ x ∈ P.compFinset, mergeDiscrepancy n P.p P.q (z x)) +
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc 1 (P.p + P.q), mergeDiscrepancy n P.p P.q (gammaVal n P.p P.q k)) +
          (∑ i ∈ Finset.Icc 1 P.p, mergeDiscrepancy n P.p P.q (alphaVal n P.p i)) +
          (∑ j ∈ Finset.Icc 1 P.q, mergeDiscrepancy n P.p P.q (betaVal n P.q j))) := by
    have hG1 : transmissionGini P.mergedGraph = (1 / 2 : ℝ) * ∑ u : V, ∑ w : V, |ψ u - ψ w| := by
      unfold transmissionGini
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp [ψ]; ring_nf
    have hG2 : transmissionGini T = (1 / 2 : ℝ) * ∑ u : V, ∑ w : V, |φ u - φ w| := by
      unfold transmissionGini
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      dsimp [φ]; ring_nf
    rw [hG1, hG2]
    have split_double : ∀ (f : V → ℝ),
        ∑ u : V, ∑ w : V, |f u - f w| =
          (∑ x ∈ P.compFinset, ∑ y ∈ P.compFinset, |f x - f y|) +
          2 * (∑ x ∈ P.compFinset, ∑ u ∈ Mset, |f x - f u|) +
          (∑ u ∈ Mset, ∑ w ∈ Mset, |f u - f w|) := by
      intro f
      rw [huniv_split (fun u => ∑ w : V, |f u - f w|)]
      have hr1 : ∀ x ∈ P.compFinset, ∑ w : V, |f x - f w| =
          (∑ y ∈ P.compFinset, |f x - f y|) + ∑ u ∈ Mset, |f x - f u| :=
        fun x _ => huniv_split (fun w => |f x - f w|)
      have hm1 : ∀ u ∈ Mset, ∑ w : V, |f u - f w| =
          (∑ x ∈ P.compFinset, |f u - f x|) + ∑ w ∈ Mset, |f u - f w| :=
        fun u _ => huniv_split (fun w => |f u - f w|)
      rw [Finset.sum_congr rfl hr1, Finset.sum_congr rfl hm1,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hcomm_RM : ∑ u ∈ Mset, ∑ x ∈ P.compFinset, |f u - f x| =
          ∑ x ∈ P.compFinset, ∑ u ∈ Mset, |f x - f u| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => abs_sub_comm _ _
      rw [hcomm_RM]
      ring
    rw [split_double ψ, split_double φ]
    have hRR_eq : ∑ x ∈ P.compFinset, ∑ y ∈ P.compFinset, |ψ x - ψ y| =
        ∑ x ∈ P.compFinset, ∑ y ∈ P.compFinset, |φ x - φ y| := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [hψ_on_R x hx, hψ_on_R y hy]
    have hRM_diff : (∑ x ∈ P.compFinset, ∑ u ∈ Mset, |ψ x - ψ u|) -
        (∑ x ∈ P.compFinset, ∑ u ∈ Mset, |φ x - φ u|) =
        ∑ x ∈ P.compFinset, mergeDiscrepancy n P.p P.q (z x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_congr rfl fun u _ => by rw [hψ_on_R x hx]]
      exact hM_disc (z x)
    have hMM_diff : (∑ u ∈ Mset, ∑ w ∈ Mset, |ψ u - ψ w|) -
        (∑ u ∈ Mset, ∑ w ∈ Mset, |φ u - φ w|) =
        (∑ u ∈ Mset, mergeDiscrepancy n P.p P.q (ψ u)) +
          ∑ u ∈ Mset, mergeDiscrepancy n P.p P.q (φ u) := by
      have hmid_comm : ∑ u ∈ Mset, ∑ w ∈ Mset, |ψ u - φ w| =
          ∑ w ∈ Mset, ∑ u ∈ Mset, |φ w - ψ u| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => abs_sub_comm _ _
      have h1 : ∑ u ∈ Mset, mergeDiscrepancy n P.p P.q (ψ u) =
          (∑ u ∈ Mset, ∑ w ∈ Mset, |ψ u - ψ w|) - ∑ u ∈ Mset, ∑ w ∈ Mset, |ψ u - φ w| := by
        simp_rw [← hM_disc]
        exact Finset.sum_sub_distrib _ _
      have h2 : ∑ w ∈ Mset, mergeDiscrepancy n P.p P.q (φ w) =
          (∑ w ∈ Mset, ∑ u ∈ Mset, |φ w - ψ u|) - ∑ w ∈ Mset, ∑ u ∈ Mset, |φ w - φ u| := by
        simp_rw [← hM_disc]
        exact Finset.sum_sub_distrib _ _
      linarith
    have hM_psi : ∑ u ∈ Mset, mergeDiscrepancy n P.p P.q (ψ u) =
        ∑ k ∈ Finset.Icc 1 (P.p + P.q), mergeDiscrepancy n P.p P.q (gammaVal n P.p P.q k) := by
      rw [← hM_eq_C, Finset.sum_image (fun _ _ _ _ h => hC.inj h)]
      simp_rw [hψ_on_C]
      exact sum_fin_eq_Icc (P.p + P.q) (fun t => mergeDiscrepancy n P.p P.q (gammaVal n P.p P.q t))
    have hM_phi : ∑ u ∈ Mset, mergeDiscrepancy n P.p P.q (φ u) =
        (∑ i ∈ Finset.Icc 1 P.p, mergeDiscrepancy n P.p P.q (alphaVal n P.p i)) +
          (∑ j ∈ Finset.Icc 1 P.q, mergeDiscrepancy n P.p P.q (betaVal n P.q j)) := by
      rw [Finset.sum_union hdisj_AB,
        Finset.sum_image (fun _ _ _ _ h => P.hA.inj h),
        Finset.sum_image (fun _ _ _ _ h => P.hB.inj h)]
      simp_rw [hφ_on_A, hφ_on_B]
      rw [sum_fin_eq_Icc P.p (fun t => mergeDiscrepancy n P.p P.q (alphaVal n P.p t)),
        sum_fin_eq_Icc P.q (fun t => mergeDiscrepancy n P.p P.q (betaVal n P.q t))]
    rw [hM_psi, hM_phi] at hMM_diff
    linarith
  rw [hittingTimeIndex_eq_wiener_add_transmissionGini hT',
    hittingTimeIndex_eq_wiener_add_transmissionGini hT]
  unfold totalMergeDeltaHT
  have hW_mul : ((n : ℝ) - 1) * (wienerIndex P.mergedGraph : ℝ) -
      ((n : ℝ) - 1) * (wienerIndex T : ℝ) =
      ((n : ℝ) - 1) * ((r : ℝ) - 1) * (P.p : ℝ) * (P.q : ℝ) := by
    calc
      ((n : ℝ) - 1) * (wienerIndex P.mergedGraph : ℝ) - ((n : ℝ) - 1) * (wienerIndex T : ℝ)
        = ((n : ℝ) - 1) * ((wienerIndex P.mergedGraph : ℝ) - (wienerIndex T : ℝ)) :=
          (mul_sub _ _ _).symm
      _ = ((n : ℝ) - 1) * ((r : ℝ) - 1) * (P.p : ℝ) * (P.q : ℝ) := by
          rw [hW_diff]; ring
  linarith

end PendantPair

end MergeTwoArms

end HittingTimeIndex
