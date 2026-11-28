/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import HittingTimeIndex.StarMin
public import HittingTimeIndex.PendantMerge
public import Mathlib.Combinatorics.SimpleGraph.Hasse
/-!
# Resolution of the Path-Maximizer Conjecture for the Hitting Time Index of Trees

This file proves **Theorem 3**: among all finite trees `T` on `n = |V| ≥ 1` vertices, Palacios's
hitting time index `HT(T)` is maximized by the path graph `P_n = SimpleGraph.pathGraph n`, with
equality if and only if `T` is isomorphic to `P_n` (`Nonempty (T ≃g pathGraph n)`).

We also establish the exact closed-form formulas for `W(P_n)`, `G(π_{P_n})`, and `HT(P_n)` and
formalize the explicit `n = 36` counterexample showing that the Transmission Gini term `G(π_T)` is
not monotone under centroid pendant-path merging (`ΔG = -10 < 0` while `ΔHT = +1145 > 0`).
-/


@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeIndex

section PathGraphTreeAndIso

instance instDecidableRelPathGraphAdj (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b => decidable_of_iff (a.val + 1 = b.val ∨ b.val + 1 = a.val) pathGraph_adj.symm

/-- `SimpleGraph.pathGraph n` is a tree for every `n ≥ 1`. -/
theorem isTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected m, ?_⟩
  rw [Nat.card_eq_fintype_card, ← (pathGraph (m + 1)).edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : Fin m → Sym2 (Fin (m + 1)) := fun i =>
    s(⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · omega
  have hf_img : Finset.univ.image f = (pathGraph (m + 1)).edgeFinset := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset, mem_edgeSet,
      pathGraph_adj, f, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> omega
    · rintro (hab | hba)
      · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, hab⟩⟩
      · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, hba⟩⟩
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Any walk from inside a vertex list `L` to outside `L` crosses a boundary edge `x ~ y` with
`x ∈ L` and `y ∉ L`. -/
private lemma exists_boundary_adj_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List V) {a b : V} (q : G.Walk a b) (ha : a ∈ L) (hb : b ∉ L) :
    ∃ x y : V, x ∈ L ∧ y ∉ L ∧ G.Adj x y := by
  induction q with
  | nil => exact (hb ha).elim
  | @cons a c b hadj r ih =>
    by_cases hc : c ∈ L
    · exact ih hc hb
    · exact ⟨a, c, ha, hc, hadj⟩

/-- Every finite tree `T` with `∀ u, T.degree u ≤ 2` is isomorphic to `pathGraph |V|`. -/
theorem nonempty_iso_pathGraph_of_forall_degree_le_two
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ u : V, T.degree u ≤ 2) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases eq_or_lt_of_le hn1 with hcard1 | h2
  · -- `|V| = 1`: both graphs have empty edge sets
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp
  · -- `|V| ≥ 2`: trace a longest simple path starting from a leaf `u₀`
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨u₀, hu₀_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u_end, _, hu_max⟩ :=
      Finset.exists_max_image Finset.univ (fun w => T.dist u₀ w) ⟨u₀, Finset.mem_univ u₀⟩
    have hu_ne : u₀ ≠ u_end := by
      obtain ⟨v₁, hv₁⟩ := exists_ne u₀
      have hpos : 0 < T.dist u₀ v₁ := hT.connected.pos_dist_of_ne hv₁.symm
      have hle := hu_max v₁ (Finset.mem_univ v₁)
      intro heq
      rw [← heq, T.dist_self] at hle
      omega
    obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist u₀ u_end
    -- Every vertex of `V` lies in `p.support`
    have hall_mem : ∀ z : V, z ∈ p.support := by
      intro z
      by_contra hz_not
      obtain ⟨q⟩ := hT.connected u₀ z
      obtain ⟨x, y, hx_in, hy_not, hadj_xy⟩ :=
        exists_boundary_adj_of_walk p.support q p.start_mem_support hz_not
      by_cases hxu₀ : x = u₀
      · subst hxu₀
        have hnotnil : ¬p.Nil := Walk.not_nil_of_ne hu_ne
        have hadj_snd : T.Adj x p.snd := p.adj_snd hnotnil
        have hsnd_mem : p.snd ∈ p.support := p.getVert_mem_support 1
        have hy_ne_snd : y ≠ p.snd := fun heq => hy_not (heq ▸ hsnd_mem)
        have hsub : ({p.snd, y} : Finset V) ⊆ T.neighborFinset x := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwy
          · exact (T.mem_neighborFinset x p.snd).mpr hadj_snd
          · rw [Finset.mem_singleton.mp hwy]
            exact (T.mem_neighborFinset x y).mpr hadj_xy
        have hcard2 : 2 ≤ T.degree x := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hy_ne_snd.symm] at hc
          exact hc
        omega
      · by_cases hxe : x = u_end
        · subst hxe
          have hcat_path : (p.concat hadj_xy).IsPath := hp.concat hy_not hadj_xy
          have hdist_y : T.dist u₀ y = p.length + 1 := by
            rw [dist_eq_length_of_isPath hT hcat_path, Walk.length_concat]
          have hle := hu_max y (Finset.mem_univ y)
          omega
        · -- Internal vertex `x` of `p` would have 3 distinct neighbors `{w₁, w₂, y}`
          let p₁ := p.takeUntil x hx_in
          let p₂ := p.dropUntil x hx_in
          have happ : p₁.append p₂ = p := Walk.take_spec p hx_in
          have hnotnil₁ : ¬p₁.reverse.Nil := Walk.not_nil_of_ne hxu₀
          have hnotnil₂ : ¬p₂.Nil := Walk.not_nil_of_ne hxe
          let w₁ := p₁.reverse.snd
          let w₂ := p₂.snd
          have hadj₁ : T.Adj x w₁ := p₁.reverse.adj_snd hnotnil₁
          have hadj₂ : T.Adj x w₂ := p₂.adj_snd hnotnil₂
          have hw₁_p₁ : w₁ ∈ p₁.support := by
            have hm : w₁ ∈ p₁.reverse.support := p₁.reverse.getVert_mem_support 1
            rwa [Walk.support_reverse, List.mem_reverse] at hm
          have hw₂_tail : w₂ ∈ p₂.support.tail := p₂.snd_mem_tail_support hnotnil₂
          have hnodup : (p₁.append p₂).support.Nodup :=
            Eq.mp (congrArg (fun w => w.support.Nodup) happ.symm) hp.support_nodup
          rw [Walk.support_append, List.nodup_append] at hnodup
          have hw₁_ne_w₂ : w₁ ≠ w₂ := fun heq => hnodup.2.2 w₁ hw₁_p₁ w₂ hw₂_tail heq
          have hw₁_in_p : w₁ ∈ p.support := by
            rw [← happ, Walk.support_append, List.mem_append]; exact Or.inl hw₁_p₁
          have hw₂_in_p : w₂ ∈ p.support := by
            rw [← happ, Walk.support_append, List.mem_append]; exact Or.inr hw₂_tail
          have hw₁_ne_y : w₁ ≠ y := fun heq => hy_not (heq ▸ hw₁_in_p)
          have hw₂_ne_y : w₂ ≠ y := fun heq => hy_not (heq ▸ hw₂_in_p)
          have hsub3 : ({w₁, w₂, y} : Finset V) ⊆ T.neighborFinset x := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw | hw <;> rw [hw]
            · exact (T.mem_neighborFinset x w₁).mpr hadj₁
            · exact (T.mem_neighborFinset x w₂).mpr hadj₂
            · exact (T.mem_neighborFinset x y).mpr hadj_xy
          have hcard3 : 3 ≤ T.degree x := by
            have hc := Finset.card_le_card hsub3
            rw [← SimpleGraph.degree] at hc
            have h3 : ({w₁, w₂, y} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hw₂_ne_y]
              simp [hw₁_ne_w₂, hw₁_ne_y]
            omega
          have hdx := hdeg x
          omega
    -- Hence `p.length + 1 = Fintype.card V`
    have hplen_card : p.length + 1 = Fintype.card V := by
      have htoFin : p.support.toFinset = Finset.univ := by
        ext z; simp [hall_mem z]
      have hc := congrArg Finset.card htoFin
      rw [List.card_toFinset, List.dedup_eq_self.mpr hp.support_nodup, Walk.length_support,
        Finset.card_univ] at hc
      exact hc
    -- Use `p.pathGraphHom` + edge-count pigeonhole to get `pathGraph (p.length + 1) ≃g T`
    let hom := p.pathGraphHom
    have hhom_inj : Function.Injective hom := by
      intro i j hij
      have hiso := hp.pathGraphIsoToSubgraph.injective
      apply hiso
      ext
      exact hij
    have hbij : Function.Bijective hom := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hhom_inj, by rw [Fintype.card_fin, hplen_card]⟩
    let e := Equiv.ofBijective hom hbij
    -- Map on edges is injective from `(pathGraph (p.length + 1)).edgeFinset` into `T.edgeFinset`
    let emap : Sym2 (Fin (p.length + 1)) → Sym2 V := Sym2.map e
    have hemap_inj : Function.Injective emap := Sym2.map.injective e.injective
    have hemap_sub : (pathGraph (p.length + 1)).edgeFinset.image emap ⊆ T.edgeFinset := by
      intro ed hed
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hed
      rcases s with ⟨i, j⟩
      rw [mem_edgeFinset] at hs ⊢
      exact hom.map_rel hs
    have hP_tree : (pathGraph (p.length + 1)).IsTree := isTree_pathGraph (by omega)
    have hcard_edges_eq : ((pathGraph (p.length + 1)).edgeFinset.image emap).card =
        T.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ hemap_inj]
      have h1 := hP_tree.card_edgeFinset
      have h2' := hT.card_edgeFinset
      rw [Fintype.card_fin] at h1
      omega
    have hemap_eq : (pathGraph (p.length + 1)).edgeFinset.image emap = T.edgeFinset :=
      Finset.eq_of_subset_of_card_le hemap_sub hcard_edges_eq.ge
    have iso_len : pathGraph (p.length + 1) ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro i j
          constructor
          · intro hadjT
            have hmemT : emap s(i, j) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadjT
            rw [← hemap_eq, Finset.mem_image] at hmemT
            obtain ⟨s', hs', hs'_eq⟩ := hmemT
            have hs_eq : s' = s(i, j) := hemap_inj hs'_eq
            subst hs_eq
            exact (pathGraph (p.length + 1)).mem_edgeFinset.mp hs'
          · exact fun hadjP => hom.map_rel hadjP }
    have iso_card : pathGraph (p.length + 1) ≃g pathGraph (Fintype.card V) :=
      hplen_card ▸ SimpleGraph.Iso.refl
    exact ⟨iso_len.symm.trans iso_card⟩

/-- Conversely, every graph isomorphic to `pathGraph n` has all degrees `≤ 2`. -/
theorem forall_degree_le_two_of_iso_pathGraph
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (iso : T ≃g pathGraph (Fintype.card V)) :
    ∀ u : V, T.degree u ≤ 2 := by
  intro u
  set n := Fintype.card V
  let i : Fin n := iso u
  have hdeg_eq : T.degree u = (pathGraph n).degree i := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => iso w) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact iso.map_rel_iff.mpr hw
    · intro w₁ _ w₂ _ heq
      exact iso.injective heq
    · intro j hj
      refine ⟨iso.symm j, ?_, iso.apply_symm_apply j⟩
      rw [mem_neighborFinset] at hj ⊢
      exact iso.map_rel_iff.mp (by simpa [i] using hj)
  rw [hdeg_eq]
  -- On `pathGraph n`, neighbors of `i` have `val` in `{i.val - 1, i.val + 1}` (at most 2 values!)
  have hinj_val : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  have hsub_nat : ((pathGraph n).neighborFinset i).image Fin.val ⊆ {i.val - 1, i.val + 1} := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [mem_neighborFinset, pathGraph_adj] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    (pathGraph n).degree i = (((pathGraph n).neighborFinset i).image Fin.val).card :=
      (Finset.card_image_of_injective _ hinj_val).symm
    _ ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := Finset.card_le_card hsub_nat
    _ ≤ 2 := Finset.card_insert_le _ _

end PathGraphTreeAndIso

section ExtractPendantArm

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- The shadow subtree `branchSet T v ch = {y : V | d_T(v, y) = 1 + d_T(ch, y)}` of `ch` away from
its neighbor `v`. -/
noncomputable def branchSet (T : SimpleGraph V) (v ch : V) : Finset V :=
  Finset.univ.filter (fun y => T.dist v y = 1 + T.dist ch y)

omit [DecidableEq V] [DecidableRel T.Adj] in
lemma mem_branchSet_self {v ch : V} (hadj : T.Adj v ch) : ch ∈ branchSet T v ch := by
  simp [branchSet, T.dist_eq_one_iff_adj.mpr hadj]

omit [DecidableEq V] [DecidableRel T.Adj] in
lemma not_mem_branchSet_root (v ch : V) : v ∉ branchSet T v ch := by
  simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and, T.dist_self]
  omega

omit [DecidableRel T.Adj] in
/-- Across any edge `v ~ ch` in a tree `T`, `(π_T(ch) : ℤ) - (π_T(v) : ℤ) = |V| - 2 * |branchSet T v ch|`. -/
lemma transmission_sub_eq_card_sub_two_branchSet (hT : T.IsTree) {v ch : V} (hadj : T.Adj v ch) :
    (transmission T ch : ℤ) - (transmission T v : ℤ) =
      (Fintype.card V : ℤ) - 2 * ((branchSet T v ch).card : ℤ) := by
  unfold transmission
  push_cast
  rw [← Finset.sum_sub_distrib]
  let S := branchSet T v ch
  let Sc := Finset.univ \ S
  have hunion : S ∪ Sc = Finset.univ := by
    ext y; by_cases hy : y ∈ S <;> simp [Sc, hy]
  have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
  have hSc_card : Sc.card = Fintype.card V - S.card := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hc
    omega
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rw [← hunion, Finset.sum_union hdisj]
  have hS_val : ∀ y ∈ S, (T.dist ch y : ℤ) - (T.dist v y : ℤ) = -1 := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    omega
  have hSc_val : ∀ y ∈ Sc, (T.dist ch y : ℤ) - (T.dist v y : ℤ) = 1 := by
    intro y hy
    have hnot : T.dist v y ≠ 1 + T.dist ch y := by
      intro heq
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩)
    have hstep := hT.dist_eq_dist_add_one_of_adj y hadj
    rw [T.dist_comm (u := y) (v := v), T.dist_comm (u := y) (v := ch)] at hstep
    omega
  rw [Finset.sum_congr rfl hS_val, Finset.sum_congr rfl hSc_val,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hSc_card]
  dsimp [S] at hS_le ⊢
  omega

/-- Disjointness of `branchSet T v ch₁` and `branchSet T v ch₂` for distinct neighbors `ch₁ ≠ ch₂` of `v`. -/
lemma disjoint_branchSet (hT : T.IsTree) {v ch₁ ch₂ : V}
    (hadj₁ : T.Adj v ch₁) (hadj₂ : T.Adj v ch₂) (hne : ch₁ ≠ ch₂) :
    Disjoint (branchSet T v ch₁) (branchSet T v ch₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have hd₁ : T.dist v y = 1 + T.dist ch₁ y := (Finset.mem_filter.mp hy₁).2
  have hd₂ : T.dist v y = 1 + T.dist ch₂ y := (Finset.mem_filter.mp hy₂).2
  have hvy : v ≠ y := fun h => by subst h; simp at hd₁; omega
  obtain ⟨w₀, hw₀_mem, hw₀_dist, hothers⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hvy
  have hc₁ : ch₁ = w₀ := by
    by_contra hc
    have := hothers ch₁ ((T.mem_neighborFinset v ch₁).mpr hadj₁) hc
    omega
  have hc₂ : ch₂ = w₀ := by
    by_contra hc
    have := hothers ch₂ ((T.mem_neighborFinset v ch₂).mpr hadj₂) hc
    omega
  exact hne (hc₁.trans hc₂.symm)

/-- Partition of `Finset.univ.erase v` into `branchSet T v ch` over `ch ∈ T.neighborFinset v`. -/
lemma biUnion_branchSet_eq_erase (hT : T.IsTree) (v : V) :
    (T.neighborFinset v).biUnion (fun ch => branchSet T v ch) = (Finset.univ : Finset V).erase v := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨ch, _, hy⟩
    intro rfl
    exact not_mem_branchSet_root y ch hy
  · intro hyv
    obtain ⟨w₀, hw₀_mem, hw₀_dist, _⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hyv.symm
    exact ⟨w₀, hw₀_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩⟩

/-- **Geodesic Extraction of a Pendant Arm**:
If `T.Adj v ch` and every vertex in `S = branchSet T v ch` has degree `≤ 2`, then there exists
`arm : Fin S.card → V` satisfying `IsPendantArm T v S.card arm` and `Finset.univ.image arm = S`. -/
theorem extract_pendantArm (hT : T.IsTree) {v ch : V} (hadj : T.Adj v ch)
    (hdeg : ∀ y ∈ branchSet T v ch, T.degree y ≤ 2) :
    ∃ arm : Fin (branchSet T v ch).card → V,
      IsPendantArm T v (branchSet T v ch).card arm ∧
      Finset.univ.image arm = branchSet T v ch := by
  let S := branchSet T v ch
  set m := S.card
  have hch_S : ch ∈ S := mem_branchSet_self hadj
  have hm_pos : 1 ≤ m := Finset.one_le_card.mpr ⟨ch, hch_S⟩
  -- 1. Every `y ∈ S \ {ch}` has a unique parent `w₀ ∈ S` with `T.Adj y w₀` and `T.dist v w₀ + 1 = T.dist v y`.
  have parent_mem_S : ∀ y ∈ S, y ≠ ch →
      ∃ w₀ ∈ S, T.Adj y w₀ ∧ T.dist v w₀ + 1 = T.dist v y ∧
        ∀ w, T.Adj y w → w ≠ w₀ → T.dist v w = T.dist v y + 1 := by
    intro y hy hych
    have hvy_eq : T.dist v y = 1 + T.dist ch y := (Finset.mem_filter.mp hy).2
    have hchy_pos : 0 < T.dist ch y := hT.connected.pos_dist_of_ne hych.symm
    have hyv : y ≠ v := fun h => by subst h; simp at hvy_eq; omega
    obtain ⟨w₀, hw₀_mem, hw₀_dist, hothers⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hyv
    obtain ⟨u₀, hu₀_mem, hu₀_dist, _⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hych
    have hadj_yu₀ : T.Adj y u₀ := (T.mem_neighborFinset y u₀).mp hu₀_mem
    have hu₀_eq_w₀ : u₀ = w₀ := by
      by_contra hne
      have hfar := hothers u₀ hu₀_mem hne
      have htri : T.dist v u₀ ≤ T.dist v ch + T.dist ch u₀ := hT.connected.dist_triangle
      rw [T.dist_comm (u := u₀) (v := v), T.dist_comm (u := y) (v := v)] at hfar
      rw [T.dist_comm (u := u₀) (v := ch), T.dist_comm (u := y) (v := ch)] at hu₀_dist
      rw [T.dist_eq_one_iff_adj.mpr hadj] at htri
      omega
    subst hu₀_eq_w₀
    have hw₀_S : u₀ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, ?_⟩
      rw [T.dist_comm (u := u₀) (v := v)] at hw₀_dist
      rw [T.dist_comm (u := y) (v := v)] at hw₀_dist
      rw [T.dist_comm (u := u₀) (v := ch)] at hu₀_dist
      rw [T.dist_comm (u := y) (v := ch)] at hu₀_dist
      omega
    refine ⟨u₀, hw₀_S, hadj_yu₀, ?_, ?_⟩
    · simpa [T.dist_comm] using hw₀_dist
    · intro w hadj_yw hw_ne
      simpa [T.dist_comm] using hothers w ((T.mem_neighborFinset y w).mpr hadj_yw) hw_ne
  -- 2. Any neighbor `z` of `y ∈ S` with `T.dist v z = T.dist v y + 1` also belongs to `S`.
  have child_mem_S : ∀ y ∈ S, ∀ z : V, T.Adj y z → T.dist v z = T.dist v y + 1 → z ∈ S := by
    intro y hy z hadj_yz hdz
    have hvy_eq : T.dist v y = 1 + T.dist ch y := (Finset.mem_filter.mp hy).2
    have htri1 : T.dist v z ≤ T.dist v ch + T.dist ch z := hT.connected.dist_triangle
    have htri2 : T.dist ch z ≤ T.dist ch y + T.dist y z := hT.connected.dist_triangle
    rw [T.dist_eq_one_iff_adj.mpr hadj] at htri1
    rw [T.dist_eq_one_iff_adj.mpr hadj_yz] at htri2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
  -- 3. `T.dist v` is injective on `S`.
  have dist_inj_S : ∀ d : ℕ, ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      T.dist v y₁ = d → T.dist v y₂ = d → y₁ = y₂ := by
    intro d
    induction d with
    | zero =>
      intro y₁ hy₁ _ _ hd₁ _
      have := (Finset.mem_filter.mp hy₁).2
      omega
    | succ d ih =>
      intro y₁ hy₁ y₂ hy₂ hd₁ hd₂
      rcases eq_or_ne d 0 with rfl | hd_pos
      · have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have hc1 : T.dist ch y₁ = 0 := by omega
        have hc2 : T.dist ch y₂ = 0 := by omega
        rw [← hT.connected.dist_eq_zero_iff.mp hc1, ← hT.connected.dist_eq_zero_iff.mp hc2]
      · have hy₁_ch : y₁ ≠ ch := fun h => by
          subst h; rw [T.dist_eq_one_iff_adj.mpr hadj] at hd₁; omega
        have hy₂_ch : y₂ ≠ ch := fun h => by
          subst h; rw [T.dist_eq_one_iff_adj.mpr hadj] at hd₂; omega
        obtain ⟨w₁, hw₁_S, hadj₁, hdw₁, _⟩ := parent_mem_S y₁ hy₁ hy₁_ch
        obtain ⟨w₂, hw₂_S, hadj₂, hdw₂, _⟩ := parent_mem_S y₂ hy₂ hy₂_ch
        have hw_eq : w₁ = w₂ := ih w₁ hw₁_S w₂ hw₂_S (by omega) (by omega)
        subst hw_eq
        by_contra hy_ne
        -- `w₁ ∈ S` has `T.dist v w₁ = d ≥ 1`, so `w₁ ≠ v`, hence has a neighbor `u` at distance `d - 1`
        have hw₁_v : w₁ ≠ v := fun h => by subst h; simp at hdw₁; omega
        obtain ⟨u, hu_mem, hdu, _⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hw₁_v
        rw [T.dist_comm (u := u) (v := v), T.dist_comm (u := w₁) (v := v)] at hdu
        have hu_ne_y₁ : u ≠ y₁ := fun h => by subst h; omega
        have hu_ne_y₂ : u ≠ y₂ := fun h => by subst h; omega
        have hsub3 : ({u, y₁, y₂} : Finset V) ⊆ T.neighborFinset w₁ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz <;> rw [hz]
          · exact hu_mem
          · exact (T.mem_neighborFinset w₁ y₁).mpr hadj₁.symm
          · exact (T.mem_neighborFinset w₁ y₂).mpr hadj₂.symm
        have hcard3 : 3 ≤ T.degree w₁ := by
          have hc := Finset.card_le_card hsub3
          rw [← SimpleGraph.degree] at hc
          have h3 : ({u, y₁, y₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hy_ne]
            simp [hu_ne_y₁, hu_ne_y₂]
          omega
        have := hdeg w₁ hw₁_S
        omega
  -- 4. Every distance `1 .. T.dist v y` (`y ∈ S`) is attained in `S`, so `T.dist v y ≤ m`.
  have exists_at_dist : ∀ k : ℕ, (∃ y ∈ S, T.dist v y = k + 1) →
      ∀ t ≤ k, ∃ z ∈ S, T.dist v z = t + 1 := by
    intro k
    induction k with
    | zero =>
      rintro ⟨y, hy, hdy⟩ t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨y, hy, hdy⟩
    | succ k ih =>
      rintro ⟨y, hy, hdy⟩ t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact ⟨y, hy, hdy⟩
      · have hy_ch : y ≠ ch := fun h => by
          subst h; rw [T.dist_eq_one_iff_adj.mpr hadj] at hdy; omega
        obtain ⟨w₀, hw₀_S, _, hdw₀, _⟩ := parent_mem_S y hy hy_ch
        exact ih ⟨w₀, hw₀_S, by omega⟩ t (Nat.le_of_lt_succ hlt)
  have dist_le_m : ∀ y ∈ S, 1 ≤ T.dist v y ∧ T.dist v y ≤ m := by
    intro y hy
    have hvy := (Finset.mem_filter.mp hy).2
    have h1 : 1 ≤ T.dist v y := by omega
    set k := T.dist v y - 1
    have hall := exists_at_dist k ⟨y, hy, by omega⟩
    let g : Fin (k + 1) → V := fun i => Classical.choose (hall i.val (Nat.le_of_lt_succ i.isLt))
    have hg_spec : ∀ i : Fin (k + 1), g i ∈ S ∧ T.dist v (g i) = i.val + 1 :=
      fun i => Classical.choose_spec (hall i.val (Nat.le_of_lt_succ i.isLt))
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hdi := (hg_spec i).2
      have hdj := (hg_spec j).2
      rw [hij] at hdi
      exact Fin.ext (by omega)
    have hg_sub : Finset.univ.image g ⊆ S := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hg_spec i).1
    have hcard_le := Finset.card_le_card hg_sub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact ⟨h1, by omega⟩
  -- 5. Bijection `idx : S ≃ Fin m` via `y ↦ ⟨T.dist v y - 1, _⟩`
  let idx : {y // y ∈ S} → Fin m := fun y =>
    ⟨T.dist v y.val - 1, by have := dist_le_m y.val y.property; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro y₁ y₂ heq
    have hval : T.dist v y₁.val - 1 = T.dist v y₂.val - 1 := congrArg Fin.val heq
    have h1 := (dist_le_m y₁.val y₁.property).1
    have h2 := (dist_le_m y₂.val y₂.property).1
    ext
    exact dist_inj_S (T.dist v y₁.val) y₁.val y₁.property y₂.val y₂.property rfl (by omega)
  have hidx_bij : Function.Bijective idx := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hidx_inj, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  let eqv : {y // y ∈ S} ≃ Fin m := Equiv.ofBijective idx hidx_bij
  let arm : Fin m → V := fun i => (eqv.symm i).val
  have harm_mem : ∀ i : Fin m, arm i ∈ S := fun i => (eqv.symm i).property
  have harm_dist : ∀ i : Fin m, T.dist v (arm i) = i.val + 1 := by
    intro i
    have hi : idx (eqv.symm i) = i := eqv.apply_symm_apply i
    have hval : T.dist v (arm i) - 1 = i.val := congrArg Fin.val hi
    have h1 := (dist_le_m (arm i) (harm_mem i)).1
    omega
  have harm_inj : Function.Injective arm := by
    intro i j hij
    exact eqv.symm.injective (Subtype.ext hij)
  have harm_img : Finset.univ.image arm = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact harm_mem i
    · intro hy; exact ⟨eqv ⟨y, hy⟩, by simp [arm]⟩
  have harm_zero : arm ⟨0, hm_pos⟩ = ch :=
    dist_inj_S 1 (arm ⟨0, hm_pos⟩) (harm_mem _) ch hch_S
      (harm_dist ⟨0, hm_pos⟩) (T.dist_eq_one_iff_adj.mpr hadj)
  have harm_succ_adj : ∀ {i : Fin m} {j : Fin m}, i.val + 1 = j.val → T.Adj (arm i) (arm j) := by
    intro i j hij
    have hj_ch : arm j ≠ ch := by
      intro h
      have hdj := harm_dist j
      rw [h, T.dist_eq_one_iff_adj.mpr hadj] at hdj
      omega
    obtain ⟨w₀, hw₀_S, hadj_jw₀, hdw₀, _⟩ := parent_mem_S (arm j) (harm_mem j) hj_ch
    have hw₀_eq : w₀ = arm i :=
      dist_inj_S (i.val + 1) w₀ hw₀_S (arm i) (harm_mem i)
        (by have := harm_dist j; omega) (harm_dist i)
    subst hw₀_eq
    exact hadj_jw₀.symm
  refine ⟨arm, ⟨hm_pos, harm_inj, ?_, ?_⟩, harm_img⟩
  · intro i heq
    have := harm_dist i
    rw [heq, T.dist_self] at this
    omega
  · intro i x
    constructor
    · intro hadj_ix
      rcases eq_or_ne i.val 0 with hi0 | hi_pos
      · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
        rw [hi_eq, harm_zero] at hadj_ix
        have hstep := hT.dist_eq_dist_add_one_of_adj v hadj_ix
        rw [T.dist_eq_one_iff_adj.mpr hadj] at hstep
        rcases hstep with hdx0 | hdx2
        · have h0 : T.dist v x = 0 := by omega
          exact Or.inl ⟨hi0, (hT.connected.dist_eq_zero_iff.mp h0).symm⟩
        · have hx_S : x ∈ S := child_mem_S ch hch_S x hadj_ix (by rw [T.dist_eq_one_iff_adj.mpr hadj]; omega)
          obtain ⟨i', _, hi'_eq⟩ := Finset.mem_image.mp (harm_img ▸ hx_S)
          have hdi' := harm_dist i'
          rw [hi'_eq] at hdi'
          exact Or.inr (Or.inr ⟨i', by omega, hi'_eq.symm⟩)
      · have hi_ch : arm i ≠ ch := by
          intro h
          have hdi := harm_dist i
          rw [h, T.dist_eq_one_iff_adj.mpr hadj] at hdi
          omega
        obtain ⟨w₀, hw₀_S, _, hdw₀, hothers⟩ := parent_mem_S (arm i) (harm_mem i) hi_ch
        by_cases hxw₀ : x = w₀
        · subst hxw₀
          obtain ⟨i', _, hi'_eq⟩ := Finset.mem_image.mp (harm_img ▸ hw₀_S)
          have hdi := harm_dist i
          have hdi' := harm_dist i'
          rw [hi'_eq] at hdi'
          exact Or.inr (Or.inl ⟨i', by omega, hi'_eq.symm⟩)
        · have hdx := hothers x hadj_ix hxw₀
          have hx_S : x ∈ S := child_mem_S (arm i) (harm_mem i) x hadj_ix hdx
          obtain ⟨i', _, hi'_eq⟩ := Finset.mem_image.mp (harm_img ▸ hx_S)
          have hdi := harm_dist i
          have hdi' := harm_dist i'
          rw [hi'_eq] at hdi'
          exact Or.inr (Or.inr ⟨i', by omega, hi'_eq.symm⟩)
    · rintro (⟨hi0, rfl⟩ | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩)
      · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
        rw [hi_eq, harm_zero]
        exact hadj.symm
      · exact (harm_succ_adj hi').symm
      · exact harm_succ_adj hi'

end ExtractPendantArm

section CentroidReductionAndMainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Centroid Pendant-Path Extraction**:
For every tree `T` having at least one vertex of degree `≥ 3`, there exists a `PendantPair T`
satisfying `P.p + 1 ≤ P.compFinset.card` and the balanced 3-arm spider condition, hence strictly
increasing `hittingTimeIndex` while reducing `branchExcess` by `1`! -/
theorem exists_tree_gt_ht_and_lt_branchExcess
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hex3 : ∃ w : V, 3 ≤ T.degree w) :
    ∃ (T' : SimpleGraph V) (_ : DecidableRel T'.Adj),
      T'.IsTree ∧
      PendantPair.branchExcess T' + 1 = PendantPair.branchExcess T ∧
      hittingTimeIndex T < hittingTimeIndex T' := by
  set n := Fintype.card V
  have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hT.connected.nonempty
  -- Choose a centroid `c` minimizing `transmission T`
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ (transmission T) huniv_ne
  have hc_branch_le : ∀ ch : V, T.Adj c ch → 2 * (branchSet T c ch).card ≤ n := by
    intro ch hadj
    have hdiff := transmission_sub_eq_card_sub_two_branchSet hT hadj
    have hge : transmission T c ≤ transmission T ch := hc_min ch (Finset.mem_univ ch)
    omega
  by_cases hother3 : ∃ w : V, w ≠ c ∧ 3 ≤ T.degree w
  · -- **Case 1**: There exists a branching vertex `v ≠ c`; pick one maximizing `T.dist c v`!
    let B3 : Finset V := Finset.univ.filter (fun w => w ≠ c ∧ 3 ≤ T.degree w)
    have hB3_ne : B3.Nonempty := by
      obtain ⟨w, hw1, hw2⟩ := hother3
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1, hw2⟩⟩
    obtain ⟨v, hv_B3, hv_max⟩ := Finset.exists_max_image B3 (fun w => T.dist c w) hB3_ne
    obtain ⟨hvc, hv_deg⟩ : v ≠ c ∧ 3 ≤ T.degree v := (Finset.mem_filter.mp hv_B3).2
    -- Unique neighbor `w₀` of `v` closer to `c`
    obtain ⟨w₀, hw₀_mem, hw₀_dist, hothers_v⟩ := exists_neighbor_dist_sub_one_and_others_add_one hT hvc
    have hrem_card : 2 ≤ ((T.neighborFinset v).erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀_mem]
      change 2 ≤ T.degree v - 1
      omega
    obtain ⟨ch₁, ch₂, hch₁_mem, hch₂_mem, hch_ne⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < ((T.neighborFinset v).erase w₀).card)
    have hadj₁ : T.Adj v ch₁ := (T.mem_neighborFinset v ch₁).mp (Finset.mem_erase.mp hch₁_mem).2
    have hadj₂ : T.Adj v ch₂ := (T.mem_neighborFinset v ch₂).mp (Finset.mem_erase.mp hch₂_mem).2
    have hch₁_ne_w₀ : ch₁ ≠ w₀ := (Finset.mem_erase.mp hch₁_mem).1
    have hch₂_ne_w₀ : ch₂ ≠ w₀ := (Finset.mem_erase.mp hch₂_mem).1
    -- First step `ch₀` from `c` toward `v` (`v ∈ branchSet T c ch₀`)
    have hv_erase_c : v ∈ (Finset.univ : Finset V).erase c :=
      Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩
    rw [← biUnion_branchSet_eq_erase hT c, Finset.mem_biUnion] at hv_erase_c
    obtain ⟨ch₀, hch₀_mem, hv_in_B0⟩ := hv_erase_c
    have hadj_c0 : T.Adj c ch₀ := (T.mem_neighborFinset c ch₀).mp hch₀_mem
    -- Show every `y ∈ branchSet T v chᵢ` (`i = 1, 2`) satisfies `T.dist c y = T.dist c v + T.dist v y`,
    -- hence `y ∈ branchSet T c ch₀` AND `T.degree y ≤ 2`!
    have hsub_away : ∀ {ch : V}, T.Adj v ch → ch ≠ w₀ →
        ∀ y ∈ branchSet T v ch,
          T.dist c y = T.dist c v + T.dist v y ∧ y ∈ branchSet T c ch₀ ∧ T.degree y ≤ 2 := by
      intro ch hadj_vch hch_ne_w₀ y hy
      have hd_vy : T.dist v y = 1 + T.dist ch y := (Finset.mem_filter.mp hy).2
      -- Take shortest path `q_cv` from `c` to `v` and shortest path `q_vy` (`v — ch — ⋯ — y`)
      obtain ⟨q_cv, hq_cv, hlen_cv⟩ := hT.connected.exists_path_of_dist c v
      obtain ⟨q_chy, hq_chy, hlen_chy⟩ := hT.connected.exists_path_of_dist ch y
      have hv_not_qchy : v ∉ q_chy.support := by
        intro hv_mem
        have happ := Walk.take_spec q_chy hv_mem
        have hlen_app := congrArg Walk.length happ
        rw [Walk.length_append] at hlen_app
        have hle : T.dist v y ≤ (q_chy.dropUntil v hv_mem).length := T.dist_le _
        omega
      let q_vy : T.Walk v y := Walk.cons hadj_vch q_chy
      have hq_vy_path : q_vy.IsPath := (Walk.cons_isPath_iff hadj_vch q_chy).mpr ⟨hq_chy, hv_not_qchy⟩
      -- Show `q_cv.reverse` (`v → c`) has first step `w₀`, so `q_cv` and `q_vy` cannot share vertices besides `v`!
      -- Even simpler: if `q_cv.support` and `q_vy.support.tail` shared a vertex `z`, take `z` closest to `v`:
      -- instead, prove by induction on `k := T.dist ch y` that `T.dist c y = T.dist c v + 1 + k`!
      have hdist_cy : T.dist c y = T.dist c v + T.dist v y := by
        -- Along `q_vy = v — ch — ⋯ — y`: `T.dist c ch = T.dist c v + 1` (`hothers_v`)!
        -- Wait: could `q_cy` avoid `v`? In a tree, `q_cv` (`c` to `v`, last edge `w₀ — v`) concatenated with
        -- `q_vy` (`v — ch — ⋯ — y`) is a trail iff consecutive edges are distinct (`IsAcyclic.isPath_iff_isChain`!!)!
        -- LOOK AT `Acyclic.lean` LINE 268: `hT.isAcyclic.isPath_iff_isChain`!!
        -- A walk in a tree is a simple path IFF no two consecutive edges are equal!!
        have hcat_path : (q_cv.append q_vy).IsPath := by
          rw [hT.isAcyclic.isPath_iff_isChain]
          have hc1 : List.IsChain (· ≠ ·) q_cv.edges := (hT.isAcyclic.isPath_iff_isChain q_cv).mp hq_cv
          have hc2 : List.IsChain (· ≠ ·) q_vy.edges := (hT.isAcyclic.isPath_iff_isChain q_vy).mp hq_vy_path
          -- Check boundary between last edge of `q_cv` (`s(w₀, v)`) and first edge of `q_vy` (`s(v, ch)`):
          have hnotnil_rev : ¬q_cv.reverse.Nil := Walk.not_nil_of_ne hvc
          have hsnd_eq_w₀ : q_cv.reverse.snd = w₀ := by
            have hadj_rev : T.Adj v q_cv.reverse.snd := q_cv.reverse.adj_snd hnotnil_rev
            have htail_len : T.dist q_cv.reverse.snd c + 1 = T.dist v c := by
              rw [dist_eq_length_of_isPath hT hq_cv.reverse.tail,
                q_cv.reverse.length_tail_add_one hnotnil_rev, Walk.length_reverse, hlen_cv,
                T.dist_comm (u := c) (v := v)]
            by_contra hne_w
            have := hothers_v q_cv.reverse.snd ((T.mem_neighborFinset v _).mpr hadj_rev) hne_w
            omega
          have hedges_rev : q_cv.reverse.edges =
              s(v, q_cv.reverse.snd) :: q_cv.reverse.tail.edges := by
            conv_lhs => rw [← q_cv.reverse.cons_tail_eq hnotnil_rev]
            simp
          have hrev_edges : q_cv.edges =
              q_cv.reverse.tail.edges.reverse ++ [s(v, q_cv.reverse.snd)] := by
            have h1 := congrArg List.reverse hedges_rev
            rw [Walk.edges_reverse, List.reverse_reverse, List.reverse_cons] at h1
            exact h1
          have hlink : s(v, q_cv.reverse.snd) ≠ s(v, ch) := by
            rw [hsnd_eq_w₀]
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hch_ne_w₀.symm rfl
            · exact hadj_vch.ne rfl
          rw [Walk.edges_append, hrev_edges]
          change List.IsChain (· ≠ ·)
            ((q_cv.reverse.tail.edges.reverse ++ [s(v, q_cv.reverse.snd)]) ++
              (s(v, ch) :: q_chy.edges))
          rw [List.append_assoc, List.singleton_append]
          exact List.isChain_append_cons_cons.mpr ⟨by rwa [← hrev_edges], hlink, hc2⟩
        rw [dist_eq_length_of_isPath hT hcat_path, Walk.length_append, hlen_cv,
          dist_eq_length_of_isPath hT hq_vy_path]
      have hy_B0 : y ∈ branchSet T c ch₀ := by
        have hv_B0_eq : T.dist c v = 1 + T.dist ch₀ v := (Finset.mem_filter.mp hv_in_B0).2
        have htri1 : T.dist c y ≤ 1 + T.dist ch₀ y := by
          have ht : T.dist c y ≤ T.dist c ch₀ + T.dist ch₀ y := hT.connected.dist_triangle
          rwa [T.dist_eq_one_iff_adj.mpr hadj_c0] at ht
        have htri2 : T.dist ch₀ y ≤ T.dist ch₀ v + T.dist v y := hT.connected.dist_triangle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
      have hy_deg2 : T.degree y ≤ 2 := by
        by_contra hgt2
        have hvy_pos : 1 ≤ T.dist v y := by omega
        have hyc : y ≠ c := by
          intro rfl
          rw [T.dist_self] at hdist_cy
          omega
        have hy_B3 : y ∈ B3 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyc, by omega⟩
        have hle := hv_max y hy_B3
        omega
      exact ⟨hdist_cy, hy_B0, hy_deg2⟩
    -- Extract the two pendant arms at `v`!
    let m₁ := (branchSet T v ch₁).card
    let m₂ := (branchSet T v ch₂).card
    obtain ⟨arm₁, harm₁, himg₁⟩ :=
      extract_pendantArm hT hadj₁ (fun y hy => (hsub_away hadj₁ hch₁_ne_w₀ y hy).2.2)
    obtain ⟨arm₂, harm₂, himg₂⟩ :=
      extract_pendantArm hT hadj₂ (fun y hy => (hsub_away hadj₂ hch₂_ne_w₀ y hy).2.2)
    have hdisj12 : Disjoint (branchSet T v ch₁) (branchSet T v ch₂) :=
      disjoint_branchSet hT hadj₁ hadj₂ hch_ne
    -- Bound `m₁ + m₂ + 1 ≤ n / 2`!
    have hsum_le_half : 2 * (m₁ + m₂ + 1) ≤ n := by
      let U : Finset V := insert v (branchSet T v ch₁ ∪ branchSet T v ch₂)
      have hv_not_12 : v ∉ branchSet T v ch₁ ∪ branchSet T v ch₂ := by
        rw [Finset.mem_union]
        rintro (h1 | h2)
        · exact not_mem_branchSet_root v ch₁ h1
        · exact not_mem_branchSet_root v ch₂ h2
      have hU_sub : U ⊆ branchSet T c ch₀ := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy12
        · exact hv_in_B0
        · rcases Finset.mem_union.mp hy12 with h1 | h2
          · exact (hsub_away hadj₁ hch₁_ne_w₀ y h1).2.1
          · exact (hsub_away hadj₂ hch₂_ne_w₀ y h2).2.1
      have hU_card : U.card = m₁ + m₂ + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_12, Finset.card_union_of_disjoint hdisj12]
      have hle_B0 := Finset.card_le_card hU_sub
      have hc0 := hc_branch_le ch₀ hadj_c0
      omega
    -- Order `(arm₁, arm₂)` so `q ≤ p`
    have hdisj_fn : ∀ (i : Fin m₁) (j : Fin m₂), arm₁ i ≠ arm₂ j := by
      intro i j heq
      have h1 : arm₁ i ∈ branchSet T v ch₁ := himg₁ ▸ Finset.mem_image_of_mem arm₁ (Finset.mem_univ i)
      have h2 : arm₂ j ∈ branchSet T v ch₂ := himg₂ ▸ Finset.mem_image_of_mem arm₂ (Finset.mem_univ j)
      exact Finset.disjoint_left.mp hdisj12 h1 (heq ▸ h2)
    by_cases hm_le : m₂ ≤ m₁
    · let P : PendantPair T :=
        { v := v, p := m₁, q := m₂, hq := harm₂.pos, hqp := hm_le, hv_deg := hv_deg,
          armA := arm₁, armB := arm₂, hA := harm₁, hB := harm₂, disj := hdisj_fn }
      have hcomp_unfold : P.compFinset = Finset.univ \ (branchSet T v ch₁ ∪ branchSet T v ch₂) := by
        change Finset.univ \ (Finset.univ.image arm₁ ∪ Finset.univ.image arm₂) = _
        rw [himg₁, himg₂]
      have hn_eq : n = P.compFinset.card + m₁ + m₂ := by
        have hun : P.compFinset ∪ (branchSet T v ch₁ ∪ branchSet T v ch₂) = Finset.univ := by
          rw [hcomp_unfold]
          ext u; by_cases hu : u ∈ branchSet T v ch₁ ∪ branchSet T v ch₂ <;> simp [hu]
        have hdisj_comp : Disjoint P.compFinset (branchSet T v ch₁ ∪ branchSet T v ch₂) := by
          rw [hcomp_unfold]; exact Finset.sdiff_disjoint
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj_comp,
          Finset.card_union_of_disjoint hdisj12, Finset.card_univ] at hc
        dsimp [m₁, m₂]
        omega
      have hm₂_pos : 1 ≤ m₂ := harm₂.pos
      have hr_ge : m₁ + m₂ + 2 ≤ P.compFinset.card := by omega
      have hpos := totalMergeDeltaHT_pos P.compFinset
        (fun x => (transmission T x : ℝ) - (transmission T P.v : ℝ))
        hm₂_pos hm_le (by omega : m₁ + 1 ≤ P.compFinset.card) hn_eq rfl
        (fun hr_eq _ => absurd hr_eq (by omega))
      rw [← P.hittingTimeIndex_merged_sub hT] at hpos
      exact ⟨P.mergedGraph, inferInstance, P.isTree_merged hT, P.branchExcess_merged, by linarith⟩
    · have hm_le' : m₁ ≤ m₂ := by omega
      let P : PendantPair T :=
        { v := v, p := m₂, q := m₁, hq := harm₁.pos, hqp := hm_le', hv_deg := hv_deg,
          armA := arm₂, armB := arm₁, hA := harm₂, hB := harm₁,
          disj := fun i j h => hdisj_fn j i h.symm }
      have hcomp_unfold : P.compFinset = Finset.univ \ (branchSet T v ch₂ ∪ branchSet T v ch₁) := by
        change Finset.univ \ (Finset.univ.image arm₂ ∪ Finset.univ.image arm₁) = _
        rw [himg₂, himg₁]
      have hn_eq : n = P.compFinset.card + m₂ + m₁ := by
        have hun : P.compFinset ∪ (branchSet T v ch₂ ∪ branchSet T v ch₁) = Finset.univ := by
          rw [hcomp_unfold]
          ext u; by_cases hu : u ∈ branchSet T v ch₂ ∪ branchSet T v ch₁ <;> simp [hu]
        have hdisj_comp : Disjoint P.compFinset (branchSet T v ch₂ ∪ branchSet T v ch₁) := by
          rw [hcomp_unfold]; exact Finset.sdiff_disjoint
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj_comp,
          Finset.card_union_of_disjoint hdisj12.symm, Finset.card_univ] at hc
        dsimp [m₁, m₂]
        omega
      have hm₁_pos : 1 ≤ m₁ := harm₁.pos
      have hr_ge : m₂ + m₁ + 2 ≤ P.compFinset.card := by omega
      have hpos := totalMergeDeltaHT_pos P.compFinset
        (fun x => (transmission T x : ℝ) - (transmission T P.v : ℝ))
        hm₁_pos hm_le' (by omega : m₂ + 1 ≤ P.compFinset.card) hn_eq rfl
        (fun hr_eq _ => absurd hr_eq (by omega))
      rw [← P.hittingTimeIndex_merged_sub hT] at hpos
      exact ⟨P.mergedGraph, inferInstance, P.isTree_merged hT, P.branchExcess_merged, by linarith⟩
  · -- **Case 2**: Spider centered at `c` (`∀ w ≠ c, T.degree w ≤ 2` and `3 ≤ T.degree c`)!
    push Not at hother3
    have hc_deg : 3 ≤ T.degree c := by
      obtain ⟨w, hw3⟩ := hex3
      by_cases hwc : w = c
      · rwa [← hwc]
      · exfalso
        have := hother3 w hwc
        omega
    have hdeg_branches : ∀ ch ∈ T.neighborFinset c, ∀ y ∈ branchSet T c ch, T.degree y ≤ 2 := by
      intro ch _ y hy
      have hyc : y ≠ c := fun h => not_mem_branchSet_root c ch (h ▸ hy)
      exact Nat.lt_succ_iff.mp (by have := hother3 y hyc; omega)
    -- Pick two neighbors `chB ≠ chA` of `c` with smallest `(branchSet T c ·).card` (`q ≤ p`)
    have hnc_ne : (T.neighborFinset c).Nonempty :=
      Finset.card_pos.mp (by change 0 < T.degree c; omega)
    obtain ⟨chB, hchB_mem, hchB_min⟩ :=
      Finset.exists_min_image (T.neighborFinset c) (fun ch => (branchSet T c ch).card) hnc_ne
    have hnc_erase1_ne : ((T.neighborFinset c).erase chB).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hchB_mem]
      change 0 < T.degree c - 1
      omega
    obtain ⟨chA, hchA_erase, hchA_min⟩ :=
      Finset.exists_min_image ((T.neighborFinset c).erase chB) (fun ch => (branchSet T c ch).card)
        hnc_erase1_ne
    have hchA_ne_B : chA ≠ chB := (Finset.mem_erase.mp hchA_erase).1
    have hchA_mem : chA ∈ T.neighborFinset c := (Finset.mem_erase.mp hchA_erase).2
    let remN : Finset V := ((T.neighborFinset c).erase chB).erase chA
    have hremN_ne : remN.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hchA_erase, Finset.card_erase_of_mem hchB_mem]
      change 0 < T.degree c - 1 - 1
      omega
    have hadjA : T.Adj c chA := (T.mem_neighborFinset c chA).mp hchA_mem
    have hadjB : T.Adj c chB := (T.mem_neighborFinset c chB).mp hchB_mem
    let p := (branchSet T c chA).card
    let q := (branchSet T c chB).card
    obtain ⟨armA, harmA, himgA⟩ := extract_pendantArm hT hadjA (hdeg_branches chA hchA_mem)
    obtain ⟨armB, harmB, himgB⟩ := extract_pendantArm hT hadjB (hdeg_branches chB hchB_mem)
    have hqp : q ≤ p := hchB_min chA hchA_mem
    have hdisjAB : Disjoint (branchSet T c chA) (branchSet T c chB) :=
      disjoint_branchSet hT hadjA hadjB hchA_ne_B
    have hdisj_fn : ∀ (i : Fin p) (j : Fin q), armA i ≠ armB j := by
      intro i j heq
      have h1 : armA i ∈ branchSet T c chA := himgA ▸ Finset.mem_image_of_mem armA (Finset.mem_univ i)
      have h2 : armB j ∈ branchSet T c chB := himgB ▸ Finset.mem_image_of_mem armB (Finset.mem_univ j)
      exact Finset.disjoint_left.mp hdisjAB h1 (heq ▸ h2)
    let P : PendantPair T :=
      { v := c, p := p, q := q, hq := harmB.pos, hqp := hqp, hv_deg := hc_deg,
        armA := armA, armB := armB, hA := harmA, hB := harmB, disj := hdisj_fn }
    have hcomp_unfold : P.compFinset = Finset.univ \ (branchSet T c chA ∪ branchSet T c chB) := by
      change Finset.univ \ (Finset.univ.image armA ∪ Finset.univ.image armB) = _
      rw [himgA, himgB]
    -- Characterize `P.compFinset = insert c (remN.biUnion (branchSet T c))`!
    have hcomp_eq : P.compFinset = insert c (remN.biUnion (fun ch => branchSet T c ch)) := by
      rw [hcomp_unfold]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_biUnion]
      by_cases hyc : y = c
      · subst hyc
        simp [not_mem_branchSet_root]
      · simp only [hyc, false_or]
        have hy_er : y ∈ (Finset.univ : Finset V).erase c :=
          Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ y⟩
        rw [← biUnion_branchSet_eq_erase hT c, Finset.mem_biUnion] at hy_er
        obtain ⟨ch₀, hch₀_mem, hy_ch₀⟩ := hy_er
        constructor
        · intro hnotAB
          refine ⟨ch₀, ?_, hy_ch₀⟩
          have hneB : ch₀ ≠ chB := fun h => hnotAB (Or.inr (h ▸ hy_ch₀))
          have hneA : ch₀ ≠ chA := fun h => hnotAB (Or.inl (h ▸ hy_ch₀))
          exact Finset.mem_erase.mpr ⟨hneA, Finset.mem_erase.mpr ⟨hneB, hch₀_mem⟩⟩
        · rintro ⟨ch₁, hch₁_rem, hy_ch₁⟩ (hyA | hyB)
          · have hneA : ch₁ ≠ chA := (Finset.mem_erase.mp hch₁_rem).1
            have hc1_mem : ch₁ ∈ T.neighborFinset c :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp hch₁_rem).2).2
            exact Finset.disjoint_left.mp
              (disjoint_branchSet hT ((T.mem_neighborFinset c ch₁).mp hc1_mem) hadjA hneA) hy_ch₁ hyA
          · have hneB : ch₁ ≠ chB := (Finset.mem_erase.mp (Finset.mem_erase.mp hch₁_rem).2).1
            have hc1_mem : ch₁ ∈ T.neighborFinset c :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp hch₁_rem).2).2
            exact Finset.disjoint_left.mp
              (disjoint_branchSet hT ((T.mem_neighborFinset c ch₁).mp hc1_mem) hadjB hneB) hy_ch₁ hyB
    have hc_not_bi : c ∉ remN.biUnion (fun ch => branchSet T c ch) := by
      rw [Finset.mem_biUnion]
      rintro ⟨ch, _, hmem⟩
      exact not_mem_branchSet_root c ch hmem
    have hpair_disj : (remN : Set V).PairwiseDisjoint (fun ch => branchSet T c ch) := by
      intro ch₁ h1 ch₂ h2 hne
      have hm1 : ch₁ ∈ T.neighborFinset c := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
      have hm2 : ch₂ ∈ T.neighborFinset c := (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2
      exact disjoint_branchSet hT ((T.mem_neighborFinset c ch₁).mp hm1)
        ((T.mem_neighborFinset c ch₂).mp hm2) hne
    have hcomp_card : P.compFinset.card = 1 + ∑ ch ∈ remN, (branchSet T c ch).card := by
      rw [hcomp_eq, Finset.card_insert_of_notMem hc_not_bi, Finset.card_biUnion hpair_disj]
      omega
    have hrem_ge_p : ∀ ch ∈ remN, p ≤ (branchSet T c ch).card := by
      intro ch hch
      exact hchA_min ch (Finset.mem_erase.mp hch).2
    obtain ⟨ch₃, hch₃_rem⟩ := hremN_ne
    have hr_ge : p + 1 ≤ P.compFinset.card := by
      have hsingle := Finset.single_le_sum (f := fun ch => (branchSet T c ch).card)
        (fun _ _ => Nat.zero_le _) hch₃_rem
      have hp3 := hrem_ge_p ch₃ hch₃_rem
      omega
    have hn_eq : n = P.compFinset.card + p + q := by
      have hun : P.compFinset ∪ (branchSet T c chA ∪ branchSet T c chB) = Finset.univ := by
        rw [hcomp_unfold]
        ext u; by_cases hu : u ∈ branchSet T c chA ∪ branchSet T c chB <;> simp [hu]
      have hdisj_comp : Disjoint P.compFinset (branchSet T c chA ∪ branchSet T c chB) := by
        rw [hcomp_unfold]; exact Finset.sdiff_disjoint
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj_comp,
        Finset.card_union_of_disjoint hdisjAB, Finset.card_univ] at hc
      dsimp [p, q]
      omega
    -- Balanced 3-arm spider witness at `P.compFinset.card = p + 1`!
    have hbal : P.compFinset.card = p + 1 → (q = p ∨ q + 1 = p) →
        ∃ x₀ ∈ P.compFinset,
          (transmission T x₀ : ℝ) - (transmission T c : ℝ) = (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) := by
      intro hr_eq _
      have hp_pos : 1 ≤ p := harmB.pos.trans hqp
      have herase_zero : ∑ ch ∈ remN.erase ch₃, (branchSet T c ch).card = 0 := by
        have htot := Finset.add_sum_erase remN (fun ch => (branchSet T c ch).card) hch₃_rem
        have hp3 := hrem_ge_p ch₃ hch₃_rem
        omega
      have hch₃_card_eq : (branchSet T c ch₃).card = p := by
        have htot := Finset.add_sum_erase remN (fun ch => (branchSet T c ch).card) hch₃_rem
        omega
      have hch₃_mem : ch₃ ∈ T.neighborFinset c :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hch₃_rem).2).2
      have hadj₃ : T.Adj c ch₃ := (T.mem_neighborFinset c ch₃).mp hch₃_mem
      obtain ⟨arm₃, harm₃, himg₃⟩ := extract_pendantArm hT hadj₃ (hdeg_branches ch₃ hch₃_mem)
      let k_last : Fin (branchSet T c ch₃).card := ⟨(branchSet T c ch₃).card - 1, by omega⟩
      let x₀ : V := arm₃ k_last
      have hx₀_B3 : x₀ ∈ branchSet T c ch₃ :=
        himg₃ ▸ Finset.mem_image_of_mem arm₃ (Finset.mem_univ k_last)
      have hx₀_comp : x₀ ∈ P.compFinset := by
        rw [hcomp_eq, Finset.mem_insert]
        exact Or.inr (Finset.mem_biUnion.mpr ⟨ch₃, hch₃_rem, hx₀_B3⟩)
      have hx₀_trans : (transmission T x₀ : ℝ) =
          (transmission T c : ℝ) + alphaVal (Fintype.card V) (branchSet T c ch₃).card (k_last.val + 1) :=
        harm₃.transmission_arm_eq hT k_last
      have hk_succ : k_last.val + 1 = p := by dsimp [k_last]; omega
      rw [hk_succ, hch₃_card_eq] at hx₀_trans
      have hn' : n = (p + 1) + p + q := hr_eq ▸ hn_eq
      obtain ⟨hal_top, _, _⟩ := mergeDiscrepancy_at_top harmB.pos hqp hn'
      exact ⟨x₀, hx₀_comp, by linarith⟩
    have hpos := totalMergeDeltaHT_pos P.compFinset
      (fun x => (transmission T x : ℝ) - (transmission T P.v : ℝ))
      P.hq P.hqp hr_ge hn_eq rfl hbal
    rw [← P.hittingTimeIndex_merged_sub hT] at hpos
    exact ⟨P.mergedGraph, inferInstance, P.isTree_merged hT, P.branchExcess_merged, by linarith⟩

/-- Strong induction on `branchExcess T` proving `HT(T) ≤ HT(pathGraph |V|)`, with strict
inequality whenever `∃ w, 3 ≤ T.degree w`. -/
private lemma hittingTimeIndex_le_and_lt_aux :
    ∀ (E : ℕ) (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree → PendantPair.branchExcess T = E →
      hittingTimeIndex T ≤ hittingTimeIndex (pathGraph (Fintype.card V)) ∧
        ((∃ w : V, 3 ≤ T.degree w) →
          hittingTimeIndex T < hittingTimeIndex (pathGraph (Fintype.card V)))
  | 0, T, _, hT, hE0 => by
    have hall2 : ∀ u : V, T.degree u ≤ 2 := by
      intro u
      unfold PendantPair.branchExcess at hE0
      have h0 := (Finset.sum_eq_zero_iff.mp hE0) u (Finset.mem_univ u)
      omega
    obtain ⟨iso⟩ := nonempty_iso_pathGraph_of_forall_degree_le_two hT hall2
    have heq := (iso_hittingTimeIndex_tree_eq iso hT).symm
    refine ⟨heq.le, fun ⟨w, hw3⟩ => ?_⟩
    have := hall2 w
    omega
  | E + 1, T, _, hT, hE => by
    have hex3 : ∃ w : V, 3 ≤ T.degree w := by
      by_contra hno
      push Not at hno
      have hzero : PendantPair.branchExcess T = 0 := by
        unfold PendantPair.branchExcess
        refine Finset.sum_eq_zero fun u _ => ?_
        have := hno u
        omega
      omega
    obtain ⟨T', instT', hT'_tree, hE', hlt⟩ := exists_tree_gt_ht_and_lt_branchExcess hT hex3
    have hE'_eq : @PendantPair.branchExcess V _ T' instT' = E := by omega
    have ih := (@hittingTimeIndex_le_and_lt_aux E T' instT' hT'_tree hE'_eq).1
    exact ⟨(hlt.trans_le ih).le, fun _ => hlt.trans_le ih⟩

/-- **Theorem 3a (Path-Maximizer Conjecture — Inequality)**:
For every finite tree `T` on `n = |V|` vertices,
`HT(T) ≤ HT(pathGraph n)`. -/
theorem hittingTimeIndex_le_path {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    hittingTimeIndex T ≤ hittingTimeIndex (pathGraph (Fintype.card V)) :=
  (hittingTimeIndex_le_and_lt_aux (PendantPair.branchExcess T) T hT rfl).1

/-- **Theorem 3b (Path-Maximizer Conjecture — Strict Inequality for Non-Paths)**:
For every finite tree `T` on `n = |V|` vertices with at least one vertex of degree `≥ 3`,
`HT(T) < HT(pathGraph n)`. -/
theorem hittingTimeIndex_lt_path_of_exists_degree_ge_three
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hex3 : ∃ w : V, 3 ≤ T.degree w) :
    hittingTimeIndex T < hittingTimeIndex (pathGraph (Fintype.card V)) :=
  (hittingTimeIndex_le_and_lt_aux (PendantPair.branchExcess T) T hT rfl).2 hex3

/-- **Theorem 3c (Path-Maximizer Conjecture — Exact Equality Characterization)**:
For every finite tree `T` on `n = |V|` vertices,
`HT(T) = HT(pathGraph n) ↔ Nonempty (T ≃g pathGraph n)`. -/
theorem hittingTimeIndex_eq_path_iff {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    hittingTimeIndex T = hittingTimeIndex (pathGraph (Fintype.card V)) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  constructor
  · intro heq
    by_cases hex3 : ∃ w : V, 3 ≤ T.degree w
    · exfalso
      have hlt := hittingTimeIndex_lt_path_of_exists_degree_ge_three hT hex3
      linarith
    · push Not at hex3
      exact nonempty_iso_pathGraph_of_forall_degree_le_two hT
        (fun u => Nat.lt_succ_iff.mp (hex3 u))
  · rintro ⟨iso⟩
    exact (iso_hittingTimeIndex_tree_eq iso hT).symm

/-- **Combined Tree Extremality Theorem (Both Open Conjectures Resolved)**:
For every finite tree `T` on `n = |V|` vertices and any `r : Fin n`,
`HT(starGraph r) ≤ HT(T) ≤ HT(pathGraph n)`,
with left equality iff `T ≃g starGraph r` and right equality iff `T ≃g pathGraph n`. -/
theorem tree_hittingTimeIndex_extremality {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin (Fintype.card V)) :
    (hittingTimeIndex (starGraph r) ≤ hittingTimeIndex T ∧
      (hittingTimeIndex T = hittingTimeIndex (starGraph r) ↔ Nonempty (T ≃g starGraph r))) ∧
    (hittingTimeIndex T ≤ hittingTimeIndex (pathGraph (Fintype.card V)) ∧
      (hittingTimeIndex T = hittingTimeIndex (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V)))) :=
  ⟨⟨hittingTimeIndex_ge_star hT r, hittingTimeIndex_eq_star_iff hT r⟩,
   ⟨hittingTimeIndex_le_path hT, hittingTimeIndex_eq_path_iff hT⟩⟩

end CentroidReductionAndMainTheorem

end HittingTimeIndex
