/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import HittingTimeIndex.PathMax
public import Mathlib.Algebra.BigOperators.Fin
/-!
# Exact Quartic Closed Forms on Path Graphs via Endpoint Peeling

This file establishes the exact polynomial formulas for the Wiener index `W(P_n)`, the Transmission
Gini index `G(π_{P_n})`, and Palacios's hitting time index `HT(P_n)` on `P_n = pathGraph n`:

* `wienerIndex_pathGraph`: `(W(P_n) : ℝ) = n(n^2 - 1) / 6`,
* `transmissionGini_pathGraph_add_two`: endpoint-peeling recurrence
  `G(π_{P_{n+2}}) - G(π_{P_n}) = n(n + 1)(n + 2) / 3`,
* `transmissionGini_pathGraph_even` & `transmissionGini_pathGraph_odd`:
  `G(π_{P_n}) = n^2(n^2 - 4) / 24` (`n` even) and `(n^2 - 1)(n^2 - 3) / 24` (`n` odd),
* `hittingTimeIndex_pathGraph_even` & `hittingTimeIndex_pathGraph_odd`:
  `HT(P_n) = n(5n^3 - 4n^2 - 8n + 4) / 24` (`n` even) and
  `(n^2 - 1)(5n^2 - 4n - 3) / 24` (`n` odd).
-/


@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace HittingTimeIndex

section PathDistanceAndSums

private lemma walk_length_ge_natAbs_pathGraph {n : ℕ} {a b : Fin n}
    (p : (pathGraph n).Walk a b) :
    Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a c b hadj q ih =>
    rw [pathGraph_adj] at hadj
    rw [Walk.length_cons]
    omega

private lemma dist_pathGraph_le_of_add {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val → (pathGraph n).dist i j ≤ d
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp
  | d + 1, i, j, h => by
    rcases n with _ | m
    · exact i.elim0
    · let mid : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      have hadj : (pathGraph (m + 1)).Adj i mid := pathGraph_adj.mpr (Or.inl rfl)
      have htri : (pathGraph (m + 1)).dist i j ≤
          (pathGraph (m + 1)).dist i mid + (pathGraph (m + 1)).dist mid j :=
        (pathGraph_connected m).dist_triangle
      have h1 : (pathGraph (m + 1)).dist i mid = 1 :=
        (pathGraph (m + 1)).dist_eq_one_iff_adj.mpr hadj
      have h2 : (pathGraph (m + 1)).dist mid j ≤ d :=
        dist_pathGraph_le_of_add d mid j (by dsimp [mid]; omega)
      omega

/-- Exact shortest-path distance on `pathGraph n`: `d(i, j) = |i - j|`. -/
theorem dist_pathGraph_eq_natAbs (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  rcases n with _ | m
  · exact i.elim0
  · apply le_antisymm
    · rcases le_total i.val j.val with h | h
      · have hd := dist_pathGraph_le_of_add (j.val - i.val) i j (by omega)
        omega
      · have hd := dist_pathGraph_le_of_add (i.val - j.val) j i (by omega)
        rw [(pathGraph (m + 1)).dist_comm (u := i) (v := j)]
        omega
    · obtain ⟨p, hp⟩ := (pathGraph_connected m i j).exists_walk_length_eq_dist
      rw [← hp]
      exact walk_length_ge_natAbs_pathGraph p

/-- Real-valued distance on `pathGraph n`: `(d(i, j) : ℝ) = |(i : ℝ) - (j : ℝ)|`. -/
theorem dist_pathGraph_cast_real (n : ℕ) (i j : Fin n) :
    ((pathGraph n).dist i j : ℝ) = |(i.val : ℝ) - (j.val : ℝ)| := by
  rw [dist_pathGraph_eq_natAbs]
  rcases le_total i.val j.val with h | h
  · have hnat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val := by omega
    have hR : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
    rw [hnat, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have hnat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = i.val - j.val := by omega
    have hR : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h
    rw [hnat, Nat.cast_sub h, abs_of_nonneg (by linarith)]

private lemma sum_range_cast_id (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cast_sq (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_abs_sub (n : ℕ) :
    ∀ {k : ℕ}, k < n →
      (∑ j ∈ Finset.range n, |(k : ℝ) - (j : ℝ)|) =
        (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rw [Finset.sum_range_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
      rw [ih hlt, abs_of_nonpos (by linarith)]
      push_cast
      ring
    · have hterm : ∀ j ∈ Finset.range k, |(k : ℝ) - (j : ℝ)| = (k : ℝ) - (j : ℝ) := by
        intro j hj
        have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact abs_of_nonneg (by linarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, sum_range_cast_id, sub_self, abs_zero]
      push_cast
      ring

/-- Exact vertex transmission on `pathGraph n`:
`π_{P_n}(i) = i^2 - (n - 1) i + n(n - 1)/2`. -/
theorem transmission_pathGraph_cast_real (n : ℕ) (i : Fin n) :
    (transmission (pathGraph n) i : ℝ) =
      (i.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  unfold transmission
  rw [Nat.cast_sum]
  simp_rw [dist_pathGraph_cast_real]
  rw [Fin.sum_univ_eq_sum_range (fun j => |(i.val : ℝ) - (j : ℝ)|) n]
  exact sum_range_abs_sub n i.isLt

/-- Exact Wiener index of `pathGraph n`: `(W(P_n) : ℝ) = n(n^2 - 1) / 6`. -/
theorem wienerIndex_pathGraph_cast_real (n : ℕ) :
    (wienerIndex (pathGraph n) : ℝ) = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 := by
  rw [wienerIndex_cast_eq_half_sum]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, ((pathGraph n).dist i j : ℝ)) =
        (i.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (i.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro i
    rw [← Nat.cast_sum]
    exact transmission_pathGraph_cast_real n i
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) n]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_sq, sum_range_cast_id]
  ring

/-- Natural-number Wiener index identity `6 * W(P_n) = n * (n^2 - 1)`. -/
theorem six_mul_wienerIndex_pathGraph (n : ℕ) :
    6 * wienerIndex (pathGraph n) = n * (n ^ 2 - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [wienerIndex]
  · have h1 : 1 ≤ n ^ 2 := by nlinarith [Nat.pos_of_ne_zero hn]
    have hR : ((6 * wienerIndex (pathGraph n) : ℕ) : ℝ) = ((n * (n ^ 2 - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h1]
      rw [wienerIndex_pathGraph_cast_real]
      ring
    exact Nat.cast_injective hR

end PathDistanceAndSums

section EndpointPeelingAndQuarticClosedForms

private noncomputable def pathTransPoly (n k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2

private lemma transmissionGini_pathGraph_eq_range_sum (n : ℕ) :
    transmissionGini (pathGraph n) =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        |pathTransPoly n a - pathTransPoly n b| := by
  unfold transmissionGini pathTransPoly
  congr 1
  simp_rw [transmission_pathGraph_cast_real]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin n,
    |((a : ℝ) ^ 2 - ((n : ℝ) - 1) * (a : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) -
     ((b.val : ℝ) ^ 2 - ((n : ℝ) - 1) * (b.val : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2)|) n]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fin.sum_univ_eq_sum_range
    (fun b =>
      |((a : ℝ) ^ 2 - ((n : ℝ) - 1) * (a : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2) -
       ((b : ℝ) ^ 2 - ((n : ℝ) - 1) * (b : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / 2)|) n

/-- **Endpoint-Peeling Recurrence for `G(π_{P_n})`**:
Peeling both leaves of `P_{n+2}` shifts all `n` interior vertex transmissions uniformly by `n + 1`,
leaving all interior pairwise differences invariant and adding
`2 * ∑_{j=0}^{n-1} (j + 1)(n - j) = n(n + 1)(n + 2) / 3`. -/
theorem transmissionGini_pathGraph_add_two (n : ℕ) :
    transmissionGini (pathGraph (n + 2)) - transmissionGini (pathGraph n) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 3 := by
  rw [transmissionGini_pathGraph_eq_range_sum (n + 2),
    transmissionGini_pathGraph_eq_range_sum n]
  let f := fun a b : ℕ => |pathTransPoly (n + 2) a - pathTransPoly (n + 2) b|
  have hshift : ∀ i j : ℕ,
      f (i + 1) (j + 1) = |pathTransPoly n i - pathTransPoly n j| := by
    intro i j
    dsimp [f, pathTransPoly]
    congr 1
    push_cast
    ring
  have hend0 : ∀ j ∈ Finset.range n,
      f 0 (j + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (j + 1) 0 = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (n + 1) (j + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) ∧
      f (j + 1) (n + 1) = ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hnonneg : 0 ≤ ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) :=
      mul_nonneg (by positivity) (by linarith)
    have h0j : pathTransPoly (n + 2) 0 - pathTransPoly (n + 2) (j + 1) =
        ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
      unfold pathTransPoly; push_cast; ring
    have hj0 : pathTransPoly (n + 2) (j + 1) - pathTransPoly (n + 2) 0 =
        -(((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by linarith
    have hnj : pathTransPoly (n + 2) (n + 1) - pathTransPoly (n + 2) (j + 1) =
        ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) := by
      unfold pathTransPoly; push_cast; ring
    have hjn : pathTransPoly (n + 2) (j + 1) - pathTransPoly (n + 2) (n + 1) =
        -(((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [f]; rw [h0j, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hj0, abs_neg, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hnj, abs_of_nonneg hnonneg]
    · dsimp [f]; rw [hjn, abs_neg, abs_of_nonneg hnonneg]
  have hcorners : f 0 0 = 0 ∧ f (n + 1) (n + 1) = 0 ∧ f 0 (n + 1) = 0 ∧ f (n + 1) 0 = 0 := by
    refine ⟨by simp [f], by simp [f], ?_, ?_⟩
    · dsimp [f]
      have : pathTransPoly (n + 2) 0 - pathTransPoly (n + 2) (n + 1) = 0 := by
        unfold pathTransPoly; push_cast; ring
      rw [this, abs_zero]
    · dsimp [f]
      have : pathTransPoly (n + 2) (n + 1) - pathTransPoly (n + 2) 0 = 0 := by
        unfold pathTransPoly; push_cast; ring
      rw [this, abs_zero]
  -- Peel `n + 1` (via `sum_range_succ`) and `0` (via `sum_range_succ'`) from `range (n + 2)`
  have hpeel1D : ∀ g : ℕ → ℝ,
      (∑ x ∈ Finset.range (n + 2), g x) =
        g 0 + (∑ j ∈ Finset.range n, g (j + 1)) + g (n + 1) := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  change (1 / 2 : ℝ) * (∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2), f a b) -
      (1 / 2 : ℝ) * (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        |pathTransPoly n a - pathTransPoly n b|) = _
  rw [hpeel1D (fun a => ∑ b ∈ Finset.range (n + 2), f a b),
    hpeel1D (fun b => f 0 b), hpeel1D (fun b => f (n + 1) b)]
  have hmid : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n + 2), f (a + 1) b) =
      (∑ a ∈ Finset.range n, f (a + 1) 0) +
        (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |pathTransPoly n a - pathTransPoly n b|) +
        (∑ a ∈ Finset.range n, f (a + 1) (n + 1)) := by
    have hinner : ∀ a ∈ Finset.range n,
        (∑ b ∈ Finset.range (n + 2), f (a + 1) b) =
          f (a + 1) 0 + (∑ b ∈ Finset.range n, |pathTransPoly n a - pathTransPoly n b|) +
            f (a + 1) (n + 1) := by
      intro a _
      rw [hpeel1D]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun b _ => hshift a b
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hmid, hcorners.1, hcorners.2.1, hcorners.2.2.1, hcorners.2.2.2,
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.2.1),
    Finset.sum_congr rfl (fun j hj => (hend0 j hj).2.2.2)]
  -- Evaluate `∑_{j < n} (j + 1)(n - j) = n(n + 1)(n + 2) / 6`
  have hquad_sum : (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
    have hexp : ∀ j : ℕ, ((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ)) =
        -(j : ℝ) ^ 2 + ((n : ℝ) - 1) * (j : ℝ) + (n : ℝ) := fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_sq, sum_range_cast_id]
    ring
  rw [hquad_sum]
  ring

/-- **Exact Quartic Closed Form for `G(π_{P_{2m}})` (Even `n = 2m`)**:
`G(π_{P_n}) = n^2 (n^2 - 4) / 24`. -/
theorem transmissionGini_pathGraph_even (m : ℕ) :
    transmissionGini (pathGraph (2 * m)) =
      ((2 * (m : ℝ)) ^ 2 * ((2 * (m : ℝ)) ^ 2 - 4)) / 24 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, transmissionGini_pathGraph_eq_range_sum 0]
    norm_num
  | succ k ih =>
    have hstep := transmissionGini_pathGraph_add_two (2 * k)
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    push_cast at hstep ⊢
    linarith

/-- **Exact Quartic Closed Form for `G(π_{P_{2m+1}})` (Odd `n = 2m + 1`)**:
`G(π_{P_n}) = (n^2 - 1)(n^2 - 3) / 24`. -/
theorem transmissionGini_pathGraph_odd (m : ℕ) :
    transmissionGini (pathGraph (2 * m + 1)) =
      (((2 * (m : ℝ) + 1) ^ 2 - 1) * ((2 * (m : ℝ) + 1) ^ 2 - 3)) / 24 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, transmissionGini_pathGraph_eq_range_sum 1]
    simp [pathTransPoly]
  | succ k ih =>
    have hstep := transmissionGini_pathGraph_add_two (2 * k + 1)
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h2]
    push_cast at hstep ⊢
    linarith

/-- **Exact Quartic Closed Form for `HT(P_{2m})` (Even `n = 2m`)**:
`HT(P_n) = n(5n^3 - 4n^2 - 8n + 4) / 24`. -/
theorem hittingTimeIndex_pathGraph_even (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m)) =
      (2 * (m : ℝ)) * (5 * (2 * (m : ℝ)) ^ 3 - 4 * (2 * (m : ℝ)) ^ 2 -
        8 * (2 * (m : ℝ)) + 4) / 24 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hittingTimeIndex]
  · have h1 : 1 ≤ 2 * m := by omega
    rw [hittingTimeIndex_eq_wiener_add_transmissionGini (isTree_pathGraph h1),
      Fintype.card_fin, wienerIndex_pathGraph_cast_real, transmissionGini_pathGraph_even]
    push_cast
    ring

/-- **Exact Quartic Closed Form for `HT(P_{2m+1})` (Odd `n = 2m + 1`)**:
`HT(P_n) = (n^2 - 1)(5n^2 - 4n - 3) / 24`. -/
theorem hittingTimeIndex_pathGraph_odd (m : ℕ) :
    hittingTimeIndex (pathGraph (2 * m + 1)) =
      ((2 * (m : ℝ) + 1) ^ 2 - 1) *
        (5 * (2 * (m : ℝ) + 1) ^ 2 - 4 * (2 * (m : ℝ) + 1) - 3) / 24 := by
  have h1 : 1 ≤ 2 * m + 1 := by omega
  rw [hittingTimeIndex_eq_wiener_add_transmissionGini (isTree_pathGraph h1),
    Fintype.card_fin, wienerIndex_pathGraph_cast_real, transmissionGini_pathGraph_odd]
  push_cast
  ring

end EndpointPeelingAndQuarticClosedForms

end HittingTimeIndex
