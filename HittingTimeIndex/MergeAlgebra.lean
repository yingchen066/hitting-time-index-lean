/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
/-!
# Algebraic Coupling Identities for Pendant-Path Merging

This module proves the exact polynomial identities and universal piecewise-linear lower bounds
governing the change in `HT(T) = (n - 1) * W(T) + G(π_T)` when two pendant paths of lengths
`p ≥ q ≥ 1` at a vertex `v` (with complement `R` of size `r = n - p - q ≥ p + 1`) are merged into
a single pendant path of length `p + q`.
-/


@[expose] public section

open scoped BigOperators

namespace HittingTimeIndex

section MergePolynomials

/-- Shifted transmission offset `α_i = i * (n - 2p - 1) + i^2` along an arm of length `p`. -/
def alphaVal (n p i : ℕ) : ℝ :=
  (i : ℝ) * ((n : ℝ) - 2 * (p : ℝ) - 1) + (i : ℝ) ^ 2

/-- Shifted transmission offset `β_j = j * (n - 2q - 1) + j^2` along an arm of length `q`. -/
def betaVal (n q j : ℕ) : ℝ :=
  (j : ℝ) * ((n : ℝ) - 2 * (q : ℝ) - 1) + (j : ℝ) ^ 2

/-- Shifted transmission offset `γ_k = k * (n - 2p - 2q - 1) + k^2` along the merged arm of
length `p + q`. -/
def gammaVal (n p q k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) + (k : ℝ) ^ 2

/-- The piecewise-linear coupling discrepancy
`f(z) = ∑_{k=1}^{p+q} |z - γ_k| - ∑_{i=1}^p |z - α_i| - ∑_{j=1}^q |z - β_j|`. -/
def mergeDiscrepancy (n p q : ℕ) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (p + q), |z - gammaVal n p q k|) -
    (∑ i ∈ Finset.Icc 1 p, |z - alphaVal n p i|) -
    (∑ j ∈ Finset.Icc 1 q, |z - betaVal n q j|)

/-- Closed-form summation `6 * ∑_{t=1}^M (t * C + t^2) = 3 M (M + 1) C + M (M + 1) (2 M + 1)`. -/
theorem six_mul_sum_Icc_linear_quad (M : ℕ) (C : ℝ) :
    6 * ∑ t ∈ Finset.Icc 1 M, ((t : ℝ) * C + (t : ℝ) ^ 2) =
      3 * (M : ℝ) * ((M : ℝ) + 1) * C + (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    push_cast
    ring

/-- Upper-slice summation: for `s ≤ M`,
`6 * ∑_{t = M - s + 1}^M (t * C + t^2)` equals the difference of `six_mul_sum_Icc_linear_quad` at
`M` and `M - s`. -/
theorem six_mul_sum_Icc_tail_linear_quad {M s : ℕ} (hs : s ≤ M) (C : ℝ) :
    6 * ∑ t ∈ Finset.Icc (M - s + 1) M, ((t : ℝ) * C + (t : ℝ) ^ 2) =
      (3 * (M : ℝ) * ((M : ℝ) + 1) * C + (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1)) -
        (3 * ((M : ℝ) - (s : ℝ)) * ((M : ℝ) - (s : ℝ) + 1) * C +
          ((M : ℝ) - (s : ℝ)) * ((M : ℝ) - (s : ℝ) + 1) * (2 * ((M : ℝ) - (s : ℝ)) + 1)) := by
  have hsplit : Finset.Icc 1 (M - s) ∪ Finset.Icc (M - s + 1) M = Finset.Icc 1 M := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (M - s)) (Finset.Icc (M - s + 1) M) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  have hsum : 6 * ∑ t ∈ Finset.Icc 1 (M - s) ∪ Finset.Icc (M - s + 1) M,
      ((t : ℝ) * C + (t : ℝ) ^ 2) =
      6 * ∑ t ∈ Finset.Icc 1 M, ((t : ℝ) * C + (t : ℝ) ^ 2) := by rw [hsplit]
  rw [Finset.sum_union hdisj, mul_add, six_mul_sum_Icc_linear_quad,
    six_mul_sum_Icc_linear_quad] at hsum
  have hcast : ((M - s : ℕ) : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs
  rw [hcast] at hsum
  linarith

/-- Full-sum polynomial identity: for `n = r + p + q`,
`∑ γ_k - ∑ α_i - ∑ β_j = p * q * (r - p - q - 2)`. -/
theorem sum_gamma_sub_alpha_beta {p q r n : ℕ} (hn : n = r + p + q) :
    (∑ k ∈ Finset.Icc 1 (p + q), gammaVal n p q k) -
        (∑ i ∈ Finset.Icc 1 p, alphaVal n p i) -
        (∑ j ∈ Finset.Icc 1 q, betaVal n q j) =
      (p : ℝ) * (q : ℝ) * ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) := by
  unfold gammaVal alphaVal betaVal
  have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
  rw [hnR]
  suffices h6 : 6 * ((∑ k ∈ Finset.Icc 1 (p + q),
        ((k : ℝ) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) + (k : ℝ) ^ 2)) -
      (∑ i ∈ Finset.Icc 1 p,
        ((i : ℝ) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1) + (i : ℝ) ^ 2)) -
      (∑ j ∈ Finset.Icc 1 q,
        ((j : ℝ) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1) + (j : ℝ) ^ 2))) =
      6 * ((p : ℝ) * (q : ℝ) * ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2)) by linarith
  have h1 := six_mul_sum_Icc_linear_quad (p + q)
    ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1)
  have h2 := six_mul_sum_Icc_linear_quad p ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1)
  have h3 := six_mul_sum_Icc_linear_quad q ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1)
  push_cast at h1
  linarith [
    show (3 * ((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) +
          ((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) + 1) * (2 * ((p : ℝ) + (q : ℝ)) + 1)) -
        (3 * (p : ℝ) * ((p : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1) +
          (p : ℝ) * ((p : ℝ) + 1) * (2 * (p : ℝ) + 1)) -
        (3 * (q : ℝ) * ((q : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1) +
          (q : ℝ) * ((q : ℝ) + 1) * (2 * (q : ℝ) + 1)) =
        6 * ((p : ℝ) * (q : ℝ) * ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2)) by ring]

/-- Top-slice polynomial identity: for `a ≤ p`, `b ≤ q`, and `n = r + p + q`,
`∑_{k = p+q-a-b+1}^{p+q} γ_k - ∑_{i = p-a+1}^p α_i - ∑_{j = q-b+1}^q β_j`
`= (r - p - q - 2)(a(q - b) + b p) + a(q - b)(q - b + 1) + b(p - a)(p - a + 1)`. -/
theorem tail_gamma_sub_alpha_beta {p q r n a b : ℕ} (ha : a ≤ p) (hb : b ≤ q)
    (hn : n = r + p + q) :
    (∑ k ∈ Finset.Icc (p + q - (a + b) + 1) (p + q), gammaVal n p q k) -
        (∑ i ∈ Finset.Icc (p - a + 1) p, alphaVal n p i) -
        (∑ j ∈ Finset.Icc (q - b + 1) q, betaVal n q j) =
      ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) * ((a : ℝ) * ((q : ℝ) - (b : ℝ)) + (b : ℝ) * (p : ℝ)) +
        (a : ℝ) * ((q : ℝ) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) + 1) +
        (b : ℝ) * ((p : ℝ) - (a : ℝ)) * ((p : ℝ) - (a : ℝ) + 1) := by
  unfold gammaVal alphaVal betaVal
  have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
  rw [hnR]
  have hab : a + b ≤ p + q := Nat.add_le_add ha hb
  have h1 := six_mul_sum_Icc_tail_linear_quad hab
    ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1)
  have h2 := six_mul_sum_Icc_tail_linear_quad ha ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1)
  have h3 := six_mul_sum_Icc_tail_linear_quad hb ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1)
  push_cast at h1
  linarith [
    show ((3 * ((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) +
          ((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) + 1) * (2 * ((p : ℝ) + (q : ℝ)) + 1)) -
        (3 * ((p : ℝ) + (q : ℝ) - ((a : ℝ) + (b : ℝ))) *
            ((p : ℝ) + (q : ℝ) - ((a : ℝ) + (b : ℝ)) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) +
          ((p : ℝ) + (q : ℝ) - ((a : ℝ) + (b : ℝ))) *
            ((p : ℝ) + (q : ℝ) - ((a : ℝ) + (b : ℝ)) + 1) *
            (2 * ((p : ℝ) + (q : ℝ) - ((a : ℝ) + (b : ℝ))) + 1))) -
      ((3 * (p : ℝ) * ((p : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1) +
          (p : ℝ) * ((p : ℝ) + 1) * (2 * (p : ℝ) + 1)) -
        (3 * ((p : ℝ) - (a : ℝ)) * ((p : ℝ) - (a : ℝ) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1) +
          ((p : ℝ) - (a : ℝ)) * ((p : ℝ) - (a : ℝ) + 1) * (2 * ((p : ℝ) - (a : ℝ)) + 1))) -
      ((3 * (q : ℝ) * ((q : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1) +
          (q : ℝ) * ((q : ℝ) + 1) * (2 * (q : ℝ) + 1)) -
        (3 * ((q : ℝ) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1) +
          ((q : ℝ) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) + 1) * (2 * ((q : ℝ) - (b : ℝ)) + 1))) =
      6 * (((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) *
            ((a : ℝ) * ((q : ℝ) - (b : ℝ)) + (b : ℝ) * (p : ℝ)) +
          (a : ℝ) * ((q : ℝ) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) + 1) +
          (b : ℝ) * ((p : ℝ) - (a : ℝ)) * ((p : ℝ) - (a : ℝ) + 1)) by ring]

/-- Bottom-slice polynomial identity: for `a ≤ p`, `b ≤ q`, and `n = r + p + q`,
`∑_{i=1}^a α_i + ∑_{j=1}^b β_j - ∑_{k=1}^{a+b} γ_k`
`= a b (p + q + 2 - r) + a(a + 1)(q - b) + b(b + 1)(p - a)`. -/
theorem prefix_alpha_beta_sub_gamma {p q r n a b : ℕ} (hn : n = r + p + q) :
    (∑ i ∈ Finset.Icc 1 a, alphaVal n p i) +
        (∑ j ∈ Finset.Icc 1 b, betaVal n q j) -
        (∑ k ∈ Finset.Icc 1 (a + b), gammaVal n p q k) =
      (a : ℝ) * (b : ℝ) * ((p : ℝ) + (q : ℝ) + 2 - (r : ℝ)) +
        (a : ℝ) * ((a : ℝ) + 1) * ((q : ℝ) - (b : ℝ)) +
        (b : ℝ) * ((b : ℝ) + 1) * ((p : ℝ) - (a : ℝ)) := by
  unfold alphaVal betaVal gammaVal
  have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
  rw [hnR]
  have h1 := six_mul_sum_Icc_linear_quad a ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1)
  have h2 := six_mul_sum_Icc_linear_quad b ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1)
  have h3 := six_mul_sum_Icc_linear_quad (a + b)
    ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1)
  push_cast at h3
  linarith [
    show (3 * (a : ℝ) * ((a : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 1) +
          (a : ℝ) * ((a : ℝ) + 1) * (2 * (a : ℝ) + 1)) +
        (3 * (b : ℝ) * ((b : ℝ) + 1) * ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (q : ℝ) - 1) +
          (b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 1)) -
        (3 * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1) *
            ((r : ℝ) + (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) - 2 * (q : ℝ) - 1) +
          ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1) * (2 * ((a : ℝ) + (b : ℝ)) + 1)) =
      6 * ((a : ℝ) * (b : ℝ) * ((p : ℝ) + (q : ℝ) + 2 - (r : ℝ)) +
          (a : ℝ) * ((a : ℝ) + 1) * ((q : ℝ) - (b : ℝ)) +
          (b : ℝ) * ((b : ℝ) + 1) * ((p : ℝ) - (a : ℝ))) by ring]

end MergePolynomials

section UniversalPiecewiseBound

private lemma exists_Icc_tail_of_mono (M : ℕ) (g : ℕ → ℝ)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ M → g i ≤ g j) (z : ℝ) :
    ∃ a ≤ M, (Finset.Icc 1 M).filter (fun t => z < g t) = Finset.Icc (M - a + 1) M := by
  induction M with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ m ih =>
    by_cases htop : z < g (m + 1)
    · obtain ⟨a', ha'le, ha'eq⟩ :=
        ih (fun i j hi hij hjm => hmono hi hij (Nat.le_succ_of_le hjm))
      refine ⟨a' + 1, Nat.succ_le_succ ha'le, ?_⟩
      have hsub : m + 1 - (a' + 1) + 1 = m - a' + 1 := by omega
      rw [hsub]
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ht1, htle⟩, hzt⟩
        rcases eq_or_lt_of_le htle with rfl | htlt
        · omega
        · have hmem : t ∈ (Finset.Icc 1 m).filter (fun t => z < g t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, Nat.le_of_lt_succ htlt⟩, hzt⟩
          rw [ha'eq, Finset.mem_Icc] at hmem
          omega
      · rintro ⟨htlo, hthi⟩
        refine ⟨⟨by omega, hthi⟩, ?_⟩
        rcases eq_or_lt_of_le hthi with rfl | htlt
        · exact htop
        · have hmem : t ∈ Finset.Icc (m - a' + 1) m := Finset.mem_Icc.mpr ⟨htlo, by omega⟩
          rw [← ha'eq, Finset.mem_filter] at hmem
          exact hmem.2
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [Nat.sub_zero]
      have hempty : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by simp
      rw [hempty, Finset.filter_eq_empty_iff]
      intro t ht hzt
      simp only [Finset.mem_Icc] at ht
      have hgle := hmono ht.1 ht.2 le_rfl
      linarith

private lemma exists_Icc_prefix_of_mono (M : ℕ) (g : ℕ → ℝ)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ M → g i ≤ g j) (z : ℝ) :
    ∃ a ≤ M, (Finset.Icc 1 M).filter (fun t => g t < z) = Finset.Icc 1 a := by
  induction M with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ m ih =>
    by_cases htop : g (m + 1) < z
    · refine ⟨m + 1, le_rfl, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro ht
      exact lt_of_le_of_lt (hmono ht.1 ht.2 le_rfl) htop
    · obtain ⟨a', ha'le, ha'eq⟩ :=
        ih (fun i j hi hij hjm => hmono hi hij (Nat.le_succ_of_le hjm))
      refine ⟨a', Nat.le_succ_of_le ha'le, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ht1, htle⟩, htz⟩
        rcases eq_or_lt_of_le htle with rfl | htlt
        · linarith
        · have hmem : t ∈ (Finset.Icc 1 m).filter (fun t => g t < z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, Nat.le_of_lt_succ htlt⟩, htz⟩
          rw [ha'eq, Finset.mem_Icc] at hmem
          exact hmem
      · rintro ⟨ht1, hta'⟩
        have hmem : t ∈ Finset.Icc 1 a' := Finset.mem_Icc.mpr ⟨ht1, hta'⟩
        rw [← ha'eq, Finset.mem_filter, Finset.mem_Icc] at hmem
        exact ⟨⟨hmem.1.1, by omega⟩, hmem.2⟩

private lemma alphaVal_mono {p q r n : ℕ} (hq : 1 ≤ q) (hr : p + 1 ≤ r) (hn : n = r + p + q) :
    ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ p → alphaVal n p i ≤ alphaVal n p j := by
  intro i j _ hij _
  unfold alphaVal
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hC : 0 ≤ (n : ℝ) - 2 * (p : ℝ) - 1 := by
    have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hrR : (p : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  nlinarith

private lemma betaVal_mono {p q r n : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hr : p + 1 ≤ r)
    (hn : n = r + p + q) :
    ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ q → betaVal n q i ≤ betaVal n q j := by
  intro i j _ hij _
  unfold betaVal
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hC : 0 ≤ (n : ℝ) - 2 * (q : ℝ) - 1 := by
    have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
    have hrR : (p : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  nlinarith

private lemma abs_sub_add_eq_add_two_max (z m : ℝ) :
    |z - m| + m = z + 2 * max 0 (m - z) := by
  rcases le_total z m with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    ring

private lemma abs_sub_sub_eq_neg_add_two_max (z m : ℝ) :
    |z - m| - m = -z + 2 * max 0 (z - m) := by
  rcases le_total z m with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring

private lemma sum_abs_add_eq (M : ℕ) (g : ℕ → ℝ) (z : ℝ) :
    (∑ t ∈ Finset.Icc 1 M, |z - g t|) + ∑ t ∈ Finset.Icc 1 M, g t =
      (M : ℝ) * z + 2 * ∑ t ∈ Finset.Icc 1 M, max 0 (g t - z) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [abs_sub_add_eq_add_two_max]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]

private lemma sum_abs_sub_eq (M : ℕ) (g : ℕ → ℝ) (z : ℝ) :
    (∑ t ∈ Finset.Icc 1 M, |z - g t|) - ∑ t ∈ Finset.Icc 1 M, g t =
      -(M : ℝ) * z + 2 * ∑ t ∈ Finset.Icc 1 M, max 0 (z - g t) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [abs_sub_sub_eq_neg_add_two_max]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

private lemma sum_max_zero_sub_eq_filter_sum {M : ℕ} (g : ℕ → ℝ) (z : ℝ) :
    ∑ t ∈ Finset.Icc 1 M, max 0 (g t - z) =
      ∑ t ∈ (Finset.Icc 1 M).filter (fun t => z < g t), (g t - z) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : z < g t
  · simp [h, max_eq_right (by linarith : 0 ≤ g t - z)]
  · simp [h, max_eq_left (by linarith : g t - z ≤ 0)]

private lemma sum_max_zero_sub_rev_eq_filter_sum {M : ℕ} (g : ℕ → ℝ) (z : ℝ) :
    ∑ t ∈ Finset.Icc 1 M, max 0 (z - g t) =
      ∑ t ∈ (Finset.Icc 1 M).filter (fun t => g t < z), (z - g t) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : g t < z
  · simp [h, max_eq_right (by linarith : 0 ≤ z - g t)]
  · simp [h, max_eq_left (by linarith : z - g t ≤ 0)]

private lemma card_Icc_tail {M s : ℕ} (hs : s ≤ M) :
    (Finset.Icc (M - s + 1) M).card = s := by
  rw [Nat.card_Icc]
  omega

/-- **Universal Pointwise Lower Bound**:
For all `1 ≤ q ≤ p`, `p + 1 ≤ r`, `n = r + p + q`, and every `z : ℝ`,
`-(p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2| ≤ mergeDiscrepancy n p q z`. -/
theorem mergeDiscrepancy_ge_neg_universal {p q r n : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hr : p + 1 ≤ r) (hn : n = r + p + q) (z : ℝ) :
    -(p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2| ≤ mergeDiscrepancy n p q z := by
  have hfull := sum_gamma_sub_alpha_beta (p := p) (q := q) (r := r) hn
  by_cases hreg : p + q + 2 ≤ r
  · -- Regime 1: `r ≥ p + q + 2`
    have hr_nonneg : 0 ≤ (r : ℝ) - (p : ℝ) - (q : ℝ) - 2 := by
      have : ((p + q + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hreg
      push_cast at this
      linarith
    rw [abs_of_nonneg hr_nonneg]
    have hg := sum_abs_add_eq (p + q) (gammaVal n p q) z
    have ha_abs := sum_abs_add_eq p (alphaVal n p) z
    have hb_abs := sum_abs_add_eq q (betaVal n q) z
    push_cast at hg
    have hexpand : mergeDiscrepancy n p q z +
        (p : ℝ) * (q : ℝ) * ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) =
        2 * ((∑ k ∈ Finset.Icc 1 (p + q), max 0 (gammaVal n p q k - z)) -
          (∑ i ∈ Finset.Icc 1 p, max 0 (alphaVal n p i - z)) -
          (∑ j ∈ Finset.Icc 1 q, max 0 (betaVal n q j - z))) := by
      unfold mergeDiscrepancy
      linarith
    obtain ⟨a, hap, ha_eq⟩ := exists_Icc_tail_of_mono p (alphaVal n p) (alphaVal_mono hq hr hn) z
    obtain ⟨b, hbq, hb_eq⟩ :=
      exists_Icc_tail_of_mono q (betaVal n q) (betaVal_mono hq hqp hr hn) z
    have ha_eval : ∑ i ∈ Finset.Icc 1 p, max 0 (alphaVal n p i - z) =
        (∑ i ∈ Finset.Icc (p - a + 1) p, alphaVal n p i) - (a : ℝ) * z := by
      rw [sum_max_zero_sub_eq_filter_sum, ha_eq, Finset.sum_sub_distrib, Finset.sum_const,
        card_Icc_tail hap, nsmul_eq_mul]
    have hb_eval : ∑ j ∈ Finset.Icc 1 q, max 0 (betaVal n q j - z) =
        (∑ j ∈ Finset.Icc (q - b + 1) q, betaVal n q j) - (b : ℝ) * z := by
      rw [sum_max_zero_sub_eq_filter_sum, hb_eq, Finset.sum_sub_distrib, Finset.sum_const,
        card_Icc_tail hbq, nsmul_eq_mul]
    have hab : a + b ≤ p + q := Nat.add_le_add hap hbq
    have hsub_gamma : Finset.Icc (p + q - (a + b) + 1) (p + q) ⊆ Finset.Icc 1 (p + q) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    have hg_ge : (∑ k ∈ Finset.Icc (p + q - (a + b) + 1) (p + q), gammaVal n p q k) -
        ((a : ℝ) + (b : ℝ)) * z ≤
        ∑ k ∈ Finset.Icc 1 (p + q), max 0 (gammaVal n p q k - z) := by
      calc
        (∑ k ∈ Finset.Icc (p + q - (a + b) + 1) (p + q), gammaVal n p q k) -
            ((a : ℝ) + (b : ℝ)) * z
          = ∑ k ∈ Finset.Icc (p + q - (a + b) + 1) (p + q), (gammaVal n p q k - z) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, card_Icc_tail hab, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ k ∈ Finset.Icc (p + q - (a + b) + 1) (p + q), max 0 (gammaVal n p q k - z) :=
          Finset.sum_le_sum fun k _ => le_max_right 0 _
        _ ≤ ∑ k ∈ Finset.Icc 1 (p + q), max 0 (gammaVal n p q k - z) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_gamma fun _ _ _ => le_max_left 0 _
    have htail := tail_gamma_sub_alpha_beta hap hbq hn
    have hpa : 0 ≤ (p : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hap)
    have hqb : 0 ≤ (q : ℝ) - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hbq)
    have htail_nonneg : 0 ≤
        ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) * ((a : ℝ) * ((q : ℝ) - (b : ℝ)) + (b : ℝ) * (p : ℝ)) +
          (a : ℝ) * ((q : ℝ) - (b : ℝ)) * ((q : ℝ) - (b : ℝ) + 1) +
          (b : ℝ) * ((p : ℝ) - (a : ℝ)) * ((p : ℝ) - (a : ℝ) + 1) := by positivity
    linarith
  · -- Regime 2: `r ≤ p + q + 1`
    have hr_le : r ≤ p + q + 1 := by omega
    have hr_nonpos : (r : ℝ) - (p : ℝ) - (q : ℝ) - 2 ≤ 0 := by
      have : (r : ℝ) ≤ ((p + q + 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
      push_cast at this
      linarith
    rw [abs_of_nonpos hr_nonpos]
    have hg := sum_abs_sub_eq (p + q) (gammaVal n p q) z
    have ha_abs := sum_abs_sub_eq p (alphaVal n p) z
    have hb_abs := sum_abs_sub_eq q (betaVal n q) z
    push_cast at hg
    have hexpand : mergeDiscrepancy n p q z +
        (p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ) + 2 - (r : ℝ)) =
        2 * ((∑ k ∈ Finset.Icc 1 (p + q), max 0 (z - gammaVal n p q k)) -
          (∑ i ∈ Finset.Icc 1 p, max 0 (z - alphaVal n p i)) -
          (∑ j ∈ Finset.Icc 1 q, max 0 (z - betaVal n q j))) := by
      unfold mergeDiscrepancy
      linarith
    obtain ⟨a, hap, ha_eq⟩ :=
      exists_Icc_prefix_of_mono p (alphaVal n p) (alphaVal_mono hq hr hn) z
    obtain ⟨b, hbq, hb_eq⟩ :=
      exists_Icc_prefix_of_mono q (betaVal n q) (betaVal_mono hq hqp hr hn) z
    have ha_eval : ∑ i ∈ Finset.Icc 1 p, max 0 (z - alphaVal n p i) =
        (a : ℝ) * z - ∑ i ∈ Finset.Icc 1 a, alphaVal n p i := by
      rw [sum_max_zero_sub_rev_eq_filter_sum, ha_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hb_eval : ∑ j ∈ Finset.Icc 1 q, max 0 (z - betaVal n q j) =
        (b : ℝ) * z - ∑ j ∈ Finset.Icc 1 b, betaVal n q j := by
      rw [sum_max_zero_sub_rev_eq_filter_sum, hb_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hab : a + b ≤ p + q := Nat.add_le_add hap hbq
    have hsub_gamma : Finset.Icc 1 (a + b) ⊆ Finset.Icc 1 (p + q) :=
      Finset.Icc_subset_Icc_right hab
    have hg_ge : ((a : ℝ) + (b : ℝ)) * z - ∑ k ∈ Finset.Icc 1 (a + b), gammaVal n p q k ≤
        ∑ k ∈ Finset.Icc 1 (p + q), max 0 (z - gammaVal n p q k) := by
      calc
        ((a : ℝ) + (b : ℝ)) * z - ∑ k ∈ Finset.Icc 1 (a + b), gammaVal n p q k
          = ∑ k ∈ Finset.Icc 1 (a + b), (z - gammaVal n p q k) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ k ∈ Finset.Icc 1 (a + b), max 0 (z - gammaVal n p q k) :=
          Finset.sum_le_sum fun k _ => le_max_right 0 _
        _ ≤ ∑ k ∈ Finset.Icc 1 (p + q), max 0 (z - gammaVal n p q k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_gamma fun _ _ _ => le_max_left 0 _
    have hpref := prefix_alpha_beta_sub_gamma (a := a) (b := b) hn
    have hpa : 0 ≤ (p : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hap)
    have hqb : 0 ≤ (q : ℝ) - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hbq)
    have hr2 : 0 ≤ (p : ℝ) + (q : ℝ) + 2 - (r : ℝ) := by linarith
    have hpref_nonneg : 0 ≤
        (a : ℝ) * (b : ℝ) * ((p : ℝ) + (q : ℝ) + 2 - (r : ℝ)) +
          (a : ℝ) * ((a : ℝ) + 1) * ((q : ℝ) - (b : ℝ)) +
          (b : ℝ) * ((b : ℝ) + 1) * ((p : ℝ) - (a : ℝ)) := by positivity
    linarith

/-- At the boundary `r = p + 1`, the top value `z_star = p^2 + p * q` equals both `α_p` and
`γ_{p+q}`, dominates every `α_i`, `β_j`, and `γ_k`, and satisfies
`mergeDiscrepancy n p q z_star = p * q * (q + 1)`. -/
theorem mergeDiscrepancy_at_top {p q n : ℕ} (_hq : 1 ≤ q) (hqp : q ≤ p)
    (hn : n = (p + 1) + p + q) :
    let z_star : ℝ := (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ)
    alphaVal n p p = z_star ∧
      gammaVal n p q (p + q) = z_star ∧
      mergeDiscrepancy n p q z_star = (p : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
  intro z_star
  have hnR : (n : ℝ) = (p : ℝ) + 1 + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
  have hqpR : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  have hal : alphaVal n p p = z_star := by
    unfold alphaVal z_star
    rw [hnR]
    ring
  have hga : gammaVal n p q (p + q) = z_star := by
    unfold gammaVal z_star
    rw [hnR]
    push_cast
    ring
  refine ⟨hal, hga, ?_⟩
  have hle_ga : ∀ k ∈ Finset.Icc 1 (p + q), gammaVal n p q k ≤ z_star := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    unfold gammaVal z_star
    rw [hnR]
    nlinarith
  have hle_al : ∀ i ∈ Finset.Icc 1 p, alphaVal n p i ≤ z_star := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    unfold alphaVal z_star
    rw [hnR]
    nlinarith
  have hle_be : ∀ j ∈ Finset.Icc 1 q, betaVal n q j ≤ z_star := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    unfold betaVal z_star
    rw [hnR]
    nlinarith
  have hsum_ga : ∑ k ∈ Finset.Icc 1 (p + q), |z_star - gammaVal n p q k| =
      ((p : ℝ) + (q : ℝ)) * z_star - ∑ k ∈ Finset.Icc 1 (p + q), gammaVal n p q k := by
    have h1 : ∀ k ∈ Finset.Icc 1 (p + q), |z_star - gammaVal n p q k| = z_star - gammaVal n p q k :=
      fun k hk => abs_of_nonneg (sub_nonneg.mpr (hle_ga k hk))
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring
  have hsum_al : ∑ i ∈ Finset.Icc 1 p, |z_star - alphaVal n p i| =
      (p : ℝ) * z_star - ∑ i ∈ Finset.Icc 1 p, alphaVal n p i := by
    have h1 : ∀ i ∈ Finset.Icc 1 p, |z_star - alphaVal n p i| = z_star - alphaVal n p i :=
      fun i hi => abs_of_nonneg (sub_nonneg.mpr (hle_al i hi))
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
  have hsum_be : ∑ j ∈ Finset.Icc 1 q, |z_star - betaVal n q j| =
      (q : ℝ) * z_star - ∑ j ∈ Finset.Icc 1 q, betaVal n q j := by
    have h1 : ∀ j ∈ Finset.Icc 1 q, |z_star - betaVal n q j| = z_star - betaVal n q j :=
      fun j hj => abs_of_nonneg (sub_nonneg.mpr (hle_be j hj))
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
  have hfull := sum_gamma_sub_alpha_beta (p := p) (q := q) (r := p + 1) hn
  push_cast at hfull
  unfold mergeDiscrepancy
  rw [hsum_ga, hsum_al, hsum_be]
  linarith

/-- Total variation `ΔHT = (n - 1)(r - 1) p q + ΔG(π)` under merging two pendant paths of lengths
`p ≥ q ≥ 1` at `v` with complement `R` (`|R| = r`, offsets `z : α → ℝ`). -/
noncomputable def totalMergeDeltaHT {α : Type*} (R : Finset α) (z : α → ℝ) (n p q r : ℕ) : ℝ :=
  ((n : ℝ) - 1) * ((r : ℝ) - 1) * (p : ℝ) * (q : ℝ) +
    (∑ x ∈ R, mergeDiscrepancy n p q (z x)) +
    (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k)) +
      (∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i)) +
      (∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j)))

/-- **Main Algebraic Positivity Theorem (`ΔHT > 0`)**:
For every `1 ≤ q ≤ p`, `p + 1 ≤ r`, `n = r + p + q`, and `|R| = r`, assuming in the balanced
boundary case `r = p + 1 ∧ (q = p ∨ q + 1 = p)` that `R` contains a vertex `x₀` with
`z x₀ = p^2 + p * q`, we have `0 < totalMergeDeltaHT R z n p q r`. -/
theorem totalMergeDeltaHT_pos {α : Type*} [DecidableEq α] (R : Finset α) (z : α → ℝ)
    {n p q r : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hr : p + 1 ≤ r) (hn : n = r + p + q)
    (hR : R.card = r)
    (hbal : r = p + 1 → (q = p ∨ q + 1 = p) →
      ∃ x₀ ∈ R, z x₀ = (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ)) :
    0 < totalMergeDeltaHT R z n p q r := by
  set B : ℝ := (p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|
  have huniv : ∀ w : ℝ, -B ≤ mergeDiscrepancy n p q w := by
    intro w
    have hw := mergeDiscrepancy_ge_neg_universal hq hqp hr hn w
    dsimp [B]
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hq.trans hqp))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpq_pos : (0 : ℝ) < (p : ℝ) * (q : ℝ) := mul_pos hp_pos hq_pos
  have hnR : (n : ℝ) = (r : ℝ) + (p : ℝ) + (q : ℝ) := by exact_mod_cast hn
  by_cases hspec : r = p + 1 ∧ (q = p ∨ q + 1 = p)
  · -- Balanced 3-arm spider boundary case: `r = p + 1` and `q ∈ {p, p - 1}`
    rcases hspec with ⟨hr_eq, hq_cases⟩
    obtain ⟨x₀, hx₀_mem, hx₀_val⟩ := hbal hr_eq hq_cases
    have hn' : n = (p + 1) + p + q := hr_eq ▸ hn
    obtain ⟨hal_top, hga_top, hf_top⟩ := mergeDiscrepancy_at_top hq hqp hn'
    set z_star : ℝ := (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ)
    have hB_eq : B = (p : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
      dsimp [B]
      have hrR : (r : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hr_eq
      have hneg : (r : ℝ) - (p : ℝ) - (q : ℝ) - 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hneg, hrR]
      ring
    -- Lower bound on `R`: `x₀` gives `+B`, the other `r - 1` elements give `≥ -B`
    have hR_sum : -((r : ℝ) - 2) * B ≤ ∑ x ∈ R, mergeDiscrepancy n p q (z x) := by
      rw [← Finset.add_sum_erase _ _ hx₀_mem, hx₀_val, hf_top, ← hB_eq]
      have herase : -((r : ℝ) - 1) * B ≤ ∑ x ∈ R.erase x₀, mergeDiscrepancy n p q (z x) := by
        calc
          -((r : ℝ) - 1) * B = ∑ _x ∈ R.erase x₀, (-B) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hx₀_mem, hR, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            ring
          _ ≤ ∑ x ∈ R.erase x₀, mergeDiscrepancy n p q (z x) :=
            Finset.sum_le_sum fun x _ => huniv (z x)
      linarith
    -- Lower bound on `Icc 1 (p + q)`: `p + q` gives `+B`, the other `p + q - 1` give `≥ -B`
    have hpq_mem : p + q ∈ Finset.Icc 1 (p + q) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hga_sum : -((p : ℝ) + (q : ℝ) - 2) * B ≤
        ∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k) := by
      rw [← Finset.add_sum_erase _ _ hpq_mem, hga_top, hf_top, ← hB_eq]
      have herase : -((p : ℝ) + (q : ℝ) - 1) * B ≤
          ∑ k ∈ (Finset.Icc 1 (p + q)).erase (p + q), mergeDiscrepancy n p q (gammaVal n p q k) := by
        calc
          -((p : ℝ) + (q : ℝ) - 1) * B =
              ∑ _k ∈ (Finset.Icc 1 (p + q)).erase (p + q), (-B) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hpq_mem, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p + q),
              Nat.cast_add, Nat.cast_one]
            ring
          _ ≤ ∑ k ∈ (Finset.Icc 1 (p + q)).erase (p + q),
              mergeDiscrepancy n p q (gammaVal n p q k) :=
            Finset.sum_le_sum fun k _ => huniv _
      linarith
    -- Lower bound on `Icc 1 p`: `p` gives `+B`, the other `p - 1` give `≥ -B`
    have hp_mem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hq.trans hqp, le_rfl⟩
    have hal_sum : -((p : ℝ) - 2) * B ≤
        ∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i) := by
      rw [← Finset.add_sum_erase _ _ hp_mem, hal_top, hf_top, ← hB_eq]
      have herase : -((p : ℝ) - 1) * B ≤
          ∑ i ∈ (Finset.Icc 1 p).erase p, mergeDiscrepancy n p q (alphaVal n p i) := by
        calc
          -((p : ℝ) - 1) * B = ∑ _i ∈ (Finset.Icc 1 p).erase p, (-B) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hp_mem, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub (hq.trans hqp), Nat.cast_one]
            ring
          _ ≤ ∑ i ∈ (Finset.Icc 1 p).erase p, mergeDiscrepancy n p q (alphaVal n p i) :=
            Finset.sum_le_sum fun i _ => huniv _
      linarith
    -- Lower bound on `Icc 1 q`: all `q` elements give `≥ -B`
    have hbe_sum : -(q : ℝ) * B ≤
        ∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j) := by
      calc
        -(q : ℝ) * B = ∑ _j ∈ Finset.Icc 1 q, (-B) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        _ ≤ ∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j) :=
          Finset.sum_le_sum fun j _ => huniv _
    unfold totalMergeDeltaHT
    have hsum_coef : -((r : ℝ) - 2) * B +
        (1 / 2 : ℝ) * (-((p : ℝ) + (q : ℝ) - 2) * B + -((p : ℝ) - 2) * B + -(q : ℝ) * B) =
        -((n : ℝ) - 4) * ((q : ℝ) + 1) * ((p : ℝ) * (q : ℝ)) := by
      rw [hB_eq, hnR]
      ring
    have htot_ge : (((n : ℝ) - 1) * ((r : ℝ) - 1) - ((n : ℝ) - 4) * ((q : ℝ) + 1)) *
        ((p : ℝ) * (q : ℝ)) ≤
        ((n : ℝ) - 1) * ((r : ℝ) - 1) * (p : ℝ) * (q : ℝ) +
          (∑ x ∈ R, mergeDiscrepancy n p q (z x)) +
          (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k)) +
            (∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i)) +
            (∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j))) := by
      linarith
    have hrR : (r : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hr_eq
    have hcoef_pos : 0 < ((n : ℝ) - 1) * ((r : ℝ) - 1) - ((n : ℝ) - 4) * ((q : ℝ) + 1) := by
      rcases hq_cases with hqp_eq | hqp_sub
      · have hqR : (q : ℝ) = (p : ℝ) := by exact_mod_cast hqp_eq
        have hid : ((n : ℝ) - 1) * ((r : ℝ) - 1) - ((n : ℝ) - 4) * ((q : ℝ) + 1) = 3 := by
          rw [hnR, hrR, hqR]
          ring
        linarith
      · have hqR : (q : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hqp_sub
        have hid : ((n : ℝ) - 1) * ((r : ℝ) - 1) - ((n : ℝ) - 4) * ((q : ℝ) + 1) = 3 * (p : ℝ) := by
          rw [hnR, hrR, ← hqR]
          ring
        linarith
    exact lt_of_lt_of_le (mul_pos hcoef_pos hpq_pos) htot_ge
  · -- General case: `r ≥ p + 2` OR `q + 2 ≤ p`; universal bound `-B` on all `n` weighted terms suffices!
    have hR_sum : -(r : ℝ) * B ≤ ∑ x ∈ R, mergeDiscrepancy n p q (z x) := by
      calc
        -(r : ℝ) * B = ∑ _x ∈ R, (-B) := by
          rw [Finset.sum_const, hR, nsmul_eq_mul]
          ring
        _ ≤ ∑ x ∈ R, mergeDiscrepancy n p q (z x) := Finset.sum_le_sum fun x _ => huniv _
    have hga_sum : -((p : ℝ) + (q : ℝ)) * B ≤
        ∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k) := by
      calc
        -((p : ℝ) + (q : ℝ)) * B = ∑ _k ∈ Finset.Icc 1 (p + q), (-B) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add]
          ring
        _ ≤ ∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k) :=
          Finset.sum_le_sum fun k _ => huniv _
    have hal_sum : -(p : ℝ) * B ≤
        ∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i) := by
      calc
        -(p : ℝ) * B = ∑ _i ∈ Finset.Icc 1 p, (-B) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        _ ≤ ∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i) :=
          Finset.sum_le_sum fun i _ => huniv _
    have hbe_sum : -(q : ℝ) * B ≤
        ∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j) := by
      calc
        -(q : ℝ) * B = ∑ _j ∈ Finset.Icc 1 q, (-B) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        _ ≤ ∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j) :=
          Finset.sum_le_sum fun j _ => huniv _
    unfold totalMergeDeltaHT
    have htot_ge : (((n : ℝ) - 1) * ((r : ℝ) - 1) -
        (n : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) * ((p : ℝ) * (q : ℝ)) ≤
        ((n : ℝ) - 1) * ((r : ℝ) - 1) * (p : ℝ) * (q : ℝ) +
          (∑ x ∈ R, mergeDiscrepancy n p q (z x)) +
          (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc 1 (p + q), mergeDiscrepancy n p q (gammaVal n p q k)) +
            (∑ i ∈ Finset.Icc 1 p, mergeDiscrepancy n p q (alphaVal n p i)) +
            (∑ j ∈ Finset.Icc 1 q, mergeDiscrepancy n p q (betaVal n q j))) := by
      dsimp [B] at hR_sum hga_sum hal_sum hbe_sum
      linarith [
        show ((n : ℝ) - 1) * ((r : ℝ) - 1) * (p : ℝ) * (q : ℝ) -
            (r : ℝ) * ((p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) +
            (1 / 2 : ℝ) * (-((p : ℝ) + (q : ℝ)) *
                ((p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) +
              -(p : ℝ) * ((p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) +
              -(q : ℝ) * ((p : ℝ) * (q : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|)) =
          (((n : ℝ) - 1) * ((r : ℝ) - 1) -
            ((r : ℝ) + (p : ℝ) + (q : ℝ)) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) *
            ((p : ℝ) * (q : ℝ)) by ring,
        show (((n : ℝ) - 1) * ((r : ℝ) - 1) -
            ((r : ℝ) + (p : ℝ) + (q : ℝ)) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) *
            ((p : ℝ) * (q : ℝ)) =
          (((n : ℝ) - 1) * ((r : ℝ) - 1) -
            (n : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2|) * ((p : ℝ) * (q : ℝ)) by rw [hnR]]
    have hcoef_pos : 0 < ((n : ℝ) - 1) * ((r : ℝ) - 1) -
        (n : ℝ) * |(r : ℝ) - (p : ℝ) - (q : ℝ) - 2| := by
      by_cases hreg : p + q + 2 ≤ r
      · have hr_nonneg : 0 ≤ (r : ℝ) - (p : ℝ) - (q : ℝ) - 2 := by
          have : ((p + q + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hreg
          push_cast at this
          linarith
        rw [abs_of_nonneg hr_nonneg, hnR]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith [
          show ((r : ℝ) + (p : ℝ) + (q : ℝ) - 1) * ((r : ℝ) - 1) -
              ((r : ℝ) + (p : ℝ) + (q : ℝ)) * ((r : ℝ) - (p : ℝ) - (q : ℝ) - 2) =
            (r : ℝ) * ((p : ℝ) + (q : ℝ)) + ((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) + 1) + 1 by
            ring]
      · have hr_le : r ≤ p + q + 1 := by omega
        have hr_nonpos : (r : ℝ) - (p : ℝ) - (q : ℝ) - 2 ≤ 0 := by
          have : (r : ℝ) ≤ ((p + q + 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
          push_cast at this
          linarith
        rw [abs_of_nonpos hr_nonpos, hnR]
        have hgap_nat : 1 ≤ 2 * r - p - q - 3 := by omega
        have hgapR : (1 : ℝ) ≤ 2 * (r : ℝ) - (p : ℝ) - (q : ℝ) - 3 := by
          have hadd : p + q + 4 ≤ 2 * r := by omega
          have hcast : ((p + q + 4 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hadd
          push_cast at hcast
          linarith
        nlinarith [
          show ((r : ℝ) + (p : ℝ) + (q : ℝ) - 1) * ((r : ℝ) - 1) -
              ((r : ℝ) + (p : ℝ) + (q : ℝ)) * (-((r : ℝ) - (p : ℝ) - (q : ℝ) - 2)) =
            ((r : ℝ) + (p : ℝ) + (q : ℝ)) * (2 * (r : ℝ) - (p : ℝ) - (q : ℝ) - 3) -
              ((r : ℝ) - 1) by ring]
    exact lt_of_lt_of_le (mul_pos hcoef_pos hpq_pos) htot_ge

end UniversalPiecewiseBound

end HittingTimeIndex
