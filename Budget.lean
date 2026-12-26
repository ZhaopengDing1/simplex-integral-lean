import Triangles
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounding the total weight of an admissible set -/

open Finset
namespace SimplexLP

private theorem tri_real (m : ℕ) :
    (tri m : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast two_tri m

/-- Squared coefficients are successive differences of reciprocal triangular numbers. -/
theorem coeff_sq {m : ℕ} (hm : 1 ≤ m) :
    coeff m ^ 2 = 1 / (tri m : ℝ) - 1 / (tri (m + 1) : ℝ) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [coeff, div_pow, Real.sq_sqrt (by positivity), tri_real, tri_real,
    Nat.cast_add_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  field_simp
  ring

/-- The square-root formula for the block coefficient. -/
theorem coeff_eq_sqrt {m : ℕ} (hm : 1 ≤ m) :
    coeff m = Real.sqrt (1 / (tri m : ℝ) - 1 / (tri (m + 1) : ℝ)) := by
  rw [← coeff_sq hm, Real.sqrt_sq (coeff_nonneg m)]

/-- The squared coefficients telescope over consecutive blocks. -/
theorem sum_coeff_sq {b L : ℕ} (hb : 1 ≤ b) (hbL : b ≤ L) :
    (∑ m ∈ Icc b L, coeff m ^ 2) = 1 / (tri b : ℝ) - 1 / (tri (L + 1) : ℝ) := by
  let f := fun m : ℕ => 1 / (tri m : ℝ)
  calc
    _ = ∑ m ∈ Icc b L, (f m - f (m + 1)) :=
      sum_congr rfl fun _ hm => coeff_sq (hb.trans (mem_Icc.mp hm).1)
    _ = f b - f (L + 1) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (show b ≤ L + 1 by omega),
        sum_range_sub' f, sum_range_sub' f]
      ring

/-- Start at the first block b with q b > 0. Apply Cauchy–Schwarz
using ∑ cₘ² ≤ 1/Tᵦ and ∑ qₘ ≤ k ≤ Tᵦ. -/
theorem block_budget {L k : ℕ} (q : ℕ → ℕ)
    (hcard : (∑ m ∈ Icc 2 L, q m) ≤ k)
    (hcap : ∀ m ∈ Icc 2 L, 0 < q m → k ≤ tri m) :
    (∑ m ∈ Icc 2 L, coeff m * Real.sqrt (q m : ℝ)) ≤ 1 := by
  let s := (Icc 2 L).filter fun m => 0 < q m
  have hs : s ⊆ Icc 2 L := filter_subset _ _
  have hz (m : ℕ) (hm : m ∈ Icc 2 L) (hnot : m ∉ s) :
      coeff m * Real.sqrt (q m : ℝ) = 0 := by
    have hq : q m = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
    simp [hq]
  rw [← sum_subset hs hz]
  by_cases h : s.Nonempty
  · let b := s.min' h
    have hbs : b ∈ s := s.min'_mem h
    have hb := mem_Icc.mp (hs hbs)
    have hb₁ : 1 ≤ b := by omega
    have hkt := hcap b (hs hbs) (mem_filter.mp hbs).2
    have hsub : s ⊆ Icc b L :=
      fun m hm => mem_Icc.mpr ⟨s.min'_le m hm, (mem_Icc.mp (hs hm)).2⟩
    have hc : (∑ m ∈ s, coeff m ^ 2) ≤ 1 / (tri b : ℝ) := by
      calc
        _ ≤ ∑ m ∈ Icc b L, coeff m ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ ≤ _ := by
          rw [sum_coeff_sq hb₁ hb.2]
          exact sub_le_self _ (by positivity)
    have hq : (∑ m ∈ s, Real.sqrt (q m : ℝ) ^ 2) ≤ (tri b : ℝ) := by
      simp only [Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_sum]
      exact Nat.cast_le.mpr ((sum_le_sum_of_subset_of_nonneg hs
        (fun i _ _ => Nat.zero_le (q i))).trans (hcard.trans hkt))
    apply le_of_sq_le_sq _ zero_le_one
    calc
      _ ≤ (∑ m ∈ s, coeff m ^ 2) * ∑ m ∈ s, Real.sqrt (q m : ℝ) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq s coeff (fun m => Real.sqrt (q m : ℝ))
      _ ≤ 1 / (tri b : ℝ) * (tri b : ℝ) :=
        mul_le_mul hc hq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 1 ^ 2 := by
        have ht : 0 < (tri b : ℝ) := by exact_mod_cast tri_pos hb₁
        rw [div_mul_cancel₀ _ ht.ne', one_pow]
  · simp [not_nonempty_iff_eq_empty.mp h]

end SimplexLP

