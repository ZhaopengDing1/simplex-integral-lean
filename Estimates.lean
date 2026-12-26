import Triangles
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Logarithmic estimate for the block sum -/

open Finset
open scoped Real
noncomputable section
namespace SimplexLP

/-- The constant in Lemma 8. -/
def C₀ : ℝ := 2 * Real.log (9 / 2) + 4 * Real.sqrt 2

theorem C₀_pos : 0 < C₀ :=
  add_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)

/-- Multiply by √s and complete the square. -/
private theorem sqrt_step_le {s : ℝ} (hs : 0 < s) :
    2 * √(s + 1) - 2 * √s ≤ 1 / √s := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  nlinarith [Real.sq_sqrt hs.le, Real.sq_sqrt (show 0 ≤ s + 1 by positivity),
    sq_nonneg (√(s + 1) - √s)]

/-- Sum the square-root increments to obtain the integral comparison bound. -/
theorem sqrt_sum_lower (m : ℕ) :
    2 * (√((m : ℝ) + 1) - 1) ≤ ∑ r ∈ range m, 1 / √((r : ℝ) + 1) := by
  let g := fun j : ℕ => 2 * √((j : ℝ) + 1)
  calc
    _ = g m - g 0 := by simp [g, mul_sub]
    _ = ∑ r ∈ range m, (g (r + 1) - g r) := (sum_range_sub g m).symm
    _ ≤ _ := by
      refine sum_le_sum fun r _ => ?_
      simp only [g, Nat.cast_add_one]
      exact sqrt_step_le (by positivity)

/-- Use √(x+1) + √x ≤ 2√(x+2) to bound the error. -/
private theorem sqrt_error {x : ℝ} (hx : 0 < x) :
    4 / (√x * √(x + 1) * √(x + 2)) ≤ 8 * (1 / √x - 1 / √(x + 1)) := by
  have ha : √x ≤ √(x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hb : √(x + 1) ≤ √(x + 2) := Real.sqrt_le_sqrt (by linarith)
  have hs : √(x + 1) + √x ≤ 2 * √(x + 2) := by linarith
  have he : (√(x + 1) - √x) * (√(x + 1) + √x) = 1 := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (show 0 ≤ x + 1 by positivity)]
  have h : 4 / √(x + 2) ≤ 8 * (√(x + 1) - √x) := by
    rw [div_le_iff₀ (by positivity : 0 < √(x + 2))]
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)]
  calc
    _ = (4 / √(x + 2)) / (√x * √(x + 1)) := by rw [div_div, mul_comm (√(x + 2))]
    _ ≤ (8 * (√(x + 1) - √x)) / (√x * √(x + 1)) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      have h₀ : 0 < √x := by positivity
      have h₁ : 0 < √(x + 1) := by positivity
      field_simp

/-- Separate the main term from a telescoping error using x(x+2) ≤ (x+1)². -/
private theorem sqrt_coeff_estimate {x : ℝ} (hx : 0 < x) :
    4 / (x + 1) - 8 * (1 / √x - 1 / √(x + 1)) ≤
      2 / √(x * (x + 1) * (x + 2)) * (2 * (√(x + 1) - 1)) := by
  have hden : √x * √(x + 2) ≤ x + 1 := by
    rw [← Real.sqrt_mul hx.le]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  calc
    _ ≤ 4 / (√x * √(x + 2)) - 4 / (√x * √(x + 1) * √(x + 2)) :=
      sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (sqrt_error hx)
    _ = _ := by
      rw [Real.sqrt_mul (show 0 ≤ x * (x + 1) by positivity), Real.sqrt_mul hx.le]
      have h₀ : 0 < √x := by positivity
      have h₁ : 0 < √(x + 1) := by positivity
      have h₂ : 0 < √(x + 2) := by positivity
      field_simp
      ring

/-- Apply log u ≤ u − 1 to u = (x+2)/(x+1). -/
private theorem log_increment {x : ℝ} (hx : 0 < x) :
    4 * (Real.log (x + 2) - Real.log (x + 1)) ≤ 4 / (x + 1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + 2) / (x + 1) by positivity)
  have he : (x + 2) / (x + 1) - 1 = 1 / (x + 1) := by field_simp; ring
  rw [Real.log_div (by positivity) (by positivity), he] at h
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Combining both terms lets the block estimates telescope in one sum. -/
private def blockPrimitive (m : ℕ) : ℝ :=
  4 * Real.log ((m : ℝ) + 1) + 8 / √(m : ℝ)

private theorem block_increment {m : ℕ} (hm : 2 ≤ m) :
    blockPrimitive (m + 1) - blockPrimitive m ≤
      coeff m * ∑ r ∈ range m, 1 / √((r : ℝ) + 1) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc := coeff_nonneg m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_sum_lower m) hc)
  refine le_trans ?_ (sqrt_coeff_estimate hp)
  unfold blockPrimitive
  rw [Nat.cast_add_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      ← mul_one_div 8, ← mul_one_div 8]
  linarith [log_increment hp]

/-- The cutoff gives 2n < (L+2)². -/
private theorem log_endpoint {n L : ℕ} (hn : 2 ≤ n) (ht : n + 1 < tri (L + 1)) :
    2 * Real.log n - 2 * Real.log (9 / 2) <
      4 * Real.log ((L : ℝ) + 2) - 4 * Real.log 3 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnat : 2 * n < (L + 1) * (L + 1 + 1) := by
    rw [← two_tri]
    omega
  have hr : 2 * (n : ℝ) < ((L : ℝ) + 1) * ((L : ℝ) + 1 + 1) := by exact_mod_cast hnat
  have hq : (n : ℝ) / (9 / 2) < (((L : ℝ) + 2) / 3) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hlog := Real.log_lt_log (by positivity) hq
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    Real.log_div (show (L : ℝ) + 2 ≠ 0 by positivity) (by norm_num), Nat.cast_ofNat] at hlog
  linarith

/-- Sum over complete blocks and retain the positive endpoint term 8/√(L+1). -/
theorem block_estimate {n L : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L) (ht : n + 1 < tri (L + 1)) :
    2 * Real.log n - C₀ <
      ∑ m ∈ Icc 2 L, coeff m * ∑ r ∈ range m, 1 / Real.sqrt ((r : ℝ) + 1) := by
  calc
    _ < blockPrimitive (L + 1) - blockPrimitive 2 := by
      have hroot : (8 : ℝ) / √2 = 4 * √2 := by
        rw [div_eq_iff (by positivity : √(2 : ℝ) ≠ 0)]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      unfold blockPrimitive C₀
      rw [Nat.cast_add_one, Nat.cast_ofNat, hroot,
        show (L : ℝ) + 1 + 1 = (L : ℝ) + 2 by ring, show (2 : ℝ) + 1 = 3 by norm_num]
      linarith [log_endpoint hn ht, show 0 < 8 / √((L : ℝ) + 1) by positivity]
    _ = ∑ m ∈ Icc 2 L, (blockPrimitive (m + 1) - blockPrimitive m) := by
      rw [show Icc 2 L = Ico 2 (L + 1) by ext; simp [Nat.lt_succ_iff]]
      exact (sum_Ico_sub blockPrimitive (show 2 ≤ L + 1 by omega)).symm
    _ ≤ _ := sum_le_sum fun _ hm => block_increment (mem_Icc.mp hm).1

end SimplexLP
