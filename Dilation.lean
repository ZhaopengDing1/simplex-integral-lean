import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Simplex dilation and the gamma integral -/

open MeasureTheory Set
open scoped Pointwise

noncomputable section
namespace SimplexLP

/-- At t = 1 this is the standard simplex Δₙ. -/
def simplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

theorem measurableSet_simplex (n : ℕ) (t : ℝ) : MeasurableSet (simplex n t) := by
  apply IsClosed.measurableSet
  simp only [simplex, Set.setOf_and, Set.setOf_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
    (isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)

/-- Positive dilation by t gives the simplex with coordinate sum at most t. -/
theorem smul_simplex (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t • simplex n 1 = simplex n t := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [simplex, mem_setOf_eq, Pi.smul_apply, smul_eq_mul,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr ht), ← Finset.mul_sum, inv_mul_le_iff₀ ht, mul_one]

/-- The volume element contributes tⁿ and homogeneity contributes one more factor of t. -/
theorem simplex_dilation {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 < t → f (t • x) = t * f x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x in simplex n t, f x) = t ^ (n + 1) * ∫ x in simplex n 1, f x := by
  have hchange := Measure.setIntegral_comp_smul_of_pos volume f (simplex n 1) ht
  rw [Module.finrank_fin_fun, smul_eq_mul,
    smul_simplex n ht] at hchange
  have hhom : (∫ x in simplex n 1, f (t • x)) = t * ∫ x in simplex n 1, f x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_simplex n 1) fun x hx => hf x hx.1 t ht
  rw [pow_succ, mul_assoc, ← hhom, hchange, mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]

/-- The gamma integral at m + 1 converges absolutely. -/
theorem gamma_integrable (m : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ m) (Set.Ioi (0 : ℝ)) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (show 0 < (m : ℝ) + 1 by positivity)

/-- The gamma factor is Γ(m + 1) = m!. -/
theorem gamma_moment (m : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ m) = (m.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity),
    add_sub_cancel_right]
  simp only [Real.rpow_natCast]

end SimplexLP
