import Regularity
import Layer
import ProductLaw

/-! # Lemma 6. The simplex integral as an expectation -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SimplexLP

variable {n : ℕ}

private theorem psi_bounds (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ psi x ∧ psi x ≤ ∑ i, x i :=
  ⟨psi_nonneg hx, psi_le_sum hx⟩

private theorem psi_homogeneous (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (ht : 0 < t) : psi (t • x) = t * psi x :=
  psi_smul hx ht

/-- The simplex integral of ψ converges absolutely. -/
theorem integrableOn_psi_simplex (n : ℕ) (t : ℝ) :
    IntegrableOn psi (simplex n t) :=
  integrableOn_simplex_of_bound (measurable_psi n) psi_bounds t

private theorem measurable_exp_density (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (-(∑ i, x i)))) := by
  have h : Continuous (fun x : Fin n → ℝ => ∑ i, x i) :=
    continuous_finset_sum _ fun i _ => continuous_apply i
  exact h.measurable.neg.exp.ennreal_ofReal

/-- The function ψ is integrable under the product of rate-one exponential laws. -/
theorem integrable_psi_product (n : ℕ) :
    Integrable psi (Measure.pi (fun _ : Fin n => expMeasure 1)) := by
  rw [product_density, integrable_withDensity_iff_integrable_smul' (measurable_exp_density n)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  exact integrable_weighted (measurable_psi n) psi_bounds psi_homogeneous

/-- Lemma 6 for the coordinate variables on the product space. -/
theorem lemma6_product (n : ℕ) :
    ((n + 1).factorial : ℝ) * (∫ x in simplex n 1, psi x) =
      ∫ x, psi x ∂(Measure.pi (fun _ : Fin n => expMeasure 1)) := by
  rw [product_density, integral_withDensity_eq_integral_toReal_smul (measurable_exp_density n)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  exact simplex_weighted_integral (measurable_psi n) psi_bounds psi_homogeneous

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Fin n → Ω → ℝ}

/-- The random variable ψ(Y₁,…,Yₙ) is integrable. -/
theorem integrable_psi_Y (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    Integrable (fun ω => psi (fun i => Y i ω)) P := by
  have h := integrable_psi_product n
  rw [← joint_law hY hind hlaw] at h
  exact h.comp_measurable (measurable_pi_lambda _ hY)

/-- **Lemma 6.** The identity holds on any probability space carrying the specified samples. -/
theorem lemma6 (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    ((n + 1).factorial : ℝ) * (∫ x in simplex n 1, psi x) =
      ∫ ω, psi (fun i => Y i ω) ∂P := by
  have hvec : Measurable (fun ω i => Y i ω) := measurable_pi_lambda _ hY
  rw [← integral_map hvec.aemeasurable (measurable_psi n).aestronglyMeasurable,
    joint_law hY hind hlaw]
  exact lemma6_product n

end SimplexLP

