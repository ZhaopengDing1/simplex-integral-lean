import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Joint law of independent rate-one exponential variables -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace SimplexLP

private theorem exp_neg_int :
    Integrable (fun x : ℝ => Real.exp (-x)) (volume.restrict (Ici 0)) := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul, one_mul] using exp_neg_integrableOn_Ioi 0 zero_lt_one
  exact h

/-- The exponential density on a measurable subset of the line. -/
private theorem exp_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    expMeasure 1 s =
      ENNReal.ofReal (∫ x in s, Real.exp (-x) ∂(volume.restrict (Ici 0))) := by
  have h : expMeasure 1 = (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x))) := by
    change volume.withDensity (exponentialPDF 1) = _
    rw [← withDensity_indicator measurableSet_Ici]
    congr 1
    funext x
    by_cases hx : 0 ≤ x <;> simp [exponentialPDF_eq, Set.indicator, hx]
  rw [h, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal exp_neg_int.restrict]
  exact Filter.Eventually.of_forall fun x => (Real.exp_pos (-x)).le

/-- The product density is exp(−∑ xᵢ) on the nonnegative orthant and zero elsewhere. -/
theorem product_density (n : ℕ) :
    Measure.pi (fun _ : Fin n => expMeasure 1) =
      (volume.restrict {x : Fin n → ℝ | ∀ i, 0 ≤ x i}).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(∑ i, x i)))) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine Measure.pi_eq fun s hs => ?_
  have horth : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} =
      Set.univ.pi (fun _ : Fin n => Ici (0 : ℝ)) := by
    ext x
    exact Set.mem_univ_pi.symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), horth, volume_pi,
    Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  let ν : Fin n → Measure ℝ := fun i => (volume.restrict (Ici 0)).restrict (s i)
  have hint (i : Fin n) : Integrable (fun x : ℝ => Real.exp (-x)) (ν i) :=
    exp_neg_int.restrict
  have hprod : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-x i)) (Measure.pi ν) :=
    Integrable.fintype_prod (f := fun _ : Fin n => fun x : ℝ => Real.exp (-x)) hint
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ) (μ := ν)
      (fun _ x => Real.exp (-x)),
    ENNReal.ofReal_prod_of_nonneg (f := fun i => ∫ x, Real.exp (-x) ∂ν i)
      (fun _ _ => integral_nonneg fun x => (Real.exp_pos (-x)).le)]
  exact Finset.prod_congr rfl fun i _ => (exp_one_apply (hs i)).symm

/-- Independence and the marginal laws determine the joint law. -/
theorem joint_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    P.map (fun ω i => Y i ω) = Measure.pi (fun _ : Fin n => expMeasure 1) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map (f := Y) (fun i => (hY i).aemeasurable)).mp hind]
  simp_rw [hlaw]

end SimplexLP
