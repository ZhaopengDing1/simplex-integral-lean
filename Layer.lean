import Dilation
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integration over nested simplices in the nonnegative orthant -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace SimplexLP

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

/-- The nonnegative orthant. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem measurableSet_orthant (n : ℕ) : MeasurableSet (orthant n) := by
  apply IsClosed.measurableSet
  rw [orthant, Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

/-- The coordinate sum bounds the integrand on each bounded simplex. -/
theorem integrableOn_simplex_of_bound (hm : Measurable f)
    (hb : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ f x ∧ f x ≤ ∑ i, x i) (t : ℝ) :
    IntegrableOn f (simplex n t) := by
  have hsub : simplex n t ⊆ Icc (0 : Fin n → ℝ) (fun _ => t) := by
    intro x hx
    exact ⟨hx.1, fun i =>
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  have hfin : volume (simplex n t) < ∞ :=
    lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top
  have hc : IntegrableOn (fun _ => t) (simplex n t) := integrableOn_const hfin.ne
  refine Integrable.mono' hc hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_simplex n t)] with x hx
  rw [Real.norm_of_nonneg (hb x hx.1).1]
  exact (hb x hx.1).2.trans hx.2

/-- Weight f by exp(−t) on the simplex of size t and set it to zero elsewhere. -/
def layer (f : (Fin n → ℝ) → ℝ) (t : ℝ) : (Fin n → ℝ) → ℝ :=
  (simplex n t).indicator (fun x => Real.exp (-t) * f x)

private theorem layer_measurable (hm : Measurable f) :
    Measurable (Function.uncurry (layer f)) := by
  let A : Set (ℝ × (Fin n → ℝ)) := {z | z.2 ∈ simplex n z.1}
  have ha : MeasurableSet A := by
    have hs : Continuous (fun z : ℝ × (Fin n → ℝ) => ∑ i, z.2 i) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_snd
    exact ((measurableSet_orthant n).preimage measurable_snd).inter
      (isClosed_le hs continuous_fst).measurableSet
  exact Measurable.indicator
    ((measurable_fst.neg.exp).mul (hm.comp measurable_snd)) ha

private theorem layer_nonneg
    (hb : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ f x ∧ f x ≤ ∑ i, x i)
    (t : ℝ) (x : Fin n → ℝ) : 0 ≤ layer f t x := by
  by_cases h : x ∈ simplex n t
  · rw [layer, indicator_of_mem h]
    exact mul_nonneg (Real.exp_pos _).le (hb x h.1).1
  · rw [layer, indicator_of_notMem h]

/-- For t > 0, dilation separates the gamma integrand from the unit simplex integral. -/
theorem layer_integral_x
    (hh : ∀ x, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 < t → f (t • x) = t * f x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, layer f t x) =
      (Real.exp (-t) * t ^ (n + 1)) * ∫ x in simplex n 1, f x := by
  unfold layer
  rw [integral_indicator (measurableSet_simplex n t), integral_const_mul,
    simplex_dilation f hh ht, mul_assoc]

/-- On the orthant, integration starts at the coordinate sum. The endpoint has measure zero. -/
theorem layer_integral_t (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (∫ t in Ioi (0 : ℝ), layer f t x) =
      (orthant n).indicator (fun y => Real.exp (-(∑ i, y i)) * f y) x := by
  by_cases hx : x ∈ orthant n
  · have hx' : ∀ i, 0 ≤ x i := hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx' i
    have hfun : (fun t => layer f t x) =
        (Ici (∑ i, x i)).indicator (fun t => Real.exp (-t) * f x) := by
      funext t
      simp [layer, simplex, Set.indicator, hx']
    rw [indicator_of_mem hx, hfun, ← integral_Ici_eq_integral_Ioi,
      setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right (Ici_subset_Ici.mpr hsum),
      integral_Ici_eq_integral_Ioi, integral_mul_const, integral_exp_neg_Ioi]
  · have hx' : ¬ ∀ i, 0 ≤ x i := hx
    rw [indicator_of_notMem hx]
    simp [layer, simplex, Set.indicator, hx']

/-- The gamma integral gives absolute integrability on the product space. -/
theorem integrable_layer (hm : Measurable f)
    (hb : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ f x ∧ f x ≤ ∑ i, x i)
    (hh : ∀ x, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 < t → f (t • x) = t * f x) :
    Integrable (Function.uncurry (layer f))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  apply (integrable_prod_iff (layer_measurable hm).aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro t
    apply (integrable_indicator_iff (measurableSet_simplex n t)).mpr
    exact Integrable.const_mul (integrableOn_simplex_of_bound hm hb t) (Real.exp (-t))
  · have hg := Integrable.mul_const (gamma_integrable (n + 1)) (∫ x in simplex n 1, f x)
    refine hg.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (layer_nonneg hb t _)]
    exact (layer_integral_x hh ht).symm

/-- The exponentially weighted function is integrable on the orthant. -/
theorem integrable_weighted (hm : Measurable f)
    (hb : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ f x ∧ f x ≤ ∑ i, x i)
    (hh : ∀ x, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 < t → f (t • x) = t * f x) :
    IntegrableOn (fun x => Real.exp (-(∑ i, x i)) * f x) (orthant n) := by
  rw [← integrable_indicator_iff (measurableSet_orthant n)]
  refine (integrable_layer hm hb hh).integral_prod_right.congr ?_
  exact Eventually.of_forall (layer_integral_t f)

/-- Apply Fubini's theorem to the integrable layer function. -/
theorem simplex_weighted_integral (hm : Measurable f)
    (hb : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ f x ∧ f x ≤ ∑ i, x i)
    (hh : ∀ x, (∀ i, 0 ≤ x i) → ∀ t : ℝ, 0 < t → f (t • x) = t * f x) :
    ((n + 1).factorial : ℝ) * (∫ x in simplex n 1, f x) =
      ∫ x in orthant n, Real.exp (-(∑ i, x i)) * f x := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) * t ^ (n + 1)) *
          (∫ x in simplex n 1, f x) := by rw [integral_mul_const, gamma_moment]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, layer f t x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht => (layer_integral_x hh ht).symm
    _ = ∫ x, ∫ t in Ioi (0 : ℝ), layer f t x :=
      integral_integral_swap (integrable_layer hm hb hh)
    _ = _ := by
      simp_rw [layer_integral_t]
      exact integral_indicator (measurableSet_orthant n)

end SimplexLP
