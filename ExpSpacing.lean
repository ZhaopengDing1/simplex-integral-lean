import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Lemma 1. Minima and descending spacings of independent Exp(1) samples -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExpSpacing

scoped instance exp_one_prob : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

variable {n : ℕ}

/-! ## Removing the first minimum -/

/-- The minimum of a nonempty sample. -/
def smallest (z : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z

lemma smallest_le (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : smallest z ≤ z i :=
  Finset.inf'_le z (Finset.mem_univ i)

private lemma attained (z : Fin (n + 1) → ℝ) :
    (Finset.univ.filter fun i => z i = smallest z).Nonempty := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩

/-- The least index attaining the minimum. -/
def firstMin (z : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (Finset.univ.filter fun i => z i = smallest z).min' (attained z)

lemma smallest_eq (z : Fin (n + 1) → ℝ) : smallest z = z (firstMin z) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (attained z))).2.symm

lemma firstMin_le (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (h : z i = smallest z) :
    firstMin z ≤ i :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- Subtract the minimum and skip its first occurrence. -/
def residual (z : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  z ((firstMin z).succAbove i) - smallest z

@[fun_prop]
lemma measurable_smallest : Measurable (smallest (n := n)) := by
  have h : Continuous (smallest (n := n)) :=
    Continuous.finset_inf'_apply (f := fun i (z : Fin (n + 1) → ℝ) => z i)
      Finset.univ_nonempty (fun i _ => continuous_apply i)
  exact h.measurable

@[fun_prop]
lemma measurable_firstMin : Measurable (firstMin (n := n)) := by
  apply measurable_to_countable'
  intro k
  have eq : (firstMin (n := n)) ⁻¹' {k} =
      {z | z k = smallest z} ∩ ⋂ i : Fin (n + 1), ⋂ (_ : i < k), {z | z i ≠ smallest z} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨(smallest_eq z).symm, fun i hi he => (not_le_of_gt hi) (firstMin_le z i he)⟩
    · rintro ⟨hk, h⟩
      exact le_antisymm (firstMin_le z k hk)
        (le_of_not_gt fun hi => h _ hi (smallest_eq z).symm)
  rw [eq]
  exact (measurableSet_eq_fun (measurable_pi_apply k) measurable_smallest).inter
    (.iInter fun i => .iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_smallest).compl)

@[fun_prop]
lemma measurable_residual : Measurable (residual (n := n)) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : Measurable (fun p : (Fin (n + 1) → ℝ) × Fin (n + 1) => p.1 (p.2.succAbove i)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (k.succAbove i)
  exact (h.comp (measurable_id.prodMk measurable_firstMin)).sub measurable_smallest

/-! ## Tail probability and mean of the minimum -/

/-- The survival function of a rate-one exponential variable. -/
lemma exp_tail {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← ofReal_measureReal (measure_ne_top (expMeasure 1) (Ioi t)), ← compl_Iic,
      measureReal_compl measurableSet_Iic, measureReal_univ_eq_one, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one, if_pos ht, one_mul, sub_sub_cancel]

lemma exp_lintegral {b : ℝ} (hb : 0 < b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-b * t))) = ENNReal.ofReal (1 / b) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hb), mul_zero, Real.exp_zero, neg_div_neg_eq]

section Minimum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} (Z : Ω → Fin (n + 1) → ℝ) (hZ : Measurable Z)
  (hLaw : μ.map Z = Measure.pi (fun _ : Fin (n + 1) => expMeasure 1))
include hZ hLaw

omit [IsProbabilityMeasure μ] in
/-- The minimum of n + 1 independent Exp(1) samples has rate n + 1. -/
lemma min_tail {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < smallest (Z ω)} = ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * t)) := by
  have hset : {ω | t < smallest (Z ω)} = Z ⁻¹' (univ.pi (fun _ => Ioi t)) := by
    ext ω
    rw [mem_setOf_eq, mem_preimage, mem_univ_pi]
    refine ⟨fun h i => h.trans_le (smallest_le (Z ω) i), fun h => ?_⟩
    rw [smallest_eq]
    exact h _
  rw [hset, ← Measure.map_apply hZ (MeasurableSet.univ_pi fun _ => measurableSet_Ioi),
      hLaw, Measure.pi_pi]
  simp only [exp_tail ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_add,
    Nat.cast_one, mul_neg, neg_mul]

lemma min_nonneg_ae : 0 ≤ᵐ[μ] fun ω => smallest (Z ω) := by
  have hpos : {ω | 0 < smallest (Z ω)} ∈ ae μ := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
      (measurable_smallest.comp hZ))).2
    simpa using min_tail Z hZ hLaw (le_refl 0)
  exact (show ∀ᵐ ω ∂μ, 0 < smallest (Z ω) from hpos).mono (fun _ h => h.le)

/-- Integrate the survival function to obtain the mean. -/
lemma lintegral_min :
    (∫⁻ ω, ENNReal.ofReal (smallest (Z ω)) ∂μ) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rw [lintegral_eq_lintegral_meas_lt μ (min_nonneg_ae Z hZ hLaw)
    (measurable_smallest.comp hZ).aemeasurable, ← exp_lintegral (b := (n : ℝ) + 1) (by positivity)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
    min_tail Z hZ hLaw (mem_Ioi.mp ht).le

theorem integrable_min : Integrable (fun ω => smallest (Z ω)) μ := by
  refine ⟨(measurable_smallest.comp hZ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (min_nonneg_ae Z hZ hLaw), lintegral_min Z hZ hLaw]
  exact ENNReal.ofReal_lt_top

theorem mean_min : (∫ ω, smallest (Z ω) ∂μ) = 1 / ((n : ℝ) + 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (min_nonneg_ae Z hZ hLaw)
      (integrable_min Z hZ hLaw).aestronglyMeasurable, lintegral_min Z hZ hLaw,
      ENNReal.toReal_ofReal (by positivity)]

end Minimum

/-! ## Characterizing the product law -/

/-- A vector has the product law exactly when its coordinates are independent Exp(1)
variables. -/
theorem iid_exp_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (Z : Ω → Fin n → ℝ) (hZ : Measurable Z) :
    μ.map Z = Measure.pi (fun _ : Fin n => expMeasure 1) ↔
      (iIndepFun (fun i ω => Z ω i) μ ∧ ∀ i, μ.map (fun ω => Z ω i) = expMeasure 1) := by
  have hm : ∀ i, AEMeasurable (fun ω => Z ω i) μ :=
    fun i => ((measurable_pi_apply i).comp hZ).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  constructor
  · intro h
    have marg : ∀ i, μ.map (fun ω => Z ω i) = expMeasure 1 := by
      intro i
      change μ.map ((fun z : Fin n → ℝ => z i) ∘ Z) = _
      rw [← Measure.map_map (measurable_pi_apply i) hZ, h]
      exact (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq
    exact ⟨by simpa only [marg] using h, marg⟩
  · rintro ⟨h, marg⟩
    simpa only [marg] using h

/-- The joint tails at nonnegative thresholds determine the product law. -/
theorem eq_pi_of_tail {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (h : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) →
      ν (univ.pi fun i => Ioi (a i)) = ∏ i, ENNReal.ofReal (Real.exp (-a i))) :
    ν = Measure.pi (fun _ : Fin n => expMeasure 1) := by
  have h₀ : ν (univ.pi fun _ => Ioi (0 : ℝ))ᶜ = 0 := by
    apply (prob_compl_eq_zero_iff
      (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioi)).2
    simpa using h (fun _ => 0) (fun _ => le_rfl)
  have h₁ : expMeasure 1 (Ioi 0)ᶜ = 0 := by
    apply (prob_compl_eq_zero_iff measurableSet_Ioi).2
    simpa using exp_tail (show (0 : ℝ) ≤ 0 from le_rfl)
  -- The rays (−k, ∞) cover ℝ and belong to the generating π-system.
  let span : (expMeasure 1).FiniteSpanningSetsIn (range Ioi) :=
    { set := fun k => Ioi (-(k : ℝ))
      set_mem := fun _ => ⟨_, rfl⟩
      finite := fun _ => measure_lt_top _ _
      spanning := iUnion_eq_univ_iff.mpr fun x => by
        obtain ⟨k, hk⟩ := exists_nat_gt (-x)
        exact ⟨k, neg_lt.mp hk⟩ }
  symm
  refine Measure.pi_eq_generateFrom (fun _ => (borel_eq_generateFrom_Ioi ℝ).symm)
    (fun _ => isPiSystem_Ioi) (fun _ => span) ?_
  intro s hs
  simp only [mem_range] at hs
  choose a ha using hs
  obtain rfl : s = fun i => Ioi (a i) := (funext ha).symm
  -- Almost surely all coordinates are positive, so negative thresholds can be replaced by zero.
  rw [← measure_inter_conull (s := univ.pi fun i => Ioi (a i)) h₀, ← pi_inter_distrib]
  simp only [Ioi_inter_Ioi]
  rw [h (fun i => a i ⊔ 0) (fun _ => le_sup_right)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measure_inter_conull (s := Ioi (a i)) h₁, Ioi_inter_Ioi, exp_tail le_sup_right]

/-! ## Partition by the location of the minimum -/

private def cut (a : Fin n → ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | ∀ i, p.1 + a i < p.2 i}

private lemma measurableSet_cut (a : Fin n → ℝ) : MeasurableSet (cut a) := by
  unfold cut
  rw [setOf_forall]
  exact .iInter fun i => measurableSet_lt (measurable_fst.add_const (a i))
    ((measurable_pi_apply i).comp measurable_snd)

/-- In Eₖ, every other coordinate exceeds the k-th by more than its assigned threshold. -/
private def winner (k : Fin (n + 1)) (a : Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k) ⁻¹' cut a

private lemma measurableSet_winner (k : Fin (n + 1)) (a : Fin n → ℝ) :
    MeasurableSet (winner k a) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).measurable (measurableSet_cut a)

private lemma winner_first {k : Fin (n + 1)} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {z : Fin (n + 1) → ℝ} (hz : z ∈ winner k a) : firstMin z = k := by
  change ∀ i, z k + a i < z (k.succAbove i) at hz
  by_contra h
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h
  have hlt := hz i
  rw [hi, ← smallest_eq z] at hlt
  exact (not_lt_of_ge ((smallest_le z k).trans (le_add_of_nonneg_right (ha i)))) hlt

/-- Tied minima leave a zero after deletion, ruling out the strict tail event. -/
private lemma residual_partition (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    residual ⁻¹' (univ.pi fun i => Ioi (a i)) = ⋃ k, winner k a := by
  ext z
  rw [mem_preimage, mem_univ_pi, mem_iUnion]
  constructor
  · intro h
    refine ⟨firstMin z, ?_⟩
    change ∀ i, z (firstMin z) + a i < z ((firstMin z).succAbove i)
    intro i
    rw [← smallest_eq z, add_comm]
    exact lt_sub_iff_add_lt.mp (h i)
  · rintro ⟨k, hk⟩ i
    have he := winner_first ha hk
    change ∀ j, z k + a j < z (k.succAbove j) at hk
    rw [mem_Ioi, residual, smallest_eq, he, lt_sub_iff_add_lt, add_comm]
    exact hk i

/-- Integrate the product of the remaining tail probabilities over the k-th coordinate. -/
private lemma winner_slice (k : Fin (n + 1)) (a : Fin n → ℝ) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure 1) (winner k a) =
      ∫⁻ t, ∏ i, expMeasure 1 (Ioi (t + a i)) ∂expMeasure 1 := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeasure 1) k
  unfold winner
  rw [← Measure.map_apply hp.measurable (measurableSet_cut a), hp.map_eq,
    Measure.prod_apply (measurableSet_cut a)]
  apply lintegral_congr
  intro t
  have h : Prod.mk t ⁻¹' cut a = univ.pi (fun i => Ioi (t + a i)) := by
    ext y
    rw [mem_univ_pi]
    rfl
  rw [h, Measure.pi_pi]

/-! ## Integration over the minimum -/

/-- Separate the threshold factors from the exponential in t. -/
private lemma slice_density (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    exponentialPDF 1 t * (∏ i, expMeasure 1 (Ioi (t + a i))) =
      (Ici (0 : ℝ)).indicator (fun x =>
        ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * x)) *
          ∏ i, ENNReal.ofReal (Real.exp (-a i))) t := by
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr ht), exponentialPDF_of_nonneg ht, one_mul, one_mul]
    have h (i : Fin n) : expMeasure 1 (Ioi (t + a i)) =
        ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp (-a i)) := by
      rw [exp_tail (add_nonneg ht (ha i)), neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, ← pow_succ', ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      Nat.cast_add_one, mul_neg, neg_mul]
  · rw [indicator_of_notMem (mt mem_Ici.mp ht), exponentialPDF_of_neg (lt_of_not_ge ht), zero_mul]

/-- Each possible location of the minimum contributes a factor of 1/(n + 1). -/
private lemma threshold_integral (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∫⁻ t, ∏ i, expMeasure 1 (Ioi (t + a i)) ∂expMeasure 1) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ∏ i, ENNReal.ofReal (Real.exp (-a i)) := by
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hf : ∀ᵐ t : ℝ, exponentialPDF 1 t < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫⁻ t, ∏ i, expMeasure 1 (Ioi (t + a i))
    ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm hf]
  simp only [Pi.mul_apply, slice_density a ha]
  rw [lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
    lintegral_mul_const _ (by fun_prop), exp_lintegral (by positivity)]

/-! ## Distribution of the residual vector -/

/-- Sum the disjoint events Eₖ to obtain the joint tail probability. -/
theorem residual_tail (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)
      (residual ⁻¹' (univ.pi fun i => Ioi (a i))) =
        ∏ i, ENNReal.ofReal (Real.exp (-a i)) := by
  have hd : Pairwise (fun k l => Disjoint (winner k a) (winner l a)) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun z hk hl =>
      hkl ((winner_first ha hk).symm.trans (winner_first ha hl))
  rw [residual_partition a ha, measure_iUnion hd (fun k => measurableSet_winner k a),
    tsum_fintype]
  simp_rw [winner_slice, threshold_integral a ha]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_add_one, mul_one_div_cancel (by positivity), ENNReal.ofReal_one, one_mul]

/-- The residual coordinates are independent rate-one exponential variables. -/
theorem residual_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → ℝ) (hZ : Measurable Z)
    (hLaw : μ.map Z = Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) :
    μ.map (fun ω => residual (Z ω)) = Measure.pi (fun _ : Fin n => expMeasure 1) := by
  have hW : Measurable (fun ω => residual (Z ω)) := measurable_residual.comp hZ
  letI := Measure.isProbabilityMeasure_map (μ := μ) hW.aemeasurable
  apply eq_pi_of_tail
  intro a ha
  change μ.map (residual ∘ Z) _ = _
  rw [← Measure.map_map measurable_residual hZ, hLaw,
      Measure.map_apply measurable_residual (.univ_pi fun _ => measurableSet_Ioi)]
  exact residual_tail a ha

/-- Deletion skips exactly the first zero and preserves the order of all other coordinates. -/
theorem residual_spec (z : Fin (n + 1) → ℝ) :
    let k := firstMin z
    let e := k.succAbove
    z k - smallest z = 0 ∧
    (∀ j, j < k → 0 < z j - smallest z) ∧
    StrictMono e ∧ Set.range e = {k}ᶜ ∧
    ∀ i, residual z i = z (e i) - smallest z := by
  refine ⟨sub_eq_zero.mpr (smallest_eq z).symm, ?_,
    Fin.strictMono_succAbove _, Fin.range_succAbove _, fun _ => rfl⟩
  intro j hj
  exact sub_pos.mpr (lt_of_le_of_ne (smallest_le z j) fun h =>
    (not_le_of_gt hj) (firstMin_le z j h.symm))

/-- Setting all thresholds to zero proves almost sure uniqueness of the minimum. -/
theorem ae_unique_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → Fin (n + 1) → ℝ) (hZ : Measurable Z)
    (hLaw : μ.map Z = Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) :
    ∀ᵐ ω ∂μ, ∃! k, Z ω k = smallest (Z ω) := by
  let s : Set (Fin n → ℝ) := univ.pi fun _ => Ioi 0
  have hs : MeasurableSet s := .univ_pi fun _ => measurableSet_Ioi
  have hd : Z ⁻¹' (residual ⁻¹' s) ∈ ae μ := by
    apply (mem_ae_iff_prob_eq_one (hZ (measurable_residual hs))).mpr
    rw [← Measure.map_apply hZ (measurable_residual hs), hLaw]
    simpa [s] using residual_tail (fun _ : Fin n => 0) (fun _ => le_rfl)
  filter_upwards [hd] with ω hω
  refine ⟨firstMin (Z ω), (smallest_eq _).symm, ?_⟩
  intro j hj
  by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
  have hp : 0 < residual (Z ω) i := (mem_univ_pi.mp hω) i
  rw [residual, hi, hj, sub_self] at hp
  exact lt_irrefl _ hp

/-! ## Descending order statistics and spacings -/

/-- The r-th largest value for 1 ≤ r ≤ n, and zero otherwise. -/
def rankVal (z : Fin n → ℝ) (r : ℕ) : ℝ :=
  if h : 1 ≤ r ∧ r ≤ n then z (Tuple.sort z ⟨n - r, by omega⟩) else 0

/-- A permutation realizes all descending order statistics simultaneously. -/
theorem rankVal_sorted (z : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (z ∘ σ) ∧
      ∀ i : Fin n, rankVal z (i.val + 1) = z (σ i) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort z), ?_, ?_⟩
  · intro i j hij
    exact Tuple.monotone_sort z (Fin.rev_le_rev.mpr hij)
  · intro i
    rw [rankVal, dif_pos (by omega)]
    rfl

theorem rankVal_end (z : Fin n → ℝ) : rankVal z (n + 1) = 0 := by
  rw [rankVal, dif_neg (by omega)]

/-- The last spacing is the difference between the minimum and zero. -/
def gap (z : Fin n → ℝ) (r : ℕ) : ℝ := rankVal z r - rankVal z (r + 1)

/-- Reinsert the minimum to recover the sorted sample, including ties. -/
private theorem sorted_split (z : Fin (n + 1) → ℝ) :
    z (Tuple.sort z 0) = smallest z ∧
    ∀ i : Fin n, z (Tuple.sort z i.succ) =
      residual z (Tuple.sort (residual z) i) + smallest z := by
  let σ : Equiv.Perm (Fin (n + 1)) :=
    ((finSuccEquiv n).trans (Equiv.optionCongr (Tuple.sort (residual z)))).trans
      (finSuccEquiv' (firstMin z)).symm
  have hzero : σ 0 = firstMin z := by simp [σ]
  have hsucc (i : Fin n) :
      σ i.succ = (firstMin z).succAbove (Tuple.sort (residual z) i) := by simp [σ]
  have hmono : Monotone (z ∘ σ) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, hzero, ← smallest_eq z]
      exact smallest_le z _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_le_of_gt (Fin.succ_pos i)) hij)
      | succ j =>
        simp only [Function.comp_apply, hsucc]
        have h := Tuple.monotone_sort (residual z) (Fin.succ_le_succ_iff.mp hij)
        exact (sub_le_sub_iff_right (smallest z)).mp h
  have heq := Tuple.unique_monotone (Tuple.monotone_sort z) hmono
  constructor
  · simpa only [Function.comp_apply, hzero, ← smallest_eq z] using congrFun heq 0
  · intro i
    have h := congrFun heq i.succ
    simp only [Function.comp_apply, hsucc] at h
    rw [h]
    exact (sub_add_cancel _ _).symm

theorem rankVal_last (z : Fin (n + 1) → ℝ) : rankVal z (n + 1) = smallest z := by
  rw [rankVal, dif_pos (by omega)]
  have h : (⟨n + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  rw [h]
  exact (sorted_split z).1

theorem gap_last (z : Fin (n + 1) → ℝ) : gap z (n + 1) = smallest z := by
  rw [gap, rankVal_last, rankVal_end, sub_zero]

theorem rankVal_residual (z : Fin (n + 1) → ℝ) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n + 1) :
    rankVal z r = rankVal (residual z) r + smallest z := by
  by_cases h : r ≤ n
  · let i : Fin n := ⟨n - r, by omega⟩
    have hi : (⟨n + 1 - r, by omega⟩ : Fin (n + 1)) = i.succ := by
      apply Fin.ext
      simp only [i, Fin.val_succ]
      omega
    rw [rankVal, dif_pos ⟨hr, hrn⟩, hi, rankVal, dif_pos ⟨hr, h⟩]
    exact (sorted_split z).2 i
  · have : r = n + 1 := by omega
    rw [this, rankVal_last, rankVal_end, zero_add]

/-- Deleting the first zero after subtraction preserves the first n spacings. -/
theorem gap_residual (z : Fin (n + 1) → ℝ) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    gap z r = gap (residual z) r := by
  rw [gap, rankVal_residual z r hr (by omega),
    rankVal_residual z (r + 1) (by omega) (by omega), add_sub_add_right_eq_sub, gap]

/-- The recursion gives measurability of each order statistic. -/
theorem measurable_rankVal (r : ℕ) : Measurable (fun z : Fin n → ℝ => rankVal z r) := by
  induction n with
  | zero =>
    have h : ¬(1 ≤ r ∧ r ≤ 0) := by omega
    simp only [rankVal, dif_neg h]
    exact measurable_const
  | succ n ih =>
    by_cases h : 1 ≤ r ∧ r ≤ n + 1
    · simp only [rankVal_residual _ r h.1 h.2]
      exact (ih.comp measurable_residual).add measurable_smallest
    · simp only [rankVal, dif_neg h]
      exact measurable_const

theorem measurable_gap (r : ℕ) : Measurable (fun z : Fin n → ℝ => gap z r) :=
  (measurable_rankVal r).sub (measurable_rankVal (r + 1))

/-! ## Induction on the sample size -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The r-th descending spacing is integrable and has mean 1/r. -/
theorem mean_gap {m : ℕ} (Z : Ω → Fin m → ℝ) (hZ : Measurable Z)
    (hLaw : μ.map Z = Measure.pi (fun _ : Fin m => expMeasure 1)) :
    ∀ r : ℕ, 1 ≤ r → r ≤ m →
      Integrable (fun ω => gap (Z ω) r) μ ∧ (∫ ω, gap (Z ω) r ∂μ) = 1 / (r : ℝ) := by
  induction m with
  | zero =>
    intro r hr hrm
    omega
  | succ n ih =>
    intro r hr hrm
    by_cases h : r ≤ n
    · have eq : (fun ω => gap (Z ω) r) = fun ω => gap (residual (Z ω)) r :=
        funext fun ω => gap_residual (Z ω) r hr h
      rw [eq]
      exact ih (fun ω => residual (Z ω)) (measurable_residual.comp hZ)
        (residual_law Z hZ hLaw) r hr h
    · have he : r = n + 1 := by omega
      subst r
      simp only [gap_last, Nat.cast_add_one]
      exact ⟨integrable_min Z hZ hLaw, mean_min Z hZ hLaw⟩

/-- **Lemma 1.** For m = n + 1, coordinates start at 0 and ranks at 1. Set Uₘ₊₁ = 0. If m = 1,
W is empty. -/
theorem lemma1 {n : ℕ} (Z : Fin (n + 1) → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z μ)
    (hExp : ∀ i, μ.map (Z i) = expMeasure 1) :
    let z := fun ω i => Z i ω
    let M := fun ω => smallest (z ω)
    let W := fun i ω => residual (z ω) i
    let U := fun r ω => rankVal (z ω) r
    (Integrable M μ ∧ (∫ ω, M ω ∂μ) = 1 / ((n : ℝ) + 1)) ∧
    ((∀ i, Measurable (W i)) ∧ iIndepFun W μ ∧ ∀ i, μ.map (W i) = expMeasure 1) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ n + 1 →
      Integrable (fun ω => U r ω - U (r + 1) ω) μ ∧
        (∫ ω, U r ω - U (r + 1) ω ∂μ) = 1 / (r : ℝ)) := by
  let z := fun ω i => Z i ω
  have hz : Measurable z := measurable_pi_iff.mpr hZ
  have law := (iid_exp_iff (μ := μ) z hz).mpr ⟨hInd, hExp⟩
  have hw : Measurable (fun ω => residual (z ω)) := measurable_residual.comp hz
  exact ⟨⟨integrable_min z hz law, mean_min z hz law⟩,
    ⟨measurable_pi_iff.mp hw, (iid_exp_iff _ hw).mp (residual_law z hz law)⟩,
    mean_gap z hz law⟩

end ExpSpacing
end

