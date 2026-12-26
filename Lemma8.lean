import BlockSpec
import Estimates
import Lemma7

/-! # Lemma 8. Logarithmic lower bound -/

open MeasureTheory ProbabilityTheory Finset ExpSpacing
noncomputable section
namespace SimplexLP
variable {n L : ℕ}

/-- The sample lies in the nonnegative orthant almost surely. -/
theorem expProduct_nonneg (n : ℕ) : ∀ᵐ x ∂expProduct n, ∀ i, 0 ≤ x i := by
  cases n with
  | zero => exact Filter.Eventually.of_forall fun _ i => Fin.elim0 i
  | succ k =>
    have h := min_nonneg_ae (μ := expProduct (k + 1)) (n := k) id measurable_id Measure.map_id
    filter_upwards [h] with x hx
    exact fun i => le_trans hx (smallest_le x i)

/-- Apply the mean spacing formula from Lemma 1 to each block. -/
theorem lowerSum_mean [NeZero n] (hL : tri L ≤ n + 1) :
    Integrable (lowerSum L) (expProduct n) ∧
    (∫ x, lowerSum L x ∂expProduct n) =
      ∑ m ∈ Icc 2 L, coeff m * ∑ r ∈ range m, 1 / Real.sqrt ((r : ℝ) + 1) := by
  have hb (m : ℕ) (hm : m ∈ Icc 2 L) :=
    gapSum_mean (blockAt_injective (mem_Icc.mp hm).1
      ((tri_strictMono.monotone (mem_Icc.mp hm).2).trans hL))
  let F (m : ℕ) (x : Fin n → ℝ) := coeff m * gapSum (blockVec x m)
  have hi : ∀ m ∈ Icc 2 L, Integrable (F m) (expProduct n) :=
    fun m hm => (hb m hm).1.const_mul _
  refine ⟨integrable_finset_sum _ hi, (integral_finset_sum _ hi).trans ?_⟩
  refine sum_congr rfl fun m hm => ?_
  unfold F blockVec
  rw [integral_const_mul, (hb m hm).2]

/-- Only the spacings and ψ enter the integral, so no measurable choice of weights is needed. -/
theorem psiMean_ge_blocks [NeZero n] (hL : tri L ≤ n + 1) :
    (∑ m ∈ Icc 2 L, coeff m * ∑ r ∈ range m, 1 / Real.sqrt ((r : ℝ) + 1)) ≤
      psiMean n := by
  obtain ⟨hi, he⟩ := lowerSum_mean hL
  rw [← he]
  refine integral_mono_ae hi (integrable_psi_product n) ?_
  filter_upwards [expProduct_nonneg n] with x hx
  exact lowerSum_le_psi x hx hL

/-- The proof gives a strict lower bound for every positive n. -/
theorem lemma8_strict (hn : 1 ≤ n) : 2 * Real.log n - C₀ < psiMean n := by
  by_cases hn₁ : n = 1
  · subst n
    rw [psiMean_one, Nat.cast_one, Real.log_one, mul_zero]
    linarith [C₀_pos]
  have hn₂ : 2 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨L, ⟨hL, hfit, hnext⟩, _⟩ := cutoff_unique hn₂
  exact (block_estimate hn₂ hL hnext).trans_le (psiMean_ge_blocks hfit)

/-- **Lemma 8.** The lower bound holds with C₀ = 2 log(9/2) + 4√2. -/
theorem lemma8 (hn : 1 ≤ n) : psiMean n ≥ 2 * Real.log n - C₀ :=
  (lemma8_strict hn).le

section Samples
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The bound for a finite sample on an arbitrary probability space. -/
theorem lemma8_lower (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    (∫ ω, psi (fun i => Y i ω) ∂P) ≥
      2 * Real.log n - (2 * Real.log (9 / 2) + 4 * Real.sqrt 2) := by
  rw [← psiMean_eq_expectation hY hind hlaw]
  exact lemma8 hn

/-- For an infinite sequence, the first sample is `Y 0`. -/
theorem lemma8_iid {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) (n : ℕ) (hn : 1 ≤ n) :
    (∫ ω, psi (fun i : Fin n => Y i.val ω) ∂P) ≥ 2 * Real.log n - C₀ :=
  lemma8_lower hn (Y := fun i : Fin n => Y i.val) (fun i => hY i.val)
    (hind.precomp (g := fun i : Fin n => i.val) Fin.val_injective) (fun i => hlaw i.val)

end Samples

/-- Lemma 6 transfers the bound to the simplex integral. -/
theorem lemma8_simplex (hn : 1 ≤ n) :
    2 * Real.log n - C₀ ≤ ((n + 1).factorial : ℝ) * (∫ x in simplex n 1, psi x) := by
  rw [lemma6_product]
  exact lemma8 hn

/-- Lemmas 7 and 8 bound the centered mean. -/
theorem centered_bounds (hn : 1 ≤ n) :
    -C₀ < psiMean n - 2 * Real.log n ∧ psiMean n - 2 * Real.log n ≤ 1 := by
  constructor
  · linarith [lemma8_strict hn]
  · linarith [lemma7.2.1 n hn]

end SimplexLP

