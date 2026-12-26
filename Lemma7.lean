import Step
import LogStep

/-! # Lemma 7. Logarithmic upper bound -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SimplexLP

/-- The centered expectation decreases strictly for n ≥ 1. The upper bound is strict for n ≥ 2. -/
theorem lemma7 :
    StrictAntiOn (fun n : ℕ => psiMean n - 2 * Real.log n) (Ici 1) ∧
    (∀ n : ℕ, 1 ≤ n → psiMean n ≤ 1 + 2 * Real.log n) ∧
    (∀ n : ℕ, 2 ≤ n → psiMean n < 1 + 2 * Real.log n) :=
  bound_of_step psiMean psiMean_one psiMean_step

/-- Equality holds only at n = 1. -/
theorem lemma7_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    psiMean n = 1 + 2 * Real.log n ↔ n = 1 := by
  constructor
  · intro he
    by_contra hne
    exact (lemma7.2.2 n (by omega)).ne he
  · rintro rfl
    simp [psiMean_one]

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every i.i.d. Exp(1) sample gives the same expectation as the product measure. -/
theorem psiMean_eq_expectation {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    psiMean n = ∫ ω, psi (fun i => Y i ω) ∂P :=
  (integral_psi_of_law (X := fun ω i => Y i ω)
    ⟨measurable_pi_lambda _ hY, joint_law hY hind hlaw⟩).symm

/-- The upper bound for a finite sample of size n. -/
theorem lemma7_upper {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    (∫ ω, psi (fun i => Y i ω) ∂P) ≤ 1 + 2 * Real.log n := by
  rw [← psiMean_eq_expectation hY hind hlaw]
  exact lemma7.2.1 n hn

/-- Lemma 7 for an i.i.d. sequence. The first observation Y₁ is `Y 0`. -/
theorem lemma7_iid {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = expMeasure 1) :
    StrictAntiOn (fun n : ℕ =>
      (∫ ω, psi (fun i : Fin n => Y i.val ω) ∂P) - 2 * Real.log n) (Ici 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∫ ω, psi (fun i : Fin n => Y i.val ω) ∂P) ≤ 1 + 2 * Real.log n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∫ ω, psi (fun i : Fin n => Y i.val ω) ∂P) < 1 + 2 * Real.log n) := by
  have h (n : ℕ) :
      (∫ ω, psi (fun i : Fin n => Y i.val ω) ∂P) = psiMean n := by
    have hi : iIndepFun (fun i : Fin n => Y i.val) P :=
      hind.precomp (g := fun i : Fin n => i.val) Fin.val_injective
    exact (psiMean_eq_expectation (Y := fun i : Fin n => Y i.val)
      (fun i => hY i.val) hi (fun i => hlaw i.val)).symm
  simp_rw [h]
  exact lemma7

end Samples

/-- The corresponding simplex integral bound follows from Lemma 6. -/
theorem lemma7_simplex {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1).factorial : ℝ) * (∫ x in simplex n 1, psi x) ≤ 1 + 2 * Real.log n := by
  rw [lemma6_product]
  exact lemma7.2.1 n hn

end SimplexLP

