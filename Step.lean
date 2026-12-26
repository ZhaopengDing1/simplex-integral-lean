import Lemma6
import BlockLaw
import Tail

/-! # The expectation recurrence for Lemma 7 -/

open MeasureTheory ProbabilityTheory ExpSpacing
noncomputable section
namespace SimplexLP

/-- Expected value of ψₙ under the product law of n independent Exp(1) samples. -/
def psiMean (n : ℕ) : ℝ := ∫ x, psi x ∂expProduct n

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- The expectation depends only on the joint law. -/
theorem integral_psi_of_law {X : Ω → Fin n → ℝ}
    (hX : MeasurePreserving X P (expProduct n)) :
    (∫ ω, psi (X ω) ∂P) = psiMean n := by
  rw [← integral_map hX.measurable.aemeasurable (measurable_psi n).aestronglyMeasurable,
    hX.map_eq]
  rfl

/-- For n = 1, ψ₁ is the identity on the nonnegative reals. -/
theorem psiMean_one : psiMean 1 = 1 := by
  have hp : MeasurePreserving (fun x : Fin (0 + 1) → ℝ => x)
      (expProduct 1) (expProduct 1) := MeasurePreserving.id _
  have hnn := min_nonneg_ae (n := 0) _ hp.measurable hp.map_eq
  have hM := mean_min (n := 0) _ hp.measurable hp.map_eq
  have hm (x : Fin 1 → ℝ) : smallest (n := 0) x = x 0 := by
    rw [smallest_eq, show firstMin (n := 0) x = 0 by omega]
  calc
    psiMean 1 = ∫ x, smallest (n := 0) x ∂expProduct 1 := by
      refine integral_congr_ae ?_
      filter_upwards [hnn] with x hx
      have hpos : ∀ i, 0 ≤ x i := fun i => le_trans hx (smallest_le x i)
      simp [psi, phi_one x hpos, hm]
    _ = 1 := by simpa using hM

/-- Removing the first zero after subtracting the tail minimum preserves the product law. -/
theorem shrink_law (a b : ℕ) :
    MeasurePreserving (fun p : (Fin a → ℝ) × (Fin (b + 1) → ℝ) => shrink p.1 p.2)
      ((expProduct a).prod (expProduct (b + 1))) (expProduct (a + b)) :=
  (append_law a b).comp (residual_pair_law a b)

/-- The tail minimum contributes 1/(b + 1) to the expected upper bound. -/
theorem psiMean_blocks {a b : ℕ} (hb : 1 ≤ b) (hba : b + 1 ≤ a + 2) :
    psiMean (a + (b + 1)) ≤ 1 / ((b + 1 : ℕ) : ℝ) + psiMean (a + b) := by
  let Q := (expProduct a).prod (expProduct (b + 1))
  let X := fun p : (Fin a → ℝ) × (Fin (b + 1) → ℝ) => Fin.append p.1 p.2
  let Y := fun p : (Fin a → ℝ) × (Fin (b + 1) → ℝ) => shrink p.1 p.2
  let Z := fun p : (Fin a → ℝ) × (Fin (b + 1) → ℝ) => p.2
  have hX : MeasurePreserving X Q (expProduct (a + (b + 1))) := append_law a (b + 1)
  have hY : MeasurePreserving Y Q (expProduct (a + b)) := shrink_law a b
  have hZ : MeasurePreserving Z Q (expProduct (b + 1)) := measurePreserving_snd
  have iX : Integrable (fun p => psi (X p)) Q :=
    hX.integrable_comp_of_integrable (integrable_psi_product _)
  have iY : Integrable (fun p => psi (Y p)) Q :=
    hY.integrable_comp_of_integrable (integrable_psi_product _)
  have iM := integrable_min Z hZ.measurable hZ.map_eq
  have hM := mean_min Z hZ.measurable hZ.map_eq
  have hp := min_nonneg_ae (n := a + b) X hX.measurable hX.map_eq
  calc
    _ = ∫ p, psi (X p) ∂Q := (integral_psi_of_law hX).symm
    _ ≤ ∫ p, smallest (Z p) + psi (Y p) ∂Q := by
      refine integral_mono_ae iX (iM.add iY) ?_
      filter_upwards [hp] with p hp₀
      have hn (i) : 0 ≤ X p i := le_trans hp₀ (smallest_le (n := a + b) (X p) i)
      apply psi_shrink_le hb hba p.1 p.2
      · intro i
        simpa only [X, Fin.append_left] using hn (Fin.castAdd (b + 1) i)
      · intro j
        simpa only [X, Fin.append_right] using hn (Fin.natAdd a j)
    _ = _ := by
      rw [integral_add iM iY, hM, integral_psi_of_law hY, Nat.cast_add_one]

/-- Take a tail of length s = ⌊n/2⌋ + 1. The prefix is empty when n = 2. -/
theorem psiMean_step (n : ℕ) (hn : 2 ≤ n) :
    psiMean n - psiMean (n - 1) ≤ 1 / ((n / 2 + 1 : ℕ) : ℝ) := by
  let b := n / 2
  let a := n - (b + 1)
  have h := psiMean_blocks (a := a) (b := b) (by omega) (by omega)
  rw [show a + (b + 1) = n by omega, show a + b = n - 1 by omega] at h
  exact sub_le_iff_le_add.mpr h

end SimplexLP
