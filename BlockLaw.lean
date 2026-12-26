import ExpSpacing
import Mathlib.Algebra.BigOperators.Fin

/-! # Product laws for two independent blocks -/

open MeasureTheory ProbabilityTheory Set ExpSpacing
noncomputable section
namespace SimplexLP

/-- Joint law of n independent rate-one exponential variables. -/
abbrev expProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => expMeasure 1)

/-- Concatenating two independent blocks gives the product law on all coordinates. -/
theorem append_law (a b : ℕ) :
    MeasurePreserving (fun p : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append p.1 p.2)
      ((expProduct a).prod (expProduct b)) (expProduct (a + b)) := by
  let F := fun p : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append p.1 p.2
  have hm : Measurable F := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F, Fin.append_left]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [F, Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hrect : F ⁻¹' (univ.pi s) =
      (univ.pi fun i : Fin a => s (Fin.castAdd b i)) ×ˢ
      (univ.pi fun i : Fin b => s (Fin.natAdd a i)) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ_pi, F]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd b i),
             fun i => by simpa only [Fin.append_right] using h (Fin.natAdd a i)⟩
    · rintro ⟨h₁, h₂⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact h₁ j
      · rw [Fin.append_right]
        exact h₂ j
  change ((expProduct a).prod (expProduct b)).map F (univ.pi s) = _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hrect, Measure.prod_prod,
    expProduct, expProduct, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

/-- The prefix remains independent of the residual tail. -/
theorem residual_pair_law (a b : ℕ) :
    MeasurePreserving (Prod.map id (residual (n := b)))
      ((expProduct a).prod (expProduct (b + 1)))
      ((expProduct a).prod (expProduct b)) := by
  have hr : MeasurePreserving residual (expProduct (b + 1)) (expProduct b) :=
    ⟨measurable_residual, residual_law id measurable_id Measure.map_id⟩
  exact (MeasurePreserving.id (expProduct a)).prod hr

end SimplexLP
