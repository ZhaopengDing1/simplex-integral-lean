import Theorem2

/-! # Applications of Theorem 2 -/

open Filter Asymptotics MeasureTheory
open scoped Topology
namespace SimplexLP.Examples

/-- The first normalized integral. -/
example : simplexTerm 1 = 1 := by
  simp [simplexTerm_eq_mean, psiMean_one]

/-- Express the remainder as a sequence converging to zero. -/
example : ∃ C ∈ Set.Icc (-C₀) 1, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ n : ℕ, 1 ≤ n → simplexTerm n = (2 * Real.log n + C + r n) / n := by
  obtain ⟨C, hC, ⟨r, hr, he⟩, _⟩ := theorem2
  exact ⟨C, hC, r, (isLittleO_one_iff ℝ).mp hr, he⟩

/-- Write the integration domain explicitly. -/
example :
    (fun n : ℕ => ((n + 1).factorial : ℝ) / n *
      (∫ x in {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}, psi x))
      ~[atTop] (fun n : ℕ => 2 * Real.log n / n) :=
  simplexTerm_equivalent

/-- Recover C from the normalized integral. -/
example : Tendsto (fun n : ℕ => (n : ℝ) * simplexTerm n - 2 * Real.log n)
    atTop (𝓝 limitConstant) := by
  refine centeredMean_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [centeredMean, simplexTerm_eq_mean, mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

/-- The relative error tends to zero. -/
example : Tendsto (fun n : ℕ => simplexTerm n / (2 * Real.log n / n) - 1)
    atTop (𝓝 0) := by
  simpa only [sub_self] using theorem2_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))

end SimplexLP.Examples
