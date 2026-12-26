import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Logarithmic increments in Lemma 7 -/

namespace SimplexLP

/-- On [x − 1, x], the integrand 1/t is at least 1/x and is larger at the left endpoint. -/
theorem reciprocal_integral_step {x : ℝ} (hx : 1 < x) :
    1 / x < (∫ t : ℝ in (x - 1)..x, 1 / t) := by
  have hp : 0 < x - 1 := sub_pos.mpr hx
  have hl : x - 1 < x := sub_lt_self _ zero_lt_one
  calc
    1 / x = ∫ _ : ℝ in (x - 1)..x, 1 / x := by
      rw [intervalIntegral.integral_const, sub_sub_cancel, one_smul]
    _ < _ := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
        continuousOn_const ?_ ?_ ?_
      · exact continuousOn_const.div continuousOn_id fun _ ht => (hp.trans_le ht.1).ne'
      · exact fun _ ht => one_div_le_one_div_of_le (hp.trans ht.1) ht.2
      · exact ⟨x - 1, ⟨le_rfl, hl.le⟩, one_div_lt_one_div_of_lt hp hl⟩

/-- For s = ⌊n/2⌋ + 1, compare 1/s with 2/n and integrate 2/t over [n − 1, n]. -/
theorem log_step {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n / 2 + 1 : ℕ) : ℝ) < 2 * Real.log n - 2 * Real.log (↑(n - 1 : ℕ)) := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hs : 0 < ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n / 2)
  calc
    _ < 2 / (n : ℝ) := by
      rw [div_lt_div_iff₀ hs hn₀, one_mul]
      exact_mod_cast (show n < 2 * (n / 2 + 1) by omega)
    _ < 2 * (∫ t : ℝ in ((n : ℝ) - 1)..(n : ℝ), 1 / t) := by
      rw [← mul_one_div]
      exact mul_lt_mul_of_pos_left (reciprocal_integral_step hn₁) zero_lt_two
    _ = _ := by
      rw [integral_one_div_of_pos (sub_pos.mpr hn₁) hn₀,
        Real.log_div hn₀.ne' (sub_pos.mpr hn₁).ne', mul_sub,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Strict decrease after centering gives the upper bound from the first term. -/
theorem bound_of_step (f : ℕ → ℝ) (h1 : f 1 = 1)
    (hstep : ∀ n : ℕ, 2 ≤ n → f n - f (n - 1) ≤ 1 / ((n / 2 + 1 : ℕ) : ℝ)) :
    StrictAntiOn (fun n : ℕ => f n - 2 * Real.log n) (Set.Ici 1) ∧
    (∀ n : ℕ, 1 ≤ n → f n ≤ 1 + 2 * Real.log n) ∧
    (∀ n : ℕ, 2 ≤ n → f n < 1 + 2 * Real.log n) := by
  have ha : StrictAntiOn (fun n : ℕ => f n - 2 * Real.log n) (Set.Ici 1) := by
    refine strictAntiOn_of_add_one_lt Set.ordConnected_Ici ?_
    intro m _ hm _
    have hn : 2 ≤ m + 1 := Nat.succ_le_succ hm
    have h := lt_of_le_of_lt (hstep (m + 1) hn) (log_step hn)
    rw [Nat.add_sub_cancel] at h
    linarith
  refine ⟨ha, ?_, ?_⟩
  · intro n hn
    have h := ha.antitoneOn Set.left_mem_Ici hn hn
    simpa [h1, sub_le_iff_le_add] using h
  · intro n hn
    have h := ha Set.left_mem_Ici (show 1 ≤ n by omega) (show 1 < n by omega)
    simpa [h1, sub_lt_iff_lt_add] using h

end SimplexLP
