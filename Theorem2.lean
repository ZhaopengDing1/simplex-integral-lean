import Lemma8
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Theorem 2. Asymptotics of the simplex integral -/

section ConvergenceProof
/-! ## Monotone convergence -/

open Filter Set
open scoped Topology

namespace SimplexLP

/-- The infimum over positive indices. -/
noncomputable def tailInf (a : ℕ → ℝ) : ℝ := sInf (a '' Ici 1)

/-- A strictly decreasing sequence bounded below converges to its infimum from above. -/
theorem tailInf_spec {a : ℕ → ℝ} {b : ℝ}
    (ha : StrictAntiOn a (Ici 1)) (hb : ∀ n : ℕ, 1 ≤ n → b ≤ a n) :
    b ≤ tailInf a ∧ (∀ n : ℕ, 1 ≤ n → tailInf a < a n) ∧
      Tendsto a atTop (𝓝 (tailInf a)) := by
  have hne : (a '' Ici 1).Nonempty := ⟨a 1, 1, left_mem_Ici, rfl⟩
  have hlo : ∀ x ∈ a '' Ici 1, b ≤ x := by
    rintro _ ⟨n, hn, rfl⟩
    exact hb n hn
  have hlt (n : ℕ) (hn : 1 ≤ n) : tailInf a < a n := by
    have hsucc : 1 ≤ n + 1 := hn.trans (Nat.le_succ _)
    have hle : tailInf a ≤ a (n + 1) :=
      csInf_le ⟨b, hlo⟩ ⟨n + 1, hsucc, rfl⟩
    exact hle.trans_lt (ha hn hsucc (Nat.lt_succ_self n))
  refine ⟨le_csInf hne hlo, hlt, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro y hy
    exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn => hy.trans (hlt n hn)
  · intro y hy
    obtain ⟨_, ⟨m, hm, rfl⟩, hmy⟩ := exists_lt_of_csInf_lt hne hy
    refine (eventually_ge_atTop m).mono fun n hmn => ?_
    exact (ha.antitoneOn hm ((mem_Ici.mp hm).trans hmn) hmn).trans_lt hmy

end SimplexLP
end ConvergenceProof

section EquivalenceProof
/-! ## Asymptotic equivalence -/

open Filter Asymptotics
open scoped Topology
namespace SimplexLP

private theorem twice_log_tendsto :
    Tendsto (fun n : ℕ => 2 * Real.log n) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two

/-- A finite limit for aₙ − 2 log n implies aₙ/n ∼ 2 log n/n. -/
theorem equiv_of_centered {a : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n => a n - 2 * Real.log n) atTop (𝓝 C)) :
    (fun n : ℕ => a n / n) ~[atTop] (fun n : ℕ => 2 * Real.log n / n) := by
  have ha : a ~[atTop] (fun n : ℕ => 2 * Real.log n) := by
    rw [IsEquivalent]
    refine isLittleO_of_tendsto' ?_ (h.div_atTop twice_log_tendsto)
    filter_upwards [twice_log_tendsto.eventually (eventually_gt_atTop 0)] with n hn
    exact fun he => (hn.ne' he).elim
  exact ha.div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)))

/-- The denominator is nonzero for n ≥ 2, which suffices for the ratio limit. -/
theorem ratio_of_centered {a : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n => a n - 2 * Real.log n) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (a n / n) / (2 * Real.log n / n)) atTop (𝓝 1) := by
  have hne : ∀ᶠ n : ℕ in atTop, 2 * Real.log n / n ≠ 0 := by
    filter_upwards [twice_log_tendsto.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (0 : ℕ)] with n hlog hn
    exact (div_pos hlog (Nat.cast_pos.mpr hn)).ne'
  exact (isEquivalent_iff_tendsto_one hne).mp (equiv_of_centered h)

end SimplexLP
end EquivalenceProof

/-! ## Applying Lemmas 6–8 -/

open MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section
namespace SimplexLP

/-- The expected value of ψₙ minus 2 log n. -/
def centeredMean (n : ℕ) : ℝ := psiMean n - 2 * Real.log n

/-- The constant C in Theorem 2. -/
def limitConstant : ℝ := tailInf centeredMean

/-- Lemma 7 gives strict decrease and Lemma 8 gives a lower bound. -/
theorem centeredMean_spec :
    -C₀ ≤ limitConstant ∧
    (∀ n : ℕ, 1 ≤ n → limitConstant < centeredMean n) ∧
    Tendsto centeredMean atTop (𝓝 limitConstant) := by
  apply tailInf_spec (a := centeredMean) lemma7.1
  intro n hn
  exact (centered_bounds hn).1.le

theorem centeredMean_tendsto : Tendsto centeredMean atTop (𝓝 limitConstant) :=
  centeredMean_spec.2.2

/-- Strict decrease from 1 excludes the upper endpoint. -/
theorem limitConstant_bounds : -C₀ ≤ limitConstant ∧ limitConstant < 1 := by
  refine ⟨centeredMean_spec.1, ?_⟩
  simpa [centeredMean, psiMean_one] using centeredMean_spec.2.1 1 le_rfl

/-- The o(1) term in the numerator. -/
def simplexError (n : ℕ) : ℝ := centeredMean n - limitConstant

theorem simplexError_pos {n : ℕ} (hn : 1 ≤ n) : 0 < simplexError n :=
  sub_pos.mpr (centeredMean_spec.2.1 n hn)

theorem simplexError_tendsto : Tendsto simplexError atTop (𝓝 0) := by
  simpa only [simplexError, sub_self] using
    centeredMean_tendsto.sub (tendsto_const_nhds (x := limitConstant))

theorem simplexError_littleO :
    simplexError =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
  (isLittleO_one_iff ℝ).mpr simplexError_tendsto

/-- The normalized simplex integral. -/
def simplexTerm (n : ℕ) : ℝ :=
  ((n + 1).factorial : ℝ) / (n : ℝ) * (∫ x in simplex n 1, psi x)

/-- By Lemma 6 the normalized integral equals the mean divided by n. -/
theorem simplexTerm_eq_mean (n : ℕ) : simplexTerm n = psiMean n / (n : ℝ) := by
  rw [simplexTerm, div_mul_eq_mul_div₀, lemma6_product]
  rfl

theorem simplexTerm_expansion (n : ℕ) :
    simplexTerm n = (2 * Real.log n + limitConstant + simplexError n) / (n : ℝ) := by
  rw [simplexTerm_eq_mean, simplexError, centeredMean]
  ring

/-- After division by n, the remainder is o(1/n). -/
theorem simplexTerm_littleO :
    (fun n : ℕ => simplexTerm n - (2 * Real.log n + limitConstant) / n)
      =o[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  have h := simplexError_littleO.mul_isBigO
    (isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop)
  refine h.congr (fun n => ?_) (fun n => ?_)
  · rw [simplexTerm_expansion, add_div, add_sub_cancel_left, div_eq_mul_inv]
  · rw [div_eq_mul_inv]

theorem simplexTerm_equivalent :
    simplexTerm ~[atTop] (fun n : ℕ => 2 * Real.log n / n) := by
  have he : simplexTerm = (fun n : ℕ => psiMean n / n) := funext simplexTerm_eq_mean
  rw [he]
  exact equiv_of_centered (a := psiMean) centeredMean_tendsto

/-- Ratio form of Theorem 2. -/
theorem theorem2_ratio :
    Tendsto (fun n : ℕ => simplexTerm n / (2 * Real.log n / n)) atTop (𝓝 1) := by
  simp_rw [simplexTerm_eq_mean]
  exact ratio_of_centered (a := psiMean) centeredMean_tendsto

/-- **Theorem 2.** The normalized integral has a second-order expansion with a
constant C ∈ [−C₀, 1] and leading term 2 log n / n. -/
theorem theorem2 :
    ∃ C : ℝ, C ∈ Set.Icc (-C₀) 1 ∧
      (∃ ε : ℕ → ℝ, (ε =o[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
        ∀ n : ℕ, 1 ≤ n →
          ((n + 1).factorial : ℝ) / (n : ℝ) * (∫ x in simplex n 1, psi x) =
            (2 * Real.log n + C + ε n) / (n : ℝ)) ∧
      ((fun n : ℕ => ((n + 1).factorial : ℝ) / (n : ℝ) *
          (∫ x in simplex n 1, psi x)) ~[atTop]
        (fun n : ℕ => 2 * Real.log n / n)) :=
  ⟨limitConstant, ⟨limitConstant_bounds.1, limitConstant_bounds.2.le⟩,
    ⟨simplexError, simplexError_littleO, fun n _ => simplexTerm_expansion n⟩,
    simplexTerm_equivalent⟩

/-- The constant is unique even if the expansion holds only eventually. -/
theorem theorem2_unique :
    ∃! C : ℝ, ∃ ε : ℕ → ℝ, (ε =o[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, simplexTerm n = (2 * Real.log n + C + ε n) / n := by
  refine ⟨limitConstant, ⟨simplexError, simplexError_littleO,
    Eventually.of_forall simplexTerm_expansion⟩, ?_⟩
  rintro D ⟨r, hr, he⟩
  have hd : Tendsto (fun n => D + r n) atTop (𝓝 D) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := D)).add ((isLittleO_one_iff ℝ).mp hr)
  refine tendsto_nhds_unique_of_eventuallyEq hd centeredMean_tendsto ?_
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n heq hn
  rw [simplexTerm_eq_mean] at heq
  have hnum := (div_left_inj' (show (n : ℝ) ≠ 0 by positivity)).mp heq
  change D + r n = psiMean n - 2 * Real.log n
  linarith

end SimplexLP
end

#print axioms SimplexLP.theorem2
#print axioms SimplexLP.theorem2_ratio
#print axioms SimplexLP.theorem2_unique
