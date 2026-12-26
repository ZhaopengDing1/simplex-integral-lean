import Lemma5
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Bounds, homogeneity, and measurability of ψ -/

open Finset
noncomputable section
namespace SimplexLP

variable {n : ℕ} {x : Fin n → ℝ}

/-- The minimum covering cost is a sum of nonnegative weights. -/
theorem psi_nonneg (hx : ∀ i, 0 ≤ x i) : 0 ≤ psi x := by
  obtain ⟨w, hw, hv⟩ := (lemma5 x hx).1
  rw [← hv]
  exact sum_nonneg fun J _ => hw.1 J

/-- The zero packing is feasible in (7), hence φ ≥ 0. -/
theorem psi_le_sum (hx : ∀ i, 0 ≤ x i) : psi x ≤ ∑ i, x i := by
  have hp : 0 ≤ phi x := (isGreatest_phi hx).2 ⟨0, zero_mem_packing hx, by simp [gain]⟩
  exact sub_le_self _ hp

/-- Scaling the inputs and all weights together preserves feasibility. -/
theorem covering_smul {w : Weights n} (hw : w ∈ covering x) {t : ℝ} (ht : 0 ≤ t) :
    t • w ∈ covering (t • x) := by
  refine ⟨fun J => mul_nonneg ht (hw.1 J), fun J hJ => ?_, fun i => ?_⟩
  · simp [hw.2.1 J hJ]
  · rw [load_eq_sum]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    rw [← load_eq_sum, hw.2.2 i]

private theorem psi_smul_le (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) :
    psi (t • x) ≤ t * psi x := by
  obtain ⟨w, hw, hv⟩ := (lemma5 x hx).1
  have htx : ∀ i, 0 ≤ (t • x) i := fun i => mul_nonneg ht (hx i)
  refine (lemma5 _ htx).2 ⟨t • w, covering_smul hw ht, ?_⟩
  rw [← hv]
  simp only [cost, Pi.smul_apply, smul_eq_mul, mul_sum]

/-- Scale optimal covers by t and its inverse to obtain both inequalities. -/
theorem psi_smul (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    psi (t • x) = t * psi x := by
  refine le_antisymm (psi_smul_le hx ht.le) ?_
  have htx : ∀ i, 0 ≤ (t • x) i := fun i => mul_nonneg ht.le (hx i)
  have h := psi_smul_le htx (inv_pos.mpr ht).le
  rw [inv_smul_smul₀ ht.ne'] at h
  exact (le_inv_mul_iff₀ ht).mp h

private theorem nonneg_load (F : Finset (Finset (Fin n))) {w : Weights n}
    (hw : ∀ J, 0 ≤ w J) (i : Fin n) : 0 ≤ load F w i := by
  rw [load_eq_sum]
  exact sum_nonneg fun J _ => hw J

/-- Each sublevel set in the orthant is the continuous image of a compact set of weights. -/
theorem isCompact_psi_sublevel (n : ℕ) (a : ℝ) :
    IsCompact {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ psi x ≤ a} := by
  let W := Set.Icc (0 : Weights n) (fun _ => a) ∩ {w | cost w ≤ a}
  have hc : Continuous (@cost n) :=
    continuous_finset_sum (Sbar n) fun J _ => continuous_apply J
  have hW : IsCompact W := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have he : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ psi x ≤ a} = load (Sbar n) '' W := by
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      obtain ⟨w, hw, hv⟩ := (lemma5 x hx).1
      refine ⟨w, ⟨⟨hw.1, ?_⟩, hv.le.trans hxa⟩, funext hw.2.2⟩
      intro J
      change w J ≤ a
      by_cases hJ : J ∈ Sbar n
      · exact (single_le_sum (fun K _ => hw.1 K) hJ).trans (hv.le.trans hxa)
      · rw [hw.2.1 J hJ]
        exact (psi_nonneg hx).trans hxa
    · rintro ⟨w, ⟨hb, hcst⟩, rfl⟩
      have hx := nonneg_load (Sbar n) (w := w) hb.1
      refine ⟨hx, le_trans ?_ hcst⟩
      exact (lemma5_explicit _ hx).2 ⟨w, fun J _ => hb.1 J,
        fun i => (load_eq_sum _ _ i).symm, rfl⟩
  rw [he]
  exact hW.image (continuous_pi fun i => continuous_load _ i)

/-- Outside the orthant the packing set is empty and its real supremum is zero. -/
private theorem psi_outside (hx : ¬ ∀ i, 0 ≤ x i) : psi x = ∑ i, x i := by
  have he : packing x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun w hw => hx fun i => (nonneg_load (S n) (w := w) hw.1 i).trans (hw.2.2 i)
  rw [psi, phi, he, Set.image_empty, Real.sSup_empty, sub_zero]

/-- The extension is Borel measurable and has no effect on either integral in Lemma 6. -/
theorem measurable_psi (n : ℕ) : Measurable (@psi n) := by
  apply measurable_of_Iic
  intro a
  have hpos : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hsum : Continuous (fun x : Fin n → ℝ => ∑ i, x i) :=
    continuous_finset_sum _ fun i _ => continuous_apply i
  have he : (@psi n) ⁻¹' Set.Iic a =
      {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ psi x ≤ a} ∪
      ({x : Fin n → ℝ | ∀ i, 0 ≤ x i}ᶜ ∩ {x | (∑ i, x i) ≤ a}) := by
    ext x
    by_cases hx : ∀ i, 0 ≤ x i
    · simp [hx]
    · simp [hx, psi_outside hx]
  rw [he]
  exact (isCompact_psi_sublevel n a).isClosed.measurableSet.union
    (hpos.measurableSet.compl.inter (isClosed_le hsum continuous_const).measurableSet)

end SimplexLP
