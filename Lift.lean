import Lemma5
import Mathlib.Data.Fin.Embedding

/-! # Lifting a feasible solution after deleting one coordinate -/

open Finset
noncomputable section
namespace SimplexLP

variable {n : ℕ}

/-- Form J′ by increasing each index at or above k by one. -/
def skipSet (k : Fin (n + 1)) (J : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  J.map k.succAboveEmb

theorem skipSet_injective (k : Fin (n + 1)) : Function.Injective (skipSet k) :=
  map_injective k.succAboveEmb

@[simp] theorem skipSet_card (k : Fin (n + 1)) (J : Finset (Fin n)) :
    (skipSet k J).card = J.card := card_map _

@[simp] theorem notMem_skipSet (k : Fin (n + 1)) (J : Finset (Fin n)) :
    k ∉ skipSet k J := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  exact Fin.succAbove_ne k i hi

@[simp] theorem mem_skipSet (k : Fin (n + 1)) (J : Finset (Fin n)) (i : Fin n) :
    k.succAbove i ∈ skipSet k J ↔ i ∈ J :=
  mem_map' k.succAboveEmb

/-- The cardinality bound still holds because no index decreases. -/
theorem skipSet_mem_Sbar (k : Fin (n + 1)) {J : Finset (Fin n)}
    (hJ : J ∈ Sbar n) : skipSet k J ∈ Sbar (n + 1) := by
  rcases mem_union.mp hJ with h | h
  · refine mem_union_left _ (mem_S.mpr ?_)
    obtain ⟨hcard, hle⟩ := mem_S.mp h
    rw [skipSet_card]
    refine ⟨hcard, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    have hmono : j.val ≤ (k.succAbove j).val := by
      unfold Fin.succAbove
      split
      · exact le_rfl
      · exact Nat.le_succ _
    exact (hle j hj).trans (Nat.add_le_add_right hmono 2)
  · obtain ⟨j, _, rfl⟩ := mem_image.mp h
    rw [skipSet, map_singleton]
    exact singleton_mem_Sbar _

section Weights

variable {I : Finset (Fin (n + 1))} {k : Fin (n + 1)} {M : ℝ} {μ : Weights n}

/-- Transfer μ to the shifted sets and assign M to I when k ∈ I. -/
def liftWeights (I : Finset (Fin (n + 1))) (k : Fin (n + 1)) (M : ℝ) (μ : Weights n) :
    Weights (n + 1) :=
  Function.extend (skipSet k) μ (fun H => if H = I then M else 0)

theorem liftWeights_skip (J : Finset (Fin n)) :
    liftWeights I k M μ (skipSet k J) = μ J :=
  (skipSet_injective k).extend_apply _ _ _

theorem liftWeights_at_I (hk : k ∈ I) : liftWeights I k M μ I = M := by
  have h : ¬∃ J, skipSet k J = I := by
    rintro ⟨J, rfl⟩
    exact notMem_skipSet k J hk
  rw [liftWeights, Function.extend_apply' _ _ _ h, if_pos rfl]

private theorem liftWeights_nonneg (hm : 0 ≤ M) (hμ : ∀ J, 0 ≤ μ J)
    (H : Finset (Fin (n + 1))) : 0 ≤ liftWeights I k M μ H := by
  by_cases h : ∃ J, skipSet k J = H
  · obtain ⟨J, rfl⟩ := h
    rw [liftWeights_skip]
    exact hμ J
  · rw [liftWeights, Function.extend_apply' _ _ _ h]
    split
    · exact hm
    · exact le_rfl

private theorem liftWeights_zero (hz : ∀ J, J ∉ Sbar n → μ J = 0)
    {H : Finset (Fin (n + 1))} (hH : H ∉ insert I ((Sbar n).image (skipSet k))) :
    liftWeights I k M μ H = 0 := by
  by_cases h : ∃ J, skipSet k J = H
  · obtain ⟨J, rfl⟩ := h
    rw [liftWeights_skip]
    exact hz J fun hJ => hH (mem_insert_of_mem (mem_image_of_mem _ hJ))
  · have hne : H ≠ I := fun he => hH (mem_insert.mpr (.inl he))
    rw [liftWeights, Function.extend_apply' _ _ _ h, if_neg hne]

private theorem support_subset (hI : I ∈ Sbar (n + 1)) (k : Fin (n + 1)) :
    insert I ((Sbar n).image (skipSet k)) ⊆ Sbar (n + 1) := by
  intro H hH
  rcases mem_insert.mp hH with rfl | h
  · exact hI
  · obtain ⟨J, hJ, rfl⟩ := mem_image.mp h
    exact skipSet_mem_Sbar k hJ

/-- Separate the contribution of I from those of the shifted sets. -/
theorem sum_liftWeights (hI : I ∈ Sbar (n + 1)) (hk : k ∈ I)
    (hz : ∀ J, J ∉ Sbar n → μ J = 0)
    (p : Finset (Fin (n + 1)) → Prop) [DecidablePred p] :
    (∑ H ∈ Sbar (n + 1), if p H then liftWeights I k M μ H else 0) =
      (if p I then M else 0) + ∑ J ∈ Sbar n, if p (skipSet k J) then μ J else 0 := by
  have hnot : I ∉ (Sbar n).image (skipSet k) := by
    intro h
    obtain ⟨J, _, rfl⟩ := mem_image.mp h
    exact notMem_skipSet k J hk
  have hzero (H) (_ : H ∈ Sbar (n + 1)) (hH : H ∉ insert I ((Sbar n).image (skipSet k))) :
      (if p H then liftWeights I k M μ H else 0) = 0 := by
    rw [liftWeights_zero hz hH, ite_self]
  rw [← sum_subset (support_subset hI k) hzero, sum_insert hnot,
    sum_image (skipSet_injective k).injOn, liftWeights_at_I hk]
  simp only [liftWeights_skip]

theorem cost_liftWeights (hI : I ∈ Sbar (n + 1)) (hk : k ∈ I)
    (hz : ∀ J, J ∉ Sbar n → μ J = 0) :
    cost (liftWeights I k M μ) = M + cost μ := by
  simpa only [cost, if_true] using sum_liftWeights (M := M) hI hk hz (fun _ => True)

/-- Coordinate k receives only M. Each other coordinate in I gains M. -/
theorem liftWeights_mem_covering {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (hI : I ∈ Sbar (n + 1)) (hk : k ∈ I) (hμ : μ ∈ covering y)
    (hm : 0 ≤ M) (hkx : x k = M)
    (he : ∀ j, x (k.succAbove j) = (if k.succAbove j ∈ I then M else 0) + y j) :
    liftWeights I k M μ ∈ covering x := by
  refine ⟨liftWeights_nonneg hm hμ.1, fun H hH => liftWeights_zero hμ.2.1
    (fun h => hH (support_subset hI k h)), fun i => ?_⟩
  unfold load
  rw [sum_liftWeights hI hk hμ.2.1 (fun H => i ∈ H)]
  by_cases hi : i = k
  · subst i
    simp [hk, hkx]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [mem_skipSet, he, ← hμ.2.2 j, load]

end Weights

/-- Lifting an optimal solution for y gives a feasible solution for x of cost M + ψ(y). -/
theorem psi_lift_le {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {M : ℝ}
    (I : Finset (Fin (n + 1))) (k : Fin (n + 1))
    (hI : I ∈ Sbar (n + 1)) (hk : k ∈ I) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hm : 0 ≤ M) (hkx : x k = M)
    (he : ∀ j, x (k.succAbove j) = (if k.succAbove j ∈ I then M else 0) + y j) :
    psi x ≤ M + psi y := by
  obtain ⟨μ, hμ, hopt⟩ := (lemma5 y hy).1
  exact (lemma5 x hx).2 ⟨liftWeights I k M μ,
    liftWeights_mem_covering hI hk hμ hm hkx he, by rw [cost_liftWeights hI hk hμ.2.1, hopt]⟩

end SimplexLP

