import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! # Lemma 5. Equivalent packing and covering problems -/

open Finset
noncomputable section
namespace SimplexLP

variable {n : ℕ}

/-- The paper numbers coordinates from 1, so the cardinality bound at i is `i.val + 2`. -/
def S (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun J => 2 ≤ J.card ∧ ∀ i ∈ J, J.card ≤ i.val + 2

theorem mem_S {J : Finset (Fin n)} :
    J ∈ S n ↔ 2 ≤ J.card ∧ ∀ i ∈ J, J.card ≤ i.val + 2 := by
  simp [S]

/-- It suffices to check the bound at the least index. -/
theorem mem_S_iff_min {J : Finset (Fin n)} (hJ : J.Nonempty) :
    J ∈ S n ↔ 2 ≤ J.card ∧ J.card ≤ ((J.min' hJ).val + 1) + 1 := by
  rw [mem_S]
  refine and_congr_right fun _ => ⟨fun h => h _ (J.min'_mem hJ), ?_⟩
  intro h i hi
  exact h.trans (Nat.add_le_add_right (Fin.le_def.mp (J.min'_le i hi)) 2)

/-- All singleton sets. -/
def singles (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.image fun i : Fin n => ({i} : Finset (Fin n))

/-- Adjoin the singletons to the admissible family. -/
def Sbar (n : ℕ) : Finset (Finset (Fin n)) := S n ∪ singles n

@[simp] theorem singleton_not_mem_S (i : Fin n) : ({i} : Finset (Fin n)) ∉ S n := by
  simp [mem_S]

@[simp] theorem singleton_mem_Sbar (i : Fin n) : ({i} : Finset (Fin n)) ∈ Sbar n := by
  exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

theorem S_disjoint_singles (n : ℕ) : Disjoint (S n) (singles n) := by
  refine disjoint_left.mpr fun J hJ h => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact singleton_not_mem_S i hJ

/-- Split a sum over the enlarged family into its original and singleton terms. -/
theorem sum_Sbar (f : Finset (Fin n) → ℝ) :
    ∑ J ∈ Sbar n, f J = (∑ J ∈ S n, f J) + ∑ i : Fin n, f {i} := by
  unfold Sbar
  rw [sum_union (S_disjoint_singles n)]
  unfold singles
  rw [sum_image]
  intro i _ j _ hij
  simpa using hij

abbrev Weights (n : ℕ) := Finset (Fin n) → ℝ

/-- Total weight assigned to coordinate i. -/
def load (F : Finset (Finset (Fin n))) (w : Weights n) (i : Fin n) : ℝ :=
  ∑ J ∈ F, if i ∈ J then w J else 0

/-- Feasible packings in (7), extended by zero outside `S n`. -/
def packing (x : Fin n → ℝ) : Set (Weights n) :=
  {τ | (∀ J, 0 ≤ τ J) ∧ (∀ J, J ∉ S n → τ J = 0) ∧
    ∀ i, load (S n) τ i ≤ x i}

/-- Feasible covers in Lemma 5, extended by zero outside `Sbar n`. -/
def covering (x : Fin n → ℝ) : Set (Weights n) :=
  {w | (∀ J, 0 ≤ w J) ∧ (∀ J, J ∉ Sbar n → w J = 0) ∧
    ∀ i, load (Sbar n) w i = x i}

/-- The objective maximized in (7). -/
def gain (τ : Weights n) : ℝ :=
  ∑ J ∈ S n, ((J.card : ℝ) - 1) * τ J

/-- The total weight minimized in Lemma 5. -/
def cost (w : Weights n) : ℝ := ∑ J ∈ Sbar n, w J

/-- The packing supremum. For nonnegative inputs, `isGreatest_phi` proves attainment. -/
def phi (x : Fin n → ℝ) : ℝ := sSup (gain '' packing x)

def psi (x : Fin n → ℝ) : ℝ := (∑ i, x i) - phi x

section Correspondence

/-- Keep only the weights on the original family. -/
def restrict (w : Weights n) : Weights n :=
  fun J => if J ∈ S n then w J else 0

/-- Assign the slack in each packing constraint to the corresponding singleton. -/
def extend (x : Fin n → ℝ) (τ : Weights n) : Weights n :=
  fun J => if J ∈ S n then τ J
    else ∑ i : Fin n, if J = {i} then x i - load (S n) τ i else 0

@[simp] theorem extend_singleton (x : Fin n → ℝ) (τ : Weights n) (i : Fin n) :
    extend x τ {i} = x i - load (S n) τ i := by
  simp [extend]

theorem extend_of_mem (x : Fin n → ℝ) (τ : Weights n) {J : Finset (Fin n)}
    (hJ : J ∈ S n) : extend x τ J = τ J := by
  simp [extend, hJ]

theorem extend_of_not_mem (x : Fin n → ℝ) (τ : Weights n) {J : Finset (Fin n)}
    (hJ : J ∉ Sbar n) : extend x τ J = 0 := by
  have h : J ∉ S n := fun h' => hJ (mem_union_left _ h')
  rw [extend, if_neg h]
  apply sum_eq_zero
  intro i _
  exact if_neg (fun he : J = {i} => hJ (he.symm ▸ singleton_mem_Sbar i))

theorem load_restrict (w : Weights n) (i : Fin n) :
    load (S n) (restrict w) i = load (S n) w i := by
  apply sum_congr rfl
  intro J hJ
  simp [restrict, hJ]

theorem load_extend (x : Fin n → ℝ) (τ : Weights n) (i : Fin n) :
    load (S n) (extend x τ) i = load (S n) τ i := by
  apply sum_congr rfl
  intro J hJ
  rw [extend_of_mem x τ hJ]

/-- The singleton at i contributes the only new term to its load. -/
theorem load_Sbar (w : Weights n) (i : Fin n) :
    load (Sbar n) w i = load (S n) w i + w {i} := by
  unfold load
  rw [sum_Sbar]
  simp

variable {x : Fin n → ℝ} {τ w : Weights n}

/-- The covering equations determine each singleton weight uniquely. -/
theorem singleton_forced (hw : w ∈ covering x) (i : Fin n) :
    w {i} = x i - load (S n) (restrict w) i := by
  rw [load_restrict, ← hw.2.2 i, load_Sbar, add_sub_cancel_left]

private theorem nonneg_if {p : Prop} [Decidable p] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (if p then a else b) := by
  split <;> assumption

theorem restrict_feasible (hw : w ∈ covering x) : restrict w ∈ packing x := by
  refine ⟨fun J => ?_, fun J h => if_neg h, fun i => ?_⟩
  · exact nonneg_if (hw.1 J) le_rfl
  · exact sub_nonneg.mp ((singleton_forced hw i) ▸ hw.1 {i} :
      0 ≤ x i - load (S n) (restrict w) i)

theorem extend_feasible (hτ : τ ∈ packing x) : extend x τ ∈ covering x := by
  refine ⟨fun J => ?_, fun _ h => extend_of_not_mem x τ h, fun i => ?_⟩
  · unfold extend
    exact nonneg_if (hτ.1 J) (sum_nonneg fun i _ =>
      nonneg_if (sub_nonneg.mpr (hτ.2.2 i)) le_rfl)
  · rw [load_Sbar, load_extend, extend_singleton, add_sub_cancel]

theorem restrict_extend (hτ : τ ∈ packing x) : restrict (extend x τ) = τ := by
  funext J
  by_cases hJ : J ∈ S n
  · simp [restrict, hJ, extend_of_mem x τ hJ]
  · simp [restrict, hJ, hτ.2.1 J hJ]

theorem extend_restrict (hw : w ∈ covering x) : extend x (restrict w) = w := by
  funext J
  by_cases h : J ∈ Sbar n
  · rcases mem_union.mp h with hJ | hJ
    · rw [extend_of_mem _ _ hJ, restrict, if_pos hJ]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hJ
      exact (extend_singleton x _ i).trans (singleton_forced hw i).symm
  · exact (extend_of_not_mem _ _ h).trans (hw.2.1 J h).symm

/-- Adding and removing singleton weights are inverse operations on feasible solutions. -/
def feasibleEquiv (x : Fin n → ℝ) : packing x ≃ covering x where
  toFun τ := ⟨extend x τ.1, extend_feasible τ.2⟩
  invFun w := ⟨restrict w.1, restrict_feasible w.2⟩
  left_inv τ := Subtype.ext (restrict_extend τ.2)
  right_inv w := Subtype.ext (extend_restrict w.2)

end Correspondence

section Objectives

/-- Summing the loads counts each weight once for every member of its set. -/
theorem sum_load (τ : Weights n) :
    ∑ i, load (S n) τ i = ∑ J ∈ S n, (J.card : ℝ) * τ J := by
  unfold load
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- After adding the slacks, the covering cost equals the total input minus the packing gain. -/
theorem cost_extend (x : Fin n → ℝ) (τ : Weights n) :
    cost (extend x τ) = (∑ i, x i) - gain τ := by
  have h : ∑ J ∈ S n, extend x τ J = ∑ J ∈ S n, τ J :=
    sum_congr rfl fun _ hJ => extend_of_mem _ _ hJ
  unfold cost gain
  rw [sum_Sbar, h]
  simp only [extend_singleton, sum_sub_distrib, sum_load, sub_mul, one_mul]
  ring

/-- The covering cost is the total input minus the gain of the restricted packing. -/
theorem cost_eq {x : Fin n → ℝ} {w : Weights n} (hw : w ∈ covering x) :
    cost w = (∑ i, x i) - gain (restrict w) := by
  exact (congrArg cost (extend_restrict hw)).symm.trans (cost_extend x (restrict w))

end Objectives

section Attainment

variable {x : Fin n → ℝ}

theorem zero_mem_packing (hx : ∀ i, 0 ≤ x i) : (0 : Weights n) ∈ packing x := by
  exact ⟨fun _ => le_rfl, fun _ _ => rfl, fun i => by simpa [load] using hx i⟩

theorem continuous_load (F : Finset (Finset (Fin n))) (i : Fin n) :
    Continuous (fun τ : Weights n => load F τ i) := by
  unfold load
  refine continuous_finset_sum _ fun J _ => ?_
  by_cases h : i ∈ J
  · simp only [if_pos h]
    exact continuous_apply J
  · simp only [if_neg h]
    exact continuous_const

theorem continuous_gain (n : ℕ) : Continuous (@gain n) := by
  unfold gain
  exact continuous_finset_sum _ fun J _ => continuous_const.mul (continuous_apply J)

theorem isClosed_packing (x : Fin n → ℝ) : IsClosed (packing x) := by
  simp only [packing, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun J => ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const (continuous_apply J)
  · exact isClosed_iInter fun J => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply J) continuous_const
  · exact isClosed_iInter fun i => isClosed_le (continuous_load _ i) continuous_const

/-- Each weight is bounded by the total input. -/
theorem weight_le_total (hx : ∀ i, 0 ≤ x i) {τ : Weights n}
    (hτ : τ ∈ packing x) (J : Finset (Fin n)) : τ J ≤ ∑ i, x i := by
  by_cases hJ : J ∈ S n
  · have hne : J.Nonempty :=
      card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_S.mp hJ).1)
    obtain ⟨i, hi⟩ := hne
    calc
      τ J ≤ load (S n) τ i := by
        have h := single_le_sum (f := fun K => if i ∈ K then τ K else 0)
          (fun K _ => nonneg_if (hτ.1 K) le_rfl) hJ
        simpa only [if_pos hi, load] using h
      _ ≤ x i := hτ.2.2 i
      _ ≤ ∑ j, x j := single_le_sum (fun j _ => hx j) (mem_univ i)
  · rw [hτ.2.1 J hJ]
    exact sum_nonneg fun i _ => hx i

/-- The feasible set is a closed subset of a compact box. -/
theorem isCompact_packing (hx : ∀ i, 0 ≤ x i) : IsCompact (packing x) := by
  refine (isCompact_Icc (a := (0 : Weights n)) (b := fun _ => ∑ i, x i)).of_isClosed_subset
    (isClosed_packing x) ?_
  exact fun _ hτ => ⟨hτ.1, weight_le_total hx hτ⟩

/-- For nonnegative inputs, a feasible packing attains the supremum in (7). -/
theorem isGreatest_phi (hx : ∀ i, 0 ≤ x i) :
    IsGreatest (gain '' packing x) (phi x) := by
  obtain ⟨τ, hτ, hmax⟩ := (isCompact_packing hx).exists_isMaxOn
    ⟨0, zero_mem_packing hx⟩ (continuous_gain n).continuousOn
  have h : IsGreatest (gain '' packing x) (gain τ) := by
    refine ⟨⟨τ, hτ, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact isMaxOn_iff.mp hmax σ hσ
  rwa [phi, h.csSup_eq]

end Attainment

/-- **Lemma 5.** The minimum covering cost is attained and equals ψ. -/
theorem lemma5 (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    IsLeast (cost '' covering x) (psi x) := by
  have hmax := isGreatest_phi hx
  constructor
  · obtain ⟨τ, hτ, hval⟩ := hmax.1
    exact ⟨extend x τ, extend_feasible hτ, by rw [cost_extend, hval, psi]⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [cost_eq hw, psi]
    exact sub_le_sub_left (hmax.2 ⟨restrict w, restrict_feasible hw, rfl⟩) _

/-- The infimum formulation of Lemma 5. -/
theorem lemma5_eq_sInf (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    psi x = sInf (cost '' covering x) :=
  (lemma5 x hx).csInf_eq.symm

/-- Corresponding feasible solutions are optimal simultaneously. -/
theorem optimal_iff {x : Fin n → ℝ} {w : Weights n} (hw : w ∈ covering x) :
    cost w = psi x ↔ gain (restrict w) = phi x := by
  rw [cost_eq hw, psi, sub_right_inj]

/-- In dimension one the packing family is empty, so φ vanishes. -/
theorem phi_one (x : Fin 1 → ℝ) (hx : ∀ i, 0 ≤ x i) : phi x = 0 := by
  have hS : S 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro J hJ
    have hle : J.card ≤ 1 := by simpa using J.card_le_univ
    exact (by decide : ¬ (2 : ℕ) ≤ 1) ((mem_S.mp hJ).1.trans hle)
  obtain ⟨τ, _, hτ⟩ := (isGreatest_phi hx).1
  rw [← hτ, gain, hS, sum_empty]

section Formulas

/-- Sum only over sets containing i. -/
theorem load_eq_sum (F : Finset (Finset (Fin n))) (w : Weights n) (i : Fin n) :
    load F w i = ∑ J ∈ F with i ∈ J, w J :=
  (sum_filter _ _).symm

/-- Zeroing weights outside the family leaves all loads unchanged. -/
private theorem zero_outside (F : Finset (Finset (Fin n))) (w : Weights n)
    (hw : ∀ J ∈ F, 0 ≤ w J) :
    ∃ u : Weights n, (∀ J, 0 ≤ u J) ∧ (∀ J, J ∉ F → u J = 0) ∧
      (∀ J ∈ F, u J = w J) ∧ ∀ i, load F u i = ∑ J ∈ F with i ∈ J, w J := by
  let u : Weights n := fun J => if J ∈ F then w J else 0
  have he : ∀ J ∈ F, u J = w J := fun _ h => if_pos h
  refine ⟨u, fun J => ?_, fun _ h => if_neg h, he, fun i => ?_⟩
  · by_cases h : J ∈ F
    · rw [he J h]
      exact hw J h
    · simp [u, h]
  · rw [load_eq_sum]
    exact sum_congr rfl fun J h => he J (mem_filter.mp h).1

/-- Equation (7) with nonnegativity required only on the original family. -/
theorem eq7_explicit (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    IsGreatest {v : ℝ | ∃ τ : Weights n, (∀ J ∈ S n, 0 ≤ τ J) ∧
      (∀ i, (∑ J ∈ S n with i ∈ J, τ J) ≤ x i) ∧
      (∑ J ∈ S n, ((J.card : ℝ) - 1) * τ J) = v} (phi x) := by
  have hmax := isGreatest_phi hx
  constructor
  · obtain ⟨τ, hτ, hv⟩ := hmax.1
    exact ⟨τ, fun J _ => hτ.1 J, fun i => by rw [← load_eq_sum]; exact hτ.2.2 i, hv⟩
  · rintro _ ⟨τ, hτ, hload, rfl⟩
    obtain ⟨u, hu, hz, he, hi⟩ := zero_outside (S n) τ hτ
    refine hmax.2 ⟨u, ⟨hu, hz, fun i => (hi i).le.trans (hload i)⟩, ?_⟩
    exact sum_congr rfl fun J hJ => congrArg (fun t => ((J.card : ℝ) - 1) * t) (he J hJ)

/-- Lemma 5 with no conditions on weights outside the enlarged family. -/
theorem lemma5_explicit (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    IsLeast {v : ℝ | ∃ w : Weights n, (∀ J ∈ Sbar n, 0 ≤ w J) ∧
      (∀ i, (∑ J ∈ Sbar n with i ∈ J, w J) = x i) ∧
      (∑ J ∈ Sbar n, w J) = v} (psi x) := by
  have hmin := lemma5 x hx
  constructor
  · obtain ⟨w, hw, hv⟩ := hmin.1
    exact ⟨w, fun J _ => hw.1 J, fun i => (load_eq_sum _ _ i).symm.trans (hw.2.2 i), hv⟩
  · rintro _ ⟨w, hw, hload, rfl⟩
    obtain ⟨u, hu, hz, he, hi⟩ := zero_outside (Sbar n) w hw
    exact hmin.2 ⟨u, ⟨hu, hz, fun i => (hi i).trans (hload i)⟩, sum_congr rfl he⟩

end Formulas

end SimplexLP

