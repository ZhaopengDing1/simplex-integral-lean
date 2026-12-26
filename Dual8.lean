import Blocks8
import Budget
import Weights8
import Lemma5
import Marginal8

/-! # A pointwise lower bound by weak duality -/

open Finset ExpSpacing
noncomputable section
namespace SimplexLP

variable {n L : ℕ}

/-- The cardinality bound also holds for singletons. The paper numbers coordinates from one. -/
theorem card_le_index {J : Finset (Fin n)} (hJ : J ∈ Sbar n)
    {i : Fin n} (hi : i ∈ J) : J.card ≤ i.val + 2 := by
  rcases mem_union.mp hJ with h | h
  · exact (mem_S.mp h).2 i hi
  · obtain ⟨j, _, rfl⟩ := mem_image.mp h
    rw [card_singleton]
    omega

/-- Exchange the finite sums in an optimal cover from Lemma 5. -/
theorem lower_of_dual {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (w : Fin n → ℝ)
    (hw : ∀ J ∈ Sbar n, (∑ i ∈ J, w i) ≤ 1) :
    (∑ i, w i * x i) ≤ psi x := by
  obtain ⟨μ, hμ, he⟩ := (lemma5 x hx).1
  calc
    _ = ∑ i, w i * load (Sbar n) μ i :=
      sum_congr rfl fun i _ => by rw [hμ.2.2 i]
    _ = ∑ J ∈ Sbar n, (∑ i ∈ J, w i) * μ J := by
      simp only [load, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]
    _ ≤ cost μ := sum_le_sum fun J hJ =>
      mul_le_of_le_one_left (hμ.1 J) (hw J hJ)
    _ = psi x := he

variable [NeZero n]

/-- Sum the rank contributions at coordinate i. Unused coordinates receive zero. -/
def rankWeight (L : ℕ) (σ : BlockPerms) (i : Fin n) : ℝ :=
  ∑ m ∈ Icc 2 L, coeff m * ∑ r ∈ range m, if pos n σ m r = i then inc r else 0

/-- Group the weighted sum over J by block and rank. -/
theorem sum_rankWeight (L : ℕ) (σ : BlockPerms) (J : Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ i ∈ J, rankWeight L σ i * x i) =
      ∑ m ∈ Icc 2 L, coeff m * ∑ r ∈ selected σ J m, inc r * x (pos n σ m r) := by
  simp only [rankWeight, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, sum_comm, selected, sum_filter]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq]

/-- Each block m meeting J gives |J| ≤ Tₘ, as its last position is Tₘ − 1. -/
theorem rankWeight_feasible (σ : BlockPerms) (hL : tri L ≤ n + 1)
    (J : Finset (Fin n)) (hJ : J ∈ Sbar n) :
    (∑ i ∈ J, rankWeight L σ i) ≤ 1 := by
  have he := sum_rankWeight L σ J (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  refine le_trans (sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (inc_sum_le (selected σ J m)) (coeff_nonneg m)) ?_
  refine block_budget (fun m => (selected σ J m).card) (selected_count σ J hL) ?_
  intro m hm hq
  obtain ⟨r, hr⟩ := card_pos.mp hq
  obtain ⟨hrm, hir⟩ := mem_filter.mp hr
  have hp := (pos_bounds σ hL hm (mem_range.mp hrm)).2
  have hc := card_le_index hJ hir
  omega

/-- All positions from T_L onward have zero weight. -/
theorem rankWeight_outside (σ : BlockPerms) (hL : tri L ≤ n + 1)
    (i : Fin n) (hi : tri L ≤ i.val + 1) : rankWeight L σ i = 0 := by
  refine sum_eq_zero fun m hm => ?_
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun r hr => if_neg ?_
  intro e
  have h := (pos_bounds σ hL hm (mem_range.mp hr)).2
  rw [e] at h
  exact (not_lt_of_ge ((tri_strictMono.monotone (mem_Icc.mp hm).2).trans hi)) h

/-- The coordinates of block m in their original order. -/
def blockVec (x : Fin n → ℝ) (m : ℕ) : Fin m → ℝ :=
  fun j => x (blockAt n m j)

/-- The lower bound in terms of spacings, independent of the choice of sorting permutation. -/
def lowerSum (L : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ m ∈ Icc 2 L, coeff m * gapSum (blockVec x m)

/-- Sort each block, apply weak duality, and sum by parts. -/
theorem lowerSum_le_psi (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hL : tri L ≤ n + 1) :
    lowerSum L x ≤ psi x := by
  choose σ hσ _htie using fun m => stable_rank (blockVec x m)
  refine le_trans (le_of_eq ?_)
    (lower_of_dual hx (rankWeight L σ) (rankWeight_feasible σ hL))
  rw [sum_rankWeight, lowerSum]
  refine sum_congr rfl fun m _ => ?_
  rw [gapSum, ← sum_inc_eq_gap]
  have hs : selected σ (univ : Finset (Fin n)) m = range m := by simp [selected]
  rw [hs]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hrm := mem_range.mp hr
  rw [pos, dif_pos hrm, hσ m ⟨r, hrm⟩]
  rfl

end SimplexLP
