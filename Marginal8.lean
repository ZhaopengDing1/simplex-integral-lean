import BlockLaw
import Triangles

/-! # Expected weighted spacings within a block -/

open MeasureTheory ProbabilityTheory Finset ExpSpacing
noncomputable section
namespace SimplexLP

/-- Selecting distinct indices preserves the i.i.d. Exp(1) law. -/
theorem subvector_law {n m : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) :
    MeasurePreserving (fun x : Fin n → ℝ => fun i => x (e i)) (expProduct n) (expProduct m) := by
  have hm : Measurable (fun x : Fin n → ℝ => fun i => x (e i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  have hi := (iid_exp_iff (μ := expProduct n) (n := n) id measurable_id).mp Measure.map_id
  exact ⟨hm, (iid_exp_iff _ hm).mpr ⟨hi.1.precomp he, fun i => hi.2 (e i)⟩⟩

/-- The contribution of a block before multiplication by its coefficient. -/
def gapSum {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  ∑ r ∈ range m, Real.sqrt ((r : ℝ) + 1) * gap z (r + 1)

/-- At rank s = r + 1, the weight √s times the mean spacing 1/s gives 1/√s. -/
theorem gapSum_mean {n m : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) :
    Integrable (fun x => gapSum (fun i => x (e i))) (expProduct n) ∧
    (∫ x, gapSum (fun i => x (e i)) ∂expProduct n) =
      ∑ r ∈ range m, 1 / Real.sqrt ((r : ℝ) + 1) := by
  let Z := fun (x : Fin n → ℝ) i => x (e i)
  have hZ := subvector_law he
  have hg (r : ℕ) (hr : r ∈ range m) :=
    mean_gap Z hZ.measurable hZ.map_eq (r + 1) (Nat.succ_pos _) (mem_range.mp hr)
  let F := fun (r : ℕ) x => Real.sqrt ((r : ℝ) + 1) * gap (Z x) (r + 1)
  have hF : ∀ r ∈ range m, Integrable (F r) (expProduct n) :=
    fun r hr => (hg r hr).1.const_mul _
  refine ⟨integrable_finset_sum _ hF, (integral_finset_sum _ hF).trans ?_⟩
  refine sum_congr rfl fun r hr => ?_
  unfold F
  rw [integral_const_mul, (hg r hr).2, Nat.cast_add_one, mul_one_div, Real.sqrt_div_self']

end SimplexLP
