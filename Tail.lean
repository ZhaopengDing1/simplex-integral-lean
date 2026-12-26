import ExpSpacing
import Lift

/-! # Pointwise upper bound from the tail minimum -/

open Finset ExpSpacing
noncomputable section
namespace SimplexLP

variable {a b : ℕ}

/-- The last s indices are a through a + s − 1 in zero-based notation. -/
def trailing (a s : ℕ) : Finset (Fin (a + s)) :=
  univ.map (Fin.natAddEmb a)

theorem trailing_mem_S (hb : 1 ≤ b) (hba : b + 1 ≤ a + 2) :
    trailing a (b + 1) ∈ S (a + (b + 1)) := by
  have hcard : (trailing a (b + 1)).card = b + 1 := by simp [trailing]
  rw [mem_S, hcard]
  refine ⟨by omega, ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  change b + 1 ≤ a + j.val + 2
  omega

private theorem in_trailing (a : ℕ) (i : Fin b) : Fin.natAdd a i ∈ trailing a b :=
  mem_map.mpr ⟨i, mem_univ _, rfl⟩

private theorem outside_trailing (b : ℕ) (i : Fin a) :
    Fin.castAdd b i ∉ trailing a b := by
  intro hi
  obtain ⟨j, _, he⟩ := mem_map.mp hi
  have h := congrArg Fin.val he
  change a + j.val = i.val at h
  omega

/-- Skipping a tail index leaves the prefix unchanged. -/
private theorem skip_front (k : Fin (b + 1)) (i : Fin a) :
    Fin.succAbove (n := a + b) (Fin.natAdd a k) (Fin.castAdd b i) =
      Fin.castAdd (b + 1) i := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change i.val < a + k.val
    omega

/-- Skipping a + k in the full vector agrees with skipping k in the tail. -/
private theorem skip_tail (a : ℕ) (k : Fin (b + 1)) (i : Fin b) :
    Fin.succAbove (n := a + b) (Fin.natAdd a k) (Fin.natAdd a i) =
      Fin.natAdd a (k.succAbove i) := by
  rcases lt_or_ge i.castSucc k with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show (Fin.natAdd a i).castSucc < Fin.natAdd a k
        from Nat.add_lt_add_left (show i.val < k.val from h) a),
        Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (show Fin.natAdd a k ≤ (Fin.natAdd a i).castSucc
        from Nat.add_le_add_left (show k.val ≤ i.val from h) a),
        Fin.succAbove_of_le_castSucc _ _ h]
    rfl

private theorem append_nonneg {u : Fin a → ℝ} {v : Fin b → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ Fin.append u v i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hu j
  · rw [Fin.append_right]
    exact hv j

/-- Keep the prefix, subtract the tail minimum, then remove the first zero in the tail. -/
def shrink (u : Fin a → ℝ) (z : Fin (b + 1) → ℝ) : Fin (a + b) → ℝ :=
  Fin.append u (ExpSpacing.residual z)

/-- The bound also covers ties for the minimum and an empty prefix. -/
theorem psi_shrink_le (hb : 1 ≤ b) (hba : b + 1 ≤ a + 2)
    (u : Fin a → ℝ) (z : Fin (b + 1) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i) :
    psi (Fin.append u z) ≤ smallest z + psi (shrink u z) := by
  have hm : 0 ≤ smallest z := by
    rw [smallest_eq]
    exact hz _
  have hr : ∀ i, 0 ≤ ExpSpacing.residual z i := fun i =>
    sub_nonneg.mpr (smallest_le z ((firstMin z).succAbove i))
  refine psi_lift_le (n := a + b)
    (x := Fin.append (m := a) (n := b + 1) u z) (y := shrink u z)
    (trailing a (b + 1)) (Fin.natAdd a (firstMin z))
    (mem_union_left _ (trailing_mem_S hb hba)) (in_trailing _ _)
    (append_nonneg hu hz) (append_nonneg hu hr) hm ?_ ?_
  · rw [Fin.append_right]
    exact (smallest_eq z).symm
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [skip_front, if_neg (outside_trailing _ _), zero_add, shrink,
        Fin.append_left, Fin.append_left]
    · rw [skip_tail, if_pos (in_trailing _ _), shrink, Fin.append_right, Fin.append_right,
        ExpSpacing.residual, add_comm (smallest z), sub_add_cancel]

end SimplexLP

