import Triangles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # Triangular blocks and selected ranks -/

open Finset
namespace SimplexLP
variable {n L m : ℕ} [NeZero n]

/-- Embed a block in the full vector. Complete blocks never use the default index. -/
def blockAt (n m : ℕ) [NeZero n] (j : Fin m) : Fin n :=
  if h : tri (m-1) - 1 + j.val < n then ⟨tri (m-1) - 1 + j.val, h⟩ else 0

/-- Offset j starts at zero and corresponds to position Tₘ₋₁ + j in the paper. -/
theorem blockAt_val (hm : 2 ≤ m) (hfit : tri m ≤ n + 1) (j : Fin m) :
    (blockAt n m j).val + 1 = tri (m-1) + j.val := by
  have hp := tri_pos (m := m-1) (by omega)
  have hs : tri m = tri (m-1) + m := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using tri_succ (m-1)
  have hj : tri (m-1) - 1 + j.val < n := by omega
  rw [blockAt, dif_pos hj]
  change tri (m-1) - 1 + j.val + 1 = _
  omega

theorem blockAt_injective (hm : 2 ≤ m) (hfit : tri m ≤ n + 1) :
    Function.Injective (blockAt n m) := by
  intro i j h
  have hi := blockAt_val hm hfit i
  rw [h, blockAt_val hm hfit j] at hi
  exact Fin.ext (Nat.add_left_cancel hi.symm)

theorem blockAt_bounds (hm : 2 ≤ m) (hfit : tri m ≤ n + 1) (j : Fin m) :
    tri (m-1) ≤ (blockAt n m j).val + 1 ∧ (blockAt n m j).val + 1 < tri m := by
  rw [blockAt_val hm hfit]
  have hs : tri m = tri (m-1) + m := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using tri_succ (m-1)
  omega

/-- A permutation of the coordinates within each block. -/
abbrev BlockPerms := (m : ℕ) → Equiv.Perm (Fin m)

def pos (n : ℕ) [NeZero n] (σ : BlockPerms) (m r : ℕ) : Fin n :=
  if h : r < m then blockAt n m (σ m ⟨r, h⟩) else 0

theorem pos_bounds (σ : BlockPerms) (hL : tri L ≤ n + 1) (hm : m ∈ Icc 2 L)
    {r : ℕ} (hr : r < m) :
    tri (m-1) ≤ (pos n σ m r).val + 1 ∧ (pos n σ m r).val + 1 < tri m := by
  rw [pos, dif_pos hr]
  exact blockAt_bounds (mem_Icc.mp hm).1
    ((tri_strictMono.monotone (mem_Icc.mp hm).2).trans hL) _

/-- Zero-based ranks in block m whose coordinates belong to J. -/
def selected (σ : BlockPerms) (J : Finset (Fin n)) (m : ℕ) : Finset ℕ :=
  (range m).filter fun r => pos n σ m r ∈ J

/-- The blocks are disjoint, so each coordinate of J contributes at most once. -/
theorem selected_count (σ : BlockPerms) (J : Finset (Fin n)) (hL : tri L ≤ n + 1) :
    (∑ m ∈ Icc 2 L, (selected σ J m).card) ≤ J.card := by
  let A (m : ℕ) := (selected σ J m).image (pos n σ m)
  have hA {m : ℕ} (hm : m ∈ Icc 2 L) {i : Fin n} (hi : i ∈ A m) :
      tri (m-1) ≤ i.val + 1 ∧ i.val + 1 < tri m := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    exact pos_bounds σ hL hm (mem_range.mp (mem_filter.mp hr).1)
  have hd : (Icc 2 L).toSet.PairwiseDisjoint A := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    have hu := hA hi hxi
    have hv := hA hj hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have ht := tri_strictMono.monotone (show i ≤ j-1 by omega)
      omega
    · have ht := tri_strictMono.monotone (show j ≤ i-1 by omega)
      omega
  have hsub : (Icc 2 L).biUnion A ⊆ J := by
    intro i hi
    obtain ⟨m, _, hm⟩ := mem_biUnion.mp hi
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hr).2
  calc
    _ = ∑ m ∈ Icc 2 L, (A m).card := by
      refine sum_congr rfl fun m hm => (card_image_of_injOn ?_).symm
      intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      rw [pos, dif_pos hi', pos, dif_pos hj'] at he
      have hb := blockAt_injective (mem_Icc.mp hm).1
        ((tri_strictMono.monotone (mem_Icc.mp hm).2).trans hL)
      exact congrArg Fin.val ((σ m).injective (hb he))
    _ = ((Icc 2 L).biUnion A).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub

end SimplexLP
