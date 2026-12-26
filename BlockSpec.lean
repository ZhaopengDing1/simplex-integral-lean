import Dual8

/-! # Block positions and their weights -/

open Finset
namespace SimplexLP
variable {n L m k r s : ℕ} [NeZero n]

/-- The block embedding preserves the order of indices. -/
theorem blockAt_strictMono (hm : 2 ≤ m) (hfit : tri m ≤ n + 1) :
    StrictMono (blockAt n m) := by
  intro i j hij
  have hi := blockAt_val hm hfit i
  have hj := blockAt_val hm hfit j
  exact Fin.lt_def.mpr (by omega)

/-- Each covered coordinate determines its block and rank. -/
theorem pos_unique (σ : BlockPerms) (hL : tri L ≤ n + 1)
    (hm : m ∈ Icc 2 L) (hr : r < m) (hk : k ∈ Icc 2 L) (hs : s < k)
    (he : pos n σ m r = pos n σ k s) : m = k ∧ r = s := by
  have ha := pos_bounds σ hL hm hr
  have hb := pos_bounds σ hL hk hs
  rw [he] at ha
  have hmk : m = k := by
    rcases lt_trichotomy m k with h | h | h
    · have ht := tri_strictMono.monotone (show m ≤ k-1 by omega)
      omega
    · exact h
    · have ht := tri_strictMono.monotone (show k ≤ m-1 by omega)
      omega
  subst k
  rw [pos, dif_pos hr, pos, dif_pos hs] at he
  have hinj := blockAt_injective (mem_Icc.mp hm).1
    ((tri_strictMono.monotone (mem_Icc.mp hm).2).trans hL)
  exact ⟨rfl, congrArg Fin.val ((σ m).injective (hinj he))⟩

/-- The blocks partition the first T_L − 1 coordinates. -/
theorem block_partition (σ : BlockPerms) (hL : tri L ≤ n + 1) (i : Fin n) :
    i.val + 1 < tri L ↔
      ∃! p : ℕ × ℕ, p.1 ∈ Icc 2 L ∧ p.2 < p.1 ∧ pos n σ p.1 p.2 = i := by
  constructor
  · intro hi
    have hex : ∃ m, i.val + 1 < tri m := ⟨L, hi⟩
    let t := Nat.find hex
    have ht : i.val + 1 < tri t := Nat.find_spec hex
    have htL : t ≤ L := Nat.find_min' hex hi
    have ht2 : 2 ≤ t := tri_strictMono.lt_iff_lt.mp
      (lt_of_le_of_lt (show tri 1 ≤ i.val + 1 by change 1 ≤ i.val + 1; omega) ht)
    have ht0 : tri (t-1) ≤ i.val + 1 :=
      le_of_not_gt (Nat.find_min hex (show t-1 < t by omega))
    have he : tri t = tri (t-1) + t := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t)] using tri_succ (t-1)
    let j : Fin t := ⟨i.val + 1 - tri (t-1), by omega⟩
    let r := (σ t).symm j
    have hx : pos n σ t r.val = i := by
      rw [pos, dif_pos r.isLt]
      change blockAt n t (σ t ((σ t).symm j)) = _
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have h := blockAt_val ht2 ((tri_strictMono.monotone htL).trans hL) j
      exact Nat.add_right_cancel (h.trans (Nat.add_sub_of_le ht0))
    have hm := mem_Icc.mpr (show 2 ≤ t ∧ t ≤ L from ⟨ht2, htL⟩)
    refine ⟨(t, r.val), ⟨hm, r.isLt, hx⟩, ?_⟩
    rintro ⟨k,s⟩ ⟨hk, hs, hp⟩
    have hu := pos_unique σ hL hk hs hm r.isLt (hp.trans hx.symm)
    exact Prod.ext hu.1 hu.2
  · rintro ⟨⟨m,r⟩, ⟨hm, hr, he⟩, _⟩
    have ht := (pos_bounds σ hL hm hr).2
    rw [he] at ht
    exact ht.trans_le (tri_strictMono.monotone (mem_Icc.mp hm).2)

/-- The weight at rank r + 1. See `rankWeight_outside` for the remaining coordinates. -/
theorem rankWeight_at (σ : BlockPerms) (hL : tri L ≤ n + 1)
    (hm : m ∈ Icc 2 L) (hr : r < m) :
    rankWeight L σ (pos n σ m r) = coeff m * (Real.sqrt ((r : ℝ) + 1) - Real.sqrt r) := by
  unfold rankWeight
  rw [sum_eq_single_of_mem m hm]
  · rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · rw [if_pos rfl, inc]
    · intro s hs hne
      exact if_neg fun e => hne (pos_unique σ hL hm (mem_range.mp hs) hm hr e).2
  · intro k hk hne
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun s hs => if_neg ?_
    exact fun e => hne (pos_unique σ hL hk (mem_range.mp hs) hm hr e).1

end SimplexLP
