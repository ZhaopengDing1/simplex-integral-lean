import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Find

/-! # Triangular numbers and block coefficients -/

noncomputable section
namespace SimplexLP

/-- The triangular number Tₘ. -/
def tri (m : ℕ) : ℕ := m * (m+1) / 2

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  rw [show (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem two_tri (m : ℕ) : 2 * tri m = m * (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tri_succ, mul_add, ih]
    ring

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun i => by rw [tri_succ]; omega

theorem tri_pos {m : ℕ} (hm : 1 ≤ m) : 0 < tri m :=
  tri_strictMono (show 0 < m from hm)

theorem le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [tri_succ]; omega

/-- Block L is the last complete block among the first n coordinates. -/
theorem cutoff_unique {n : ℕ} (hn : 2 ≤ n) :
    ∃! L : ℕ, 2 ≤ L ∧ tri L ≤ n + 1 ∧ n + 1 < tri (L + 1) := by
  have hex : ∃ m, n + 1 < tri m := ⟨n + 2, lt_of_lt_of_le (by omega) (le_tri _)⟩
  let t := Nat.find hex
  have ht : n + 1 < tri t := Nat.find_spec hex
  have ht2 : 2 < t := tri_strictMono.lt_iff_lt.mp
    (lt_of_le_of_lt (show tri 2 ≤ n + 1 by change 3 ≤ n + 1; omega) ht)
  have ht' : tri (t - 1) ≤ n + 1 := le_of_not_gt (Nat.find_min hex (show t - 1 < t by omega))
  refine ⟨t - 1, ⟨by omega, ht', by rw [show t - 1 + 1 = t by omega]; exact ht⟩, ?_⟩
  rintro k ⟨_, hk, hk'⟩
  have h₁ : k < t := tri_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hk ht)
  have h₂ : t - 1 < k + 1 := tri_strictMono.lt_iff_lt.mp (lt_of_le_of_lt ht' hk')
  omega

/-- The coefficient of block m. See `coeff_eq_sqrt` for its expression in triangular numbers. -/
def coeff (m : ℕ) : ℝ :=
  2 / Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2))

theorem coeff_nonneg (m : ℕ) : 0 ≤ coeff m := by
  unfold coeff
  positivity

end SimplexLP
