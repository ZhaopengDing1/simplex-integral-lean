import ExpSpacing

/-! # Rank weights and descending spacings -/

open Finset ExpSpacing
noncomputable section
namespace SimplexLP

/-- The square-root increment at rank r + 1. -/
def inc (r : ℕ) : ℝ := Real.sqrt ((r : ℝ) + 1) - Real.sqrt r

private theorem inc_reciprocal (r : ℕ) :
    inc r = 1 / (Real.sqrt ((r : ℝ) + 1) + Real.sqrt r) := by
  rw [inc, eq_div_iff (by positivity), mul_comm, ← sq_sub_sq,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- The denominator in `inc_reciprocal` increases with the rank. -/
theorem inc_antitone : Antitone inc := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  rw [inc_reciprocal, inc_reciprocal]
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt h))

/-- Any q increments sum to at most √q, the sum of the first q increments. -/
theorem inc_sum_le (S : Finset ℕ) :
    (∑ r ∈ S, inc r) ≤ Real.sqrt (S.card : ℝ) := by
  refine Finset.induction_on_max S (by simp) ?_
  intro r T hr ih
  have hn : r ∉ T := fun h => lt_irrefl r (hr r h)
  have hsub : T ⊆ range r := fun i hi => mem_range.mpr (hr i hi)
  have hc : T.card ≤ r := (card_le_card hsub).trans_eq (card_range r)
  rw [sum_insert hn, card_insert_of_notMem hn, Nat.cast_add_one]
  calc
    _ ≤ inc T.card + Real.sqrt T.card := add_le_add (inc_antitone hc) ih
    _ = _ := by rw [inc, sub_add_cancel]

/-- Sorting the negated values gives descending order and breaks ties by increasing index.
The resulting values agree with the order statistics of Lemma 1. -/
theorem stable_rank {m : ℕ} (z : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i : Fin m, rankVal z (i.val + 1) = z (σ i)) ∧
      (∀ i j : Fin m, i < j → z (σ i) = z (σ j) → σ i < σ j) := by
  let f : Fin m → ℝ := fun i => -z i
  let σ := Tuple.sort f
  have hs := (Tuple.eq_sort_iff (f := f) (σ := σ)).mp rfl
  have hant : Antitone (z ∘ σ) := fun _ _ hij => neg_le_neg_iff.mp (hs.1 hij)
  obtain ⟨τ, hτ, hval⟩ := rankVal_sorted z
  refine ⟨σ, fun i => (hval i).trans (congrFun (Tuple.unique_antitone hτ hant) i), ?_⟩
  intro i j hij he
  exact hs.2 i j hij (congrArg Neg.neg he)

/-- In summation by parts, √0 and the appended zero cancel the boundary terms. -/
theorem sum_inc_eq_gap {m : ℕ} (z : Fin m → ℝ) :
    (∑ r ∈ range m, inc r * rankVal z (r + 1)) =
      ∑ r ∈ range m, Real.sqrt ((r : ℝ) + 1) * gap z (r + 1) := by
  let F : ℕ → ℝ := fun r => Real.sqrt r * rankVal z (r + 1)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = ∑ r ∈ range m, (F (r + 1) - F r) := by
      refine sum_congr rfl fun r _ => ?_
      simp only [inc, gap, F, Nat.cast_add_one]
      ring
    _ = 0 := by
      rw [sum_range_sub]
      simp [F, rankVal_end]

end SimplexLP
