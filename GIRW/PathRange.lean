import GIRW.PathCounting

namespace GIRW

open scoped Classical

theorem Extrema.snoc {n : ℕ} {f : Fin n → ℤ} {lo hi : ℤ}
    (he : Extrema f lo hi) (z : ℤ) :
    Extrema (Fin.snoc f z) (min lo z) (max hi z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using min_le_right lo z
    | cast i => simpa using (min_le_left lo z).trans (he.lower i)
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using le_max_right hi z
    | cast i => simpa using (he.upper i).trans (le_max_left hi z)
  · rcases le_total lo z with hz | hz
    · obtain ⟨i, hi⟩ := he.attains_lower
      exact ⟨i.castSucc, by simp [hi, min_eq_left hz]⟩
    · exact ⟨Fin.last n, by simp [min_eq_right hz]⟩
  · rcases le_total z hi with hz | hz
    · obtain ⟨i, hi'⟩ := he.attains_upper
      exact ⟨i.castSucc, by simp [hi', max_eq_left hz]⟩
    · exact ⟨Fin.last n, by simp [max_eq_right hz]⟩

def PathEndMax {n : ℕ} (f : StandardPath n) : Prop := ∀ i, f.val i ≤ f.val (Fin.last n)
def PathEndMin {n : ℕ} (f : StandardPath n) : Prop := ∀ i, f.val (Fin.last n) ≤ f.val i

def reverseNegPath {n : ℕ} (f : StandardPath n) : StandardPath n := by
  refine ⟨fun i => f.val (Fin.last n) - f.val i.rev, ?_, ?_⟩
  · intro u v huv
    have hrev : (SimpleGraph.pathGraph (n + 1)).Adj u.rev v.rev := by
      apply SimpleGraph.pathGraph_adj.mpr
      have hu := u.isLt
      have hv := v.isLt
      rcases SimpleGraph.pathGraph_adj.mp huv with h | h <;>
        simp only [Fin.val_rev] <;> omega
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using f.property.1 hrev
  · simp

theorem reverseNegPath_involutive (n : ℕ) :
    Function.Involutive (@reverseNegPath n) := by
  intro f
  apply Subtype.ext
  funext i
  change (f.val (Fin.last n) - f.val (Fin.last n).rev) -
    (f.val (Fin.last n) - f.val i.rev.rev) = f.val i
  simp [f.property.2]

def reverseNegPathEquiv (n : ℕ) : StandardPath n ≃ StandardPath n :=
  (reverseNegPath_involutive n).toPerm

theorem nonnegative_reverseNegPath {n : ℕ} (f : StandardPath n) :
    NonnegativePath (reverseNegPath f) ↔ PathEndMax f := by
  constructor
  · intro h i
    have hi := h i.rev
    change 0 ≤ f.val (Fin.last n) - f.val i.rev.rev at hi
    simpa only [Fin.rev_rev, sub_nonneg] using hi
  · intro h i
    change 0 ≤ f.val (Fin.last n) - f.val i.rev
    exact sub_nonneg.mpr (h i.rev)

noncomputable def pathEndMaxCount (n : ℕ) : ℤ := by
  classical
  exact ∑ f : StandardPath n, if PathEndMax f then 1 else 0

noncomputable def pathEndMinCount (n : ℕ) : ℤ := by
  classical
  exact ∑ f : StandardPath n, if PathEndMin f then 1 else 0

theorem pathEndMaxCount_eq_nonnegative (n : ℕ) :
    pathEndMaxCount n = nonnegativePathCount n := by
  classical
  unfold pathEndMaxCount nonnegativePathCount
  apply Fintype.sum_equiv (reverseNegPathEquiv n)
  intro f
  change (if PathEndMax f then (1 : ℤ) else 0) =
    (if NonnegativePath (reverseNegPath f) then 1 else 0)
  rw [nonnegative_reverseNegPath]

theorem pathEndMinCount_eq_max (n : ℕ) : pathEndMinCount n = pathEndMaxCount n := by
  classical
  unfold pathEndMinCount pathEndMaxCount
  apply Fintype.sum_equiv (pathNegEquiv n)
  intro f
  have he : PathEndMax (pathNegEquiv n f) ↔ PathEndMin f := by
    change (∀ i, -f.val i ≤ -f.val (Fin.last n)) ↔ _
    simp only [neg_le_neg_iff, PathEndMin]
  rw [he]

theorem path_range_step_sum {n : ℕ} (f : StandardPath n) :
    heightRange 0 (extendPath f (unitStepBoolEquiv.symm true)).val +
      heightRange 0 (extendPath f (unitStepBoolEquiv.symm false)).val =
    2 * heightRange 0 f.val + (if PathEndMax f then 1 else 0) +
      (if PathEndMin f then 1 else 0) := by
  classical
  obtain ⟨lo, hi, he⟩ := exists_extrema (0 : Fin (n + 1)) f.val
  have hlo := he.lower (Fin.last n)
  have hhi := he.upper (Fin.last n)
  have hmax : PathEndMax f ↔ f.val (Fin.last n) = hi := by
    constructor
    · intro h
      obtain ⟨i, hi'⟩ := he.attains_upper
      have hx := h i
      omega
    · intro h i
      rw [h]
      exact he.upper i
  have hmin : PathEndMin f ↔ f.val (Fin.last n) = lo := by
    constructor
    · intro h
      obtain ⟨i, hi'⟩ := he.attains_lower
      have hx := h i
      omega
    · intro h i
      rw [h]
      exact he.lower i
  change heightRange 0 (Fin.snoc f.val (f.val (Fin.last n) + 1)) +
      heightRange 0 (Fin.snoc f.val (f.val (Fin.last n) + -1)) = _
  rw [heightRange_eq_of_extrema 0 (he.snoc _), heightRange_eq_of_extrema 0 (he.snoc _),
    heightRange_eq_of_extrema 0 he]
  simp only [hmax, hmin]
  have hminup : min lo (f.val (Fin.last n) + 1) = lo := min_eq_left (by omega)
  have hmaxdown : max hi (f.val (Fin.last n) + -1) = hi := max_eq_left (by omega)
  rw [hminup, hmaxdown]
  by_cases hu : f.val (Fin.last n) = hi <;>
    by_cases hl : f.val (Fin.last n) = lo
  · simp only [hu, hl, ↓reduceIte]
    rw [max_eq_right (by omega), min_eq_right (by omega)]
    omega
  · simp only [hu, hl, ↓reduceIte]
    rw [max_eq_right (by omega), min_eq_left (by omega)]
    omega
  · simp only [hu, hl, ↓reduceIte]
    rw [max_eq_left (by omega), min_eq_right (by omega)]
    omega
  · simp only [hu, hl, ↓reduceIte]
    rw [max_eq_left (by omega), min_eq_left (by omega)]
    omega

noncomputable def pathRangeSum (n : ℕ) : ℤ :=
  ∑ f : StandardPath n, heightRange 0 f.val

theorem pathRangeSum_succ (n : ℕ) :
    pathRangeSum (n + 1) = 2 * pathRangeSum n + 2 * nonnegativePathCount n := by
  unfold pathRangeSum
  rw [← (pathLastBoolEquiv n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pathLastBoolEquiv_symm_apply, path_range_step_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + pathEndMaxCount n + pathEndMinCount n = _
  rw [pathEndMinCount_eq_max, pathEndMaxCount_eq_nonnegative]
  ring

theorem pathRangeSum_zero : pathRangeSum 0 = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  have hf (i : Fin (0 + 1)) : f.val i = 0 := by
    have hi : i = 0 := by apply Fin.ext; have h := i.isLt; simp only [Fin.val_zero]; omega
    rw [hi, f.property.2]
  have he : Extrema f.val 0 0 :=
    ⟨fun i => (hf i).symm.le, fun i => (hf i).le, ⟨0, f.property.2⟩, ⟨0, f.property.2⟩⟩
  rw [heightRange_eq_of_extrema 0 he]
  omega

theorem path_expectation_eq_rangeSum (n : ℕ) :
    standardExpectation (SimpleGraph.pathGraph (n + 1)) (SimpleGraph.pathGraph_connected n) 0 =
      (pathRangeSum n : ℝ) / (2 : ℝ) ^ n := by
  classical
  unfold standardExpectation pathRangeSum
  rw [← Nat.card_eq_fintype_card, path_standard_card]
  push_cast
  congr 1

/-- The analytic sequence is the expected max-minus-min range of the actual path model. -/
theorem standard_path_expectation_eq_b (n : ℕ) :
    standardExpectation (SimpleGraph.pathGraph (n + 1)) (SimpleGraph.pathGraph_connected n) 0 =
      PathEnvelope.b n := by
  rw [path_expectation_eq_rangeSum]
  induction n with
  | zero => simp [pathRangeSum_zero, PathEnvelope.b_zero]
  | succ n ih =>
    rw [pathRangeSum_succ, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_mul, Int.cast_ofNat, pow_succ, PathEnvelope.b_succ]
    calc
      _ = (pathRangeSum n : ℝ) / 2 ^ n + (nonnegativePathCount n : ℝ) / 2 ^ n := by
        ring
      _ = _ := by rw [ih, nonnegativePathCount_probability]

end GIRW
