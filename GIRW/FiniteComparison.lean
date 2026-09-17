import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Finite analytic comparisons used in Sections 3.1 and 3.3

This file proves general finite-sum statements. In particular, the first part is
the pointwise estimate in the first display of the proof of Lemma 3.1. The
weighted version does not require independence or normalized weights.

The complete finite-sum argument of Lemma 3.1 is proved below, including its
forest-subset expansion. These results do not identify a graph rank, a spanning
tree, or a walk-range distribution. Those graph-theoretic identifications and
the analytic kernel formula in Lemma 3.2 are separate obligations.
-/

namespace GIRW.FiniteComparison

open scoped BigOperators

/-- On the closed unit interval, increasing an integer exponent decreases the power. -/
theorem unit_pow_antitone (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : s ^ b ≤ s ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hk : s ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        s ^ k * s ≤ s ^ k * 1 := mul_le_mul_of_nonneg_left hs1 (pow_nonneg hs0 k)
        _ ≤ 1 := by simpa using ih
  rw [pow_add]
  simpa using mul_le_mul_of_nonneg_left hk (pow_nonneg hs0 a)

/-- Every term in a finite geometric difference is at least its last possible term.
This includes `s = 0` and `s = 1`, with Lean's convention `0 ^ 0 = 1`. -/
theorem power_gap_lower_aux (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (d x n : ℕ) (hupper : x + n ≤ d) :
    (n : ℝ) * (1 - s) * s ^ (d - 1) ≤ s ^ x - s ^ (x + n) := by
  revert hupper
  induction n with
  | zero =>
    intro hupper
    simp
  | succ n ih =>
    intro hupper
    have hprev : x + n ≤ d := by omega
    have hind := ih hprev
    have hexp : x + n ≤ d - 1 := by omega
    have hpow := unit_pow_antitone s hs0 hs1 hexp
    have hterm : (1 - s) * s ^ (d - 1) ≤ (1 - s) * s ^ (x + n) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    rw [← Nat.add_assoc, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The pointwise power-gap estimate used in the proof of manuscript Lemma 3.1. -/
theorem power_gap_lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (d x u : ℕ) (hxu : x ≤ u) (hud : u ≤ d) :
    ((u : ℝ) - (x : ℝ)) * (1 - s) * s ^ (d - 1) ≤ s ^ x - s ^ u := by
  have hadd : x + (u - x) = u := Nat.add_sub_of_le hxu
  have h := power_gap_lower_aux s hs0 hs1 d x (u - x) (by omega)
  rw [hadd, Nat.cast_sub hxu] at h
  exact h

/-- Weighted finite expectation of a pointwise power-gap estimate.
No independence assumption is made, and weights need not sum to one. -/
theorem weighted_power_gap_lower {Ω : Type*} (t : Finset Ω)
    (w : Ω → ℝ) (hw : ∀ ω ∈ t, 0 ≤ w ω)
    (X U : Ω → ℕ) (d : ℕ)
    (hXU : ∀ ω ∈ t, X ω ≤ U ω) (hUd : ∀ ω ∈ t, U ω ≤ d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ ω ∈ t, w ω * ((U ω : ℝ) - (X ω : ℝ))) * (1 - s) * s ^ (d - 1) ≤
      (∑ ω ∈ t, w ω * s ^ X ω) - ∑ ω ∈ t, w ω * s ^ U ω := by
  calc
    _ = ∑ ω ∈ t, w ω * (((U ω : ℝ) - (X ω : ℝ)) * (1 - s) * s ^ (d - 1)) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ ≤ ∑ ω ∈ t, w ω * (s ^ X ω - s ^ U ω) := by
      apply Finset.sum_le_sum
      intro ω hω
      exact mul_le_mul_of_nonneg_left
        (power_gap_lower s hs0 hs1 d (X ω) (U ω) (hXU ω hω) (hUd ω hω))
        (hw ω hω)
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω hω
      ring

/-- The averaging step in Lemma 3.1, written in rank variables.
Here `q` is an abstract rank and `Z` the number of selected tree edges. -/
theorem weighted_rank_gap_lower {Ω : Type*} (t : Finset Ω)
    (w : Ω → ℝ) (hw : ∀ ω ∈ t, 0 ≤ w ω)
    (q Z : Ω → ℕ) (d : ℕ)
    (hZq : ∀ ω ∈ t, Z ω ≤ q ω) (hqd : ∀ ω ∈ t, q ω ≤ d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ ω ∈ t, w ω * ((q ω : ℝ) - (Z ω : ℝ))) * (1 - s) * s ^ (d - 1) ≤
      (∑ ω ∈ t, w ω * s ^ (d - q ω)) - ∑ ω ∈ t, w ω * s ^ (d - Z ω) := by
  have h := weighted_power_gap_lower t w hw (fun ω => d - q ω)
    (fun ω => d - Z ω) d
    (fun ω hω => Nat.sub_le_sub_left (hZq ω hω) d)
    (fun ω _ => Nat.sub_le d (Z ω)) s hs0 hs1
  have hsum : (∑ ω ∈ t, w ω * ((↑(d - Z ω) : ℝ) - ↑(d - q ω))) =
      ∑ ω ∈ t, w ω * ((q ω : ℝ) - (Z ω : ℝ)) := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [Nat.cast_sub (le_trans (hZq ω hω) (hqd ω hω)), Nat.cast_sub (hqd ω hω)]
    ring
  rw [hsum] at h
  exact h

/-- Nonnegative coefficients allow us to keep all singleton terms of the forest
expansion. This is the second inequality in the proof of Lemma 3.1. -/
theorem powerset_singleton_lower {E : Type*} [DecidableEq E]
    (T : Finset E) (gap : Finset E → ℝ)
    (hgap : ∀ F ∈ T.powerset, 0 ≤ gap F)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * s ^ (T.card - 1) * (∑ e ∈ T, gap {e}) ≤
      ∑ F ∈ T.powerset, s ^ (T.card - F.card) * (1 - s) ^ F.card * gap F := by
  classical
  let singles := T.image (fun e => ({e} : Finset E))
  have hsub : singles ⊆ T.powerset := by
    intro F hF
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hF
    simpa using he
  have hsum : (∑ F ∈ singles, s ^ (T.card - F.card) * (1 - s) ^ F.card * gap F) =
      (1 - s) * s ^ (T.card - 1) * (∑ e ∈ T, gap {e}) := by
    change (∑ F ∈ T.image (fun e => ({e} : Finset E)),
      s ^ (T.card - F.card) * (1 - s) ^ F.card * gap F) = _
    rw [Finset.sum_image]
    · simp only [Finset.card_singleton, pow_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    · intro a ha b hb hab
      simpa only [Finset.singleton_inj] using hab
  rw [← hsum]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro F hF hFs
  exact mul_nonneg (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (by linarith) _))
    (hgap F hF)

/-- The binomial polynomial is exactly the powerset expansion with baseline
forest probabilities `(1-p)^|F|`. -/
theorem powerset_binomial_baseline {E : Type*} [DecidableEq E]
    (T : Finset E) (p s : ℝ) :
    (∑ F ∈ T.powerset,
      s ^ (T.card - F.card) * (1 - s) ^ F.card * (1 - p) ^ F.card) =
      (1 - p + p * s) ^ T.card := by
  calc
    _ = ∑ F ∈ T.powerset, ((1 - s) * (1 - p)) ^ F.card * s ^ (T.card - F.card) := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [mul_pow]
      ring
    _ = (((1 - s) * (1 - p)) + s) ^ T.card :=
      Finset.sum_pow_mul_eq_add_pow _ _ T
    _ = _ := by congr 1; ring

/-- The powerset expansion dominates the binomial polynomial with a quantitative
singleton surplus. This statement uses every forest moment lower bound. -/
theorem forest_polynomial_surplus {E : Type*} [DecidableEq E]
    (T : Finset E) (P : Finset E → ℝ) (p s : ℝ)
    (hP : ∀ F ∈ T.powerset, (1 - p) ^ F.card ≤ P F)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * s ^ (T.card - 1) * (∑ e ∈ T, (P {e} - (1 - p))) ≤
      (∑ F ∈ T.powerset, s ^ (T.card - F.card) * (1 - s) ^ F.card * P F) -
        (1 - p + p * s) ^ T.card := by
  have h := powerset_singleton_lower T (fun F => P F - (1 - p) ^ F.card)
    (fun F hF => sub_nonneg.mpr (hP F hF)) s hs0 hs1
  simp only [Finset.card_singleton, pow_one] at h
  have heq : (∑ F ∈ T.powerset,
      s ^ (T.card - F.card) * (1 - s) ^ F.card * (P F - (1 - p) ^ F.card)) =
      (∑ F ∈ T.powerset, s ^ (T.card - F.card) * (1 - s) ^ F.card * P F) -
        (1 - p + p * s) ^ T.card := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, powerset_binomial_baseline]
  rw [heq] at h
  exact h

/-- Deterministic forest-subset expansion of a tree's nonzero-edge generating function. -/
theorem selected_set_power_expansion {E : Type*} [DecidableEq E]
    (T A : Finset E) (s : ℝ) :
    s ^ (T.card - (T ∩ A).card) =
      ∑ F ∈ T.powerset,
        s ^ (T.card - F.card) * (1 - s) ^ F.card * (if F ⊆ A then 1 else 0) := by
  classical
  have hprod : (∏ e ∈ T, ((1 - s) * (if e ∈ A then 1 else 0) + s)) =
      s ^ (T.card - (T ∩ A).card) := by
    calc
      _ = ∏ e ∈ T, if e ∈ A then 1 else s := by
        apply Finset.prod_congr rfl
        intro e he
        by_cases h : e ∈ A <;> simp [h]
      _ = _ := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
        rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.inter_comm]
  rw [← hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro F hF
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole,
    Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hF)]
  change (1 - s) ^ F.card * (if F ⊆ A then 1 else 0) * s ^ (T.card - F.card) = _
  ring

/-- A finite nonnegative measure of an event prescribing every edge of `F`. -/
def forestMoment {Ω E : Type*} [DecidableEq E]
    (t : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset E) (F : Finset E) : ℝ :=
  ∑ ω ∈ t, w ω * (if F ⊆ A ω then 1 else 0)

/-- Finite averaging commutes with the exact forest expansion. -/
theorem expected_selected_set_power_expansion {Ω E : Type*} [DecidableEq E]
    (t : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset E) (T : Finset E) (s : ℝ) :
    (∑ ω ∈ t, w ω * s ^ (T.card - (T ∩ A ω).card)) =
      ∑ F ∈ T.powerset,
        s ^ (T.card - F.card) * (1 - s) ^ F.card * forestMoment t w A F := by
  simp_rw [selected_set_power_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F hF
  rw [forestMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

/-- The sum of singleton forest moments is the mean number of selected tree edges. -/
theorem singleton_moments_eq_expected_count {Ω E : Type*} [DecidableEq E]
    (t : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset E) (T : Finset E) :
    (∑ e ∈ T, forestMoment t w A {e}) =
      ∑ ω ∈ t, w ω * ((T ∩ A ω).card : ℝ) := by
  simp only [forestMoment, Finset.singleton_subset_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- The full finite-probability content of Lemma 3.1, stated independently of graph theory.

`T` plays the role of a fixed spanning tree. To apply this theorem to the paper,
one still must establish that its selected-edge count is bounded by the graph
rank `q`, and that the forest probability hypotheses hold. No generating-function
comparison is assumed in this statement. Probability normalization is unnecessary:
the empty-set instance of `hforest` already supplies the needed mass lower bound. -/
theorem finite_forest_rank_surplus {Ω E : Type*} [DecidableEq E]
    (t : Finset Ω) (w : Ω → ℝ) (hw : ∀ ω ∈ t, 0 ≤ w ω)
    (A : Ω → Finset E) (T : Finset E) (q : Ω → ℕ)
    (hZq : ∀ ω ∈ t, (T ∩ A ω).card ≤ q ω)
    (hqd : ∀ ω ∈ t, q ω ≤ T.card)
    (p s : ℝ)
    (hforest : ∀ F ∈ T.powerset, (1 - p) ^ F.card ≤ forestMoment t w A F)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (∑ ω ∈ t, w ω * (q ω : ℝ)) - (1 - p) * T.card ∧
    ((∑ ω ∈ t, w ω * (q ω : ℝ)) - (1 - p) * T.card) * (1 - s) *
        s ^ (T.card - 1) ≤
      (∑ ω ∈ t, w ω * s ^ (T.card - q ω)) - (1 - p + p * s) ^ T.card := by
  have hcount : (1 - p) * (T.card : ℝ) ≤
      ∑ ω ∈ t, w ω * ((T ∩ A ω).card : ℝ) := by
    rw [← singleton_moments_eq_expected_count]
    calc
      _ = ∑ e ∈ T, (1 - p) := by simp [mul_comm]; ring
      _ ≤ ∑ e ∈ T, forestMoment t w A {e} := by
        apply Finset.sum_le_sum
        intro e he
        simpa using hforest {e} (by simpa using he)
  have hmean : (∑ ω ∈ t, w ω * ((T ∩ A ω).card : ℝ)) ≤
      ∑ ω ∈ t, w ω * (q ω : ℝ) := by
    apply Finset.sum_le_sum
    intro ω hω
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hZq ω hω)) (hw ω hω)
  constructor
  · linarith
  · have hrank := weighted_rank_gap_lower t w hw q (fun ω => (T ∩ A ω).card)
      T.card hZq hqd s hs0 hs1
    have htree := forest_polynomial_surplus T (forestMoment t w A) p s hforest hs0 hs1
    rw [← expected_selected_set_power_expansion] at htree
    have hgapsum : (∑ ω ∈ t, w ω * ((q ω : ℝ) - ((T ∩ A ω).card : ℝ))) =
        (∑ ω ∈ t, w ω * (q ω : ℝ)) - ∑ ω ∈ t, w ω * ((T ∩ A ω).card : ℝ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
    rw [hgapsum] at hrank
    have hsingles : (∑ e ∈ T, (forestMoment t w A {e} - (1 - p))) =
        (∑ ω ∈ t, w ω * ((T ∩ A ω).card : ℝ)) - (1 - p) * T.card := by
      rw [Finset.sum_sub_distrib, singleton_moments_eq_expected_count]
      simp [mul_comm]
      ring
    rw [hsingles] at htree
    nlinarith

/-- The algebraic error transfer in Proposition 3.3.
`BX`, `BY` are envelope expectations and `bX`, `bY` are range expectations.
The envelope comparison is an input here; this theorem does not assert its
integral representation or its applicability to graph ranks. -/
theorem envelope_error_transfer
    (BX BY bX bY aX ε Δ J : ℝ)
    (hX : BX - bX = aX) (hY : BY - bY = ε)
    (henvelope : BX - BY ≤ -Δ * J) :
    bX - bY ≤ ε - Δ * J - aX := by
  linarith

/-- A nonnegative envelope error and a strictly smaller parity error give strictness. -/
theorem strict_comparison_from_surplus
    (bX bY aX ε Δ J c : ℝ)
    (hcomparison : bX - bY ≤ ε - Δ * J - aX)
    (haX : 0 ≤ aX) (hJ : 0 ≤ J) (hΔ : c ≤ Δ) (hε : ε < c * J) :
    bX < bY := by
  have hprod : c * J ≤ Δ * J := mul_le_mul_of_nonneg_right hΔ hJ
  linarith

end GIRW.FiniteComparison
