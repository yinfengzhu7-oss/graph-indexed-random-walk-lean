import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical components of the graph-indexed random walk manuscript

These statements verify the algebra in (4.7)--(4.11), the numerical consequences
of (5.7)--(5.8), and the constants in Lemmas 3.4 and 5.4.

The graph-theoretic identification of `cycleRankValue` with a graphic rank, the
probability bounds, and the analytic bounds for the envelope are not asserted
here. Their required numerical consequences appear as explicit hypotheses.
-/

namespace GIRW.CycleArithmetic

open scoped BigOperators

/-- The rank formula for a subset of cycle edges, after the graph-theoretic
identification of its cardinality with `z`. This is only a numerical function. -/
noncomputable def cycleRankValue (ell z : ℝ) : ℝ :=
  z - if z = ell then 1 else 0

/-- The multiplied form of equation (4.7). Oddness of the actual zero-edge count
is used outside this lemma to ensure `1 ≤ z`. -/
theorem odd_cycle_rank_scaled (ell z : ℝ) (hz : 1 ≤ z) :
    (ell - 2) * z + 1 ≤ (ell - 1) * cycleRankValue ell z := by
  by_cases h : z = ell
  · subst z
    simp only [cycleRankValue, ↓reduceIte]
    nlinarith
  · simp only [cycleRankValue, h, ↓reduceIte, sub_zero]
    nlinarith

/-- Equation (4.7), once the rank formula and the positive zero-edge count hold. -/
theorem odd_cycle_rank (ell z : ℝ) (hell : 3 ≤ ell) (hz : 1 ≤ z) :
    ((ell - 2) * z + 1) / (ell - 1) ≤ cycleRankValue ell z := by
  apply (div_le_iff₀ (by linarith : 0 < ell - 1)).2
  nlinarith [odd_cycle_rank_scaled ell z hz]

/-- Equation (4.10), in multiplied form. For an even integer count, the condition
`z = 0 ∨ 2 ≤ z` follows from evenness and nonnegativity. -/
theorem even_cycle_rank_scaled (ell z : ℝ) (hell : 4 ≤ ell)
    (hz : z = 0 ∨ 2 ≤ z) :
    (ell - 4) * z + 2 + (if z = ell then 1 else 0) -
      2 * (if z = 0 then 1 else 0) ≤
        (ell - 3) * cycleRankValue ell z := by
  by_cases hfull : z = ell
  · subst z
    have hnz : ell ≠ 0 := by linarith
    simp only [cycleRankValue, hnz, ↓reduceIte]
    nlinarith
  · by_cases hzero : z = 0
    · subst z
      have hne : (0 : ℝ) ≠ ell := by linarith
      simp [cycleRankValue, hne]
    · have hz2 : 2 ≤ z := hz.resolve_left hzero
      simp only [cycleRankValue, hfull, hzero, ↓reduceIte, sub_zero]
      nlinarith

/-- The division form of equation (4.10). -/
theorem even_cycle_rank (ell z : ℝ) (hell : 4 ≤ ell)
    (hz : z = 0 ∨ 2 ≤ z) :
    ((ell - 4) * z + 2 + (if z = ell then 1 else 0) -
      2 * (if z = 0 then 1 else 0)) / (ell - 3) ≤
        cycleRankValue ell z := by
  apply (div_le_iff₀ (by linarith : 0 < ell - 3)).2
  nlinarith [even_cycle_rank_scaled ell z hell hz]

/-- The binomial coefficient bound used in (4.9). In fact every entry in a
positive row of Pascal's triangle is at most half the row sum. -/
theorem normalized_binomial_le_half (n k : ℕ) :
    ((n + 1).choose k : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
  have h : ((n + 1).choose k : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_succ_le_two_pow n k
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n + 1))).2
  rw [pow_succ]
  linarith

/-- Increasing the denominator to a product of zero-edge weights preserves
the binomial half bound. The product lower bound is an explicit hypothesis. -/
theorem weighted_binomial_le_half (n k : ℕ) (weight : ℝ)
    (hweight : (2 : ℝ) ^ (n + 1) ≤ weight) :
    ((n + 1).choose k : ℝ) / weight ≤ 1 / 2 := by
  have hbase : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hw : 0 < weight := lt_of_lt_of_le hbase hweight
  calc
    ((n + 1).choose k : ℝ) / weight ≤
        ((n + 1).choose k : ℝ) / (2 : ℝ) ^ (n + 1) := by
      apply (div_le_div_iff₀ hw hbase).2
      exact mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg _)
    _ ≤ 1 / 2 := normalized_binomial_le_half n k

/-- Algebra from the expected version of (4.7) to (4.8). `eq` and `ez` stand for
the two expectations; the passage to expectations is an explicit hypothesis. -/
theorem odd_cycle_mean_surplus (ell eq ez : ℝ) (hell : 3 ≤ ell)
    (hz : ell / 2 ≤ ez)
    (hrank : (ell - 2) * ez + 1 ≤ (ell - 1) * eq) :
    (ell - 1) / 2 + 1 / (2 * (ell - 1)) ≤ eq := by
  have hl : 0 < ell - 1 := by linarith
  have hprod : (ell - 2) * (ell / 2) ≤ (ell - 2) * ez :=
    mul_le_mul_of_nonneg_left hz (by linarith)
  apply (le_of_mul_le_mul_left ?_ hl)
  have hid : (ell - 1) * ((ell - 1) / 2 + 1 / (2 * (ell - 1))) =
      (ell - 2) * (ell / 2) + 1 := by
    field_simp [ne_of_gt hl]
    ring
  rw [hid]
  linarith

/-- Algebra from (4.9) and the expected version of (4.10) to (4.11). -/
theorem even_cycle_mean_surplus (ell eq ez pfull pempty : ℝ)
    (hell : 4 ≤ ell) (hz : ell / 2 ≤ ez)
    (hprob : 2 * pempty ≤ pfull)
    (hrank : (ell - 4) * ez + 2 + pfull - 2 * pempty ≤ (ell - 3) * eq) :
    (ell - 1) / 2 + 1 / (2 * (ell - 3)) ≤ eq := by
  have hl : 0 < ell - 3 := by linarith
  have hprod : (ell - 4) * (ell / 2) ≤ (ell - 4) * ez :=
    mul_le_mul_of_nonneg_left hz (by linarith)
  apply (le_of_mul_le_mul_left ?_ hl)
  have hid : (ell - 3) * ((ell - 1) / 2 + 1 / (2 * (ell - 3))) =
      (ell - 4) * (ell / 2) + 2 := by
    field_simp [ne_of_gt hl]
    ring
  rw [hid]
  linarith

/-- Taking a finite, nonnegative, normalized weighted mean preserves the
pointwise linear rank estimate. This supplies the expectation step without a
measure-theoretic assumption. -/
theorem weighted_rank_bound {ι : Type*} [Fintype ι]
    (w z q : ι → ℝ) (a b c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hpoint : ∀ i, a * z i + b ≤ c * q i) :
    a * (∑ i, w i * z i) + b ≤ c * (∑ i, w i * q i) := by
  calc
    a * (∑ i, w i * z i) + b = ∑ i, w i * (a * z i + b) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, w i * (c * q i) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
    _ = c * (∑ i, w i * q i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A finite weighted version of equation (4.8), including the passage from
the pointwise inequality to its mean. -/
theorem odd_cycle_weighted_surplus {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (ell : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hell : 3 ≤ ell) (hz : ∀ i, 1 ≤ z i)
    (hmean : ell / 2 ≤ ∑ i, w i * z i) :
    (ell - 1) / 2 + 1 / (2 * (ell - 1)) ≤
      ∑ i, w i * cycleRankValue ell (z i) := by
  apply odd_cycle_mean_surplus ell _ _ hell hmean
  exact weighted_rank_bound w z (fun i => cycleRankValue ell (z i))
    (ell - 2) 1 (ell - 1) hw hw1 (fun i => odd_cycle_rank_scaled ell (z i) (hz i))

/-- A finite weighted version of equation (4.11), with its empty/full event
comparison explicitly expressed as finite sums. -/
theorem even_cycle_weighted_surplus {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (ell : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hell : 4 ≤ ell)
    (hz : ∀ i, z i = 0 ∨ 2 ≤ z i)
    (hmean : ell / 2 ≤ ∑ i, w i * z i)
    (hprob : 2 * (∑ i, w i * (if z i = 0 then 1 else 0)) ≤
      ∑ i, w i * (if z i = ell then 1 else 0)) :
    (ell - 1) / 2 + 1 / (2 * (ell - 3)) ≤
      ∑ i, w i * cycleRankValue ell (z i) := by
  apply even_cycle_mean_surplus ell _ _ _ _ hell hmean hprob
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left
      (even_cycle_rank_scaled ell (z i) hell (hz i)) (hw i))
  have hleft : (∑ i, w i * ((ell - 4) * z i + 2 +
      (if z i = ell then 1 else 0) - 2 * (if z i = 0 then 1 else 0))) =
      (ell - 4) * (∑ i, w i * z i) + 2 +
        (∑ i, w i * (if z i = ell then 1 else 0)) -
          2 * (∑ i, w i * (if z i = 0 then 1 else 0)) := by
    have hlinear : (∑ i, w i * ((ell - 4) * z i)) =
        (ell - 4) * (∑ i, w i * z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hconst : (∑ i, w i * 2) = 2 := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have hevent : (∑ i, w i * (2 * (if z i = 0 then 1 else 0))) =
        2 * (∑ i, w i * (if z i = 0 then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hlinear, hconst, hevent]
  have hright : (∑ i, w i * ((ell - 3) * cycleRankValue ell (z i))) =
      (ell - 3) * ∑ i, w i * cycleRankValue ell (z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright] at hsum
  exact hsum

/-- The final algebra in Proposition 4.3: adding the fixed forest transfers a
cycle surplus to the whole graph. `k` is `ell - 1` or `ell - 3`. -/
theorem transfer_cycle_surplus (d ell k eq eqCycle : ℝ)
    (hk : 0 < k) (hkd : k ≤ d)
    (hcycle : (ell - 1) / 2 + 1 / (2 * k) ≤ eqCycle)
    (hforest : eqCycle + (d - (ell - 1)) / 2 ≤ eq) :
    1 / (2 * d) ≤ eq - d / 2 := by
  have hd : 0 < d := lt_of_lt_of_le hk hkd
  have hden : 1 / (2 * d) ≤ 1 / (2 * k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  linarith

/-- The bipartite counting calculation in (5.7). Here `x = 2^d`, `m` is the
standard-function count and `i` the partial-zero-set count. -/
theorem bipartite_partial_probability (x m i : ℝ) (hx : 8 ≤ x)
    (hm0 : 0 ≤ m) (hm : m ≤ x) (hi : 2 * x - 4 ≤ i) :
    (4 : ℝ) / 7 ≤ i / (i + m + 1) := by
  have hden : 0 < i + m + 1 := by linarith
  apply (div_le_div_iff₀ (by norm_num) hden).2
  nlinarith

/-- The nonbipartite counting calculation in (5.7), where the only excluded
height function is the constant one. -/
theorem nonbipartite_partial_probability (n : ℝ) (hn : 7 ≤ n) :
    (6 : ℝ) / 7 ≤ 1 - 1 / n := by
  have hden : 0 < n := by linarith
  have h : 1 / n ≤ (1 : ℝ) / 7 := by
    apply (div_le_div_iff₀ hden (by norm_num)).2
    nlinarith
  linarith

/-- At least one of the chosen trees has a rank deficit of at least one. This is
the averaging arithmetic in (5.8); existence of that tree is a hypothesis. -/
theorem tree_deficit_sum {ι : Type*} [Fintype ι] (q : ℝ) (z : ι → ℝ)
    (hz : ∀ i, z i ≤ q) (j : ι) (hj : z j + 1 ≤ q) :
    1 ≤ ∑ i, (q - z i) := by
  calc
    1 ≤ q - z j := by linarith
    _ ≤ ∑ i, (q - z i) :=
      Finset.single_le_sum (fun i _ => sub_nonneg.mpr (hz i)) (Finset.mem_univ j)

/-- The normalized finite-average version of (5.8). The index count is `2d`
in the paper; the numerical statement works for every positive count. -/
theorem tree_deficit_average {ι : Type*} [Fintype ι] (q : ℝ) (z : ι → ℝ)
    (hc : 0 < (Fintype.card ι : ℝ))
    (hz : ∀ i, z i ≤ q) (j : ι) (hj : z j + 1 ≤ q) :
    1 / (Fintype.card ι : ℝ) ≤ q - (∑ i, z i) / (Fintype.card ι : ℝ) := by
  have h : 1 ≤ (Fintype.card ι : ℝ) * q - ∑ i, z i := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] using tree_deficit_sum q z hz j hj
  apply (div_le_iff₀ hc).2
  have hid : (q - (∑ i, z i) / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) * q - ∑ i, z i := by
    field_simp [ne_of_gt hc]
  rw [hid]
  exact h

/-- Algebraic consequence of (5.7) and the expected form of (5.8). -/
theorem average_deficit_surplus (d eq treeMean prob : ℝ) (hd : 0 < d)
    (hprob : (4 : ℝ) / 7 ≤ prob) (htree : d / 3 ≤ treeMean)
    (hdeficit : prob / (2 * d) ≤ eq - treeMean) :
    2 / (7 * d) ≤ eq - d / 3 := by
  have h : ((4 : ℝ) / 7) / (2 * d) ≤ prob / (2 * d) :=
    div_le_div_of_nonneg_right hprob (by positivity)
  have hid : ((4 : ℝ) / 7) / (2 * d) = 2 / (7 * d) := by
    field_simp [ne_of_gt hd]
    ring
  rw [hid] at h
  linarith

/-- Passing a cyclic block's lower bound to a graph with more edges in a
spanning tree; nonnegative contributions of the other blocks are hypothesized. -/
theorem block_surplus (d di delta deltaBlock : ℝ) (hdi : 0 < di)
    (hle : di ≤ d) (hblock : 2 / (7 * di) ≤ deltaBlock)
    (hdelta : deltaBlock ≤ delta) :
    2 / (7 * d) ≤ delta := by
  have hd : 0 < d := lt_of_lt_of_le hdi hle
  have h : 2 / (7 * d) ≤ 2 / (7 * di) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact h.trans (hblock.trans hdelta)

/-- The rational-function simplification in (3.13), after applying the gamma
recurrence. This lemma does not assert any gamma-function identity. -/
theorem gamma_ratio_algebra (d : ℝ) (hd : 0 < d) :
    ((d + 1) * (d - 1 / 2) * (d + 3 / 2)) / (d * (d + 1) ^ 2) =
      1 - 3 / (4 * d * (d + 1)) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hd1 : d + 1 ≠ 0 := by linarith
  field_simp [hd0, hd1]
  ring

/-- The ratio in (3.13) is strictly below one. -/
theorem gamma_ratio_lt_one (d : ℝ) (hd : 0 < d) :
    1 - 3 / (4 * d * (d + 1)) < 1 := by
  have h : 0 < 3 / (4 * d * (d + 1)) := by positivity
  linarith

/-- Positive values satisfying the stated ratio are strictly decreasing. -/
theorem gamma_sequence_step (d t tnext : ℝ) (hd : 0 < d) (ht : 0 < t)
    (hrec : tnext / t = 1 - 3 / (4 * d * (d + 1))) :
    tnext < t := by
  have h : tnext / t < 1 := by rw [hrec]; exact gamma_ratio_lt_one d hd
  exact (div_lt_one ht).1 h

/-- Substituting `d = 3` in the recurrence takes the manuscript's `T3` value
to its `T4` value. -/
theorem t4_from_t3 (p : ℝ) :
    (105 * p / 256) * (1 - 3 / (4 * 3 * (3 + 1))) = 1575 * p / 4096 := by
  ring

/-- The rational upper bound used to compare `T3` with `sqrt 2`. -/
theorem t3_upper_bound (p : ℝ) (hp : p < 22 / 7) :
    105 * p / 256 < 165 / 128 := by linarith

theorem t3_rational_lt_sqrt_two : (165 : ℝ) / 128 < Real.sqrt 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem sqrt_six_lt_five_halves : Real.sqrt 6 < (5 : ℝ) / 2 := by
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (6 : ℝ)
  nlinarith

/-- The strict rational comparison explicitly cited in Lemma 5.4. -/
theorem lazy_integer_constant : (259875 : ℕ) < 262144 := by norm_num

theorem lazy_rational_constant : (37125 : ℚ) / 131072 < 2 / 7 := by norm_num

/-- The large-`d` constant calculation in Lemma 5.4. The upper bound on the
parameter `p` (used for pi in the paper) is explicit. -/
theorem lazy_large_d_constant (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 22 / 7) :
    (3 * Real.sqrt 6 / 32) * (1575 * p / 4096) < 2 / 7 := by
  calc
    (3 * Real.sqrt 6 / 32) * (1575 * p / 4096) ≤
        (3 * ((5 : ℝ) / 2) / 32) * (1575 * p / 4096) := by
      apply mul_le_mul_of_nonneg_right
      · linarith [sqrt_six_lt_five_halves]
      · positivity
    _ < (3 * ((5 : ℝ) / 2) / 32) * (1575 * (22 / 7) / 4096) := by
      apply mul_lt_mul_of_pos_left
      · linarith
      · norm_num
    _ = (37125 : ℝ) / 131072 := by norm_num
    _ < 2 / 7 := by norm_num

/-- The `d = 2` expansion in Lemma 5.4, conditional only on a nonzero pi value. -/
theorem lazy_d2_identity (p : ℝ) (hp : p ≠ 0) :
    (4 / 9) * (8 / p - 5 / 2) - (8 / p - 2) / 7 =
      152 / (63 * p) - 52 / 63 := by
  field_simp [hp]
  ring

/-- The `d = 3` expansion in Lemma 5.4. -/
theorem lazy_d3_identity (p : ℝ) (hp : p ≠ 0) :
    (4 / 9) * (8 / p - 5 / 2) - 2 * (3 - 8 / p) / 21 =
      272 / (63 * p) - 88 / 63 := by
  field_simp [hp]
  ring

/-- The weak lower bound `31/10 < pi` suffices for both small cases. -/
theorem lazy_d2_negative (p : ℝ) (hp : 31 / 10 < p) :
    152 / (63 * p) - 52 / 63 < 0 := by
  have hp0 : 0 < 63 * p := by linarith
  have h : 152 / (63 * p) < (52 : ℝ) / 63 := by
    apply (div_lt_iff₀ hp0).2
    nlinarith
  linarith

theorem lazy_d3_negative (p : ℝ) (hp : 31 / 10 < p) :
    272 / (63 * p) - 88 / 63 < 0 := by
  have hp0 : 0 < 63 * p := by linarith
  have h : 272 / (63 * p) < (88 : ℝ) / 63 := by
    apply (div_lt_iff₀ hp0).2
    nlinarith
  linarith

/-- The two familiar pi bounds used by the manuscript, obtained from the
library's certified decimal bounds. -/
theorem manuscript_pi_bounds : (31 : ℝ) / 10 < Real.pi ∧ Real.pi < 22 / 7 := by
  constructor
  · linarith [Real.pi_gt_d2]
  · linarith [Real.pi_lt_d4]

/-- The explicit large-`d` constant in Lemma 5.4, with pi specialized. -/
theorem lazy_large_d_pi_constant :
    (3 * Real.sqrt 6 / 32) * (1575 * Real.pi / 4096) < 2 / 7 :=
  lazy_large_d_constant Real.pi (le_of_lt Real.pi_pos) manuscript_pi_bounds.2

theorem lazy_d2_pi_negative :
    (4 / 9) * (8 / Real.pi - 5 / 2) - (8 / Real.pi - 2) / 7 < 0 := by
  rw [lazy_d2_identity Real.pi (ne_of_gt Real.pi_pos)]
  exact lazy_d2_negative Real.pi manuscript_pi_bounds.1

theorem lazy_d3_pi_negative :
    (4 / 9) * (8 / Real.pi - 5 / 2) - 2 * (3 - 8 / Real.pi) / 21 < 0 := by
  rw [lazy_d3_identity Real.pi (ne_of_gt Real.pi_pos)]
  exact lazy_d3_negative Real.pi manuscript_pi_bounds.1

/-- The `d = 2`, `p = 1/2` comparison in Lemma 3.4 is independent of the
numerical value of pi. -/
theorem standard_d2_negative (p : ℝ) :
    2 / p - 5 / 8 < 2 / p - 1 / 2 := by linarith

/-- Final subtraction used in both strict contraction comparisons, once the
analytic estimate and graph rank surplus have been supplied. -/
theorem strict_comparison (difference epsilon delta j error threshold : ℝ)
    (hj : 0 ≤ j) (herror : 0 ≤ error) (hdelta : threshold ≤ delta)
    (hepsilon : epsilon < threshold * j)
    (hcomparison : difference ≤ epsilon - delta * j - error) :
    difference < 0 := by
  have hmul : threshold * j ≤ delta * j := mul_le_mul_of_nonneg_right hdelta hj
  linarith

end GIRW.CycleArithmetic
