import GIRW.PathEnvelope
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace GIRW.PathEnvelope

open scoped BigOperators
open Set MeasureTheory

theorem binomialMean_insert {E : Type*} [DecidableEq E] (s : Finset E) (e : E)
    (he : e ∉ s) (p : ℝ) (f : ℕ → ℝ) :
    binomialMean (insert e s) p f = (1 - p) * binomialMean s p f +
      p * binomialMean s p (fun m => f (m + 1)) := by
  unfold binomialMean mean binomialWeight
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro F hF
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hF)
    rw [Finset.card_insert_of_notMem he,
      show s.card + 1 - F.card = (s.card - F.card) + 1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro F hF
    have hef : e ∉ F := fun h => he (Finset.mem_powerset.mp hF h)
    simp only [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem hef]
    rw [Nat.add_sub_add_right, pow_succ]
    ring

noncomputable def smooth (n : ℕ) : ℝ := binomialMean (Finset.range n) (1 / 2) b

theorem smooth_zero : smooth 0 = 0 := by
  simp [smooth, binomialMean, mean, binomialWeight, b_zero]

theorem smooth_step_expectation (n : ℕ) :
    smooth (n + 1) - smooth n =
      (1 / 2) * binomialMean (Finset.range n) (1 / 2) increment := by
  rw [smooth, Finset.range_add_one, binomialMean_insert _ _ (by simp)]
  simp_rw [b_succ]
  simp only [binomialMean, mean_add]
  change (1 - 1 / 2) * smooth n + (1 / 2) *
    (smooth n + binomialMean (Finset.range n) (1 / 2) increment) - smooth n = _
  unfold binomialMean
  ring

theorem increment_integral (m : ℕ) :
    increment m = (1 / Real.pi) * halfIntegral
      (fun x => (1 + x) * x ^ m + (1 - x) * (-x) ^ m) := by
  by_cases hm : m % 2 = 0
  · have he : Even m := Nat.even_iff.mpr hm
    rw [increment_moment_even hm]
    have hker : halfIntegral (fun x => (1 + x) * x ^ m + (1 - x) * (-x) ^ m) =
        2 * moment m := by
      change _ = 2 * halfIntegral (fun x => x ^ m)
      rw [← halfIntegral_const_mul]
      apply halfIntegral_congr
      intro x hx
      rw [he.neg_pow]
      ring
    rw [hker]
    ring
  · have hm1 : m % 2 = 1 := by omega
    have ho : Odd m := Nat.odd_iff.mpr hm1
    rw [increment_moment_odd hm1]
    have hker : halfIntegral (fun x => (1 + x) * x ^ m + (1 - x) * (-x) ^ m) =
        2 * moment (m + 1) := by
      change _ = 2 * halfIntegral (fun x => x ^ (m + 1))
      rw [← halfIntegral_const_mul]
      apply halfIntegral_congr
      intro x hx
      rw [ho.neg_pow, pow_succ]
      ring
    rw [hker]
    ring

theorem moment_half_angle (n : ℕ) :
    halfIntegral (fun x => ((1 + x) / 2) ^ n + ((1 - x) / 2) ^ n) =
      2 * moment (2 * n) := by
  have hpoint (θ : ℝ) : ((1 + Real.cos θ) / 2) ^ n + ((1 - Real.cos θ) / 2) ^ n =
      Real.cos (θ / 2) ^ (2 * n) + Real.sin (θ / 2) ^ (2 * n) := by
    have hc := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    have he : (1 + Real.cos θ) / 2 = Real.cos (θ / 2) ^ 2 := by linarith
    have ho : (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by linarith
    rw [he, ho, pow_mul, pow_mul]
  have hsin : (∫ θ in (0 : ℝ)..Real.pi / 4, Real.sin θ ^ (2 * n)) =
      ∫ θ in Real.pi / 4..Real.pi / 2, Real.cos θ ^ (2 * n) := by
    have h := intervalIntegral.integral_comp_sub_mul
      (a := (0 : ℝ)) (b := Real.pi / 4) (c := 1)
      (fun θ => Real.cos θ ^ (2 * n)) (by norm_num) (Real.pi / 2)
    simpa only [one_mul, Real.cos_pi_div_two_sub, inv_one, one_smul,
      mul_zero, sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] using h
  have hsum : (∫ θ in (0 : ℝ)..Real.pi / 4,
      Real.cos θ ^ (2 * n) + Real.sin θ ^ (2 * n)) = moment (2 * n) := by
    have hc : Continuous (fun θ : ℝ => Real.cos θ ^ (2 * n)) := by fun_prop
    have hs : Continuous (fun θ : ℝ => Real.sin θ ^ (2 * n)) := by fun_prop
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hs.intervalIntegrable _ _), hsin,
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rfl
  unfold halfIntegral
  simp_rw [hpoint]
  have hdiv := intervalIntegral.integral_comp_div
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := 2)
    (fun θ => Real.cos θ ^ (2 * n) + Real.sin θ ^ (2 * n)) (by norm_num)
  simpa only [zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    smul_eq_mul, hsum] using hdiv

theorem binomialMean_increment {E : Type*} (s : Finset E) :
    binomialMean s (1 / 2) increment = 2 *
      ((Nat.centralBinom (s.card + 1) : ℝ) / 4 ^ (s.card + 1)) := by
  unfold binomialMean
  simp_rw [increment_integral]
  rw [mean_const_mul, mean_halfIntegral _ _ _ (fun F _ => by
    exact (((continuous_const.add continuous_id).mul (continuous_id.pow F.card)).add
      ((continuous_const.sub continuous_id).mul (continuous_id.neg.pow F.card))).continuousOn)]
  have hker : halfIntegral (fun x => mean s.powerset (binomialWeight s (1 / 2))
      (fun F => (1 + x) * x ^ F.card + (1 - x) * (-x) ^ F.card)) =
      2 * halfIntegral (fun x => ((1 + x) / 2) ^ (s.card + 1) +
        ((1 - x) / 2) ^ (s.card + 1)) := by
    rw [← halfIntegral_const_mul]
    apply halfIntegral_congr
    intro x hx
    rw [mean_add, mean_const_mul, mean_const_mul]
    change (1 + x) * binomialMean s (1 / 2) (fun m => x ^ m) +
      (1 - x) * binomialMean s (1 / 2) (fun m => (-x) ^ m) = _
    rw [binomial_pgf, binomial_pgf, pow_succ, pow_succ]
    have he : 1 - (1 / 2 : ℝ) + (1 / 2) * x = (1 + x) / 2 := by ring
    have ho : 1 - (1 / 2 : ℝ) + (1 / 2) * (-x) = (1 - x) / 2 := by ring
    rw [he, ho]
    ring
  rw [hker, moment_half_angle, moment_even]
  field_simp

theorem smooth_succ (n : ℕ) :
    smooth (n + 1) = smooth n + (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) := by
  have h := smooth_step_expectation n
  rw [binomialMean_increment, Finset.card_range] at h
  linarith

theorem smooth_discrete_concave (n : ℕ) :
    smooth (n + 2) - smooth (n + 1) ≤ smooth (n + 1) - smooth n := by
  simp only [smooth_succ, add_sub_cancel_left]
  exact central_ratio_antitone (by omega)

theorem binomialMean_eq_range {E : Type*} (s : Finset E) (p : ℝ) (f : ℕ → ℝ) :
    binomialMean s p f = binomialMean (Finset.range s.card) p f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [binomialMean, mean, binomialWeight]
  | @insert e s he ih =>
    rw [binomialMean_insert s e he, Finset.card_insert_of_notMem he, Finset.range_add_one,
      binomialMean_insert _ _ (by simp), ih f, ih (fun m => f (m + 1))]

theorem binomialMean_b_eq_smooth {E : Type*} (s : Finset E) :
    binomialMean s (1 / 2) b = smooth s.card := binomialMean_eq_range s (1 / 2) b

theorem smooth_add (n k : ℕ) :
    smooth (n + k) = smooth n + ∑ i ∈ Finset.range k,
      (Nat.centralBinom (n + i + 1) : ℝ) / 4 ^ (n + i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, smooth_succ, ih, Finset.sum_range_succ]
    ring

theorem smooth_balanced_ordered (a b : ℕ) (hab : a ≤ b) :
    smooth a + smooth b ≤ smooth ((a + b) / 2) + smooth ((a + b + 1) / 2) := by
  let j := (a + b + 1) / 2
  let k := (a + b) / 2 - a
  have ham : a ≤ (a + b) / 2 := by omega
  have haj : a ≤ j := by dsimp [j]; omega
  have hmid : (a + b) / 2 = a + k := by dsimp [k]; omega
  have hb : b = j + k := by dsimp [j, k]; omega
  have hsum : (∑ i ∈ Finset.range k,
      (Nat.centralBinom (j + i + 1) : ℝ) / 4 ^ (j + i + 1)) ≤
      ∑ i ∈ Finset.range k, (Nat.centralBinom (a + i + 1) : ℝ) / 4 ^ (a + i + 1) := by
    exact Finset.sum_le_sum (fun i _ => central_ratio_antitone (by omega))
  calc
    smooth a + smooth b = smooth a + (smooth j + ∑ i ∈ Finset.range k,
        (Nat.centralBinom (j + i + 1) : ℝ) / 4 ^ (j + i + 1)) := by rw [hb, smooth_add]
    _ ≤ smooth a + (smooth j + ∑ i ∈ Finset.range k,
        (Nat.centralBinom (a + i + 1) : ℝ) / 4 ^ (a + i + 1)) := by linarith
    _ = smooth (a + k) + smooth j := by rw [smooth_add]; ring
    _ = _ := by rw [← hmid]

/-- Binomial smoothing preserves the balancing inequality (4.14). -/
theorem smooth_balanced (a b : ℕ) :
    smooth a + smooth b ≤ smooth ((a + b) / 2) + smooth ((a + b + 1) / 2) := by
  rcases le_total a b with hab | hba
  · exact smooth_balanced_ordered a b hab
  · simpa only [Nat.add_comm b a, add_comm (smooth b) (smooth a)] using smooth_balanced_ordered b a hba

theorem increment_pair (n : ℕ) :
    increment (2 * n + 1) = (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) ∧
    increment (2 * n + 2) = (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) := by
  unfold increment
  rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    show (2 * n + 2 + 1) / 2 = n + 1 by omega]
  exact ⟨rfl, rfl⟩

theorem b_odd_smooth (n : ℕ) : b (2 * n + 1) = 1 + 2 * smooth n := by
  induction n with
  | zero => norm_num [smooth_zero, b, increment]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 by omega,
      b_succ ((2 * n + 1) + 1), b_succ (2 * n + 1), ih, smooth_succ,
      show (2 * n + 1) + 1 = 2 * n + 2 by omega, (increment_pair n).1, (increment_pair n).2]
    ring

theorem b_even_smooth (n : ℕ) : b (2 * n + 2) = 1 + smooth n + smooth (n + 1) := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, b_succ, b_odd_smooth,
    smooth_succ, (increment_pair n).1]
  ring

/-- The exact balanced identity (4.15), proved from the actual binomial law. -/
theorem balanced_path_identity (n : ℕ) :
    b (n + 1) = 1 + smooth (n / 2) + smooth ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := he
    have hn : n = 2 * j := by omega
    rw [hn]
    rw [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, b_odd_smooth]
    ring
  · obtain ⟨j, hj⟩ := ho
    have hn : n = 2 * j + 1 := by omega
    rw [hn]
    rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
      show 2 * j + 1 + 1 = 2 * j + 2 by omega, b_even_smooth]

/-- The final deterministic comparison used to close the BHM induction. -/
theorem bipartition_balancing (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 + smooth (a - 1) + smooth (b - 1) ≤ PathEnvelope.b (a + b - 1) := by
  rw [show a + b - 1 = ((a - 1) + (b - 1)) + 1 by omega, balanced_path_identity]
  linarith [smooth_balanced (a - 1) (b - 1)]

end GIRW.PathEnvelope
