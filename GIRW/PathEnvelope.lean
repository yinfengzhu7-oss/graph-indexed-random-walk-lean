import GIRW.FiniteComparison
import GIRW.CycleArithmetic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Central

/-!
# Positive path envelope on a compact interval

We use the substitution `s = cos θ` from the manuscript.  This removes the
endpoint singularity from every individual expression: the kernels below are
continuous on `[0,1]`.  The identification with the range of an actual random
walk is a separate combinatorial obligation, not an assumption hidden here.
-/

namespace GIRW.PathEnvelope

open scoped BigOperators
open Set MeasureTheory

noncomputable def moment (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ ^ n

theorem moment_zero : moment 0 = Real.pi / 2 := by
  simp [moment]

theorem moment_one : moment 1 = 1 := by
  simp [moment, integral_cos]

theorem moment_step (n : ℕ) :
    moment (n + 2) = ((n : ℝ) + 1) / (n + 2) * moment n := by
  simp [moment, integral_cos_pow]

theorem moment_even (r : ℕ) :
    moment (2 * r) = Real.pi / 2 * (Nat.centralBinom r : ℝ) / 4 ^ r := by
  induction r with
  | zero => simp [moment_zero]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, moment_step, ih]
    have hc : ((r : ℝ) + 1) * (Nat.centralBinom (r + 1) : ℝ) =
        2 * (2 * r + 1) * (Nat.centralBinom r : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ r
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp
    nlinarith [hc]

/-- The analytic increment sequence of (3.3), paired in consecutive indices. -/
noncomputable def increment (m : ℕ) : ℝ :=
  (Nat.centralBinom ((m + 1) / 2) : ℝ) / 4 ^ ((m + 1) / 2)

noncomputable def b (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, increment k

theorem b_zero : b 0 = 0 := by simp [b]

theorem b_succ (m : ℕ) : b (m + 1) = b m + increment m := by
  simp [b, Finset.sum_range_succ]

theorem increment_pos (m : ℕ) : 0 < increment m := by
  unfold increment
  exact div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos _)) (by positivity)

theorem b_strictMono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [b_succ]
  linarith [increment_pos m]

theorem central_ratio_step (r : ℕ) :
    (Nat.centralBinom (r + 1) : ℝ) / 4 ^ (r + 1) =
      ((2 * r + 1 : ℝ) / (2 * r + 2)) *
        ((Nat.centralBinom r : ℝ) / 4 ^ r) := by
  have hc : ((r : ℝ) + 1) * (Nat.centralBinom (r + 1) : ℝ) =
      2 * (2 * r + 1) * (Nat.centralBinom r : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ r
  have hr : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  nlinarith [hc]

theorem central_ratio_antitone :
    Antitone (fun r : ℕ => (Nat.centralBinom r : ℝ) / 4 ^ r) := by
  apply antitone_nat_of_succ_le
  intro r
  rw [central_ratio_step]
  have hfac : (2 * r + 1 : ℝ) / (2 * r + 2) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith
  exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq (one_mul _)

theorem increment_antitone : Antitone increment := by
  intro m n hmn
  exact central_ratio_antitone (Nat.div_le_div_right (by omega : m + 1 ≤ n + 1))

theorem b_discrete_concave (m : ℕ) : b (m + 2) - b (m + 1) ≤ b (m + 1) - b m := by
  simp only [b_succ, add_sub_cancel_left]
  exact increment_antitone (by omega)

theorem cos_unit_interval {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos θ ∈ Icc (0 : ℝ) 1 := by
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩,
    Real.cos_le_one θ⟩

noncomputable def halfIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi / 2, f (Real.cos θ)

theorem half_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun θ => f (Real.cos θ)) volume 0 (Real.pi / 2) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact hf.comp Real.continuous_cos.continuousOn (fun θ hθ => cos_unit_interval hθ)

theorem halfIntegral_nonneg {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) : 0 ≤ halfIntegral f := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ hθ
  exact hf _ (cos_unit_interval hθ)

theorem halfIntegral_mono {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) :
    halfIntegral f ≤ halfIntegral g := by
  apply intervalIntegral.integral_mono_on (by positivity) (half_integrable hf) (half_integrable hg)
  intro θ hθ
  exact hfg _ (cos_unit_interval hθ)

theorem halfIntegral_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    halfIntegral (fun x => f x + g x) = halfIntegral f + halfIntegral g :=
  intervalIntegral.integral_add (half_integrable hf) (half_integrable hg)

theorem halfIntegral_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    halfIntegral (fun x => f x - g x) = halfIntegral f - halfIntegral g :=
  intervalIntegral.integral_sub (half_integrable hf) (half_integrable hg)

theorem halfIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) :
    halfIntegral (fun x => c * f x) = c * halfIntegral f :=
  intervalIntegral.integral_const_mul c _

theorem halfIntegral_congr {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) : halfIntegral f = halfIntegral g := by
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  exact hfg _ (cos_unit_interval hθ)

theorem increment_moment (m : ℕ) :
    increment m = (2 / Real.pi) * moment (2 * ((m + 1) / 2)) := by
  rw [moment_even]
  unfold increment
  field_simp

theorem increment_moment_even {m : ℕ} (hm : m % 2 = 0) :
    increment m = (2 / Real.pi) * moment m := by
  rw [increment_moment]
  congr 2
  omega

theorem increment_moment_odd {m : ℕ} (hm : m % 2 = 1) :
    increment m = (2 / Real.pi) * moment (m + 1) := by
  rw [increment_moment]
  congr 2
  omega

noncomputable def errorKernel (x : ℝ) : ℝ := (1 - x) / (1 + x)

noncomputable def powerKernel (m : ℕ) (x : ℝ) : ℝ := x ^ m / (1 + x)

theorem errorKernel_continuous : ContinuousOn errorKernel (Icc 0 1) := by
  apply ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
    (continuous_const.add continuous_id).continuousOn
  intro x hx
  change 1 + x ≠ 0
  linarith [hx.1]

theorem powerKernel_continuous (m : ℕ) : ContinuousOn (powerKernel m) (Icc 0 1) := by
  apply ContinuousOn.div (continuous_id.pow m).continuousOn
    (continuous_const.add continuous_id).continuousOn
  intro x hx
  change 1 + x ≠ 0
  linarith [hx.1]

noncomputable def alpha : ℝ := (2 / Real.pi) * halfIntegral errorKernel

noncomputable def J (d : ℕ) : ℝ := (4 / Real.pi) * halfIntegral (powerKernel d)

noncomputable def B (m : ℕ) : ℝ :=
  (if m = 0 then 0 else alpha) + ∑ k ∈ Finset.range m, J (k + 1)

noncomputable def parityError (m : ℕ) : ℝ :=
  if m = 0 ∨ m % 2 = 1 then 0
  else (2 / Real.pi) * halfIntegral (fun x => x ^ m * errorKernel x)

theorem alpha_nonneg : 0 ≤ alpha := by
  apply mul_nonneg (by positivity)
  apply halfIntegral_nonneg
  intro x hx
  exact div_nonneg (by linarith [hx.2]) (by linarith [hx.1])

theorem J_nonneg (d : ℕ) : 0 ≤ J d := by
  apply mul_nonneg (by positivity)
  apply halfIntegral_nonneg
  intro x hx
  exact div_nonneg (pow_nonneg hx.1 _) (by linarith [hx.1])

theorem parityError_nonneg (m : ℕ) : 0 ≤ parityError m := by
  unfold parityError
  split_ifs
  · exact le_rfl
  · apply mul_nonneg (by positivity)
    apply halfIntegral_nonneg
    intro x hx
    exact mul_nonneg (pow_nonneg hx.1 _)
      (div_nonneg (by linarith [hx.2]) (by linarith [hx.1]))

theorem B_zero : B 0 = 0 := by simp [B]

theorem parityError_zero : parityError 0 = 0 := by simp [parityError]

theorem parityError_odd {m : ℕ} (hm : m % 2 = 1) : parityError m = 0 := by
  simp [parityError, hm]

theorem B_succ {m : ℕ} (hm : 0 < m) : B (m + 1) - B m = J (m + 1) := by
  simp [B, ne_of_gt hm, Finset.sum_range_succ]

theorem power_error_continuous (m : ℕ) :
    ContinuousOn (fun x => x ^ m * errorKernel x) (Icc 0 1) :=
  (continuous_id.pow m).continuousOn.mul errorKernel_continuous

theorem B_one : B 1 = 1 := by
  have hker : halfIntegral errorKernel + 2 * halfIntegral (powerKernel 1) =
      halfIntegral (fun _ => (1 : ℝ)) := by
    rw [← halfIntegral_const_mul, ← halfIntegral_add errorKernel_continuous
      ((powerKernel_continuous 1).const_mul 2)]
    apply halfIntegral_congr
    intro x hx
    dsimp [errorKernel, powerKernel]
    have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
    field_simp
    ring
  simp only [B, Finset.range_one, Finset.sum_singleton, zero_add, one_ne_zero,
    ↓reduceIte, alpha, J]
  have hconst : halfIntegral (fun _ => (1 : ℝ)) = Real.pi / 2 := by
    simp [halfIntegral]
  rw [hconst] at hker
  calc
    _ = (2 / Real.pi) * (halfIntegral errorKernel + 2 * halfIntegral (powerKernel 1)) := by ring
    _ = _ := by rw [hker]; field_simp

theorem increment_sub_even_error {m : ℕ} (hm : m % 2 = 0) :
    increment m - (2 / Real.pi) * halfIntegral (fun x => x ^ m * errorKernel x) =
      J (m + 1) := by
  rw [increment_moment_even hm]
  change (2 / Real.pi) * halfIntegral (fun x => x ^ m) - _ = _
  rw [← mul_sub, ← halfIntegral_sub (f := fun x => x ^ m)
    (continuous_id.pow m).continuousOn (power_error_continuous m)]
  have heq : halfIntegral (fun x => x ^ m - x ^ m * errorKernel x) =
      2 * halfIntegral (powerKernel (m + 1)) := by
    rw [← halfIntegral_const_mul]
    apply halfIntegral_congr
    intro x hx
    dsimp [errorKernel, powerKernel]
    have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
    rw [pow_succ]
    field_simp
    ring
  rw [heq, J]
  ring

theorem increment_add_odd_error {m : ℕ} (hm : m % 2 = 1) :
    increment m + (2 / Real.pi) * halfIntegral (fun x => x ^ (m + 1) * errorKernel x) =
      J (m + 1) := by
  rw [increment_moment_odd hm]
  change (2 / Real.pi) * halfIntegral (fun x => x ^ (m + 1)) + _ = _
  rw [← mul_add, ← halfIntegral_add (f := fun x => x ^ (m + 1))
    (continuous_id.pow (m + 1)).continuousOn
    (power_error_continuous (m + 1))]
  have heq : halfIntegral (fun x => x ^ (m + 1) + x ^ (m + 1) * errorKernel x) =
      2 * halfIntegral (powerKernel (m + 1)) := by
    rw [← halfIntegral_const_mul]
    apply halfIntegral_congr
    intro x hx
    dsimp [errorKernel, powerKernel]
    have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
    field_simp
    ring
  rw [heq, J]
  ring

/-- The positive-kernel envelope has exactly the positive-even error in (3.5).
The sequence `b` here is defined by the explicit central-binomial increments. -/
theorem envelope_identity (m : ℕ) : B m = b m + parityError m := by
  induction m with
  | zero => simp [B_zero, b_zero, parityError_zero]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst m
      simp [B_one, b_succ, b_zero, increment, parityError]
    have hB := B_succ (m := m) (by omega)
    rw [ih] at hB
    rw [b_succ]
    have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hcases with hm | hm
    · have hnext : (m + 1) % 2 = 1 := by omega
      have he := increment_sub_even_error hm
      simp only [parityError, hm0, hm, hnext, Nat.succ_ne_zero, Nat.reduceEqDiff,
        or_self, false_or, ↓reduceIte] at hB ⊢
      linarith
    · have hnext : (m + 1) % 2 = 0 := by omega
      have he := increment_add_odd_error hm
      simp only [parityError, hm0, hm, hnext, Nat.succ_ne_zero, Nat.reduceEqDiff,
        or_self, false_or, ↓reduceIte] at hB ⊢
      linarith

theorem b_le_envelope (m : ℕ) : b m ≤ B m := by
  rw [envelope_identity]
  linarith [parityError_nonneg m]

theorem J_pos (d : ℕ) : 0 < J d := by
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos (by positivity)
  · exact (powerKernel_continuous d).comp Real.continuous_cos.continuousOn
      (fun θ hθ => cos_unit_interval hθ)
  · intro θ hθ
    have hx := cos_unit_interval (Ioc_subset_Icc_self hθ)
    exact div_nonneg (pow_nonneg hx.1 _) (by linarith [hx.1])
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    norm_num [powerKernel]

theorem kernel_zero_integral : halfIntegral (powerKernel 0) = 1 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ : ℝ => Real.tan (θ / 2)) (powerKernel 0 (Real.cos θ)) θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hc : Real.cos (θ / 2) ≠ 0 := by
      apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    have hh := (Real.hasDerivAt_tan hc).comp θ ((hasDerivAt_id θ).div_const 2)
    have hdouble := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hdouble
    convert hh using 1 <;> try rfl
    dsimp [powerKernel]
    rw [hdouble]
    field_simp
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (half_integrable (powerKernel_continuous 0))
  change halfIntegral (powerKernel 0) = _ at hint
  simpa only [zero_div, Real.tan_zero, sub_zero,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four] using hint

theorem alpha_value : alpha = 4 / Real.pi - 1 := by
  have hi : halfIntegral errorKernel = 2 * halfIntegral (powerKernel 0) - moment 0 := by
    change halfIntegral errorKernel = 2 * halfIntegral (powerKernel 0) -
      halfIntegral (fun _ => (1 : ℝ))
    rw [← halfIntegral_const_mul, ← halfIntegral_sub
      ((powerKernel_continuous 0).const_mul 2) continuousOn_const]
    apply halfIntegral_congr
    intro x hx
    dsimp [errorKernel, powerKernel]
    have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
    field_simp
    ring
  rw [alpha, hi, kernel_zero_integral, moment_zero]
  field_simp
  ring

theorem J_add_succ (m : ℕ) : J m + J (m + 1) = (4 / Real.pi) * moment m := by
  unfold J
  rw [← mul_add, ← halfIntegral_add (powerKernel_continuous m) (powerKernel_continuous (m + 1))]
  congr 1
  change halfIntegral (fun x => powerKernel m x + powerKernel (m + 1) x) =
    halfIntegral (fun x => x ^ m)
  apply halfIntegral_congr
  intro x hx
  dsimp [powerKernel]
  have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
  rw [pow_succ]
  field_simp

theorem J_zero : J 0 = 4 / Real.pi := by rw [J, kernel_zero_integral, mul_one]

theorem J_one : J 1 = 2 - 4 / Real.pi := by
  have h := J_add_succ 0
  rw [J_zero, moment_zero] at h
  have he : (4 / Real.pi) * (Real.pi / 2) = 2 := by field_simp; norm_num
  rw [he] at h
  linarith

theorem J_two : J 2 = 8 / Real.pi - 2 := by
  have h := J_add_succ 1
  rw [J_one, moment_one] at h
  ring_nf at h ⊢
  linarith

theorem J_three : J 3 = 3 - 8 / Real.pi := by
  have h := J_add_succ 2
  have hm : moment 2 = Real.pi / 4 := by
    have h0 := moment_step 0
    rw [moment_zero] at h0
    norm_num at h0
    linarith
  rw [J_two, hm] at h
  have he : (4 / Real.pi) * (Real.pi / 4) = 1 := by field_simp
  rw [he] at h
  linarith

theorem B_two : B 2 = 8 / Real.pi - 1 := by
  have h := B_succ (m := 1) (by omega)
  rw [B_one, J_two] at h
  linarith

theorem parityError_two : parityError 2 = 8 / Real.pi - 5 / 2 := by
  have h := envelope_identity 2
  rw [B_two] at h
  have hb : b 2 = 3 / 2 := by norm_num [b, increment, Finset.sum_range_succ, Nat.centralBinom]
  rw [hb] at h
  linarith

noncomputable def geometricKernel (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, powerKernel (k + 1) x

theorem geometricKernel_continuous (m : ℕ) :
    ContinuousOn (geometricKernel m) (Icc 0 1) := by
  exact continuousOn_finsetSum _ (fun k _ => powerKernel_continuous (k + 1))

theorem geometricKernel_mul (m : ℕ) (x : ℝ) :
    geometricKernel m x * (1 - x) = x / (1 + x) * (1 - x ^ m) := by
  induction m with
  | zero => simp [geometricKernel]
  | succ m ih =>
    simp only [geometricKernel, Finset.sum_range_succ] at ih ⊢
    rw [add_mul, ih]
    dsimp [powerKernel]
    rw [pow_succ]
    ring

theorem halfIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 1)) :
    halfIntegral (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, halfIntegral (f i) := by
  exact intervalIntegral.integral_finsetSum (fun i hi => half_integrable (hf i hi))

theorem B_integral (m : ℕ) :
    B m = (if m = 0 then 0 else alpha) +
      (4 / Real.pi) * halfIntegral (geometricKernel m) := by
  unfold B geometricKernel
  rw [halfIntegral_sum _ _ (fun i _ => powerKernel_continuous _), Finset.mul_sum]
  rfl

noncomputable def mean {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω ∈ s, w ω * f ω

theorem mean_sub {Ω : Type*} (s : Finset Ω) (w f g : Ω → ℝ) :
    mean s w (fun ω => f ω - g ω) = mean s w f - mean s w g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_add {Ω : Type*} (s : Finset Ω) (w f g : Ω → ℝ) :
    mean s w (fun ω => f ω + g ω) = mean s w f + mean s w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const_mul {Ω : Type*} (s : Finset Ω) (w f : Ω → ℝ) (c : ℝ) :
    mean s w (fun ω => c * f ω) = c * mean s w f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

theorem mean_const {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (c : ℝ)
    (hw : mean s w (fun _ => 1) = 1) : mean s w (fun _ => c) = c := by
  simp only [mean, mul_one] at hw
  simp [mean, ← Finset.sum_mul, hw]

theorem mean_geometricKernel_mul {Ω : Type*} (s : Finset Ω)
    (w : Ω → ℝ) (X : Ω → ℕ) (hw : mean s w (fun _ => 1) = 1) (x : ℝ) :
    mean s w (fun ω => geometricKernel (X ω) x) * (1 - x) =
      x / (1 + x) * (1 - mean s w (fun ω => x ^ X ω)) := by
  calc
    _ = mean s w (fun ω => geometricKernel (X ω) x * (1 - x)) := by
      simp only [mean, Finset.sum_mul, mul_assoc]
    _ = mean s w (fun ω => x / (1 + x) * (1 - x ^ X ω)) := by
      simp_rw [geometricKernel_mul]
    _ = x / (1 + x) * mean s w (fun ω => 1 - x ^ X ω) := by
      simp only [mean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = _ := by rw [mean_sub, mean_const _ _ 1 hw]

theorem mean_geometricKernel_continuous {Ω : Type*} (s : Finset Ω)
    (w : Ω → ℝ) (X : Ω → ℕ) :
    ContinuousOn (fun x => mean s w (fun ω => geometricKernel (X ω) x)) (Icc 0 1) := by
  exact continuousOn_finsetSum _ (fun ω _ => (geometricKernel_continuous (X ω)).const_mul _)

theorem mean_halfIntegral {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (f : Ω → ℝ → ℝ) (hf : ∀ ω ∈ s, ContinuousOn (f ω) (Icc 0 1)) :
    mean s w (fun ω => halfIntegral (f ω)) =
      halfIntegral (fun x => mean s w (fun ω => f ω x)) := by
  simp only [mean]
  rw [halfIntegral_sum _ _ (fun ω hω => (hf ω hω).const_mul _)]
  simp only [halfIntegral_const_mul]

theorem mean_B_formula {Ι : Type*} (a : Finset Ι) (u : Ι → ℝ) (Z : Ι → ℕ) :
    mean a u (fun ω => B (Z ω)) =
    mean a u (fun ω => if Z ω = 0 then 0 else alpha) +
      (4 / Real.pi) * halfIntegral (fun x => mean a u (fun ω => geometricKernel (Z ω) x)) := by
  have hh := mean_halfIntegral a u (fun ω => geometricKernel (Z ω))
    (fun ω _ => geometricKernel_continuous _)
  simp only [mean] at hh
  simp_rw [B_integral]
  simp only [mean, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

theorem mean_nonzero_indicator {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ℕ)
    (hw : mean s w (fun _ => 1) = 1) :
    mean s w (fun ω => if X ω = 0 then 0 else 1) =
      1 - mean s w (fun ω => if X ω = 0 then 1 else 0) := by
  calc
    _ = mean s w (fun ω => 1 - (if X ω = 0 then 1 else 0)) := by
      unfold mean
      apply Finset.sum_congr rfl
      intro ω hω
      dsimp only
      split_ifs <;> ring
    _ = _ := by rw [mean_sub, mean_const _ _ 1 hw]

theorem mean_atom {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ℕ) :
    mean s w (fun ω => if X ω = 0 then 0 else alpha) =
      alpha * mean s w (fun ω => if X ω = 0 then 0 else 1) := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  split_ifs <;> ring

/-- Integrating a generating-function surplus against the actual positive
kernel proves the quantitative envelope inequality.  The zero atom is retained.
The two finite laws may be on different sample spaces. -/
theorem positive_kernel_comparison {Ω Λ : Type*}
    (s : Finset Ω) (t : Finset Λ) (w : Ω → ℝ) (v : Λ → ℝ)
    (X : Ω → ℕ) (Y : Λ → ℕ)
    (hw : mean s w (fun _ => 1) = 1) (hv : mean t v (fun _ => 1) = 1)
    (d : ℕ) (hd : 1 ≤ d) (delta : ℝ)
    (hgen : ∀ x ∈ Icc (0 : ℝ) 1,
      delta * (1 - x) * x ^ (d - 1) ≤
        mean s w (fun ω => x ^ X ω) - mean t v (fun ω => x ^ Y ω))
    (hzero : mean t v (fun ω => if Y ω = 0 then 1 else 0) ≤
      mean s w (fun ω => if X ω = 0 then 1 else 0)) :
    delta * J d ≤ mean t v (fun ω => B (Y ω)) - mean s w (fun ω => B (X ω)) := by
  let f : ℝ → ℝ := fun x => mean t v (fun ω => geometricKernel (Y ω) x) -
    mean s w (fun ω => geometricKernel (X ω) x)
  have hf : ContinuousOn f (Icc 0 1) :=
    (mean_geometricKernel_continuous t v Y).sub (mean_geometricKernel_continuous s w X)
  have hpoint : ∀ x ∈ Ioo (0 : ℝ) 1, delta * powerKernel d x ≤ f x := by
    intro x hx
    have hleft := mean_geometricKernel_mul s w X hw x
    have hright := mean_geometricKernel_mul t v Y hv x
    have hm := mul_le_mul_of_nonneg_left (hgen x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
      (show 0 ≤ x / (1 + x) by exact div_nonneg (le_of_lt hx.1) (by linarith [hx.1]))
    have hpow : x ^ (d - 1) * x = x ^ d := by
      rw [← pow_succ]
      congr 1
      omega
    have halg : x / (1 + x) * (delta * (1 - x) * x ^ (d - 1)) =
        delta * powerKernel d x * (1 - x) := by
      dsimp [powerKernel]
      calc
        _ = delta * (1 - x) * (x ^ (d - 1) * x) / (1 + x) := by ring
        _ = _ := by rw [hpow]; ring
    rw [halg] at hm
    apply (mul_le_mul_iff_left₀ (show 0 < 1 - x by linarith [hx.2])).1
    dsimp [f]
    nlinarith
  have hint : delta * halfIntegral (powerKernel d) ≤ halfIntegral f := by
    rw [← halfIntegral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
      (half_integrable ((powerKernel_continuous d).const_mul delta)) (half_integrable hf)
    intro θ hθ
    apply hpoint
    constructor
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0)
        (by norm_num) (le_of_lt hθ.2) hθ.1
  have hint' := mul_le_mul_of_nonneg_left hint (show 0 ≤ 4 / Real.pi by positivity)
  have hnonzero : mean s w (fun ω => if X ω = 0 then 0 else 1) ≤
      mean t v (fun ω => if Y ω = 0 then 0 else 1) := by
    rw [mean_nonzero_indicator s w X hw, mean_nonzero_indicator t v Y hv]
    linarith
  have hAtom : mean s w (fun ω => if X ω = 0 then 0 else alpha) ≤
      mean t v (fun ω => if Y ω = 0 then 0 else alpha) := by
    rw [mean_atom, mean_atom]
    exact mul_le_mul_of_nonneg_left hnonzero alpha_nonneg
  rw [mean_B_formula, mean_B_formula]
  dsimp only [f] at hint'
  rw [halfIntegral_sub (mean_geometricKernel_continuous t v Y)
    (mean_geometricKernel_continuous s w X)] at hint'
  dsimp [J]
  nlinarith

/-- Proposition 3.3 for two finite laws, now with the envelope and its
positive-kernel comparison proved rather than supplied as hypotheses. -/
theorem path_comparison {Ω Λ : Type*}
    (s : Finset Ω) (t : Finset Λ) (w : Ω → ℝ) (v : Λ → ℝ)
    (X : Ω → ℕ) (Y : Λ → ℕ)
    (hw : mean s w (fun _ => 1) = 1) (hv : mean t v (fun _ => 1) = 1)
    (d : ℕ) (hd : 2 ≤ d) (delta : ℝ)
    (hgen : ∀ x ∈ Icc (0 : ℝ) 1,
      delta * (1 - x) * x ^ (d - 1) ≤
        mean s w (fun ω => x ^ X ω) - mean t v (fun ω => x ^ Y ω)) :
    mean s w (fun ω => b (X ω)) - mean t v (fun ω => b (Y ω)) ≤
      mean t v (fun ω => parityError (Y ω)) - delta * J d -
        mean s w (fun ω => parityError (X ω)) := by
  have hz := hgen 0 (by norm_num)
  have hd0 : d - 1 ≠ 0 := by omega
  simp only [zero_pow hd0, mul_zero, zero_pow_eq] at hz
  have hzero : mean t v (fun ω => if Y ω = 0 then 1 else 0) ≤
      mean s w (fun ω => if X ω = 0 then 1 else 0) := by linarith
  have h := positive_kernel_comparison s t w v X Y hw hv d (by omega) delta hgen hzero
  simp_rw [envelope_identity] at h
  simp only [mean, mul_add, Finset.sum_add_distrib] at h ⊢
  linarith

noncomputable def binomialWeight {E : Type*} (T : Finset E) (p : ℝ) (F : Finset E) : ℝ :=
  p ^ F.card * (1 - p) ^ (T.card - F.card)

noncomputable def binomialMean {E : Type*} (T : Finset E) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  mean T.powerset (binomialWeight T p) (fun F => f F.card)

theorem binomial_pgf {E : Type*} (T : Finset E) (p x : ℝ) :
    binomialMean T p (fun m => x ^ m) = (1 - p + p * x) ^ T.card := by
  unfold binomialMean mean binomialWeight
  calc
    _ = ∑ F ∈ T.powerset, (p * x) ^ F.card * (1 - p) ^ (T.card - F.card) := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [mul_pow]
      ring
    _ = (p * x + (1 - p)) ^ T.card := Finset.sum_pow_mul_eq_add_pow _ _ T
    _ = _ := by congr 1; ring

theorem binomial_mass {E : Type*} (T : Finset E) (p : ℝ) :
    mean T.powerset (binomialWeight T p) (fun _ => 1) = 1 := by
  have h := binomial_pgf T p 1
  simpa [binomialMean] using h

theorem binomialWeight_nonneg {E : Type*} (T F : Finset E) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binomialWeight T p F :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

noncomputable def epsilon {E : Type*} (T : Finset E) (p : ℝ) : ℝ :=
  binomialMean T p parityError

theorem parityError_integral (m : ℕ) :
    parityError m = (1 / Real.pi) * halfIntegral (fun x => errorKernel x *
      (x ^ m + (-x) ^ m - 2 * (if m = 0 then 1 else 0))) := by
  by_cases hm0 : m = 0
  · subst m
    norm_num [parityError_zero, halfIntegral]
  by_cases hm : m % 2 = 1
  · have ho : Odd m := Nat.odd_iff.mpr hm
    simp [parityError_odd hm, ho.neg_pow, hm0, halfIntegral]
  · have he : Even m := Nat.even_iff.mpr (by omega)
    have hi : halfIntegral (fun x => errorKernel x * (x ^ m + (-x) ^ m -
        2 * (if m = 0 then 1 else 0))) =
        2 * halfIntegral (fun x => x ^ m * errorKernel x) := by
      rw [← halfIntegral_const_mul]
      apply halfIntegral_congr
      intro x hx
      simp only [he.neg_pow, hm0, ↓reduceIte, mul_zero, sub_zero]
      ring
    rw [hi]
    simp only [parityError, hm0, hm, or_self, ↓reduceIte]
    ring

theorem parity_integrand_continuous (m : ℕ) :
    ContinuousOn (fun x : ℝ => errorKernel x *
      (x ^ m + (-x) ^ m - 2 * (if m = 0 then 1 else 0))) (Icc 0 1) := by
  apply errorKernel_continuous.mul
  exact ((continuous_id.pow m).add (continuous_id.neg.pow m)).continuousOn.sub continuousOn_const

/-- Exact parity expansion (3.11), in the equivalent compact cosine coordinate.
The subtraction of the time-zero term is part of the proved formula. -/
theorem epsilon_integral {E : Type*} (T : Finset E) (p : ℝ) :
    epsilon T p = (1 / Real.pi) * halfIntegral (fun x => errorKernel x *
      ((1 - p + p * x) ^ T.card + (1 - p - p * x) ^ T.card -
        2 * (1 - p) ^ T.card)) := by
  unfold epsilon binomialMean
  simp_rw [parityError_integral]
  rw [mean_const_mul, mean_halfIntegral _ _ _ (fun F _ => parity_integrand_continuous F.card)]
  congr 1
  apply halfIntegral_congr
  intro x hx
  rw [mean_const_mul, mean_sub, mean_add, mean_const_mul]
  change errorKernel x * (binomialMean T p (fun m => x ^ m) +
    binomialMean T p (fun m => (-x) ^ m) - 2 *
      binomialMean T p (fun m => if m = 0 then 1 else 0)) = _
  have hzero : binomialMean T p (fun m => if m = 0 then 1 else 0) = (1 - p) ^ T.card := by
    simpa only [zero_pow_eq, mul_zero, add_zero] using binomial_pgf T p 0
  rw [binomial_pgf, binomial_pgf, hzero]
  congr 3
  ring

theorem parity_binomial_remainder_negative (d : ℕ) {p x : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3) (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - p - p * x) ^ d - 2 * (1 - p) ^ d < 0 := by
  have hp : 0 ≤ p := by linarith
  have ha : 0 < 1 - p := by linarith
  have hpx0 : 0 ≤ p * x := mul_nonneg hp hx.1
  have hpx1 : p * x ≤ p := by nlinarith [hx.2]
  have hu : |1 - p - p * x| ≤ 1 - p := by
    apply abs_le.mpr
    constructor <;> linarith
  have hpow : (1 - p - p * x) ^ d ≤ (1 - p) ^ d := by
    calc
      _ ≤ |(1 - p - p * x) ^ d| := le_abs_self _
      _ = |1 - p - p * x| ^ d := abs_pow _ _
      _ ≤ (1 - p) ^ d := pow_le_pow_left₀ (abs_nonneg _) hu _
  nlinarith [pow_pos ha d]

/-- The strict integral upper bound in the first step of Lemma 3.4.
It includes the negative time-zero correction, before any Beta estimate. -/
theorem epsilon_integral_upper {E : Type*} (T : Finset E) {p : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3) :
    epsilon T p < (1 / Real.pi) * halfIntegral
      (fun x => errorKernel x * (1 - p + p * x) ^ T.card) := by
  let f : ℝ → ℝ := fun x => errorKernel x *
    ((1 - p + p * x) ^ T.card + (1 - p - p * x) ^ T.card - 2 * (1 - p) ^ T.card)
  let g : ℝ → ℝ := fun x => errorKernel x * (1 - p + p * x) ^ T.card
  have hf : ContinuousOn f (Icc 0 1) := by
    apply errorKernel_continuous.mul
    exact (((continuous_const.add (continuous_const.mul continuous_id)).pow T.card).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow T.card)).continuousOn.sub
        continuousOn_const
  have hg : ContinuousOn g (Icc 0 1) := by
    exact errorKernel_continuous.mul
      (((continuous_const.add (continuous_const.mul continuous_id)).pow T.card).continuousOn)
  have hint : halfIntegral f < halfIntegral g := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity)
      (hf.comp Real.continuous_cos.continuousOn (fun θ hθ => cos_unit_interval hθ))
      (hg.comp Real.continuous_cos.continuousOn (fun θ hθ => cos_unit_interval hθ))
    · intro θ hθ
      have hx := cos_unit_interval (Ioc_subset_Icc_self hθ)
      have he := parity_binomial_remainder_negative T.card hp0 hp1 hx
      have hq : 0 ≤ errorKernel (Real.cos θ) :=
        div_nonneg (by linarith [hx.2]) (by linarith [hx.1])
      dsimp [f, g]
      nlinarith
    · refine ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, ?_⟩
      dsimp [f, g]
      rw [Real.cos_pi_div_two]
      norm_num [errorKernel]
      nlinarith [pow_pos (by linarith : 0 < 1 - p) T.card]
  rw [epsilon_integral]
  exact mul_lt_mul_of_pos_left hint (by positivity)

theorem epsilon_two {E : Type*} (T : Finset E) (hT : T.card = 2) (p : ℝ) :
    epsilon T p = p ^ 2 * parityError 2 := by
  rw [epsilon_integral, hT]
  have he : halfIntegral (fun x => errorKernel x *
      ((1 - p + p * x) ^ 2 + (1 - p - p * x) ^ 2 - 2 * (1 - p) ^ 2)) =
      (2 * p ^ 2) * halfIntegral (fun x => x ^ 2 * errorKernel x) := by
    rw [← halfIntegral_const_mul]
    apply halfIntegral_congr
    intro x hx
    ring
  rw [he]
  norm_num [parityError]
  ring

theorem epsilon_three {E : Type*} (T : Finset E) (hT : T.card = 3) (p : ℝ) :
    epsilon T p = 3 * p ^ 2 * (1 - p) * parityError 2 := by
  rw [epsilon_integral, hT]
  have he : halfIntegral (fun x => errorKernel x *
      ((1 - p + p * x) ^ 3 + (1 - p - p * x) ^ 3 - 2 * (1 - p) ^ 3)) =
      (6 * p ^ 2 * (1 - p)) * halfIntegral (fun x => x ^ 2 * errorKernel x) := by
    rw [← halfIntegral_const_mul]
    apply halfIntegral_congr
    intro x hx
    ring
  rw [he]
  norm_num [parityError]
  ring

theorem epsilon_standard_two {E : Type*} (T : Finset E) (hT : T.card = 2) :
    epsilon T (1 / 2) < J 2 / 4 := by
  rw [epsilon_two T hT, parityError_two, J_two]
  have h := CycleArithmetic.standard_d2_negative Real.pi
  nlinarith

theorem epsilon_lazy_two {E : Type*} (T : Finset E) (hT : T.card = 2) :
    epsilon T (2 / 3) < J 2 / 7 := by
  rw [epsilon_two T hT, parityError_two, J_two]
  have h := CycleArithmetic.lazy_d2_pi_negative
  norm_num at h ⊢
  nlinarith

theorem epsilon_lazy_three {E : Type*} (T : Finset E) (hT : T.card = 3) :
    epsilon T (2 / 3) < 2 * J 3 / 21 := by
  rw [epsilon_three T hT, parityError_two, J_three]
  have h := CycleArithmetic.lazy_d3_pi_negative
  norm_num at h ⊢
  nlinarith

/-- The complete finite-forest-to-path-envelope comparison.  Forest moments,
rank domination, and normalization are the only probabilistic inputs.
There is no assumed generating-function or envelope inequality. -/
theorem finite_forest_path_comparison {Ω E : Type*} [DecidableEq E]
    (s : Finset Ω) (w : Ω → ℝ) (hw0 : ∀ ω ∈ s, 0 ≤ w ω)
    (hw1 : mean s w (fun _ => 1) = 1)
    (A : Ω → Finset E) (T : Finset E) (q : Ω → ℕ)
    (hZq : ∀ ω ∈ s, (T ∩ A ω).card ≤ q ω)
    (hqd : ∀ ω ∈ s, q ω ≤ T.card) (hd : 2 ≤ T.card)
    (p : ℝ)
    (hforest : ∀ F ∈ T.powerset,
      (1 - p) ^ F.card ≤ FiniteComparison.forestMoment s w A F) :
    mean s w (fun ω => b (T.card - q ω)) - binomialMean T p b ≤
      epsilon T p - (mean s w (fun ω => (q ω : ℝ)) - (1 - p) * T.card) * J T.card -
        mean s w (fun ω => parityError (T.card - q ω)) := by
  apply path_comparison s T.powerset w (binomialWeight T p)
    (fun ω => T.card - q ω) Finset.card hw1 (binomial_mass T p) T.card hd
    (mean s w (fun ω => (q ω : ℝ)) - (1 - p) * T.card)
  intro x hx
  have h := (FiniteComparison.finite_forest_rank_surplus s w hw0 A T q
    hZq hqd p x hforest hx.1 hx.2).2
  change _ ≤ mean s w (fun ω => x ^ (T.card - q ω)) -
    binomialMean T p (fun m => x ^ m)
  rw [binomial_pgf]
  exact h

/-- The actual Gamma expression (3.12); no recurrence is an input hypothesis. -/
noncomputable def T (d : ℕ) : ℝ :=
  d * Real.Gamma ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) + 3 / 2) /
    Real.Gamma ((d : ℝ) + 1) ^ 2

theorem T_pos {d : ℕ} (hd : 1 ≤ d) : 0 < T d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold T
  apply div_pos
  · exact mul_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  · exact sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))

theorem T_recurrence {d : ℕ} (hd : 1 ≤ d) :
    T (d + 1) = T d * (1 - 3 / (4 * (d : ℝ) * (d + 1))) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hgm : Real.Gamma ((d : ℝ) + 1 - 1 / 2) =
      ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) := by
    rw [show (d : ℝ) + 1 - 1 / 2 = (d : ℝ) - 1 / 2 + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hgp : Real.Gamma ((d : ℝ) + 1 + 3 / 2) =
      ((d : ℝ) + 3 / 2) * Real.Gamma ((d : ℝ) + 3 / 2) := by
    rw [show (d : ℝ) + 1 + 3 / 2 = (d : ℝ) + 3 / 2 + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hgd : Real.Gamma ((d : ℝ) + 1 + 1) =
      ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) :=
    Real.Gamma_add_one (by linarith)
  have hg : Real.Gamma ((d : ℝ) + 1) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  simp only [T, Nat.cast_add, Nat.cast_one, hgm, hgp, hgd]
  field_simp
  ring

theorem T_step_lt {d : ℕ} (hd : 1 ≤ d) : T (d + 1) < T d := by
  rw [T_recurrence hd]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h := CycleArithmetic.gamma_ratio_lt_one d hdR
  nlinarith [T_pos hd]

theorem T_antitone_from_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : T n ≤ T m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (le_of_lt (T_step_lt (by omega))).trans ih

theorem T_three : T 3 = 105 * Real.pi / 256 := by
  have h1 := Real.Gamma_nat_add_half 2
  have h2 := Real.Gamma_nat_add_half 4
  norm_num at h1 h2
  norm_num [T, h1, h2, Real.Gamma_nat_eq_factorial]
  nlinarith [Real.sq_sqrt (le_of_lt Real.pi_pos)]

theorem T_four : T 4 = 1575 * Real.pi / 4096 := by
  have h := T_recurrence (d := 3) (by omega)
  rw [T_three] at h
  norm_num at h ⊢
  linarith

theorem T_lt_sqrt_two {d : ℕ} (hd : 3 ≤ d) : T d < Real.sqrt 2 := by
  calc
    T d ≤ T 3 := T_antitone_from_one (by omega) hd
    _ = 105 * Real.pi / 256 := T_three
    _ < 165 / 128 := CycleArithmetic.t3_upper_bound _ CycleArithmetic.manuscript_pi_bounds.2
    _ < Real.sqrt 2 := CycleArithmetic.t3_rational_lt_sqrt_two

theorem T_lazy_constant {d : ℕ} (hd : 4 ≤ d) :
    (3 * Real.sqrt 6 / 32) * T d < 2 / 7 := by
  calc
    (3 * Real.sqrt 6 / 32) * T d ≤
        (3 * Real.sqrt 6 / 32) * T 4 :=
      mul_le_mul_of_nonneg_left (T_antitone_from_one (by omega) hd) (by positivity)
    _ = (3 * Real.sqrt 6 / 32) * (1575 * Real.pi / 4096) := by rw [T_four]
    _ < 2 / 7 := CycleArithmetic.lazy_large_d_pi_constant

end GIRW.PathEnvelope
