import GIRW.PathEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace GIRW.PathEnvelope

open Set MeasureTheory

noncomputable def lowerMap (θ : ℝ) : ℝ := 2 * Real.arcsin (Real.sin θ / Real.sqrt 2)

noncomputable def lowerDeriv (θ : ℝ) : ℝ :=
  2 * (1 / Real.sqrt (1 - (Real.sin θ / Real.sqrt 2) ^ 2)) * (Real.cos θ / Real.sqrt 2)

theorem lower_radicand_pos (θ : ℝ) : 0 < 1 - (Real.sin θ / Real.sqrt 2) ^ 2 := by
  have hs := Real.sin_sq_le_one θ
  have hc : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [div_pow, hc]
  linarith

theorem lowerMap_hasDeriv (θ : ℝ) : HasDerivAt lowerMap (lowerDeriv θ) θ := by
  have ha := lower_radicand_pos θ
  have hm : Real.sin θ / Real.sqrt 2 ≠ -1 := by intro h; rw [h] at ha; norm_num at ha
  have hp : Real.sin θ / Real.sqrt 2 ≠ 1 := by intro h; rw [h] at ha; norm_num at ha
  convert ((Real.hasDerivAt_arcsin hm hp).comp θ
    ((Real.hasDerivAt_sin θ).div_const (Real.sqrt 2))).const_mul 2 using 1 <;>
    try rfl
  dsimp [lowerDeriv]
  ring

theorem lowerDeriv_continuous : Continuous lowerDeriv := by
  unfold lowerDeriv
  apply Continuous.mul
  · apply continuous_const.mul
    apply continuous_const.div
    · fun_prop
    · intro θ
      exact ne_of_gt (Real.sqrt_pos.mpr (lower_radicand_pos θ))
  · fun_prop

theorem lowerMap_cos (θ : ℝ) : Real.cos (lowerMap θ) = Real.cos θ ^ 2 := by
  have hr := Real.sq_sqrt (le_of_lt (lower_radicand_pos θ))
  have hc : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [lowerMap, Real.cos_two_mul, Real.cos_arcsin, hr, div_pow, hc]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem lowerMap_zero : lowerMap 0 = 0 := by simp [lowerMap]

theorem lowerMap_pi_div_two : lowerMap (Real.pi / 2) = Real.pi / 2 := by
  have h : (1 : ℝ) / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  rw [lowerMap, Real.sin_pi_div_two, h, Real.arcsin_sin]
  · ring
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

noncomputable def safeKernel (d : ℕ) (θ : ℝ) : ℝ :=
  Real.cos θ ^ d / (1 + |Real.cos θ|)

theorem safeKernel_continuous (d : ℕ) : Continuous (safeKernel d) := by
  apply (Real.continuous_cos.pow d).div (continuous_const.add Real.continuous_cos.abs)
  intro θ
  have h := abs_nonneg (Real.cos θ)
  change 1 + |Real.cos θ| ≠ 0
  linarith

theorem J_safeKernel (d : ℕ) :
    J d = (4 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi / 2, safeKernel d θ := by
  unfold J halfIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  rw [safeKernel, abs_of_nonneg (cos_unit_interval hθ).1]
  rfl

theorem lower_integrand (d : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    (1 / Real.sqrt 2) * Real.cos θ ^ (2 * d + 1) ≤
      safeKernel d (lowerMap θ) * lowerDeriv θ := by
  let z := Real.cos θ
  let r := Real.sqrt (1 - (Real.sin θ / Real.sqrt 2) ^ 2)
  have hz0 : 0 ≤ z := (cos_unit_interval hθ).1
  have hz1 : z ≤ 1 := (cos_unit_interval hθ).2
  have hr0 : 0 < r := Real.sqrt_pos.mpr (lower_radicand_pos θ)
  have hr1 : r ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    nlinarith [sq_nonneg (Real.sin θ / Real.sqrt 2)]
  have hdpos : 0 < (1 + z ^ 2) * r := by positivity
  have hdle : (1 + z ^ 2) * r ≤ 2 := by
    have hzsq : z ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 1 + z ^ 2 by positivity)
    nlinarith
  have hfac : 1 ≤ 2 / ((1 + z ^ 2) * r) := (le_div_iff₀ hdpos).2 (by simpa using hdle)
  have hc : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hfac (show 0 ≤ z ^ (2 * d + 1) / Real.sqrt 2 by positivity)
  rw [mul_one] at hmul
  calc
    _ = z ^ (2 * d + 1) / Real.sqrt 2 := by dsimp [z]; ring
    _ ≤ z ^ (2 * d + 1) / Real.sqrt 2 * (2 / ((1 + z ^ 2) * r)) := hmul
    _ = safeKernel d (lowerMap θ) * lowerDeriv θ := by
      rw [safeKernel, lowerMap_cos, abs_of_nonneg (sq_nonneg _)]
      change z ^ (2 * d + 1) / Real.sqrt 2 * (2 / ((1 + z ^ 2) * r)) =
        (z ^ 2) ^ d / (1 + z ^ 2) * (2 * (1 / r) * (z / Real.sqrt 2))
      rw [pow_succ, pow_mul]
      field_simp

/-- The denominator estimate in Lemma 3.4, via a nonsingular arcsine change
of variables; `moment (2*d+1)` equals half the relevant Beta integral. -/
theorem J_moment_lower (d : ℕ) :
    (2 * Real.sqrt 2 / Real.pi) * moment (2 * d + 1) ≤ J d := by
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := lowerMap) (f' := lowerDeriv)
    (g := safeKernel d) (fun θ _ => lowerMap_hasDeriv θ)
    lowerDeriv_continuous.continuousOn (safeKernel_continuous d)
  rw [lowerMap_zero, lowerMap_pi_div_two] at hchange
  have hbound : (1 / Real.sqrt 2) * moment (2 * d + 1) ≤
      ∫ θ in (0 : ℝ)..Real.pi / 2, safeKernel d (lowerMap θ) * lowerDeriv θ := by
    rw [moment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact (continuous_const.mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
    · exact ((safeKernel_continuous d).comp (by unfold lowerMap; fun_prop)).mul
        lowerDeriv_continuous |>.intervalIntegrable _ _
    · exact fun θ hθ => lower_integrand d hθ
  change _ ≤ ∫ θ in (0 : ℝ)..Real.pi / 2, (safeKernel d ∘ lowerMap) θ * lowerDeriv θ at hbound
  rw [hchange] at hbound
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 4 / Real.pi by positivity)
  rw [J_safeKernel]
  convert hm using 1
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  rw [hs]
  ring

noncomputable def upperMap (p θ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (2 * p) * Real.sin (θ / 2))

noncomputable def upperDeriv (p θ : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - (Real.sqrt (2 * p) * Real.sin (θ / 2)) ^ 2)) *
    (Real.sqrt (2 * p) * (Real.cos (θ / 2) / 2))

theorem half_angle_data {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin (θ / 2) ∧ 0 < Real.cos (θ / 2) ∧
      Real.sin (θ / 2) ^ 2 ≤ 1 / 2 := by
  have ht0 : 0 ≤ θ / 2 := by linarith [hθ.1]
  have ht1 : θ / 2 < Real.pi / 2 := by linarith [hθ.2, Real.pi_pos]
  have hu := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht1⟩
  have hs := Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith [Real.pi_pos]⟩
  have hdouble := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hdouble
  have hcos := (cos_unit_interval hθ).1
  have hid := Real.sin_sq_add_cos_sq (θ / 2)
  exact ⟨hs, hu, by nlinarith⟩

theorem upper_radicand_pos {p θ : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 < 1 - (Real.sqrt (2 * p) * Real.sin (θ / 2)) ^ 2 := by
  have hs := (half_angle_data hθ).2.2
  have hc : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by linarith)
  rw [mul_pow, hc]
  have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * p by linarith)
  nlinarith

theorem upperMap_hasDeriv {p θ : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (upperMap p) (upperDeriv p θ) θ := by
  have ha := upper_radicand_pos hp0 hp1 hθ
  have hm : Real.sqrt (2 * p) * Real.sin (θ / 2) ≠ -1 := by
    intro h; rw [h] at ha; norm_num at ha
  have hp : Real.sqrt (2 * p) * Real.sin (θ / 2) ≠ 1 := by
    intro h; rw [h] at ha; norm_num at ha
  convert (Real.hasDerivAt_arcsin hm hp).comp θ
    (((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul
      (Real.sqrt (2 * p))) using 1 <;> try rfl
  dsimp [upperDeriv]
  ring

theorem upperDeriv_continuousOn {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3) :
    ContinuousOn (upperDeriv p) (Icc 0 (Real.pi / 2)) := by
  unfold upperDeriv
  apply ContinuousOn.mul
  · apply continuousOn_const.div
    · exact (by fun_prop : Continuous (fun θ : ℝ =>
        Real.sqrt (1 - (Real.sqrt (2 * p) * Real.sin (θ / 2)) ^ 2))).continuousOn
    · intro θ hθ
      exact ne_of_gt (Real.sqrt_pos.mpr (upper_radicand_pos hp0 hp1 hθ))
  · exact (by fun_prop : Continuous (fun θ : ℝ => Real.sqrt (2 * p) * (Real.cos (θ / 2) / 2))).continuousOn

theorem upperMap_endpoints {p : ℝ} (_hp0 : 1 / 2 ≤ p) :
    upperMap p 0 = 0 ∧ upperMap p (Real.pi / 2) ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  constructor
  · simp [upperMap]
  · refine ⟨Real.arcsin_nonneg.mpr ?_, Real.arcsin_le_pi_div_two _⟩
    exact mul_nonneg (Real.sqrt_nonneg _) (half_angle_data ⟨by positivity, le_rfl⟩).1

theorem upper_scalar_inequality (d : ℕ) (hd : 2 ≤ d) (c t u r : ℝ)
    (hc : 0 < c) (hu : 0 < u) (hr : 0 < r) (hru : r ≤ u) :
    t ^ 2 / u ^ 2 * (r ^ 2) ^ d ≤
      (2 / c ^ 3) * ((c * t) ^ 2 * r ^ (2 * d - 2)) *
        ((1 / r) * (c * (u / 2))) := by
  have hn : 2 * d = (2 * d - 3) + 3 := by omega
  have hm : 2 * d - 2 = (2 * d - 3) + 1 := by omega
  have hcube : r ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (le_of_lt hr) hru 3
  have hK : 0 ≤ t ^ 2 * r ^ (2 * d - 3) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcube hK
  have hleft : t ^ 2 / u ^ 2 * (r ^ 2) ^ d =
      (t ^ 2 * r ^ (2 * d - 3)) * r ^ 3 / u ^ 2 := by
    have hpow : (r ^ 2) ^ d = r ^ (2 * d - 3) * r ^ 3 := by
      rw [← pow_mul, ← pow_add]
      congr 1
    rw [hpow]
    ring
  have hright : (2 / c ^ 3) * ((c * t) ^ 2 * r ^ (2 * d - 2)) *
      ((1 / r) * (c * (u / 2))) = (t ^ 2 * r ^ (2 * d - 3)) * u := by
    rw [hm, pow_succ]
    field_simp
    ring
  rw [hleft, hright]
  apply (div_le_iff₀ (sq_pos_of_pos hu)).2
  nlinarith

noncomputable def upperIntegrand (d : ℕ) (φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 * Real.cos φ ^ (2 * d - 2)

theorem upperIntegrand_continuous (d : ℕ) : Continuous (upperIntegrand d) := by
  exact (Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow _)

theorem upper_integrand_bound {p θ : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3)
    (d : ℕ) (hd : 2 ≤ d) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    errorKernel (Real.cos θ) * (1 - p + p * Real.cos θ) ^ d ≤
      (2 / Real.sqrt (2 * p) ^ 3) * upperIntegrand d (upperMap p θ) * upperDeriv p θ := by
  let c := Real.sqrt (2 * p)
  let t := Real.sin (θ / 2)
  let u := Real.cos (θ / 2)
  let r := Real.sqrt (1 - (c * t) ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = 2 * p := Real.sq_sqrt (by linarith)
  have ht : 0 ≤ t := (half_angle_data hθ).1
  have hu : 0 < u := (half_angle_data hθ).2.1
  have hr : 0 < r := Real.sqrt_pos.mpr (upper_radicand_pos hp0 hp1 hθ)
  have hr2 : r ^ 2 = 1 - (c * t) ^ 2 := Real.sq_sqrt (le_of_lt (upper_radicand_pos hp0 hp1 hθ))
  have htu : t ^ 2 + u ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hdouble : Real.cos θ = 2 * u ^ 2 - 1 := by
    simpa only [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
  have hru : r ≤ u := by
    have hsq : (c * t) ^ 2 = (2 * p) * t ^ 2 := by rw [mul_pow, hc2]
    rw [hsq] at hr2
    have hh := mul_le_mul_of_nonneg_right hp0 (sq_nonneg t)
    nlinarith
  have harg0 : -1 ≤ c * t := by have hh := mul_nonneg hc.le ht; linarith
  have harg1 : c * t ≤ 1 := by
    have hrad := upper_radicand_pos hp0 hp1 hθ
    change 0 < 1 - (c * t) ^ 2 at hrad
    nlinarith
  have hs : Real.sin (upperMap p θ) = c * t := Real.sin_arcsin harg0 harg1
  have hcos : Real.cos (upperMap p θ) = r := Real.cos_arcsin _
  have hbase : 1 - p + p * Real.cos θ = r ^ 2 := by
    rw [hdouble, hr2, mul_pow, hc2]
    nlinarith [htu]
  have herr : errorKernel (Real.cos θ) = t ^ 2 / u ^ 2 := by
    rw [errorKernel, hdouble]
    field_simp
    nlinarith [htu]
  rw [herr, hbase, upperIntegrand, hs, hcos]
  exact upper_scalar_inequality d hd c t u r hc hu hr hru

theorem upperIntegrand_nonneg (d : ℕ) (hd : 1 ≤ d) (φ : ℝ) :
    0 ≤ upperIntegrand d φ := by
  unfold upperIntegrand
  rw [show 2 * d - 2 = 2 * (d - 1) by omega, pow_mul]
  positivity

theorem upperIntegrand_integral (d : ℕ) (hd : 1 ≤ d) :
    (∫ φ in (0 : ℝ)..Real.pi / 2, upperIntegrand d φ) = moment (2 * d - 2) - moment (2 * d) := by
  have hp : ∀ φ, upperIntegrand d φ = Real.cos φ ^ (2 * d - 2) - Real.cos φ ^ (2 * d) := by
    intro φ
    have hsin := Real.sin_sq_add_cos_sq φ
    have he : Real.cos φ ^ (2 * d) = Real.cos φ ^ 2 * Real.cos φ ^ (2 * d - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [upperIntegrand, he]
    rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by nlinarith [hsin]]
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_sub]
  · rfl
  · exact (Real.continuous_cos.pow _).intervalIntegrable _ _
  · exact (Real.continuous_cos.pow _).intervalIntegrable _ _

theorem error_integral_moment_upper {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3)
    (d : ℕ) (hd : 2 ≤ d) :
    halfIntegral (fun x => errorKernel x * (1 - p + p * x) ^ d) ≤
      (2 / Real.sqrt (2 * p) ^ 3) * (moment (2 * d - 2) - moment (2 * d)) := by
  have hc : 0 < Real.sqrt (2 * p) := Real.sqrt_pos.mpr (by linarith)
  have he := upperMap_endpoints hp0
  have hdcont : ContinuousOn (upperDeriv p) (uIcc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact upperDeriv_continuousOn hp0 hp1
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := upperMap p) (f' := upperDeriv p)
    (g := upperIntegrand d) (fun θ hθ => upperMap_hasDeriv hp0 hp1
      (by simpa only [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hθ))
    hdcont (upperIntegrand_continuous d)
  rw [he.1] at hchange
  have hprod : IntervalIntegrable
      (fun θ => upperIntegrand d (upperMap p θ) * upperDeriv p θ) volume 0 (Real.pi / 2) := by
    apply ContinuousOn.intervalIntegrable
    exact ((upperIntegrand_continuous d).comp (by unfold upperMap; fun_prop)).continuousOn.mul hdcont
  have hint : halfIntegral (fun x => errorKernel x * (1 - p + p * x) ^ d) ≤
      (2 / Real.sqrt (2 * p) ^ 3) *
        ∫ θ in (0 : ℝ)..Real.pi / 2, upperIntegrand d (upperMap p θ) * upperDeriv p θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact half_integrable (errorKernel_continuous.mul
        ((continuous_const.add (continuous_const.mul continuous_id)).pow d).continuousOn)
    · exact hprod.const_mul _
    · intro θ hθ
      simpa only [mul_assoc] using upper_integrand_bound hp0 hp1 d hd hθ
  change _ ≤ (2 / Real.sqrt (2 * p) ^ 3) *
    ∫ θ in (0 : ℝ)..Real.pi / 2, (upperIntegrand d ∘ upperMap p) θ * upperDeriv p θ at hint
  rw [hchange] at hint
  have hfull : (∫ θ in (0 : ℝ)..upperMap p (Real.pi / 2), upperIntegrand d θ) ≤
      ∫ θ in (0 : ℝ)..Real.pi / 2, upperIntegrand d θ := by
    apply intervalIntegral.integral_mono_interval le_rfl he.2.1 he.2.2
    · exact Filter.Eventually.of_forall (fun θ => upperIntegrand_nonneg d (by omega) θ)
    · exact (upperIntegrand_continuous d).intervalIntegrable _ _
  calc
    _ ≤ (2 / Real.sqrt (2 * p) ^ 3) *
        ∫ θ in (0 : ℝ)..upperMap p (Real.pi / 2), upperIntegrand d θ := hint
    _ ≤ (2 / Real.sqrt (2 * p) ^ 3) *
        ∫ θ in (0 : ℝ)..Real.pi / 2, upperIntegrand d θ :=
      mul_le_mul_of_nonneg_left hfull (by positivity)
    _ = _ := by rw [upperIntegrand_integral d (by omega)]

theorem epsilon_moment_upper {E : Type*} (T : Finset E) {p : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3) (hd : 2 ≤ T.card) :
    epsilon T p < (2 / (Real.pi * Real.sqrt (2 * p) ^ 3)) *
      (moment (2 * T.card - 2) - moment (2 * T.card)) := by
  have h := error_integral_moment_upper hp0 hp1 T.card hd
  have hs := epsilon_integral_upper T hp0 hp1
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / Real.pi by positivity)
  have hid : (1 / Real.pi) * ((2 / Real.sqrt (2 * p) ^ 3) *
      (moment (2 * T.card - 2) - moment (2 * T.card))) =
      (2 / (Real.pi * Real.sqrt (2 * p) ^ 3)) *
      (moment (2 * T.card - 2) - moment (2 * T.card)) := by ring
  rw [hid] at hm
  exact hs.trans_le hm

theorem moment_pos (n : ℕ) : 0 < moment n := by
  apply intervalIntegral.integral_pos (by positivity) (Real.continuous_cos.pow n).continuousOn
  · intro θ hθ
    exact pow_nonneg (cos_unit_interval (Ioc_subset_Icc_self hθ)).1 n
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

theorem moment_even_gamma (r : ℕ) :
    moment (2 * r) = Real.sqrt Real.pi * Real.Gamma ((r : ℝ) + 1 / 2) /
      (2 * Real.Gamma ((r : ℝ) + 1)) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one]
    rw [Nat.mul_zero, moment_zero]
    have hs := Real.sq_sqrt (le_of_lt Real.pi_pos)
    nlinarith
  | succ r ih =>
    have hga : Real.Gamma ((r : ℝ) + 1 + 1 / 2) =
        ((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) := by
      rw [show (r : ℝ) + 1 + 1 / 2 = (r : ℝ) + 1 / 2 + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hgb : Real.Gamma ((r : ℝ) + 1 + 1) =
        ((r : ℝ) + 1) * Real.Gamma ((r : ℝ) + 1) := Real.Gamma_add_one (by positivity)
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, moment_step, ih]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, hga, hgb]
    field_simp

theorem moment_odd_gamma (r : ℕ) :
    moment (2 * r + 1) = Real.sqrt Real.pi * Real.Gamma ((r : ℝ) + 1) /
      (2 * Real.Gamma ((r : ℝ) + 3 / 2)) := by
  induction r with
  | zero =>
    have hg : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
      have hh := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
      norm_num at hh
      simpa only [Real.Gamma_one_half_eq] using hh
    simp only [Nat.mul_zero, zero_add, moment_one, Nat.cast_zero, hg, Real.Gamma_one]
    field_simp
  | succ r ih =>
    have hga : Real.Gamma ((r : ℝ) + 1 + 1) =
        ((r : ℝ) + 1) * Real.Gamma ((r : ℝ) + 1) := Real.Gamma_add_one (by positivity)
    have hgb : Real.Gamma ((r : ℝ) + 1 + 3 / 2) =
        ((r : ℝ) + 3 / 2) * Real.Gamma ((r : ℝ) + 3 / 2) := by
      rw [show (r : ℝ) + 1 + 3 / 2 = (r : ℝ) + 3 / 2 + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, moment_step, ih]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, hga, hgb]
    field_simp
    ring

theorem moment_T_identity {d : ℕ} (hd : 1 ≤ d) :
    (2 * (d : ℝ)) * (moment (2 * d - 2) - moment (2 * d)) = T d * moment (2 * d + 1) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : moment (2 * d - 2) = Real.sqrt Real.pi * Real.Gamma ((d : ℝ) - 1 / 2) /
      (2 * Real.Gamma (d : ℝ)) := by
    rw [show 2 * d - 2 = 2 * (d - 1) by omega, moment_even_gamma, Nat.cast_sub hd, Nat.cast_one]
    rw [show (d : ℝ) - 1 + 1 / 2 = (d : ℝ) - 1 / 2 by ring, sub_add_cancel]
  have hg : Real.Gamma ((d : ℝ) + 1 / 2) =
      ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) := by
    rw [show (d : ℝ) + 1 / 2 = (d : ℝ) - 1 / 2 + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hg1 : Real.Gamma ((d : ℝ) + 1) = (d : ℝ) * Real.Gamma (d : ℝ) :=
    Real.Gamma_add_one (by linarith)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hgd : Real.Gamma (d : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hgp : Real.Gamma ((d : ℝ) + 3 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  rw [hm, moment_even_gamma, moment_odd_gamma, T, hg, hg1]
  field_simp
  ring

/-- The full-dimensional parity bound, expressed with square roots instead of
real powers.  It is equivalent to the Gamma-ratio bound (3.9). -/
theorem epsilon_scaled_bound {E : Type*} (s : Finset E) {p : ℝ}
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 2 / 3) (hd : 2 ≤ s.card) :
    (s.card : ℝ) * epsilon s p <
      (T s.card / (2 * Real.sqrt 2 * Real.sqrt (2 * p) ^ 3)) * J s.card := by
  have hd0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hc : 0 < Real.sqrt (2 * p) := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hupper := epsilon_moment_upper s hp0 hp1 hd
  have hmoment := moment_T_identity (d := s.card) (by omega)
  have hlower := J_moment_lower s.card
  have hT : 0 < T s.card := T_pos (by omega)
  calc
    _ < (s.card : ℝ) * ((2 / (Real.pi * Real.sqrt (2 * p) ^ 3)) *
        (moment (2 * s.card - 2) - moment (2 * s.card))) :=
      mul_lt_mul_of_pos_left hupper hd0
    _ = (T s.card / (2 * Real.sqrt 2 * Real.sqrt (2 * p) ^ 3)) *
        ((2 * Real.sqrt 2 / Real.pi) * moment (2 * s.card + 1)) := by
      field_simp
      nlinarith [hmoment]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

theorem lazy_sqrt_constant :
    1 / (2 * Real.sqrt 2 * Real.sqrt (2 * ((2 : ℝ) / 3)) ^ 3) =
      3 * Real.sqrt 6 / 32 := by
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc2 : Real.sqrt (2 * ((2 : ℝ) / 3)) ^ 2 = (4 : ℝ) / 3 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs60 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hc0 : 0 < Real.sqrt (2 * ((2 : ℝ) / 3)) := Real.sqrt_pos.mpr (by norm_num)
  have hcross : Real.sqrt 2 * Real.sqrt (2 * ((2 : ℝ) / 3)) = 2 * Real.sqrt 6 / 3 := by
    have hh : (Real.sqrt 2 * Real.sqrt (2 * ((2 : ℝ) / 3))) ^ 2 = (8 : ℝ) / 3 := by
      rw [mul_pow, hs2, hc2]
      ring
    nlinarith [mul_pos hs0 hc0]
  have hden : 2 * Real.sqrt 2 * Real.sqrt (2 * ((2 : ℝ) / 3)) ^ 3 = 16 * Real.sqrt 6 / 9 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hc2]
    nlinarith [hcross]
  rw [hden]
  field_simp
  nlinarith

/-- The complete inequality (3.10), including its separately evaluated d=2 case. -/
theorem epsilon_standard_bound {E : Type*} (s : Finset E) (hd : 2 ≤ s.card) :
    epsilon s (1 / 2) < J s.card / (2 * (s.card : ℝ)) := by
  by_cases hd2 : s.card = 2
  · simpa only [hd2, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using epsilon_standard_two s hd2
  have hd3 : 3 ≤ s.card := by omega
  have hd0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have h := epsilon_scaled_bound s (p := 1 / 2) (by norm_num) (by norm_num) hd
  norm_num at h
  have hcoeff : T s.card / (2 * Real.sqrt 2) < (1 : ℝ) / 2 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [T_lt_sqrt_two hd3]
  have hmul := mul_lt_mul_of_pos_right hcoeff (J_pos s.card)
  apply (lt_div_iff₀ (by positivity : 0 < 2 * (s.card : ℝ))).2
  nlinarith

/-- The complete lazy-model parity compensation bound of Lemma 5.4. -/
theorem epsilon_lazy_bound {E : Type*} (s : Finset E) (hd : 2 ≤ s.card) :
    epsilon s (2 / 3) < 2 * J s.card / (7 * (s.card : ℝ)) := by
  by_cases hd2 : s.card = 2
  · have h := epsilon_lazy_two s hd2
    rw [hd2]
    norm_num
    nlinarith
  by_cases hd3 : s.card = 3
  · simpa only [hd3, Nat.cast_ofNat, show (7 : ℝ) * 3 = 21 by norm_num] using epsilon_lazy_three s hd3
  have hd4 : 4 ≤ s.card := by omega
  have hd0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have h := epsilon_scaled_bound s (p := 2 / 3) (by norm_num) (by norm_num) hd
  have hcoeff : T s.card / (2 * Real.sqrt 2 * Real.sqrt (2 * ((2 : ℝ) / 3)) ^ 3) < 2 / 7 := by
    rw [div_eq_mul_one_div, lazy_sqrt_constant, mul_comm]
    exact T_lazy_constant hd4
  have hmul := mul_lt_mul_of_pos_right hcoeff (J_pos s.card)
  apply (lt_div_iff₀ (by positivity : 0 < 7 * (s.card : ℝ))).2
  nlinarith

theorem finite_forest_strict_standard {Ω E : Type*} [DecidableEq E]
    (s : Finset Ω) (w : Ω → ℝ) (hw0 : ∀ ω ∈ s, 0 ≤ w ω)
    (hw1 : mean s w (fun _ => 1) = 1)
    (A : Ω → Finset E) (edges : Finset E) (q : Ω → ℕ)
    (hZq : ∀ ω ∈ s, (edges ∩ A ω).card ≤ q ω)
    (hqd : ∀ ω ∈ s, q ω ≤ edges.card) (hd : 2 ≤ edges.card)
    (hforest : ∀ F ∈ edges.powerset,
      (1 - (1 / 2 : ℝ)) ^ F.card ≤ FiniteComparison.forestMoment s w A F)
    (hdelta : 1 / (2 * (edges.card : ℝ)) ≤
      mean s w (fun ω => (q ω : ℝ)) - (1 - (1 / 2 : ℝ)) * edges.card) :
    mean s w (fun ω => b (edges.card - q ω)) < binomialMean edges (1 / 2) b := by
  have hcompare := finite_forest_path_comparison s w hw0 hw1 A edges q hZq hqd hd
    (1 / 2) hforest
  have ha : 0 ≤ mean s w (fun ω => parityError (edges.card - q ω)) :=
    Finset.sum_nonneg (fun ω hω => mul_nonneg (hw0 ω hω) (parityError_nonneg _))
  have he : epsilon edges (1 / 2) < (1 / (2 * (edges.card : ℝ))) * J edges.card := by
    convert epsilon_standard_bound edges hd using 1
    ring
  exact FiniteComparison.strict_comparison_from_surplus _ _ _ _ _ _ _
    hcompare ha (J_nonneg _) hdelta he

theorem finite_forest_strict_lazy {Ω E : Type*} [DecidableEq E]
    (s : Finset Ω) (w : Ω → ℝ) (hw0 : ∀ ω ∈ s, 0 ≤ w ω)
    (hw1 : mean s w (fun _ => 1) = 1)
    (A : Ω → Finset E) (edges : Finset E) (q : Ω → ℕ)
    (hZq : ∀ ω ∈ s, (edges ∩ A ω).card ≤ q ω)
    (hqd : ∀ ω ∈ s, q ω ≤ edges.card) (hd : 2 ≤ edges.card)
    (hforest : ∀ F ∈ edges.powerset,
      (1 - (2 / 3 : ℝ)) ^ F.card ≤ FiniteComparison.forestMoment s w A F)
    (hdelta : 2 / (7 * (edges.card : ℝ)) ≤
      mean s w (fun ω => (q ω : ℝ)) - (1 - (2 / 3 : ℝ)) * edges.card) :
    mean s w (fun ω => b (edges.card - q ω)) < binomialMean edges (2 / 3) b := by
  have hcompare := finite_forest_path_comparison s w hw0 hw1 A edges q hZq hqd hd
    (2 / 3) hforest
  have ha : 0 ≤ mean s w (fun ω => parityError (edges.card - q ω)) :=
    Finset.sum_nonneg (fun ω hω => mul_nonneg (hw0 ω hω) (parityError_nonneg _))
  have he : epsilon edges (2 / 3) < (2 / (7 * (edges.card : ℝ))) * J edges.card := by
    convert epsilon_lazy_bound edges hd using 1
    ring
  exact FiniteComparison.strict_comparison_from_surplus _ _ _ _ _ _ _
    hcompare ha (J_nonneg _) hdelta he

end GIRW.PathEnvelope
