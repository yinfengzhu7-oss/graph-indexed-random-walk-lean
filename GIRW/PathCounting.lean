import GIRW.PathWalk
import GIRW.BinaryCounting
import GIRW.PathEnvelope
import Mathlib.Tactic.Ring

namespace GIRW

abbrev StandardPath (n : ℕ) := RootedStandard (SimpleGraph.pathGraph (n + 1)) 0

noncomputable instance standardPath_fintype (n : ℕ) : Fintype (StandardPath n) := by
  let := rootedStandard_finite (SimpleGraph.pathGraph_connected n) (0 : Fin (n + 1))
  exact Fintype.ofFinite _

def NonnegativePath {n : ℕ} (f : StandardPath n) : Prop := ∀ i, 0 ≤ f.val i

noncomputable def endpointCount (n : ℕ) (z : ℤ) : ℤ := by
  classical
  exact ∑ f : StandardPath n, if f.val (Fin.last n) = z then 1 else 0

noncomputable def nonnegativeEndpointCount (n : ℕ) (z : ℤ) : ℤ := by
  classical
  exact ∑ f : StandardPath n, if f.val (Fin.last n) = z ∧ NonnegativePath f then 1 else 0

def pathLastBoolEquiv (n : ℕ) : StandardPath (n + 1) ≃ StandardPath n × Bool :=
  (pathLastStepEquiv n).trans (Equiv.prodCongr (Equiv.refl _) unitStepBoolEquiv)

@[simp] theorem pathLastBoolEquiv_symm_apply (n : ℕ) (f : StandardPath n) (b : Bool) :
    (pathLastBoolEquiv n).symm (f, b) = extendPath f (unitStepBoolEquiv.symm b) := rfl

@[simp] theorem unitStepBoolEquiv_symm_val (b : Bool) :
    (unitStepBoolEquiv.symm b).val = boolStep b := rfl

theorem nonnegative_extendPath {n : ℕ} (f : StandardPath n) (s : UnitStep) :
    NonnegativePath (extendPath f s) ↔ NonnegativePath f ∧ 0 ≤ f.val (Fin.last n) + s.val := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last (n + 1))⟩
  · rintro ⟨h, hs⟩ i
    induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using h i

theorem endpointCount_succ (n : ℕ) (z : ℤ) :
    endpointCount (n + 1) z = endpointCount n (z - 1) + endpointCount n (z + 1) := by
  classical
  unfold endpointCount
  rw [← (pathLastBoolEquiv n).symm.sum_comp]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Fintype.sum_bool, pathLastBoolEquiv_symm_apply, extendPath_last,
    unitStepBoolEquiv_symm_val]
  dsimp [boolStep]
  have h₁ : f.val (Fin.last n) + 1 = z ↔ f.val (Fin.last n) = z - 1 := by omega
  have h₂ : f.val (Fin.last n) + -1 = z ↔ f.val (Fin.last n) = z + 1 := by omega
  simp only [h₁, h₂]

theorem nonnegativeEndpointCount_succ (n : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    nonnegativeEndpointCount (n + 1) z =
      nonnegativeEndpointCount n (z - 1) + nonnegativeEndpointCount n (z + 1) := by
  classical
  unfold nonnegativeEndpointCount
  rw [← (pathLastBoolEquiv n).symm.sum_comp]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Fintype.sum_bool, pathLastBoolEquiv_symm_apply, extendPath_last,
    nonnegative_extendPath, unitStepBoolEquiv_symm_val]
  dsimp [boolStep]
  have h₁ : (f.val (Fin.last n) + 1 = z ∧ NonnegativePath f ∧
      0 ≤ f.val (Fin.last n) + 1) ↔ (f.val (Fin.last n) = z - 1 ∧ NonnegativePath f) := by
    constructor
    · rintro ⟨he, hn, _⟩
      exact ⟨by omega, hn⟩
    · rintro ⟨he, hn⟩
      exact ⟨by omega, hn, by omega⟩
  have h₂ : (f.val (Fin.last n) + -1 = z ∧ NonnegativePath f ∧
      0 ≤ f.val (Fin.last n) + -1) ↔ (f.val (Fin.last n) = z + 1 ∧ NonnegativePath f) := by
    constructor
    · rintro ⟨he, hn, _⟩
      exact ⟨by omega, hn⟩
    · rintro ⟨he, hn⟩
      exact ⟨by omega, hn, by omega⟩
  simp only [h₁, h₂]

theorem nonnegativeEndpointCount_neg (n : ℕ) {z : ℤ} (hz : z < 0) :
    nonnegativeEndpointCount n z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro f _
  have hn : ¬ (f.val (Fin.last n) = z ∧ NonnegativePath f) := by
    rintro ⟨h, hf⟩
    have hh := hf (Fin.last n)
    omega
  simp [hn]

def pathNegEquiv (n : ℕ) : StandardPath n ≃ StandardPath n where
  toFun f := ⟨fun i => -f.val i, isStandard_neg f.property.1, by simp [f.property.2]⟩
  invFun f := ⟨fun i => -f.val i, isStandard_neg f.property.1, by simp [f.property.2]⟩
  left_inv f := by apply Subtype.ext; funext i; exact neg_neg _
  right_inv f := by apply Subtype.ext; funext i; exact neg_neg _

theorem endpointCount_neg (n : ℕ) (z : ℤ) : endpointCount n (-z) = endpointCount n z := by
  classical
  unfold endpointCount
  apply Fintype.sum_equiv (pathNegEquiv n)
  intro f
  change (if f.val (Fin.last n) = -z then (1 : ℤ) else 0) =
    (if -f.val (Fin.last n) = z then 1 else 0)
  congr 1
  apply propext
  omega

theorem endpointCount_zero (z : ℤ) : endpointCount 0 z = if z = 0 then 1 else 0 := by
  classical
  unfold endpointCount
  have hlast (f : StandardPath 0) : f.val (Fin.last 0) = 0 := f.property.2
  simp only [hlast]
  rw [Finset.sum_const]
  have hcard : Fintype.card (StandardPath 0) = 1 := by
    rw [← Nat.card_eq_fintype_card, path_standard_card]
    rfl
  simp [hcard, eq_comm]

theorem nonnegativeEndpointCount_zero (z : ℤ) :
    nonnegativeEndpointCount 0 z = if z = 0 then 1 else 0 := by
  classical
  have hnn (f : StandardPath 0) : NonnegativePath f := by
    intro i
    have hi : i = 0 := by apply Fin.ext; have h := i.isLt; simp only [Fin.val_zero]; omega
    simp [hi, f.property.2]
  unfold nonnegativeEndpointCount
  simp only [hnn, and_true]
  exact endpointCount_zero z

/-- Reflection counting, proved from the exact walk recurrences including the boundary at zero. -/
theorem nonnegativeEndpointCount_reflection (n : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    nonnegativeEndpointCount n z = endpointCount n z - endpointCount n (z + 2) := by
  induction n generalizing z with
  | zero =>
    rw [nonnegativeEndpointCount_zero, endpointCount_zero, endpointCount_zero]
    have hn : z + 2 ≠ 0 := by omega
    simp [hn]
  | succ n ih =>
    rw [nonnegativeEndpointCount_succ n z hz, endpointCount_succ, endpointCount_succ]
    by_cases hz0 : z = 0
    · subst z
      rw [nonnegativeEndpointCount_neg n (by omega : (0 : ℤ) - 1 < 0)]
      norm_num only at *
      rw [ih 1 (by omega)]
      norm_num only
      rw [endpointCount_neg n 1]
      omega
    · rw [ih (z - 1) (by omega), ih (z + 1) (by omega)]
      have h₁ : z - 1 + 2 = z + 1 := by omega
      have h₂ : z + 1 + 2 = z + 2 + 1 := by omega
      have h₃ : z + 2 - 1 = z + 1 := by omega
      rw [h₁, h₂, h₃]
      omega

theorem standardPath_height_bound {n : ℕ} (f : StandardPath n) (i : Fin (n + 1)) :
    |f.val i| ≤ i.val := by
  induction i using Fin.induction with
  | zero => simp [f.property.2]
  | succ i ih =>
    have hs := abs_le.mp ((path_standard_iff_steps f.val).mp f.property.1 i).le
    have hp := abs_le.mp ih
    simp only [Fin.val_castSucc] at hp
    apply abs_le.mpr
    simp only [pathSteps] at hs
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

theorem endpointCount_outside (n : ℕ) {z : ℤ} (hz : (n : ℤ) < |z|) :
    endpointCount n z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro f _
  have he := standardPath_height_bound f (Fin.last n)
  have hn : f.val (Fin.last n) ≠ z := by intro h; simp only [h, Fin.val_last] at he; omega
  simp [hn]

theorem heightFromSteps_last {n : ℕ} (s : Fin n → ℤ) :
    heightFromSteps s (Fin.last n) = ∑ i, s i := by
  simp [heightFromSteps, Fin.is_lt]

theorem binaryPath_endpoint (n : ℕ) (s : Fin n → Bool) :
    ((pathStandardBoolEquiv n).symm s).val (Fin.last n) = signedBoolSum s := by
  change heightFromSteps (fun i => boolStep (s i)) (Fin.last n) = signedBoolSum s
  rw [heightFromSteps_last]
  rfl

theorem endpointCount_choose (n k : ℕ) :
    endpointCount n (2 * (k : ℤ) - n) = (n.choose k : ℤ) := by
  classical
  unfold endpointCount
  rw [← (pathStandardBoolEquiv n).symm.sum_comp]
  simp only [binaryPath_endpoint]
  have he := signedBoolSum_card n k
  rw [← he]
  simp [Fintype.card_subtype]

noncomputable def nonnegativePathCount (n : ℕ) : ℤ := by
  classical
  exact ∑ f : StandardPath n, if NonnegativePath f then 1 else 0

theorem nonnegativePathCount_eq_sum_endpoints (n : ℕ) :
    nonnegativePathCount n =
      ∑ j ∈ Finset.range (n + 1), nonnegativeEndpointCount n (j : ℤ) := by
  classical
  unfold nonnegativePathCount nonnegativeEndpointCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hn : NonnegativePath f
  · simp only [hn, and_true, ↓reduceIte]
    let j := (f.val (Fin.last n)).toNat
    have hj0 : 0 ≤ f.val (Fin.last n) := hn _
    have hj : (j : ℤ) = f.val (Fin.last n) := Int.toNat_of_nonneg hj0
    have hbound := (abs_le.mp (standardPath_height_bound f (Fin.last n))).2
    have hjmem : j ∈ Finset.range (n + 1) := by simp only [Finset.mem_range]; omega
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj
      have hne : f.val (Fin.last n) ≠ (b : ℤ) := by omega
      simp [hne]
    · intro hnot
      exact False.elim (hnot hjmem)
  · simp [hn]

theorem two_step_telescope (a : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (a j - a (j + 2))) =
      a 0 + a 1 - a (n + 1) - a (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem nonnegativePathCount_reflection (n : ℕ) :
    nonnegativePathCount n = endpointCount n 0 + endpointCount n 1 := by
  rw [nonnegativePathCount_eq_sum_endpoints]
  simp_rw [nonnegativeEndpointCount_reflection _ _ (Int.natCast_nonneg _)]
  have ht := two_step_telescope (fun j => endpointCount n (j : ℤ)) n
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at ht
  rw [ht]
  have h₁ : endpointCount n ((n : ℤ) + 1) = 0 :=
    endpointCount_outside n (by rw [abs_of_nonneg (by omega)]; omega)
  have h₂ : endpointCount n ((n : ℤ) + 2) = 0 :=
    endpointCount_outside n (by rw [abs_of_nonneg (by omega)]; omega)
  rw [h₁, h₂]
  omega

theorem standardPath_height_parity {n : ℕ} (f : StandardPath n) (i : Fin (n + 1)) :
    (f.val i - (i.val : ℤ)) % 2 = 0 := by
  induction i using Fin.induction with
  | zero => simp [f.property.2]
  | succ i ih =>
    have hs := (path_standard_iff_steps f.val).mp f.property.1 i
    have hb := abs_le.mp hs.le
    have hn : pathSteps f.val i ≠ 0 := by intro h; simp [h] at hs
    simp only [pathSteps] at hb hn
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega

theorem endpointCount_wrong_parity (n : ℕ) (z : ℤ) (hz : (z - n) % 2 ≠ 0) :
    endpointCount n z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro f _
  have hf := standardPath_height_parity f (Fin.last n)
  have hn : f.val (Fin.last n) ≠ z := by intro h; simp only [h, Fin.val_last] at hf; contradiction
  simp [hn]

theorem nonnegativePathCount_even (k : ℕ) :
    nonnegativePathCount (2 * k) = ((2 * k).choose k : ℤ) := by
  rw [nonnegativePathCount_reflection,
    endpointCount_wrong_parity (2 * k) 1 (by omega), add_zero]
  convert endpointCount_choose (2 * k) k using 1 <;> push_cast <;> ring

theorem nonnegativePathCount_odd (k : ℕ) :
    nonnegativePathCount (2 * k + 1) = ((2 * k + 1).choose (k + 1) : ℤ) := by
  rw [nonnegativePathCount_reflection,
    endpointCount_wrong_parity (2 * k + 1) 0 (by omega), zero_add]
  convert endpointCount_choose (2 * k + 1) (k + 1) using 1 <;> push_cast <;> ring

/-- The exact probability of staying nonnegative is the analytic increment (3.3). -/
theorem nonnegativePathCount_probability (n : ℕ) :
    (nonnegativePathCount n : ℝ) / (2 : ℝ) ^ n = PathEnvelope.increment n := by
  have hp : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hp with hp | hp
  · rw [hp, nonnegativePathCount_even]
    have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
    simp only [PathEnvelope.increment, hdiv, Nat.centralBinom, Int.cast_natCast]
    congr 1
    rw [pow_mul]
    norm_num
  · rw [hp, nonnegativePathCount_odd]
    have hdiv : (2 * (n / 2) + 1 + 1) / 2 = n / 2 + 1 := by omega
    simp only [PathEnvelope.increment, hdiv, Int.cast_natCast]
    let k := n / 2
    have hchoose : Nat.centralBinom (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
      rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Nat.choose_succ_succ]
      have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa only [show 2 * k + 1 - k = k + 1 by omega] using h.symm
      rw [hsym]
      simp only [Nat.succ_eq_add_one]
      omega
    change ((2 * k + 1).choose (k + 1) : ℝ) / 2 ^ (2 * k + 1) =
      (Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)
    rw [hchoose]
    push_cast
    rw [pow_add, pow_mul, pow_succ]
    norm_num
    ring

end GIRW
