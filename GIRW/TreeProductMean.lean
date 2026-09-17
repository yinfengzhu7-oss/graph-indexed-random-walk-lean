import GIRW.TreeIncrements
import GIRW.BinomialBalancing
import Mathlib.Data.Fintype.Option

namespace GIRW

open scoped Classical BigOperators
open PathEnvelope

theorem nonzeroCount_eq_sum {E : Type*} [Fintype E] (s : E → Option Bool) :
    nonzeroCount s = ∑ e, if (s e).isSome then 1 else 0 := by
  unfold nonzeroCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem nonzeroCount_option {E : Type*} [Fintype E] (s : Option E → Option Bool) :
    nonzeroCount s = (if (s none).isSome then 1 else 0) +
      nonzeroCount (fun e => s (some e)) := by
  simp only [nonzeroCount_eq_sum, Fintype.sum_option]

noncomputable def optionEdgeWeight (l : ℝ) (z : Option Bool) : ℝ :=
  match z with | none => l | some _ => 1

theorem optionEdgeWeight_one (z : Option Bool) : optionEdgeWeight 1 z = 1 := by
  cases z <;> rfl

noncomputable def stepMean {E : Type*} [Fintype E] (l : E → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ s : E → Option Bool, (∏ e, optionEdgeWeight (l e) (s e)) * f (nonzeroCount s)

theorem stepMean_reindex {E E' : Type*} [Fintype E] [Fintype E'] (e : E ≃ E')
    (l : E' → ℝ) (f : ℕ → ℝ) :
    stepMean (l ∘ e) f = stepMean l f := by
  unfold stepMean
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Option Bool)))
  intro s
  congr 1
  · apply Fintype.prod_equiv e
    intro i
    simp
  · congr 1
    simp only [nonzeroCount_eq_sum]
    apply Fintype.sum_equiv e
    intro i
    simp

theorem stepMean_empty (l : PEmpty → ℝ) (f : ℕ → ℝ) : stepMean l f = f 0 := by
  simp [stepMean, nonzeroCount]

theorem stepMean_option {E : Type*} [Fintype E] (l : Option E → ℝ) (f : ℕ → ℝ) :
    stepMean l f = l none * stepMean (fun e => l (some e)) f +
      2 * stepMean (fun e => l (some e)) (fun k => f (k + 1)) := by
  classical
  letI : DecidableEq (Option E) := Classical.decEq _
  unfold stepMean
  trans ∑ p : Option Bool × (E → Option Bool),
    (∏ e, optionEdgeWeight (l e) (Option.casesOn e p.1 p.2)) *
      f (nonzeroCount (fun e => Option.casesOn e p.1 p.2))
  · apply Fintype.sum_equiv (Equiv.piOptionEquivProd :
      (Option E → Option Bool) ≃ Option Bool × (E → Option Bool))
    intro s
    have he : (fun e => Option.casesOn e (s none) (fun i => s (some i))) = s := by
      funext e
      cases e <;> rfl
    change _ = (∏ e, optionEdgeWeight (l e) ((fun e => Option.casesOn e (s none)
      (fun i => s (some i))) e)) * f (nonzeroCount (fun e => Option.casesOn e (s none)
      (fun i => s (some i))))
    rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool, Fintype.prod_option,
    nonzeroCount_option, optionEdgeWeight,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
    ite_true, zero_add, one_mul]
  simp_rw [Nat.add_comm 1, mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem stepMean_mass {E : Type*} [Fintype E] (l : E → ℝ) :
    stepMean l (fun _ => 1) = ∏ e, (l e + 2) := by
  simp only [stepMean, mul_one]
  rw [← Fintype.prod_sum]
  congr 1
  funext e
  simp [optionEdgeWeight, Fintype.sum_bool]

theorem binomialMean_mono_function {E : Type*} (T : Finset E) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℕ → ℝ} (hfg : ∀ k, f k ≤ g k) :
    binomialMean T p f ≤ binomialMean T p g := by
  apply Finset.sum_le_sum
  intro F _
  exact mul_le_mul_of_nonneg_left (hfg F.card) (binomialWeight_nonneg T F hp0 hp1)

theorem stepMean_uniform {E : Type*} [Fintype E] (f : ℕ → ℝ) :
    stepMean (fun _ : E => 1) f = (3 : ℝ) ^ Fintype.card E *
      binomialMean (Finset.range (Fintype.card E)) (2 / 3) f := by
  refine Fintype.induction_empty_option
    (P := fun E => ∀ f : ℕ → ℝ, stepMean (fun _ : E => 1) f =
      (3 : ℝ) ^ Fintype.card E * binomialMean (Finset.range (Fintype.card E)) (2 / 3) f)
    (fun E E' _ e ih => ?_) ?_ (fun E _ ih => ?_) E f
  · letI := Fintype.ofEquiv E' e.symm
    intro f
    rw [← stepMean_reindex e (fun _ => 1), ← Fintype.card_congr e]
    exact ih f
  · intro f
    simp [stepMean_empty, binomialMean, mean, binomialWeight]
  · intro f
    rw [stepMean_option, ih f, ih (fun k => f (k + 1)), Fintype.card_option,
      pow_succ, Finset.range_add_one, binomialMean_insert _ _ (by simp)]
    ring

theorem stepMean_le_half_binomial {E : Type*} [Fintype E] (l : E → ℝ)
    (hl : ∀ e, 2 ≤ l e) (f : ℕ → ℝ) (hf : Monotone f) :
    stepMean l f ≤ (∏ e, (l e + 2)) *
      binomialMean (Finset.range (Fintype.card E)) (1 / 2) f := by
  refine Fintype.induction_empty_option
    (P := fun E => ∀ (l : E → ℝ), (∀ e, 2 ≤ l e) → ∀ (f : ℕ → ℝ), Monotone f →
      stepMean l f ≤ (∏ e, (l e + 2)) *
      binomialMean (Finset.range (Fintype.card E)) (1 / 2) f)
    (fun E E' _ e ih => ?_) ?_ (fun E _ ih => ?_) E l hl f hf
  · letI := Fintype.ofEquiv E' e.symm
    intro l hl f hf
    rw [← stepMean_reindex e l, ← Fintype.card_congr e, ← e.prod_comp (fun i => l i + 2)]
    exact ih (l ∘ e) (fun i => hl (e i)) f hf
  · intro l hl f hf
    simp [stepMean_empty, binomialMean, mean, binomialWeight]
  · intro l hl f hf
    rw [stepMean_option, Fintype.prod_option, Fintype.card_option,
      Finset.range_add_one, binomialMean_insert _ _ (by simp)]
    have h0 : 0 ≤ l none := (by norm_num : (0 : ℝ) ≤ 2).trans (hl none)
    have hw : 0 ≤ ∏ e : E, (l (some e) + 2) := Finset.prod_nonneg (fun e _ => by linarith [hl (some e)])
    have h1 := ih (fun e => l (some e)) (fun e => hl (some e)) f hf
    have h2 := ih (fun e => l (some e)) (fun e => hl (some e))
      (fun k => f (k + 1)) (fun a b hab => hf (Nat.add_le_add_right hab 1))
    have hm := binomialMean_mono_function (Finset.range (Fintype.card E))
      (p := (1 : ℝ) / 2) (by norm_num) (by norm_num) (fun k => hf (Nat.le_add_right k 1))
    have hprod := mul_nonneg (sub_nonneg.mpr (hl none)) (mul_nonneg hw (sub_nonneg.mpr hm))
    nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]

theorem option_count_uniform_mean {E : Type*} [Fintype E] (f : ℕ → ℝ) :
    (∑ s : E → Option Bool, f (nonzeroCount s)) / (3 : ℝ) ^ Fintype.card E =
      binomialMean (Finset.univ : Finset E) (2 / 3) f := by
  have h := stepMean_uniform (E := E) f
  simp only [stepMean, optionEdgeWeight_one, Finset.prod_const_one, one_mul] at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]
  rw [binomialMean_eq_range (Finset.univ : Finset E), Finset.card_univ]

theorem weighted_option_count_mean_le_half {E : Type*} [Fintype E] (l : E → ℝ)
    (hl : ∀ e, 2 ≤ l e) (f : ℕ → ℝ) (hf : Monotone f) :
    stepMean l f / stepMean l (fun _ => 1) ≤
      binomialMean (Finset.univ : Finset E) (1 / 2) f := by
  have hp : 0 < ∏ e, (l e + 2) := Finset.prod_pos fun e _ => by linarith [hl e]
  rw [stepMean_mass, div_le_iff₀ hp, binomialMean_eq_range, Finset.card_univ, mul_comm]
  exact stepMean_le_half_binomial l hl f hf

end GIRW
