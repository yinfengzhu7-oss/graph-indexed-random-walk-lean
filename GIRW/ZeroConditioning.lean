import GIRW.ZeroContraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace GIRW

open scoped BigOperators

/-- The conditional mean on a finite fibre, with value zero for empty fibres. -/
noncomputable def finiteFiberMean {α I : Type*} [Fintype α]
    (classify : α → I) (r : α → ℝ) (i : I) : ℝ := by
  classical
  exact (∑ x : {x // classify x = i}, r x.val) /
    (Fintype.card {x // classify x = i} : ℝ)

theorem finiteFiberMean_mul_card {α I : Type*} [Fintype α] [DecidableEq I]
    (classify : α → I) (r : α → ℝ) (i : I) :
    finiteFiberMean classify r i * (Nat.card {x // classify x = i} : ℝ) =
      ∑ x : {x // classify x = i}, r x.val := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases hn : Fintype.card {x // classify x = i} = 0
  · haveI : IsEmpty {x // classify x = i} := Fintype.card_eq_zero_iff.mp hn
    simp [finiteFiberMean]
  · unfold finiteFiberMean
    have hn' : (Fintype.card {x // classify x = i} : ℝ) ≠ 0 := by exact_mod_cast hn
    convert div_mul_cancel₀ (∑ x : {x // classify x = i}, r x.val) hn' using 1 <;>
      congr <;> exact Subsingleton.elim _ _

/-- Finite disintegration for any weight depending only on the conditioning
statistic. No independence or unproved probabilistic rule is assumed. -/
theorem weighted_sum_finiteFiberMean {α I : Type*} [Fintype α] [Fintype I]
    (classify : α → I) (r : α → ℝ) (w : I → ℝ) :
    (∑ x, w (classify x) * r x) =
      ∑ x, w (classify x) * finiteFiberMean classify r (classify x) := by
  classical
  rw [← Fintype.sum_fiberwise classify (fun x => w (classify x) * r x),
    ← Fintype.sum_fiberwise classify (fun x => w (classify x) * finiteFiberMean classify r (classify x))]
  apply Finset.sum_congr rfl
  intro i _
  have hleft : (∑ x : {x // classify x = i}, w (classify x.val) * r x.val) =
      w i * ∑ x : {x // classify x = i}, r x.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [x.property]
  have hright : (∑ x : {x // classify x = i},
      w (classify x.val) * finiteFiberMean classify r (classify x.val)) =
      (Nat.card {x // classify x = i} : ℝ) * (w i * finiteFiberMean classify r i) := by
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _x : {x // classify x = i}, w i * finiteFiberMean classify r i := by
        apply Finset.sum_congr rfl
        intro x _
        rw [x.property]
      _ = _ := by simp
  rw [hleft, hright, ← finiteFiberMean_mul_card classify r i]
  ring

noncomputable def weightedLazyRange [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (w : SimpleGraph V → ℝ) : ℝ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  exact (∑ f : RootedLazy G o, w (zeroGraph G f.val) * (heightRange o f.val : ℝ)) /
    ∑ f : RootedLazy G o, w (zeroGraph G f.val)

noncomputable def weightedZeroQuotientRange [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (w : SimpleGraph V → ℝ) : ℝ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  exact (∑ f : RootedLazy G o, w (zeroGraph G f.val) * zeroQuotientExpectation G hc o f) /
    ∑ f : RootedLazy G o, w (zeroGraph G f.val)

/-- Equation (2.1), including arbitrary positive weights depending only on the
full zero set. The algebraic identity also holds for signed or zero weights. -/
theorem weighted_zero_contraction_identity [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (w : SimpleGraph V → ℝ) :
    weightedLazyRange G hc o w = weightedZeroQuotientRange G hc o w := by
  classical
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  have hh (f : RootedLazy G o) :
      finiteFiberMean (fun g : RootedLazy G o => zeroGraph G g.val)
          (fun g => (heightRange o g.val : ℝ)) (zeroGraph G f.val) =
        zeroQuotientExpectation G hc o f := by
    letI := Fintype.ofFinite (ZeroFiber G o f)
    rw [← zeroFiberExpectation_eq_quotient G hc o f]
    unfold finiteFiberMean zeroFiberExpectation
    congr 1
    · convert (Fintype.sum_equiv (Equiv.refl (ZeroFiber G o f))
        (fun g => (heightRange o g.val.val : ℝ))
        (fun g => (heightRange o g.val.val : ℝ)) (fun _ => rfl)) using 1 <;>
        congr <;> exact Subsingleton.elim _ _
    · exact congrArg Nat.cast (Fintype.card_congr (Equiv.refl (ZeroFiber G o f)))
  unfold weightedLazyRange weightedZeroQuotientRange
  congr 1
  rw [weighted_sum_finiteFiberMean (fun g : RootedLazy G o => zeroGraph G g.val)
    (fun g => (heightRange o g.val : ℝ)) w]
  apply Finset.sum_congr rfl
  intro f _
  rw [hh]

/-- The unweighted special case used in §5. -/
theorem lazyExpectation_zero_contraction [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) :
    lazyExpectation G hc o = weightedZeroQuotientRange G hc o (fun _ => 1) := by
  rw [← weighted_zero_contraction_identity]
  unfold lazyExpectation weightedLazyRange
  simp

end GIRW
