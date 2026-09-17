import GIRW.LazyPath
import Mathlib.Data.Nat.Choose.Sum

namespace GIRW

open scoped Classical BigOperators

def finConsEquiv (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun s := (s 0, fun i => s i.succ)
  invFun t := Fin.cons t.1 t.2
  left_inv s := by
    funext i
    induction i using Fin.cases <;> rfl
  right_inv t := rfl

theorem sum_fin_cons {α : Type*} [Fintype α] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ) :
    (∑ s, f s) = ∑ a : α, ∑ t : Fin n → α, f (Fin.cons a t) := by
  calc
    _ = ∑ t : α × (Fin n → α), f (Fin.cons t.1 t.2) :=
      (Fintype.sum_equiv (finConsEquiv n α).symm _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

abbrev BinaryWord := (k : ℕ) × (Fin k → Bool)

def prependBinary (a : Bool) (s : BinaryWord) : BinaryWord :=
  ⟨s.1 + 1, Fin.cons a s.2⟩

noncomputable def binaryWordSum (k : ℕ) (F : BinaryWord → ℝ) : ℝ :=
  ∑ s : Fin k → Bool, F ⟨k, s⟩

theorem binaryWordSum_succ (k : ℕ) (F : BinaryWord → ℝ) :
    binaryWordSum (k + 1) F =
      binaryWordSum k (fun s => F (prependBinary false s)) +
      binaryWordSum k (fun s => F (prependBinary true s)) := by
  unfold binaryWordSum
  rw [sum_fin_cons]
  simp [prependBinary, add_comm]

noncomputable def erasedWordSum (n : ℕ) (F : BinaryWord → ℝ) : ℝ :=
  ∑ s : Fin n → Option Bool, F (eraseZeroSteps s)

@[simp] theorem eraseZeroSteps_cons_none {n : ℕ} (s : Fin n → Option Bool) :
    eraseZeroSteps (Fin.cons none s) = eraseZeroSteps s := rfl

@[simp] theorem eraseZeroSteps_cons_some {n : ℕ} (s : Fin n → Option Bool) (b : Bool) :
    eraseZeroSteps (Fin.cons (some b) s) = prependBinary b (eraseZeroSteps s) := rfl

theorem erasedWordSum_succ (n : ℕ) (F : BinaryWord → ℝ) :
    erasedWordSum (n + 1) F = erasedWordSum n F +
      erasedWordSum n (fun s => F (prependBinary false s)) +
      erasedWordSum n (fun s => F (prependBinary true s)) := by
  unfold erasedWordSum
  rw [sum_fin_cons]
  simp only [Fintype.sum_option, Fintype.sum_bool, eraseZeroSteps_cons_none,
    eraseZeroSteps_cons_some]
  ring

theorem erasedWordSum_binomial (n : ℕ) (F : BinaryWord → ℝ) :
    erasedWordSum n F =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * binaryWordSum k F := by
  induction n generalizing F with
  | zero =>
    simp only [erasedWordSum, binaryWordSum, eraseZeroSteps, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    simp only [Fintype.sum_unique]
    congr 2
  | succ n ih =>
    rw [erasedWordSum_succ, ih, ih, ih,
      Finset.sum_choose_succ_mul (fun k _ => binaryWordSum k F) n]
    simp_rw [binaryWordSum_succ, mul_add]
    rw [Finset.sum_add_distrib]
    ring

theorem binaryWordSum_range (k : ℕ) :
    binaryWordSum k (fun s => (boolWalkRange s.2 : ℝ)) =
      (2 : ℝ) ^ k * PathEnvelope.b k := by
  have h := path_expectation_eq_binary_average k
  rw [standard_path_expectation_eq_b] at h
  unfold binaryWordSum
  apply (eq_div_iff (by positivity : (2 : ℝ) ^ k ≠ 0)).mp at h
  linarith

theorem lazy_path_expectation_choose (n : ℕ) :
    lazyExpectation (SimpleGraph.pathGraph (n + 1))
      (SimpleGraph.pathGraph_connected n) 0 =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (2 : ℝ) ^ k * PathEnvelope.b k) / 3 ^ n := by
  letI := rootedLazy_finite (SimpleGraph.pathGraph_connected n) (0 : Fin (n + 1))
  letI := Fintype.ofFinite (RootedLazy (SimpleGraph.pathGraph (n + 1)) 0)
  have hsum : (∑ f : RootedLazy (SimpleGraph.pathGraph (n + 1)) 0,
      (heightRange 0 f.val : ℝ)) =
      erasedWordSum n (fun s => (boolWalkRange s.2 : ℝ)) := by
    unfold erasedWordSum
    apply Fintype.sum_equiv (pathLazyOptionEquiv n)
    intro f
    have h := lazy_range_erase ((pathLazyOptionEquiv n) f)
    simpa using congrArg (fun z : ℤ => (z : ℝ)) h
  unfold lazyExpectation
  rw [hsum, ← Nat.card_eq_fintype_card, path_lazy_card, erasedWordSum_binomial]
  simp_rw [binaryWordSum_range, mul_assoc]
  norm_cast

theorem binomialMean_choose {E : Type*} (s : Finset E) (p : ℝ) (f : ℕ → ℝ) :
    PathEnvelope.binomialMean s p f =
      ∑ k ∈ Finset.range (s.card + 1),
        (s.card.choose k : ℝ) * (p ^ k * (1 - p) ^ (s.card - k) * f k) := by
  unfold PathEnvelope.binomialMean PathEnvelope.mean PathEnvelope.binomialWeight
  simpa only [nsmul_eq_mul] using
    (Finset.sum_powerset_apply_card (fun k => p ^ k * (1 - p) ^ (s.card - k) * f k)
      (x := s))

/-- The actual lazy path mean is the binomial mixture in manuscript (5.2).
This uses a bijection to three-valued increments and exact zero-step erasure. -/
theorem lazy_path_expectation_eq_binomial {E : Type*} (s : Finset E) :
    lazyExpectation (SimpleGraph.pathGraph (s.card + 1))
      (SimpleGraph.pathGraph_connected s.card) 0 =
      PathEnvelope.binomialMean s (2 / 3) PathEnvelope.b := by
  rw [lazy_path_expectation_choose, binomialMean_choose, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ s.card := by simpa using Finset.mem_range.mp hk
  have hpow : (3 : ℝ) ^ k * 3 ^ (s.card - k) = 3 ^ s.card := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, div_pow, div_pow, one_pow]
  field_simp
  linear_combination (s.card.choose k : ℝ) * PathEnvelope.b k * hpow

end GIRW
