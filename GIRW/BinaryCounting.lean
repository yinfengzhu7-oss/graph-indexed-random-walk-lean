import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace GIRW

def binarySupport {n : ℕ} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = true)

def binarySupportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := binarySupport
  invFun t i := decide (i ∈ t)
  left_inv s := by
    funext i
    cases hs : s i <;> simp [binarySupport, hs]
  right_inv t := by
    ext i
    simp [binarySupport]

def signedBoolSum {n : ℕ} (s : Fin n → Bool) : ℤ :=
  ∑ i, if s i then 1 else -1

theorem signedBoolSum_eq_support {n : ℕ} (s : Fin n → Bool) :
    signedBoolSum s = 2 * ((binarySupport s).card : ℤ) - n := by
  unfold signedBoolSum
  have he (i : Fin n) : (if s i then (1 : ℤ) else -1) =
      2 * (if s i then (1 : ℤ) else 0) - 1 := by cases s i <;> decide
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [binarySupport, Finset.sum_ite]

def binarySumEquiv (n k : ℕ) :
    {s : Fin n → Bool // signedBoolSum s = 2 * (k : ℤ) - n} ≃
      {t : Finset (Fin n) // t.card = k} :=
  (binarySupportEquiv n).subtypeEquiv (fun s => by
    change signedBoolSum s = 2 * (k : ℤ) - n ↔ (binarySupport s).card = k
    rw [signedBoolSum_eq_support]
    omega)

/-- Exact binomial counting for a simple random walk's terminal height. -/
theorem signedBoolSum_card (n k : ℕ) :
    Fintype.card {s : Fin n → Bool // signedBoolSum s = 2 * (k : ℤ) - n} = n.choose k := by
  rw [Fintype.card_congr (binarySumEquiv n k), Fintype.card_finset_len, Fintype.card_fin]

/-- Exact number of balanced sign assignments on an even cycle. -/
theorem balanced_binary_card (k : ℕ) :
    Fintype.card {s : Fin (2 * k) → Bool // signedBoolSum s = 0} = (2 * k).choose k := by
  convert signedBoolSum_card (2 * k) k using 1 <;> simp

end GIRW
