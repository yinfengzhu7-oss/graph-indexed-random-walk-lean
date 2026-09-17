import GIRW.GraphModel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Constant boundary comparison: complete integer-height theorem

This file proves manuscript Lemma 4.1. The proof is equivalent to its
finite-Fourier proof but uses real Gram factors: the concrete edge kernel is
the autocorrelation of a two-point function. Finite products and subgroup
summation give the finite-group boundary comparison by Cauchy--Schwarz.

The integer passage is also proved here. For a modulus exceeding twice the
number of vertices plus two, reduction is injective for every prescribed
integer boundary. Every positive-weight zero-boundary cyclic configuration
lifts, using short paths to the boundary and a no-wraparound argument. Only
the zero-boundary lift needs to be surjective. Thus no bound on the oscillation
of the prescribed nonconstant boundary is needed.

`constant_boundary_maximizes` uses the actual `SimpleGraph.edgeSet`, not an
abstract nonnegative Fourier expansion or an assumed lifting bijection.
-/

open scoped BigOperators
namespace GIRW

/-- A finite Gram representation for a translation-invariant real kernel. -/
def HasFiniteGram {A : Type*} [AddGroup A] (w : A → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (p : A → T → ℝ),
    ∀ x y, w (x - y) = ∑ t, p x t * p y t

/-- Summation over a subgroup preserves the maximum at the identity. -/
theorem gram_subgroup_sum_le {A : Type*} [AddCommGroup A] [Fintype A]
    (w : A → ℝ) (hw : HasFiniteGram w) (H : AddSubgroup A) [Fintype H]
    (x : A) : (∑ h : H, w (x + h)) ≤ ∑ h : H, w h := by
  classical
  obtain ⟨T, hT, p, hp⟩ := hw
  letI := hT
  let P : A → T → ℝ := fun a t => ∑ h : H, p (a + h) t
  have double (a b : A) :
      (∑ t, P a t * P b t) =
        (Fintype.card H : ℝ) * ∑ h : H, w (a - b + h) := by
    calc
      (∑ t, P a t * P b t) =
          ∑ k : H, ∑ h : H, w ((a + h) - (b + k)) := by
        simp only [P, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        exact (hp _ _).symm
      _ = ∑ k : H, ∑ h : H, w (a - b + h) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Fintype.sum_equiv (Equiv.subRight k)
        intro h
        congr 1
        simp only [Equiv.subRight_apply, AddSubgroup.coe_sub]
        abel
      _ = (Fintype.card H : ℝ) * ∑ h : H, w (a - b + h) := by simp
  have diag (a : A) : (∑ t, P a t ^ 2) =
      (Fintype.card H : ℝ) * ∑ h : H, w h := by
    simpa only [sub_self, zero_add, pow_two] using double a a
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P x) (P 0)
  rw [double, diag, diag] at hcs
  simp only [sub_zero] at hcs
  have hz : 0 ≤ (Fintype.card H : ℝ) * ∑ h : H, w h := by
    rw [← diag 0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : (Fintype.card H : ℝ) * (∑ h : H, w (x + h)) ≤
      (Fintype.card H : ℝ) * ∑ h : H, w h := by nlinarith
  exact (mul_le_mul_iff_right₀ hc).mp hh

theorem autocorrelation_hasFiniteGram {A : Type} [AddCommGroup A] [Fintype A]
    (q : A → ℝ) : HasFiniteGram (fun d => ∑ t, q t * q (t + d)) := by
  classical
  refine ⟨A, inferInstance, fun x t => q (t + x), ?_⟩
  intro x y
  symm
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro t
  change q (t + x) * q (t + y) = q (t + y) * q (t + y + (x - y))
  have he : t + y + (x - y) = t + x := by abel
  rw [he, mul_comm]

theorem product_hasFiniteGram {A : Type*} [AddCommGroup A]
    {E : Type} [Fintype E] {B : Type} [AddCommGroup B]
    (d : E → A →+ B) (w : E → B → ℝ) (hw : ∀ e, HasFiniteGram (w e)) :
    HasFiniteGram (fun x => ∏ e, w e (d e x)) := by
  classical
  choose T inst p hp using hw
  letI : ∀ e, Fintype (T e) := inst
  refine ⟨(e : E) → T e, inferInstance, fun x t => ∏ e, p e (d e x) (t e), ?_⟩
  intro x y
  simp only [map_sub, hp]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.prod_mul_distrib

/-- Coefficients of a real square root of the nearest-neighbour edge kernel. -/
noncomputable def edgeRootA (lam : ℝ) : ℝ :=
  (Real.sqrt (lam + 2) + Real.sqrt (lam - 2)) / 2

noncomputable def edgeRootB (lam : ℝ) : ℝ :=
  (Real.sqrt (lam + 2) - Real.sqrt (lam - 2)) / 2

theorem edgeRoot_mul {lam : ℝ} (hlam : 2 ≤ lam) : edgeRootA lam * edgeRootB lam = 1 := by
  have hp := Real.sq_sqrt (show 0 ≤ lam + 2 by linarith)
  have hm := Real.sq_sqrt (show 0 ≤ lam - 2 by linarith)
  dsimp [edgeRootA, edgeRootB]
  nlinarith

theorem edgeRoot_sq {lam : ℝ} (hlam : 2 ≤ lam) :
    edgeRootA lam ^ 2 + edgeRootB lam ^ 2 = lam := by
  have hp := Real.sq_sqrt (show 0 ≤ lam + 2 by linarith)
  have hm := Real.sq_sqrt (show 0 ≤ lam - 2 by linarith)
  dsimp [edgeRootA, edgeRootB]
  nlinarith

/-- The three-point edge interaction, on any additive group. -/
noncomputable def nearestWeight {A : Type*} [AddGroup A] (g : A) (lam : ℝ) (d : A) : ℝ := by
  classical
  exact if d = 0 then lam else if d = g ∨ d = -g then 1 else 0

theorem nearestWeight_hasFiniteGram {A : Type} [AddCommGroup A] [Fintype A]
    (g : A) (hg : g ≠ 0) (hgneg : g ≠ -g) (lam : ℝ) (hlam : 2 ≤ lam) :
    HasFiniteGram (nearestWeight g lam) := by
  classical
  let a := edgeRootA lam
  let b := edgeRootB lam
  let q : A → ℝ := fun t => (if t = 0 then a else 0) + (if t = g then b else 0)
  have hab : a * b = 1 := edgeRoot_mul hlam
  have habsq : a * a + b * b = lam := by simpa only [pow_two] using edgeRoot_sq hlam
  have hq (d : A) : (∑ t, q t * q (t + d)) = a * q d + b * q (g + d) := by
    simp only [q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp
  have hid : (fun d => ∑ t, q t * q (t + d)) = nearestWeight g lam := by
    funext d
    rw [hq]
    have hng : -g ≠ 0 := neg_ne_zero.mpr hg
    by_cases hd : d = 0
    · subst d
      simpa [q, nearestWeight, hg, Ne.symm hg, mul_add] using habsq
    by_cases hdg : d = g
    · subst d
      have hgg : g + g ≠ 0 := by
        intro he
        exact hgneg (eq_neg_iff_add_eq_zero.mpr he)
      have hggg : g + g ≠ g := by
        intro he
        apply hg
        exact add_left_cancel (show g + g = g + 0 by simpa using he)
      simpa [q, nearestWeight, hg, hgg, hggg] using hab
    by_cases hdn : d = -g
    · subst d
      simpa [q, nearestWeight, hg, Ne.symm hg, hng, Ne.symm hgneg, mul_comm] using hab
    · have hgd0 : g + d ≠ 0 := by
        intro he
        apply hdn
        exact eq_neg_of_add_eq_zero_right he
      have hgdg : g + d ≠ g := by
        intro he
        apply hd
        exact add_left_cancel (show g + d = g + 0 by simpa using he)
      simp [q, nearestWeight, hd, hdg, hdn, hgd0, hgdg]
  rw [← hid]
  exact autocorrelation_hasFiniteGram q

/-- Oriented incidence map; orientations are arbitrary and carry no assumptions. -/
def edgeDifference {V A : Type*} [AddCommGroup A] (u v : V) : (V → A) →+ A where
  toFun x := x u - x v
  map_zero' := sub_self _
  map_add' x y := by simp only [Pi.add_apply]; abel

def boundaryZeroSubgroup {V A : Type*} [AddCommGroup A] (U : Set V) :
    AddSubgroup (V → A) where
  carrier := {x | ∀ v ∈ U, x v = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy v hv; simp [hx v hv, hy v hv]
  neg_mem' := by intro x hx v hv; simp [hx v hv]

def BoundaryAssignments {V A : Type*} (U : Set V) (h : V → A) :=
  {x : V → A // ∀ v ∈ U, x v = h v}

instance boundaryAssignments_finite {V A : Type*} [Finite V] [Finite A]
    (U : Set V) (h : V → A) : Finite (BoundaryAssignments U h) := by
  unfold BoundaryAssignments
  infer_instance

def boundaryShiftEquiv {V A : Type*} [AddCommGroup A] (U : Set V) (h : V → A) :
    boundaryZeroSubgroup (A := A) U ≃ BoundaryAssignments U h where
  toFun x := ⟨h + x, by intro v hv; simp [x.property v hv]⟩
  invFun x := ⟨x.val - h, by intro v hv; simp [x.property v hv]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- The full finite-group graph partition function, with exactly the prescribed boundary. -/
noncomputable def groupBoundaryPartition {V E A : Type} [Fintype V] [Fintype E]
    [Fintype A] [AddCommGroup A] (s t : E → V) (g : A) (lam : E → ℝ)
    (U : Set V) (h : V → A) : ℝ := by
  letI := Fintype.ofFinite (BoundaryAssignments U h)
  exact ∑ x : BoundaryAssignments U h, ∏ e, nearestWeight g (lam e) (x.val (s e) - x.val (t e))

/-- Constant boundary values maximize the actual nearest-neighbour finite-group model.
This is the finite-group assertion of Lemma 4.1, proved by real Gram factors. -/
theorem groupBoundaryPartition_le_zero {V E A : Type} [Fintype V] [Fintype E]
    [Fintype A] [AddCommGroup A] (s t : E → V) (g : A)
    (hg : g ≠ 0) (hgneg : g ≠ -g) (lam : E → ℝ) (hlam : ∀ e, 2 ≤ lam e)
    (U : Set V) (h : V → A) :
    groupBoundaryPartition s t g lam U h ≤ groupBoundaryPartition s t g lam U 0 := by
  classical
  let H := boundaryZeroSubgroup (A := A) U
  letI : Fintype H := Fintype.ofFinite H
  let w : (V → A) → ℝ := fun x => ∏ e, nearestWeight g (lam e) (x (s e) - x (t e))
  have hw : HasFiniteGram w := product_hasFiniteGram
    (fun e => edgeDifference (s e) (t e)) (fun e => nearestWeight g (lam e))
    (fun e => nearestWeight_hasFiniteGram g hg hgneg (lam e) (hlam e))
  have hid (b : V → A) : groupBoundaryPartition s t g lam U b = ∑ x : H, w (b + x) := by
    letI := Fintype.ofFinite (BoundaryAssignments U b)
    exact (Fintype.sum_equiv (boundaryShiftEquiv U b) _ _ (fun _ => rfl)).symm
  rw [hid, hid]
  simpa only [zero_add] using gram_subgroup_sum_le w hw H h

/-- The boundary intersects every connected component, without a connectedness assumption. -/
def BoundaryMeetsComponents {V : Type*} (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ v, ∃ u ∈ U, G.Reachable u v

def IntegerBoundary {V : Type*} (G : SimpleGraph V) (U : Set V) (h : V → ℤ) :=
  {x : V → ℤ // IsLazy G x ∧ ∀ v ∈ U, x v = h v}

theorem integerBoundary_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) :
    Finite (IntegerBoundary G U h) := by
  classical
  choose b hb hp using hU
  let p : ∀ v, G.Walk (b v) v := fun v => (hp v).some
  have hs : {x : V → ℤ | ∀ v, x v ∈ Set.Icc
      (h (b v) - (p v).length) (h (b v) + (p v).length)}.Finite :=
    Set.Finite.pi' (fun v => Set.finite_Icc _ _)
  apply hs.subset
  intro x hx v
  have hbound := abs_le.mp (lazy_walk_bound hx.1 (p v))
  rw [hx.2 (b v) (hb v)] at hbound
  constructor <;> omega

theorem intCast_eq_of_abs_sub_lt {N : ℕ} {a b : ℤ}
    (he : (a : ZMod N) = (b : ZMod N)) (hl : |a - b| < (N : ℤ)) : a = b := by
  have hd : (N : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp he
  have hn : (b - a).natAbs < (N : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have hh : ((b - a).natAbs : ℤ) < N := by
      simpa only [Int.natCast_natAbs, abs_sub_comm] using hl
    exact_mod_cast hh
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn
  omega

/-- Three allowed increments in the finite cyclic group. -/
def IsCyclicLazy {V : Type*} (G : SimpleGraph V) (N : ℕ) (x : V → ZMod N) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ∃ k : ℤ, |k| ≤ 1 ∧ (k : ZMod N) = x u - x v

theorem cyclic_walk_lift {V : Type*} {G : SimpleGraph V} {N : ℕ}
    {x : V → ZMod N} (hx : IsCyclicLazy G N x) {u v : V} (p : G.Walk u v) :
    ∃ k : ℤ, |k| ≤ (p.length : ℤ) ∧ (k : ZMod N) = x v - x u := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons u v z huv p ih =>
    obtain ⟨k, hk, hke⟩ := hx huv.symm
    obtain ⟨l, hl, hle⟩ := ih
    refine ⟨k + l, ?_, ?_⟩
    · have ha := abs_add_le k l
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · rw [Int.cast_add, hke, hle]
      abel

/-- A zero-boundary cyclic configuration admits integer representatives of size < |V|. -/
theorem cyclic_zero_bounded_representatives {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Set V) (hU : BoundaryMeetsComponents G U)
    {N : ℕ} (x : V → ZMod N) (hx : IsCyclicLazy G N x)
    (hzero : ∀ v ∈ U, x v = 0) :
    ∀ v, ∃ k : ℤ, |k| < (Fintype.card V : ℤ) ∧ (k : ZMod N) = x v := by
  intro v
  obtain ⟨u, hu, huv⟩ := hU v
  obtain ⟨p, hp⟩ := huv.exists_isPath
  obtain ⟨k, hk, hke⟩ := cyclic_walk_lift hx p
  refine ⟨k, lt_of_le_of_lt hk (by exact_mod_cast hp.length_lt), ?_⟩
  simpa only [hzero u hu, sub_zero] using hke

/-- The integer lift at zero boundary. The large modulus rules out wraparound on edges. -/
theorem cyclic_zero_has_integer_lift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Set V) (hU : BoundaryMeetsComponents G U)
    {N : ℕ} (hN : 2 * Fintype.card V + 2 < N) (x : V → ZMod N)
    (hx : IsCyclicLazy G N x) (hzero : ∀ v ∈ U, x v = 0) :
    ∃ f : IntegerBoundary G U 0, ∀ v, (f.val v : ZMod N) = x v := by
  classical
  choose f hf hfe using cyclic_zero_bounded_representatives G U hU x hx hzero
  have hN' : 2 * (Fintype.card V : ℤ) + 2 < N := by exact_mod_cast hN
  have hbound (v : V) := abs_lt.mp (hf v)
  have hlazy : IsLazy G f := by
    intro u v huv
    obtain ⟨k, hk, hke⟩ := hx huv
    have he : (f u - f v : ℤ) = k := by
      apply intCast_eq_of_abs_sub_lt (N := N)
      · simpa only [Int.cast_sub, hfe] using hke.symm
      · have hk' := abs_le.mp hk
        apply abs_lt.mpr
        constructor <;> have hu := hbound u <;> have hv := hbound v <;> omega
    rw [he]
    exact hk
  have hb : ∀ v ∈ U, f v = 0 := by
    intro v hv
    apply intCast_eq_of_abs_sub_lt (N := N)
    · simpa only [Int.cast_zero, hzero v hv] using hfe v
    · simpa only [sub_zero] using lt_trans (hf v) (show (Fintype.card V : ℤ) < N by omega)
  exact ⟨⟨f, hlazy, hb⟩, hfe⟩

def reduceBoundary {V : Type*} (G : SimpleGraph V) (U : Set V) (h : V → ℤ) (N : ℕ) :
    IntegerBoundary G U h → BoundaryAssignments U (fun v => (h v : ZMod N)) :=
  fun f => ⟨fun v => (f.val v : ZMod N), by
    intro v hv
    change (f.val v : ZMod N) = (h v : ZMod N)
    rw [f.property.2 v hv]⟩

theorem reduceBoundary_injective {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) {N : ℕ}
    (hN : 2 * Fintype.card V + 2 < N) : Function.Injective (reduceBoundary G U h N) := by
  intro f g he
  apply Subtype.ext
  funext v
  obtain ⟨u, hu, huv⟩ := hU v
  obtain ⟨p, hp⟩ := huv.exists_isPath
  have hf := abs_le.mp (lazy_walk_bound f.property.1 p)
  have hg := abs_le.mp (lazy_walk_bound g.property.1 p)
  rw [f.property.2 u hu] at hf
  rw [g.property.2 u hu] at hg
  have hpl : (p.length : ℤ) < Fintype.card V := by exact_mod_cast hp.length_lt
  have hN' : 2 * (Fintype.card V : ℤ) + 2 < N := by exact_mod_cast hN
  apply intCast_eq_of_abs_sub_lt (N := N)
  · exact congrArg (fun z : BoundaryAssignments U (fun v => (h v : ZMod N)) => z.val v) he
  · apply abs_lt.mpr
    constructor <;> omega

theorem zmod_one_ne_zero {N : ℕ} (hN : 2 < N) : (1 : ZMod N) ≠ 0 := by
  intro he
  have hN' : (2 : ℤ) < N := by exact_mod_cast hN
  have hf : (1 : ℤ) = 0 := intCast_eq_of_abs_sub_lt (N := N) (by simpa using he)
    (by norm_num; omega)
  omega

theorem zmod_one_ne_neg {N : ℕ} (hN : 2 < N) : (1 : ZMod N) ≠ -1 := by
  intro he
  have hN' : (2 : ℤ) < N := by exact_mod_cast hN
  have hf : (1 : ℤ) = -1 := intCast_eq_of_abs_sub_lt (N := N) (by simpa using he)
    (by norm_num; omega)
  omega

theorem nearestWeight_intCast {N : ℕ} (hN : 2 < N) (lam : ℝ) {k : ℤ} (hk : |k| ≤ 1) :
    nearestWeight (1 : ZMod N) lam (k : ZMod N) = nearestWeight (1 : ℤ) lam k := by
  classical
  have h1 := zmod_one_ne_zero hN
  have hn1 := neg_ne_zero.mpr h1
  have cases : k = 0 ∨ k = 1 ∨ k = -1 := by have hb := abs_le.mp hk; omega
  rcases cases with rfl | rfl | rfl <;> simp [nearestWeight, h1, hn1]

theorem nearestWeight_nonneg {A : Type*} [AddGroup A] (g : A) (lam : ℝ)
    (hlam : 0 ≤ lam) (d : A) : 0 ≤ nearestWeight g lam d := by
  classical
  unfold nearestWeight
  split_ifs <;> positivity

/-- The manuscript's integer extension partition function. The endpoints list each edge once. -/
noncomputable def integerBoundaryPartition {V E : Type} [Fintype V] [Fintype E]
    (G : SimpleGraph V) (s t : E → V) (lam : E → ℝ)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) : ℝ := by
  letI := integerBoundary_finite G U hU h
  letI := Fintype.ofFinite (IntegerBoundary G U h)
  exact ∑ x : IntegerBoundary G U h, ∏ e, nearestWeight (1 : ℤ) (lam e) (x.val (s e) - x.val (t e))

theorem integerPartition_le_cyclic {V E : Type} [Fintype V] [Fintype E]
    (G : SimpleGraph V) (s t : E → V) (hadj : ∀ e, G.Adj (s e) (t e))
    (lam : E → ℝ) (hlam : ∀ e, 0 ≤ lam e)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) {N : ℕ}
    [NeZero N] (hN : 2 * Fintype.card V + 2 < N) :
    integerBoundaryPartition G s t lam U hU h ≤
      groupBoundaryPartition s t (1 : ZMod N) lam U (fun v => (h v : ZMod N)) := by
  classical
  letI := integerBoundary_finite G U hU h
  letI := Fintype.ofFinite (IntegerBoundary G U h)
  letI := Fintype.ofFinite (BoundaryAssignments U (fun v => (h v : ZMod N)))
  unfold integerBoundaryPartition groupBoundaryPartition
  apply Finset.sum_le_sum_of_injOn (reduceBoundary G U h N)
    (reduceBoundary_injective G U hU h hN).injOn (Finset.subset_univ _)
  · intro f _
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro e _
    change nearestWeight (1 : ℤ) (lam e) (f.val (s e) - f.val (t e)) =
      nearestWeight (1 : ZMod N) (lam e) ((f.val (s e) : ZMod N) - (f.val (t e) : ZMod N))
    rw [← Int.cast_sub, nearestWeight_intCast (by omega) _ (f.property.1 (hadj e))]
  · intro f _ _
    exact Finset.prod_nonneg fun e _ => nearestWeight_nonneg _ _ (hlam e) _

theorem cyclic_lazy_of_weight_ne_zero {V E : Type} [Fintype E]
    (G : SimpleGraph V) (s t : E → V)
    (hcover : ∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u))
    (lam : E → ℝ) {N : ℕ} (x : V → ZMod N)
    (hz : (∏ e, nearestWeight (1 : ZMod N) (lam e) (x (s e) - x (t e))) ≠ 0) :
    IsCyclicLazy G N x := by
  classical
  have he (e : E) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ZMod N) = x (s e) - x (t e) := by
    have hn := (Finset.prod_ne_zero_iff.mp hz) e (Finset.mem_univ _)
    by_cases h0 : x (s e) - x (t e) = 0
    · exact ⟨0, by norm_num, by simpa using h0.symm⟩
    have hm : x (s e) - x (t e) = 1 ∨ x (s e) - x (t e) = -1 := by
      by_contra hm
      exact hn (by simp [nearestWeight, h0, hm])
    rcases hm with hp | hm
    · exact ⟨1, by norm_num, by simpa using hp.symm⟩
    · exact ⟨-1, by norm_num, by simpa using hm.symm⟩
  intro u v huv
  obtain ⟨e, heuv | hevu⟩ := hcover u v huv
  · simpa only [heuv.1, heuv.2] using he e
  · obtain ⟨k, hk, hke⟩ := he e
    refine ⟨-k, by simpa only [abs_neg] using hk, ?_⟩
    rw [Int.cast_neg, hke, hevu.1, hevu.2]
    abel

theorem integerPartition_zero_eq_cyclic {V E : Type} [Fintype V] [Fintype E]
    (G : SimpleGraph V) (s t : E → V) (hadj : ∀ e, G.Adj (s e) (t e))
    (hcover : ∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u))
    (lam : E → ℝ) (U : Set V) (hU : BoundaryMeetsComponents G U) {N : ℕ}
    [NeZero N] (hN : 2 * Fintype.card V + 2 < N) :
    integerBoundaryPartition G s t lam U hU 0 =
      groupBoundaryPartition s t (1 : ZMod N) lam U 0 := by
  classical
  letI := integerBoundary_finite G U hU 0
  letI := Fintype.ofFinite (IntegerBoundary G U 0)
  letI := Fintype.ofFinite (BoundaryAssignments U (0 : V → ZMod N))
  let r : IntegerBoundary G U 0 → BoundaryAssignments U (0 : V → ZMod N) := fun f =>
    ⟨fun v => (f.val v : ZMod N), by
      intro v hv
      change (f.val v : ZMod N) = 0
      rw [f.property.2 v hv]
      simp⟩
  have ri : Function.Injective r := by
    intro f g he
    apply reduceBoundary_injective G U hU 0 hN
    apply Subtype.ext
    exact congrArg (fun z : BoundaryAssignments U (0 : V → ZMod N) => z.val) he
  have hw (f : IntegerBoundary G U 0) :
      (∏ e, nearestWeight (1 : ℤ) (lam e) (f.val (s e) - f.val (t e))) =
      ∏ e, nearestWeight (1 : ZMod N) (lam e) ((r f).val (s e) - (r f).val (t e)) := by
    apply Finset.prod_congr rfl
    intro e _
    change nearestWeight (1 : ℤ) (lam e) (f.val (s e) - f.val (t e)) =
      nearestWeight (1 : ZMod N) (lam e) ((f.val (s e) : ZMod N) - (f.val (t e) : ZMod N))
    rw [← Int.cast_sub, nearestWeight_intCast (by omega) _ (f.property.1 (hadj e))]
  unfold integerBoundaryPartition groupBoundaryPartition
  apply Finset.sum_bij_ne_zero (fun f _ _ => r f)
  · intro f _ _
    exact Finset.mem_univ _
  · intro f _ _ g _ _ hfg
    exact ri hfg
  · intro x _ hx
    have hxlazy := cyclic_lazy_of_weight_ne_zero G s t hcover lam x.val hx
    obtain ⟨f, hf⟩ := cyclic_zero_has_integer_lift G U hU hN x.val hxlazy x.property
    have hr : r f = x := by apply Subtype.ext; funext v; exact hf v
    refine ⟨f, Finset.mem_univ _, ?_, hr⟩
    rw [hw, hr]
    exact hx
  · intro f _ _
    exact hw f

/-- Lemma 4.1, including the finite-to-integer passage. No Fourier positivity,
lift, or boundary inequality is assumed. The endpoint hypotheses say exactly
that the finite index type presents the graph's undirected edges. -/
theorem integerBoundaryPartition_le_zero {V E : Type} [Fintype V] [Fintype E]
    (G : SimpleGraph V) (s t : E → V) (hadj : ∀ e, G.Adj (s e) (t e))
    (hcover : ∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u))
    (lam : E → ℝ) (hlam : ∀ e, 2 ≤ lam e)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) :
    integerBoundaryPartition G s t lam U hU h ≤ integerBoundaryPartition G s t lam U hU 0 := by
  let N := 2 * Fintype.card V + 3
  have hN : 2 * Fintype.card V + 2 < N := by dsimp [N]; omega
  have hN2 : 2 < N := by omega
  letI : NeZero N := ⟨by omega⟩
  calc
    integerBoundaryPartition G s t lam U hU h ≤
        groupBoundaryPartition s t (1 : ZMod N) lam U (fun v => (h v : ZMod N)) :=
      integerPartition_le_cyclic G s t hadj lam (fun e => by have := hlam e; linarith) U hU h hN
    _ ≤ groupBoundaryPartition s t (1 : ZMod N) lam U 0 :=
      groupBoundaryPartition_le_zero s t 1 (zmod_one_ne_zero hN2) (zmod_one_ne_neg hN2)
        lam hlam U _
    _ = integerBoundaryPartition G s t lam U hU 0 :=
      (integerPartition_zero_eq_cyclic G s t hadj hcover lam U hU hN).symm

/-- An arbitrary orientation of each actual undirected edge, chosen once. -/
noncomputable def boundaryEdgeSource {V : Type} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.val.out.1

noncomputable def boundaryEdgeTarget {V : Type} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.val.out.2

theorem boundaryEdge_adj {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    G.Adj (boundaryEdgeSource e) (boundaryEdgeTarget e) := by
  apply G.mem_edgeSet.mp
  change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
  rw [Sym2.mk, e.val.out_eq]
  exact e.property

theorem boundaryEdge_covers {V : Type} (G : SimpleGraph V) (u v : V) (huv : G.Adj u v) :
    ∃ e : G.edgeSet,
      (boundaryEdgeSource e = u ∧ boundaryEdgeTarget e = v) ∨
      (boundaryEdgeSource e = v ∧ boundaryEdgeTarget e = u) := by
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  refine ⟨e, Sym2.eq_iff.mp ?_⟩
  change s(e.val.out.1, e.val.out.2) = s(u, v)
  rw [Sym2.mk]
  exact e.val.out_eq

/-- The partition function of Lemma 4.1, indexed by the graph's actual edge set. -/
noncomputable def boundaryExtensionWeight {V : Type} [Fintype V]
    (G : SimpleGraph V) (lam : G.edgeSet → ℝ)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) : ℝ := by
  letI := Fintype.ofFinite G.edgeSet
  exact integerBoundaryPartition G boundaryEdgeSource boundaryEdgeTarget lam U hU h

/-- **Lemma 4.1.** For every finite graph, possibly disconnected, constant integer
boundary values maximize extension weight whenever every component meets the
boundary and every zero-edge weight is at least two. -/
theorem constant_boundary_maximizes {V : Type} [Fintype V]
    (G : SimpleGraph V) (lam : G.edgeSet → ℝ) (hlam : ∀ e, 2 ≤ lam e)
    (U : Set V) (hU : BoundaryMeetsComponents G U) (h : V → ℤ) :
    boundaryExtensionWeight G lam U hU h ≤ boundaryExtensionWeight G lam U hU 0 := by
  letI := Fintype.ofFinite G.edgeSet
  exact integerBoundaryPartition_le_zero G boundaryEdgeSource boundaryEdgeTarget
    (boundaryEdge_adj G) (boundaryEdge_covers G) lam hlam U hU h

end GIRW






