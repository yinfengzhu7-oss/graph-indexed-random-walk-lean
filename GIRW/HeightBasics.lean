import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Lean.Elab.Tactic.Omega

/-!
# Integer height functions: basic operations

This file formalizes the elementary operations used in §§1–2 and Lemma 5.2 of
*Paths maximize the expected range of graph-indexed random walks*.

The switching results establish the input-dependent locking-component
involution and the resulting fibre log-concavity from Lemma 5.2. The edge
probability and forest-conditioning statements require further arguments.
-/

namespace GIRW

variable {V : Type*}

/-- The unrooted lazy edge constraint from the manuscript. -/
def IsLazy (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| ≤ 1

/-- The unrooted standard edge constraint from the manuscript. -/
def IsStandard (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| = 1

def RootedLazy (G : SimpleGraph V) (o : V) :=
  {f : V → ℤ // IsLazy G f ∧ f o = 0}

def RootedStandard (G : SimpleGraph V) (o : V) :=
  {f : V → ℤ // IsStandard G f ∧ f o = 0}

def reroot (f : V → ℤ) (o : V) : V → ℤ := fun x => f x - f o

theorem isStandard_isLazy {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsStandard G f) : IsLazy G f := by
  intro u v huv
  exact le_of_eq (hf huv)

theorem isLazy_add_const {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsLazy G f) (c : ℤ) : IsLazy G (fun x => f x + c) := by
  intro u v huv
  simpa only [add_sub_add_right_eq_sub] using hf huv

theorem isStandard_add_const {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsStandard G f) (c : ℤ) : IsStandard G (fun x => f x + c) := by
  intro u v huv
  simpa only [add_sub_add_right_eq_sub] using hf huv

theorem isLazy_reroot {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsLazy G f) (o : V) : IsLazy G (reroot f o) := by
  intro u v huv
  change |(f u - f o) - (f v - f o)| ≤ 1
  have he : (f u - f o) - (f v - f o) = f u - f v := by omega
  rw [he]
  exact hf huv

theorem isStandard_reroot {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsStandard G f) (o : V) : IsStandard G (reroot f o) := by
  intro u v huv
  change |(f u - f o) - (f v - f o)| = 1
  have he : (f u - f o) - (f v - f o) = f u - f v := by omega
  rw [he]
  exact hf huv

@[simp] theorem reroot_at (f : V → ℤ) (o : V) : reroot f o o = 0 := sub_self _

theorem reroot_reroot (f : V → ℤ) (o o' : V) :
    reroot (reroot f o) o' = reroot f o' := by
  funext x
  simp only [reroot]
  omega

/-- The range-preserving change of root begins with this bijection. -/
def rerootLazyEquiv (G : SimpleGraph V) (o o' : V) :
    RootedLazy G o ≃ RootedLazy G o' where
  toFun f := ⟨reroot f.val o', isLazy_reroot f.property.1 o', reroot_at _ _⟩
  invFun f := ⟨reroot f.val o, isLazy_reroot f.property.1 o, reroot_at _ _⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val o') - (f.val o - f.val o') = f.val x
    rw [f.property.2]
    omega
  right_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val o) - (f.val o' - f.val o) = f.val x
    rw [f.property.2]
    omega

def rerootStandardEquiv (G : SimpleGraph V) (o o' : V) :
    RootedStandard G o ≃ RootedStandard G o' where
  toFun f := ⟨reroot f.val o', isStandard_reroot f.property.1 o', reroot_at _ _⟩
  invFun f := ⟨reroot f.val o, isStandard_reroot f.property.1 o, reroot_at _ _⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val o') - (f.val o - f.val o') = f.val x
    rw [f.property.2]
    omega
  right_inv f := by
    apply Subtype.ext
    funext x
    change (f.val x - f.val o) - (f.val o' - f.val o) = f.val x
    rw [f.property.2]
    omega

theorem isLazy_neg {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsLazy G f) : IsLazy G (fun x => -f x) := by
  intro u v huv
  simpa only [neg_sub_neg, abs_sub_comm] using hf huv

theorem isStandard_neg {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsStandard G f) : IsStandard G (fun x => -f x) := by
  intro u v huv
  simpa only [neg_sub_neg, abs_sub_comm] using hf huv

/-- Pointwise minima preserve the lazy constraint (Lemma 5.2). -/
theorem isLazy_min {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) :
    IsLazy G (fun x => min (f x) (g x)) := by
  intro u v huv
  change |min (f u) (g u) - min (f v) (g v)| ≤ 1
  have hfu := abs_le.mp (hf huv)
  have hgu := abs_le.mp (hg huv)
  apply abs_le.mpr
  rcases le_total (f u) (g u) with hu | hu <;>
    rcases le_total (f v) (g v) with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    omega
  · rw [min_eq_left hu, min_eq_right hv]
    omega
  · rw [min_eq_right hu, min_eq_left hv]
    omega
  · rw [min_eq_right hu, min_eq_right hv]
    omega

/-- Pointwise maxima preserve the lazy constraint (Lemma 5.2). -/
theorem isLazy_max {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) :
    IsLazy G (fun x => max (f x) (g x)) := by
  intro u v huv
  change |max (f u) (g u) - max (f v) (g v)| ≤ 1
  have hfu := abs_le.mp (hf huv)
  have hgu := abs_le.mp (hg huv)
  apply abs_le.mpr
  rcases le_total (f u) (g u) with hu | hu <;>
    rcases le_total (f v) (g v) with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
    omega
  · rw [max_eq_right hu, max_eq_left hv]
    omega
  · rw [max_eq_left hu, max_eq_right hv]
    omega
  · rw [max_eq_left hu, max_eq_left hv]
    omega

/-- A witnessed minimum and maximum, independent of any enumeration of vertices. -/
structure Extrema (f : V → ℤ) (lo hi : ℤ) : Prop where
  lower : ∀ x, lo ≤ f x
  upper : ∀ x, f x ≤ hi
  attains_lower : ∃ x, f x = lo
  attains_upper : ∃ x, f x = hi

theorem Extrema.unique {f : V → ℤ} {lo hi lo' hi' : ℤ}
    (h : Extrema f lo hi) (h' : Extrema f lo' hi') : lo = lo' ∧ hi = hi' := by
  rcases h.attains_lower with ⟨a, ha⟩
  rcases h'.attains_lower with ⟨b, hb⟩
  rcases h.attains_upper with ⟨c, hc⟩
  rcases h'.attains_upper with ⟨d, hd⟩
  have h₁ := h'.lower a
  have h₂ := h.lower b
  have h₃ := h'.upper c
  have h₄ := h.upper d
  omega

theorem Extrema.add_const {f : V → ℤ} {lo hi : ℤ}
    (h : Extrema f lo hi) (c : ℤ) :
    Extrema (fun x => f x + c) (lo + c) (hi + c) where
  lower x := by have hx := h.lower x; omega
  upper x := by have hx := h.upper x; omega
  attains_lower := by
    rcases h.attains_lower with ⟨x, hx⟩
    exact ⟨x, by rw [hx]⟩
  attains_upper := by
    rcases h.attains_upper with ⟨x, hx⟩
    exact ⟨x, by rw [hx]⟩

theorem Extrema.reroot {f : V → ℤ} {lo hi : ℤ}
    (h : Extrema f lo hi) (o : V) :
    Extrema (reroot f o) (lo - f o) (hi - f o) := by
  constructor
  · intro x
    change lo - f o ≤ f x - f o
    have hx := h.lower x
    omega
  · intro x
    change f x - f o ≤ hi - f o
    have hx := h.upper x
    omega
  · rcases h.attains_lower with ⟨x, hx⟩
    exact ⟨x, by change f x - f o = lo - f o; rw [hx]⟩
  · rcases h.attains_upper with ⟨x, hx⟩
    exact ⟨x, by change f x - f o = hi - f o; rw [hx]⟩

theorem extrema_range_preserved_reroot {f : V → ℤ} {lo hi lo' hi' : ℤ}
    (h : Extrema f lo hi) (o : V) (h' : Extrema (reroot f o) lo' hi') :
    hi' - lo' = hi - lo := by
  rcases (h.reroot o).unique h' with ⟨hl, hh⟩
  omega

/-- The scalar identity underlying the range decomposition in Proposition 2.3. -/
theorem range_decomposition_scalar (MB MW mB mW RB RW : ℤ)
    (hmax : |MB - MW| = 1) (hmin : |mB - mW| = 1)
    (hB : MB - mB = 2 * RB) (hW : MW - mW = 2 * RW) :
    max MB MW - min mB mW = 1 + RB + RW := by
  rcases le_total MB MW with hM | hM <;>
    rcases le_total mB mW with hm | hm
  · rw [max_eq_right hM, min_eq_left hm]
    rw [abs_of_nonpos (sub_nonpos.mpr hM)] at hmax
    rw [abs_of_nonpos (sub_nonpos.mpr hm)] at hmin
    omega
  · rw [max_eq_right hM, min_eq_right hm]
    rw [abs_of_nonpos (sub_nonpos.mpr hM)] at hmax
    rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hmin
    omega
  · rw [max_eq_left hM, min_eq_left hm]
    rw [abs_of_nonneg (sub_nonneg.mpr hM)] at hmax
    rw [abs_of_nonpos (sub_nonpos.mpr hm)] at hmin
    omega
  · rw [max_eq_left hM, min_eq_right hm]
    rw [abs_of_nonneg (sub_nonneg.mpr hM)] at hmax
    rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hmin
    omega

/-- Exchange two functions on a specified set of vertices. -/
noncomputable def switch (C : V → Prop) (f g : V → ℤ) : V → ℤ := by
  classical
  exact fun x => if C x then g x else f x

theorem switch_twice (C : V → Prop) (f g : V → ℤ) :
    switch C (switch C f g) (switch C g f) = f := by
  classical
  funext x
  by_cases hx : C x <;> simp [switch, hx]

theorem switch_min (C : V → Prop) (f g : V → ℤ) (x : V) :
    min (switch C f g x) (switch C g f x) = min (f x) (g x) := by
  classical
  by_cases hx : C x <;> simp [switch, hx, min_comm]

theorem switch_max (C : V → Prop) (f g : V → ℤ) (x : V) :
    max (switch C f g x) (switch C g f x) = max (f x) (g x) := by
  classical
  by_cases hx : C x <;> simp [switch, hx, max_comm]

/-- A switch is legal when both cross-constraints hold at each boundary edge. -/
theorem isLazy_switch {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) (C : V → Prop)
    (hboundary : ∀ ⦃u v : V⦄, G.Adj u v → ¬ (C u ↔ C v) →
      |f u - g v| ≤ 1 ∧ |g u - f v| ≤ 1) :
    IsLazy G (switch C f g) := by
  classical
  intro u v huv
  by_cases hu : C u <;> by_cases hv : C v
  · simpa [switch, hu, hv] using hg huv
  · have hb := hboundary huv (by simp [hu, hv])
    simpa [switch, hu, hv] using hb.2
  · have hb := hboundary huv (by simp [hu, hv])
    simpa [switch, hu, hv] using hb.1
  · simpa [switch, hu, hv] using hf huv

theorem isLazy_switch_pair {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) (C : V → Prop)
    (hboundary : ∀ ⦃u v : V⦄, G.Adj u v → ¬ (C u ↔ C v) →
      |f u - g v| ≤ 1 ∧ |g u - f v| ≤ 1) :
    IsLazy G (switch C f g) ∧ IsLazy G (switch C g f) := by
  refine ⟨isLazy_switch hf hg C hboundary, isLazy_switch hg hf C ?_⟩
  intro u v huv hC
  exact (hboundary huv hC).symm

theorem switch_pair_injective (C : V → Prop) :
    Function.Injective (fun p : (V → ℤ) × (V → ℤ) =>
      (switch C p.1 p.2, switch C p.2 p.1)) := by
  intro p q hpq
  have h₁ := congrArg Prod.fst hpq
  have h₂ := congrArg Prod.snd hpq
  change switch C p.1 p.2 = switch C q.1 q.2 at h₁
  change switch C p.2 p.1 = switch C q.2 q.1 at h₂
  apply Prod.ext
  · calc
      p.1 = switch C (switch C p.1 p.2) (switch C p.2 p.1) :=
        (switch_twice C p.1 p.2).symm
      _ = switch C (switch C q.1 q.2) (switch C q.2 q.1) := by rw [h₁, h₂]
      _ = q.1 := switch_twice C q.1 q.2
  · calc
      p.2 = switch C (switch C p.2 p.1) (switch C p.1 p.2) :=
        (switch_twice C p.2 p.1).symm
      _ = switch C (switch C q.2 q.1) (switch C q.1 q.2) := by rw [h₁, h₂]
      _ = q.2 := switch_twice C q.2 q.1

/-- The locking relation defined from the unordered vertex values in Lemma 5.2. -/
def Locking (G : SimpleGraph V) (f g : V → ℤ) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ (|min (f u) (g u) - max (f v) (g v)| ≤ 1 ∧
    |max (f u) (g u) - min (f v) (g v)| ≤ 1)

theorem locking_symm {G : SimpleGraph V} {f g : V → ℤ} {u v : V}
    (h : Locking G f g u v) : Locking G f g v u := by
  refine ⟨h.1.symm, ?_⟩
  intro hc
  apply h.2
  simpa only [abs_sub_comm, and_comm] using hc

/-- Legal inputs make the upper/lower choice constant across every locking edge. -/
theorem locking_choice {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) {u v : V}
    (h : Locking G f g u v) : (f u < g u ↔ f v < g v) := by
  have hfu := hf h.1
  have hgu := hg h.1
  constructor
  · intro hu
    by_contra hv
    have hv' : g v ≤ f v := le_of_not_gt hv
    apply h.2
    simpa only [min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu),
      min_eq_right hv', max_eq_left hv'] using And.intro hfu hgu
  · intro hv
    by_contra hu
    have hu' : g u ≤ f u := le_of_not_gt hu
    apply h.2
    simpa only [min_eq_right hu', max_eq_left hu',
      min_eq_left (le_of_lt hv), max_eq_right (le_of_lt hv)] using And.intro hgu hfu

theorem cross_legal_of_not_locking {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) {u v : V}
    (huv : G.Adj u v) (hn : ¬ Locking G f g u v) :
    |f u - g v| ≤ 1 ∧ |g u - f v| ≤ 1 := by
  have hc : |min (f u) (g u) - max (f v) (g v)| ≤ 1 ∧
      |max (f u) (g u) - min (f v) (g v)| ≤ 1 := by
    by_contra h
    exact hn ⟨huv, h⟩
  have hl := isLazy_min hf hg huv
  have hh := isLazy_max hf hg huv
  rcases le_total (f u) (g u) with hu | hu <;>
    rcases le_total (f v) (g v) with hv | hv
  · simpa only [min_eq_left hu, max_eq_right hu, min_eq_left hv, max_eq_right hv]
      using hc
  · constructor
    · simpa only [min_eq_left hu, min_eq_right hv] using hl
    · simpa only [max_eq_right hu, max_eq_left hv] using hh
  · constructor
    · simpa only [max_eq_left hu, max_eq_right hv] using hh
    · simpa only [min_eq_right hu, min_eq_left hv] using hl
  · simpa only [min_eq_right hu, max_eq_left hu, min_eq_right hv, max_eq_left hv]
      using hc.symm

/-- Membership of the locking component containing a specified vertex. -/
def LockComponent (G : SimpleGraph V) (f g : V → ℤ) (v x : V) : Prop :=
  Relation.ReflTransGen (Locking G f g) v x

theorem lockComponent_choice {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) {v x : V}
    (h : LockComponent G f g v x) : (f v < g v ↔ f x < g x) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hlock ih => exact ih.trans (locking_choice hf hg hlock)

theorem lockComponent_boundary {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) (v : V) {a b : V}
    (hab : G.Adj a b)
    (hC : ¬ (LockComponent G f g v a ↔ LockComponent G f g v b)) :
    |f a - g b| ≤ 1 ∧ |g a - f b| ≤ 1 := by
  apply cross_legal_of_not_locking hf hg hab
  intro hlock
  apply hC
  constructor
  · intro ha
    exact Relation.ReflTransGen.tail ha hlock
  · intro hb
    exact Relation.ReflTransGen.tail hb (locking_symm hlock)

theorem isLazy_lockComponent_switch {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) (v : V) :
    IsLazy G (switch (LockComponent G f g v) f g) ∧
      IsLazy G (switch (LockComponent G f g v) g f) :=
  isLazy_switch_pair hf hg _ (fun _ _ hab hc => lockComponent_boundary hf hg v hab hc)

theorem locking_switch (G : SimpleGraph V) (C : V → Prop) (f g : V → ℤ) :
    Locking G (switch C f g) (switch C g f) = Locking G f g := by
  funext u v
  simp only [Locking, switch_min, switch_max]

/-- The component is recomputed from the unordered values, so a switch preserves it. -/
theorem lockComponent_switch (G : SimpleGraph V) (C : V → Prop) (f g : V → ℤ)
    (v : V) : LockComponent G (switch C f g) (switch C g f) v =
      LockComponent G f g v := by
  funext x
  simp only [LockComponent, locking_switch]

noncomputable def lockingSwitch (G : SimpleGraph V) (v : V)
    (p : (V → ℤ) × (V → ℤ)) : (V → ℤ) × (V → ℤ) :=
  (switch (LockComponent G p.1 p.2 v) p.1 p.2,
    switch (LockComponent G p.1 p.2 v) p.2 p.1)

/-- This involution uses the input-dependent component, as in the manuscript. -/
theorem lockingSwitch_involutive (G : SimpleGraph V) (v : V) :
    Function.Involutive (lockingSwitch G v) := by
  intro p
  apply Prod.ext <;>
    simp only [lockingSwitch, lockComponent_switch, switch_twice]

theorem lockingSwitch_injective (G : SimpleGraph V) (v : V) :
    Function.Injective (lockingSwitch G v) :=
  (lockingSwitch_involutive G v).injective

/-- The switching map has precisely the four boundary values claimed in Lemma 5.2. -/
theorem lockingSwitch_boundary_values {G : SimpleGraph V} {f g : V → ℤ}
    (hf : IsLazy G f) (hg : IsLazy G g) {u v : V} (j : ℤ)
    (hfu : f u = 0) (hgu : g u = 1) (hfv : f v = j + 1) (hgv : g v = j) :
    let p := lockingSwitch G v (f, g)
    p.1 u = 0 ∧ p.1 v = j ∧ p.2 u = 1 ∧ p.2 v = j + 1 := by
  classical
  have hu : ¬ LockComponent G f g v u := by
    intro hc
    have hh := lockComponent_choice hf hg hc
    rw [hfu, hgu, hfv, hgv] at hh
    omega
  have hv : LockComponent G f g v v := Relation.ReflTransGen.refl
  simp [lockingSwitch, switch, hu, hv, hfu, hgu, hfv, hgv]

/-- The height fibre whose cardinality is denoted by `c_j` in Lemma 5.2. -/
def HeightFiber (G : SimpleGraph V) (u v : V) (j : ℤ) :=
  {f : RootedLazy G u // f.val v = j}

instance heightFiber_finite (G : SimpleGraph V) (u v : V) (j : ℤ)
    [Finite (RootedLazy G u)] : Finite (HeightFiber G u v j) := by
  unfold HeightFiber
  infer_instance

def liftFiberPair (G : SimpleGraph V) (u v : V) (j : ℤ)
    (p : HeightFiber G u v (j + 1) × HeightFiber G u v (j - 1)) :
    (V → ℤ) × (V → ℤ) :=
  (p.1.val.val, fun x => p.2.val.val x + 1)

/-- The actual injection from adjacent fibres to the square of the middle fibre. -/
noncomputable def fiberSwitch (G : SimpleGraph V) (u v : V) (j : ℤ)
    (p : HeightFiber G u v (j + 1) × HeightFiber G u v (j - 1)) :
    HeightFiber G u v j × HeightFiber G u v j := by
  let f : V → ℤ := p.1.val.val
  let g : V → ℤ := fun x => p.2.val.val x + 1
  have hf : IsLazy G f := p.1.val.property.1
  have hg : IsLazy G g := isLazy_add_const p.2.val.property.1 1
  have hfu : f u = 0 := p.1.val.property.2
  have hgu : g u = 1 := by
    change p.2.val.val u + 1 = 1
    rw [p.2.val.property.2]
    omega
  have hfv : f v = j + 1 := p.1.property
  have hgv : g v = j := by
    change p.2.val.val v + 1 = j
    rw [p.2.property]
    omega
  let q := lockingSwitch G v (f, g)
  have hq : IsLazy G q.1 ∧ IsLazy G q.2 := isLazy_lockComponent_switch hf hg v
  have hb : q.1 u = 0 ∧ q.1 v = j ∧ q.2 u = 1 ∧ q.2 v = j + 1 :=
    lockingSwitch_boundary_values hf hg j hfu hgu hfv hgv
  refine (⟨⟨q.1, hq.1, hb.1⟩, hb.2.1⟩,
    ⟨⟨fun x => q.2 x - 1, ?_, ?_⟩, ?_⟩)
  · intro a b hab
    change |(q.2 a - 1) - (q.2 b - 1)| ≤ 1
    have he : (q.2 a - 1) - (q.2 b - 1) = q.2 a - q.2 b := by omega
    rw [he]
    exact hq.2 hab
  · change q.2 u - 1 = 0
    rw [hb.2.2.1]
    omega
  · change q.2 v - 1 = j
    rw [hb.2.2.2]
    omega

theorem fiberSwitch_fst (G : SimpleGraph V) (u v : V) (j : ℤ)
    (p : HeightFiber G u v (j + 1) × HeightFiber G u v (j - 1)) :
    (fiberSwitch G u v j p).1.val.val =
      (lockingSwitch G v (liftFiberPair G u v j p)).1 := rfl

theorem fiberSwitch_snd (G : SimpleGraph V) (u v : V) (j : ℤ)
    (p : HeightFiber G u v (j + 1) × HeightFiber G u v (j - 1)) :
    (fiberSwitch G u v j p).2.val.val =
      fun x => (lockingSwitch G v (liftFiberPair G u v j p)).2 x - 1 := rfl

theorem fiberSwitch_injective (G : SimpleGraph V) (u v : V) (j : ℤ) :
    Function.Injective (fiberSwitch G u v j) := by
  intro p q hpq
  have hfst := congrArg (fun z : HeightFiber G u v j × HeightFiber G u v j =>
    z.1.val.val) hpq
  have hsnd := congrArg (fun z : HeightFiber G u v j × HeightFiber G u v j =>
    z.2.val.val) hpq
  change (fiberSwitch G u v j p).1.val.val = (fiberSwitch G u v j q).1.val.val at hfst
  change (fiberSwitch G u v j p).2.val.val = (fiberSwitch G u v j q).2.val.val at hsnd
  rw [fiberSwitch_fst, fiberSwitch_fst] at hfst
  rw [fiberSwitch_snd, fiberSwitch_snd] at hsnd
  have hsnd' : (lockingSwitch G v (liftFiberPair G u v j p)).2 =
      (lockingSwitch G v (liftFiberPair G u v j q)).2 := by
    funext x
    have hh := congrFun hsnd x
    change (lockingSwitch G v (liftFiberPair G u v j p)).2 x - 1 =
      (lockingSwitch G v (liftFiberPair G u v j q)).2 x - 1 at hh
    omega
  have hlift := lockingSwitch_injective G v (Prod.ext hfst hsnd')
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg Prod.fst hlift
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Prod.snd hlift) x
    change p.2.val.val x + 1 = q.2.val.val x + 1 at hh
    omega

/-- Lemma 5.2's fibre log-concavity, once the rooted sample space is finite. -/
theorem heightFiber_logConcavity (G : SimpleGraph V) (u v : V) (j : ℤ)
    [Finite (RootedLazy G u)] :
    Nat.card (HeightFiber G u v (j + 1)) * Nat.card (HeightFiber G u v (j - 1)) ≤
      Nat.card (HeightFiber G u v j) * Nat.card (HeightFiber G u v j) := by
  have h := Nat.card_le_card_of_injective (fiberSwitch G u v j)
    (fiberSwitch_injective G u v j)
  simpa only [Nat.card_prod] using h

end GIRW
