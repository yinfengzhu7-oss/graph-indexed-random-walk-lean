import GIRW.HeightBasics
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
The actual height-function sample spaces in the paper are finite on a finite
connected graph. This module establishes that fact rather than taking it as an
extra assumption of the target theorems.
-/

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

theorem lazy_walk_bound {f : V → ℤ} (hf : IsLazy G f)
    {u v : V} (p : G.Walk u v) : |f u - f v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have he := abs_le.mp (hf h)
    have hp := abs_le.mp ih
    apply abs_le.mpr
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

theorem rootedLazy_finite [Finite V] (hc : G.Connected) (o : V) :
    Finite (RootedLazy G o) := by
  classical
  let p : ∀ v, G.Walk o v := fun v => (hc o v).some
  have hs : {f : V → ℤ | ∀ v, f v ∈
      Set.Icc (-(p v).length : ℤ) ((p v).length : ℤ)}.Finite :=
    Set.Finite.pi' (fun v => Set.finite_Icc _ _)
  change {f : V → ℤ | IsLazy G f ∧ f o = 0}.Finite
  apply hs.subset
  intro f hf v
  have h := lazy_walk_bound hf.1 (p v)
  rw [hf.2] at h
  simp only [zero_sub, abs_neg] at h
  exact abs_le.mp h

theorem rootedStandard_finite [Finite V] (hc : G.Connected) (o : V) :
    Finite (RootedStandard G o) := by
  have hs : {f : V → ℤ | IsLazy G f ∧ f o = 0}.Finite := rootedLazy_finite hc o
  exact hs.subset (fun _ hf => ⟨isStandard_isLazy hf.1, hf.2⟩)

/-- A proper two-colouring, spelling out the bipartite hypothesis. -/
def HasBipartition (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

theorem rootedLazy_nonempty (G : SimpleGraph V) (o : V) :
    Nonempty (RootedLazy G o) := by
  refine ⟨⟨fun _ => 0, ?_, rfl⟩⟩
  intro u v huv
  simp

theorem rootedStandard_nonempty (hb : HasBipartition G) (o : V) :
    Nonempty (RootedStandard G o) := by
  classical
  obtain ⟨c, hc⟩ := hb
  let f : V → ℤ := fun v => if c v = c o then 0 else 1
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro u v huv
    have hne := hc huv
    cases hu : c u <;> cases hv : c v <;> cases ho : c o <;>
      simp_all [f]
  · simp [f]

/-- The manuscript's max-minus-min convention, including the root. -/
noncomputable def heightRange [Fintype V] (o : V) (f : V → ℤ) : ℤ := by
  classical
  letI : Nonempty V := ⟨o⟩
  exact Finset.univ.sup' Finset.univ_nonempty f -
    Finset.univ.inf' Finset.univ_nonempty f

noncomputable def lazyExpectation [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) : ℝ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  exact (∑ f : RootedLazy G o, (heightRange o f.val : ℝ)) /
    (Fintype.card (RootedLazy G o) : ℝ)

noncomputable def standardExpectation [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) : ℝ := by
  letI := rootedStandard_finite hc o
  letI := Fintype.ofFinite (RootedStandard G o)
  exact (∑ f : RootedStandard G o, (heightRange o f.val : ℝ)) /
    (Fintype.card (RootedStandard G o) : ℝ)

/-!
The following definitions freeze the exact end-to-end specifications.
Their unconditional proofs are `bhm_verified`, `lnr_verified`, and
`lnr_strict_verified` in GIRW/Main.lean. Fin (n+1) ranges over all nonempty
finite labelled vertex sets; the specifications have not been weakened.
-/

def BHMExpectationStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (hc : G.Connected),
    HasBipartition G →
    standardExpectation G hc 0 ≤
      standardExpectation (SimpleGraph.pathGraph (n+1))
        (SimpleGraph.pathGraph_connected n) 0

def LNRExpectationStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (hc : G.Connected),
    lazyExpectation G hc 0 ≤
      lazyExpectation (SimpleGraph.pathGraph (n+1))
        (SimpleGraph.pathGraph_connected n) 0

def LNRStrictStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (hc : G.Connected),
    (∃ (u : Fin (n+1)) (p : G.Walk u u), p.IsCycle) →
    lazyExpectation G hc 0 <
      lazyExpectation (SimpleGraph.pathGraph (n+1))
        (SimpleGraph.pathGraph_connected n) 0

end GIRW
