import GIRW.BHMInduction
import GIRW.DecimationComparison
import GIRW.EvenCycleSurplus
import GIRW.TreeDecimation
import GIRW.TreeLNR

namespace GIRW

open scoped Classical

/-- Proposition 4.4, with every tree, probability, rank and analytic input
supplied by proved statements about the actual height-function model. -/
theorem singleClassComponentBound : SingleClassComponentBound := by
  intro V _ _ G c hc hg o
  have hS := commonNeighbour_connected c hc hg false o
  by_cases ha : (commonNeighbourGraph G c false).IsAcyclic
  · exact decimation_tree_component_bound c hc hg o ⟨hS, ha⟩
  · apply (decimation_component_strict_of_surplus c hc hg o ha ?_).le
    letI := rootedStandard_finite hg o.val
    letI := Fintype.ofFinite (RootedStandard G o.val)
    letI := rootedLazy_finite hS o
    letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) o)
    exact cyclic_actual_rank_surplus c hc hg o ha

/-- Theorem 1.1 on an arbitrary finite vertex type, with any root. -/
theorem bhm_general {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (r : V) (hb : HasBipartition G) :
    standardExpectation G hc r ≤ PathEnvelope.b (Nat.card V - 1) :=
  bhm_of_singleClass singleClassComponentBound G hc r hb

/-- The exact BHM target stated before the formalization was undertaken. -/
theorem bhm_verified : BHMExpectationStatement :=
  bhm_statement_of_singleClass singleClassComponentBound

/-- Corollary 1.2: the exact LNR expectation target, with BHM now discharged. -/
theorem lnr_verified : LNRExpectationStatement :=
  lnr_expectation_statement_of_bhm bhm_general

/-- Corollary 1.2: strictness for every connected graph containing a cycle. -/
theorem lnr_strict_verified : LNRStrictStatement :=
  lnr_strict_statement_of_bhm bhm_general

end GIRW
