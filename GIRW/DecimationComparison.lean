import GIRW.DecimationForest
import GIRW.CycleSelection
import GIRW.ActualCycleSurplus

namespace GIRW

open scoped Classical
variable {V : Type} {G : SimpleGraph V}

theorem nonbipartite_decimation_component_strict [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) (hnb : ¬ HasBipartition (commonNeighbourGraph G c false)) :
    decimationComponentPathMean G c hc hg o <
      PathEnvelope.smooth (Nat.card (ColorClass c false) - 1) := by
  have hS := commonNeighbour_connected c hc hg false o
  have hcyc : ¬ (commonNeighbourGraph G c false).IsAcyclic :=
    fun h => hnb (acyclic_hasBipartition h)
  apply decimation_component_strict_of_surplus c hc hg o hcyc
  letI := rootedStandard_finite hg o.val
  letI := Fintype.ofFinite (RootedStandard G o.val)
  letI := rootedLazy_finite hS o
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) o)
  obtain ⟨k, emb, he⟩ := nonbipartite_odd_embedding hS hnb
  exact odd_cycle_actual_rank_surplus c hc hg o k emb he

end GIRW
