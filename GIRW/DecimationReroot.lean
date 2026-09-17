import GIRW.CycleRankSurplus
import GIRW.VertexSeparation

namespace GIRW

open scoped Classical BigOperators

variable {V : Type} {G : SimpleGraph V}

theorem constantNeighbourhoodCount_reroot [Fintype V]
    (c : V → Bool) (f : ColorClass c false → ℤ) (o : ColorClass c false) :
    constantNeighbourhoodCount (G := G) c (reroot f o) =
      constantNeighbourhoodCount (G := G) c f := by
  apply constantNeighbourhoodCount_eq_of_zeroPattern
  intro u v _
  simp [reroot]

/-- The genuine marginal law is unchanged by subtracting a new root height. -/
theorem decimationMass_reroot [Fintype V] (c : V → Bool)
    (o o' : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) o) :
    decimationMass G c o' (rerootLazyEquiv (commonNeighbourGraph G c false) o o' g) =
      decimationMass G c o g := by
  unfold decimationMass
  change (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c (reroot g.val o') /
    (Nat.card (RootedStandard G o'.val) : ℝ) = _
  rw [constantNeighbourhoodCount_reroot,
    Nat.card_congr (rerootStandardEquiv G o'.val o.val)]

/-- Transport any statistic whose values correspond under the actual root
change; this includes cycle events, graphic rank, and contracted components. -/
theorem decimation_mean_reroot [Fintype V] (c : V → Bool)
    (o o' : ColorClass c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o')]
    (F : RootedLazy (commonNeighbourGraph G c false) o → ℝ)
    (F' : RootedLazy (commonNeighbourGraph G c false) o' → ℝ)
    (hF : ∀ g, F' (rerootLazyEquiv (commonNeighbourGraph G c false) o o' g) = F g) :
    (∑ g, decimationMass G c o g * F g) =
      ∑ g, decimationMass G c o' g * F' g := by
  apply Fintype.sum_equiv (rerootLazyEquiv (commonNeighbourGraph G c false) o o')
  intro g
  rw [decimationMass_reroot, hF]

theorem decimation_zeroGraph_mean_reroot [Fintype V] (c : V → Bool)
    (o o' : ColorClass c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o')]
    (F : SimpleGraph (ColorClass c false) → ℝ) :
    (∑ g, decimationMass G c o g * F (zeroGraph (commonNeighbourGraph G c false) g.val)) =
      ∑ g, decimationMass G c o' g * F (zeroGraph (commonNeighbourGraph G c false) g.val) := by
  apply decimation_mean_reroot c o o'
  intro g
  change F (zeroGraph (commonNeighbourGraph G c false) (reroot g.val o')) = _
  rw [zeroGraph_reroot]

end GIRW
