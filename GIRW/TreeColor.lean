import GIRW.Decimation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

theorem hasBipartition_iff_isBipartite : HasBipartition G ↔ G.IsBipartite := by
  constructor
  · rintro ⟨c, hc⟩
    have h := (SimpleGraph.Coloring.mk (G := G) c (fun huv => hc huv)).colorable
    simpa using h
  · intro h
    let c : G.Coloring Bool := h.toColoring (by decide)
    exact ⟨c, fun _ _ huv => c.valid huv⟩

theorem tree_hasBipartition (hT : G.IsTree) : HasBipartition G :=
  hasBipartition_iff_isBipartite.mpr hT.isBipartite

theorem acyclic_hasBipartition (hG : G.IsAcyclic) : HasBipartition G :=
  hasBipartition_iff_isBipartite.mpr hG.isBipartite

noncomputable def treeColor (hT : G.IsTree) : V → Bool :=
  Classical.choose (tree_hasBipartition hT)

theorem treeColor_proper (hT : G.IsTree) : ProperTwoColor G (treeColor hT) :=
  Classical.choose_spec (tree_hasBipartition hT)

end GIRW
