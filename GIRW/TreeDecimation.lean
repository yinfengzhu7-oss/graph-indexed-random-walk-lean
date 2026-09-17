import GIRW.TreeProductMean
import GIRW.TreeComponentMean
import GIRW.DecimationExpectation
import GIRW.TreeColor

namespace GIRW

open scoped Classical BigOperators
open PathEnvelope

variable {V : Type} {G : SimpleGraph V}

theorem tree_option_none_boundary (hT : G.IsTree) (o : V) (g : RootedLazy G o)
    (e : G.edgeSet) :
    treeLazyOptionEquiv hT o g e = none ↔
      g.val (boundaryEdgeSource e) = g.val (boundaryEdgeTarget e) := by
  rw [treeLazyOptionEquiv_eq_none, ← zero_edge_iff_edgeDart,
    ← boundaryEdge_pair e]
  exact ⟨fun h => h.2, fun h => ⟨boundaryEdge_adj G e, h⟩⟩

theorem tree_option_weight (hT : G.IsTree) (o : V) (g : RootedLazy G o)
    (l : G.edgeSet → ℝ) (e : G.edgeSet) :
    nearestWeight (1 : ℤ) (l e)
      (g.val (boundaryEdgeSource e) - g.val (boundaryEdgeTarget e)) =
    optionEdgeWeight (l e) (treeLazyOptionEquiv hT o g e) := by
  rw [nearestWeight_eq_if_zero _ (g.property.1 (boundaryEdge_adj G e))]
  have he := tree_option_none_boundary hT o g e
  cases hs : treeLazyOptionEquiv hT o g e with
  | none =>
    have hz := he.mp hs
    simp [optionEdgeWeight, hz]
  | some q =>
    have hz : g.val (boundaryEdgeSource e) ≠ g.val (boundaryEdgeTarget e) := by
      intro h
      have hh := he.mpr h
      rw [hs] at hh
      contradiction
    simp [optionEdgeWeight, sub_ne_zero.mpr hz]

set_option maxHeartbeats 800000 in
/-- The auxiliary tree's actual marginal is a product of independently chosen
edge increments. Its zero-component mean satisfies Proposition 4.4, including
the one-vertex tree and nonconstant edge weights. -/
theorem decimation_tree_component_bound [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) (hT : (commonNeighbourGraph G c false).IsTree) :
    decimationComponentPathMean G c hc hg o ≤
      smooth (Nat.card (ColorClass c false) - 1) := by
  classical
  let H := commonNeighbourGraph G c false
  letI := rootedStandard_finite hg o.val
  letI := Fintype.ofFinite (RootedStandard G o.val)
  letI := rootedLazy_finite hT.1 o
  letI := Fintype.ofFinite (RootedLazy H o)
  letI := Fintype.ofFinite H.edgeSet
  letI : DecidableEq H.edgeSet := Classical.decEq _
  let l : H.edgeSet → ℝ := marginalEdgeLam G c
  let a : ℝ := marginalLeafFactor G c / (Nat.card (RootedStandard G o.val) : ℝ)
  have hl : ∀ e, 2 ≤ l e := marginalEdgeLam_ge_two c hc (treeColor hT) (treeColor_proper hT)
  have hs (F : ℕ → ℝ) :
      (∑ g : RootedLazy H o, decimationMass G c o g *
        F (Nat.card (zeroGraph H g.val).ConnectedComponent - 1)) = a * stepMean l F := by
    unfold stepMean
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (treeLazyOptionEquiv hT o)
    intro g
    rw [tree_components_eq_nonzeroCount hT o g]
    unfold decimationMass
    rw [marginal_weight_edge_factorization c (treeColor hT) (treeColor_proper hT)
      g.val g.property.1]
    simp_rw [tree_option_weight hT o g]
    change marginalLeafFactor G c * (∏ e, optionEdgeWeight (l e)
      (treeLazyOptionEquiv hT o g e)) / (Nat.card (RootedStandard G o.val) : ℝ) *
      F (nonzeroCount (treeLazyOptionEquiv hT o g)) = _
    dsimp only [a]
    ring
  have hm : a * stepMean l (fun _ => 1) = 1 := by
    rw [← hs]
    simpa only [mul_one] using decimationMass_sum_one c hc hg o
  have hz : stepMean l (fun _ => 1) ≠ 0 := by
    rw [stepMean_mass]
    exact ne_of_gt (Finset.prod_pos fun e _ => by linarith [hl e])
  have hav : a = 1 / stepMean l (fun _ => 1) := (eq_div_iff hz).mpr (by simpa using hm)
  have hmean : decimationComponentPathMean G c hc hg o =
      stepMean l b / stepMean l (fun _ => 1) := by
    change (∑ g : RootedLazy H o, decimationMass G c o g *
      b (Nat.card (zeroGraph H g.val).ConnectedComponent - 1)) = _
    rw [hs, hav]
    ring
  rw [hmean]
  have hbound := weighted_option_count_mean_le_half l hl b b_strictMono.monotone
  rw [binomialMean_b_eq_smooth, Finset.card_univ] at hbound
  have he : Fintype.card H.edgeSet = Nat.card (ColorClass c false) - 1 := by
    rw [← Nat.card_eq_fintype_card, ← graphicRank_eq_edges_of_acyclic H hT.2,
      graphicRank_connected H hT.1]
  rw [he] at hbound
  exact hbound

end GIRW
