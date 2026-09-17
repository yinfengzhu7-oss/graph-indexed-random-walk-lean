import GIRW.GraphModel
import GIRW.FiniteComparison
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Sigma

namespace GIRW

open SimpleGraph

/-- Graphic rank, computed from the actual connected components. -/
noncomputable def graphicRank {V : Type*} (H : SimpleGraph V) : ℕ :=
  Nat.card V - Nat.card H.ConnectedComponent

theorem graphicRank_mono {V : Type*} [Finite V] {H K : SimpleGraph V}
    (h : H ≤ K) : graphicRank H ≤ graphicRank K := by
  exact Nat.sub_le_sub_left (ConnectedComponent.card_le_card_of_le h) _

def componentEdgeMap {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
  fun x => x.1.toSimpleGraph_hom.mapEdgeSet x.2

theorem componentEdgeMap_bijective {V : Type*} (G : SimpleGraph V) :
    Function.Bijective (componentEdgeMap G) := by
  constructor
  · rintro ⟨c, e⟩ ⟨d, f⟩ hef
    have hcd : c = d := by
      obtain ⟨e, he⟩ := e
      obtain ⟨x, y⟩ := e
      obtain ⟨f, hf⟩ := f
      obtain ⟨z, w⟩ := f
      have hpair : s(x.val, y.val) = s(z.val, w.val) := congrArg Subtype.val hef
      rcases Sym2.eq_iff.mp hpair with h | h
      · exact x.property.symm.trans (h.1 ▸ z.property)
      · exact x.property.symm.trans (h.1 ▸ w.property)
    cases hcd
    congr 1
    exact (SimpleGraph.Hom.mapEdgeSet.injective c.toSimpleGraph_hom
      Subtype.val_injective) hef
  · rintro ⟨e, he⟩
    obtain ⟨u, v⟩ := e
    let c := G.connectedComponentMk u
    have hv : G.connectedComponentMk v = c :=
      (ConnectedComponent.sound he.reachable).symm
    exact ⟨⟨c, ⟨s(⟨u, rfl⟩, ⟨v, hv⟩), he⟩⟩, rfl⟩

noncomputable def componentEdgeEquiv {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ G.edgeSet :=
  Equiv.ofBijective _ (componentEdgeMap_bijective G)

/-- Euler's identity for a spanning forest, including isolated vertices. -/
theorem acyclic_card_edges_add_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Nat.card V := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  let (c : G.ConnectedComponent) : Fintype c.toSimpleGraph.edgeSet := Fintype.ofFinite _
  let : Fintype G.edgeSet := Fintype.ofFinite _
  have hc (c : G.ConnectedComponent) :
      Fintype.card c.toSimpleGraph.edgeSet + 1 =
        Fintype.card {x // G.connectedComponentMk x = c} := by
    have ht : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, hG.induce c.supp⟩
    calc
      _ = Fintype.card c := by simpa only [SimpleGraph.edgeFinset_card] using ht.card_edgeFinset
      _ = Fintype.card {x // G.connectedComponentMk x = c} :=
        Fintype.card_congr (show c ≃ {x // G.connectedComponentMk x = c} from
          { toFun := fun x => ⟨x.val, x.property⟩
            invFun := fun x => ⟨x.val, x.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
  have he := Fintype.card_congr (componentEdgeEquiv G)
  have hv := Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  simp only [Fintype.card_sigma] at he hv
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← he, ← hv]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] using Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun c _ => hc c)

theorem graphicRank_eq_edges_of_acyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    graphicRank G = Nat.card G.edgeSet := by
  have h := acyclic_card_edges_add_components G hG
  unfold graphicRank
  omega

theorem acyclic_subgraph_edges_le_rank {V : Type*} [Fintype V]
    {F A : SimpleGraph V} (hF : F.IsAcyclic) (hFA : F ≤ A) :
    Nat.card F.edgeSet ≤ graphicRank A := by
  rw [← graphicRank_eq_edges_of_acyclic F hF]
  exact graphicRank_mono hFA

theorem graphicRank_le_card_sub_one {V : Type*} [Finite V] [Nonempty V]
    (A : SimpleGraph V) : graphicRank A ≤ Nat.card V - 1 := by
  have h : 0 < Nat.card A.ConnectedComponent := Nat.card_pos
  unfold graphicRank
  omega

theorem graphicRank_connected {V : Type*} [Finite V]
    (G : SimpleGraph V) (hc : G.Connected) : graphicRank G = Nat.card V - 1 := by
  let : Nonempty V := hc.nonempty
  let : Subsingleton G.ConnectedComponent := hc.preconnected.subsingleton_connectedComponent
  simp [graphicRank, Nat.card_unique]

noncomputable def graphEdges {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

theorem graphEdges_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (graphEdges G).card = Nat.card G.edgeSet := by
  classical
  simp [graphEdges, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

theorem graphEdges_inf {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) :
    graphEdges (G ⊓ H) = graphEdges G ∩ graphEdges H := by
  classical
  ext e
  simp [graphEdges]

/-- This is the pointwise forest inequality used in Lemma 3.1, with genuine graph rank. -/
theorem tree_intersection_edges_le_rank {V : Type*} [Fintype V] [DecidableEq V]
    (T A : SimpleGraph V) (hT : T.IsAcyclic) :
    (graphEdges T ∩ graphEdges A).card ≤ graphicRank A := by
  rw [← graphEdges_inf, graphEdges_card]
  apply acyclic_subgraph_edges_le_rank _ inf_le_right
  exact hT.comap (SimpleGraph.Hom.ofLE inf_le_left) Function.injective_id

theorem tree_edges_card {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    (graphEdges T).card = Nat.card V - 1 := by
  rw [graphEdges_card, ← graphicRank_eq_edges_of_acyclic T hT.2,
    graphicRank_connected T hT.1]

theorem graphicRank_add_components {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphicRank G + Nat.card G.ConnectedComponent = Nat.card V := by
  apply Nat.sub_add_cancel
  exact Nat.card_le_card_of_surjective G.connectedComponentMk Quot.mk_surjective

/-- The number of edges in a contracted tree is exactly `d - q`. -/
theorem components_sub_one_eq_dimension_sub_rank {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent - 1 = Nat.card V - 1 - graphicRank G := by
  have h := graphicRank_add_components G
  omega

/-- Lemma 3.1 now applies to spanning subgraphs and their true graphic ranks.
The only probabilistic input is the stated lower bound on all forest events. -/
theorem graph_forest_rank_surplus {V Ω : Type*} [Fintype V] [DecidableEq V]
    (t : Finset Ω) (w : Ω → ℝ) (hw : ∀ ω ∈ t, 0 ≤ w ω)
    (A : Ω → SimpleGraph V) (T : SimpleGraph V) (hT : T.IsTree)
    (p s : ℝ)
    (hforest : ∀ F ∈ (graphEdges T).powerset, (1 - p) ^ F.card ≤
      FiniteComparison.forestMoment t w (fun ω => graphEdges (A ω)) F)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (∑ ω ∈ t, w ω * (graphicRank (A ω) : ℝ)) -
      (1 - p) * (Nat.card V - 1 : ℕ) ∧
    ((∑ ω ∈ t, w ω * (graphicRank (A ω) : ℝ)) -
      (1 - p) * (Nat.card V - 1 : ℕ)) * (1 - s) *
        s ^ (Nat.card V - 1 - 1) ≤
      (∑ ω ∈ t, w ω * s ^ (Nat.card V - 1 - graphicRank (A ω))) -
        (1 - p + p * s) ^ (Nat.card V - 1) := by
  let : Nonempty V := hT.1.nonempty
  have hqd (ω : Ω) (_hω : ω ∈ t) : graphicRank (A ω) ≤ (graphEdges T).card := by
    rw [tree_edges_card T hT]
    exact graphicRank_le_card_sub_one _
  simpa only [tree_edges_card T hT] using
    FiniteComparison.finite_forest_rank_surplus t w hw (fun ω => graphEdges (A ω))
      (graphEdges T) (fun ω => graphicRank (A ω))
      (fun ω _ => tree_intersection_edges_le_rank T (A ω) hT.2)
      hqd p s hforest hs0 hs1

end GIRW
