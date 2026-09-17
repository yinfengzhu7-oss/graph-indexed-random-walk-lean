import GIRW.GraphicRank

open scoped BigOperators
namespace GIRW

open SimpleGraph

theorem graphicRank_eq_of_reachable_eq {V : Type*} (G H : SimpleGraph V)
    (h : G.Reachable = H.Reachable) : graphicRank G = graphicRank H := by
  unfold graphicRank SimpleGraph.ConnectedComponent
  rw [h]

theorem reachable_sup_mono_left {V : Type*} {G H F : SimpleGraph V}
    (h : ∀ u v, G.Reachable u v → H.Reachable u v) {u v : V} :
    (G ⊔ F).Reachable u v → (H ⊔ F).Reachable u v := by
  rintro ⟨p⟩
  induction p with
  | nil => exact .refl _
  | @cons u v z huv p ih =>
    have he : (H ⊔ F).Reachable u v := by
      rcases huv with hu | hu
      · exact (h u v hu.reachable).mono le_sup_left
      · exact hu.reachable.mono le_sup_right
    exact he.trans ih

theorem reachable_sup_congr_left {V : Type*} (G H F : SimpleGraph V)
    (h : G.Reachable = H.Reachable) : (G ⊔ F).Reachable = (H ⊔ F).Reachable := by
  funext u v
  apply propext
  constructor
  · exact reachable_sup_mono_left (fun u v hu => h ▸ hu)
  · exact reachable_sup_mono_left (fun u v hu => h.symm ▸ hu)

theorem graphEdges_sup {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) :
    graphEdges (G ⊔ H) = graphEdges G ∪ graphEdges H := by
  classical
  ext e
  simp [graphEdges]

theorem graphEdges_disjoint_of_inf_eq_bot {V : Type*} [Fintype V]
    (G H : SimpleGraph V) (h : G ⊓ H = ⊥) : Disjoint (graphEdges G) (graphEdges H) := by
  classical
  rw [Finset.disjoint_iff_inter_eq_empty, ← graphEdges_inf, h]
  simp [graphEdges]

theorem graph_edges_sup_card {V : Type*} [Fintype V]
    (G H : SimpleGraph V) (h : G ⊓ H = ⊥) :
    Nat.card (G ⊔ H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  classical
  rw [← graphEdges_card, graphEdges_sup,
    Finset.card_union_of_disjoint (graphEdges_disjoint_of_inf_eq_bot G H h),
    graphEdges_card, graphEdges_card]

/-- A fixed forest extends every local forest inside C. The graph C is spanning:
vertices outside the local subgraph are represented by isolated vertices. -/
theorem fixed_forest_extension {V : Type*} [Fintype V]
    (G C : SimpleGraph V) (hG : G.Connected) (hCG : C ≤ G) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F ⊓ C = ⊥ ∧ F.IsAcyclic ∧
      Nat.card F.edgeSet + graphicRank C = Nat.card V - 1 ∧
      ∀ A : SimpleGraph V, graphicRank (A ⊓ C) + Nat.card (A ⊓ F).edgeSet ≤ graphicRank A := by
  classical
  obtain ⟨TC, hTCC, hTCacyc, hTCreach⟩ := C.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hTCT, hTG, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic
    (hTCC.trans hCG) hTCacyc
  have hmax := (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hTCC hTCacyc).mpr hTCreach
  have hTCeq : TC = T ⊓ C := by
    apply le_antisymm (le_inf hTCT hTCC)
    exact hmax.le_of_ge ⟨inf_le_right, hT.2.anti inf_le_left⟩ (le_inf hTCT hTCC)
  let F := T \ C
  have hFC : F ⊓ C = ⊥ := by
    ext u v
    change ((T.Adj u v ∧ ¬ C.Adj u v) ∧ C.Adj u v) ↔ False
    tauto
  have hFT : F ≤ T := sdiff_le
  have hdecomp : TC ⊔ F = T := by
    ext u v
    change (TC.Adj u v ∨ (T.Adj u v ∧ ¬ C.Adj u v)) ↔ T.Adj u v
    constructor
    · rintro (h | h)
      · exact hTCT h
      · exact h.1
    · intro ht
      by_cases hc : C.Adj u v
      · left
        rw [hTCeq]
        exact ⟨ht, hc⟩
      · exact Or.inr ⟨ht, hc⟩
  have hTCF : TC ⊓ F = ⊥ := by
    apply le_antisymm _ bot_le
    intro u v h
    exact False.elim (h.2.2 (hTCC h.1))
  have hTCcard : Nat.card TC.edgeSet = graphicRank C := by
    rw [← graphicRank_eq_edges_of_acyclic TC hTCacyc]
    exact graphicRank_eq_of_reachable_eq TC C hTCreach
  have hFcard : Nat.card F.edgeSet + graphicRank C = Nat.card V - 1 := by
    have hc := graph_edges_sup_card TC F hTCF
    rw [hdecomp, hTCcard] at hc
    have ht : Nat.card T.edgeSet = Nat.card V - 1 := by
      rw [← graphicRank_eq_edges_of_acyclic T hT.2, graphicRank_connected T hT.1]
    omega
  refine ⟨F, hFT.trans hTG, hFC, hT.2.anti hFT, hFcard, ?_⟩
  intro A
  obtain ⟨J, hJA, hJacyc, hJreach⟩ := (A ⊓ C).exists_isAcyclic_reachable_eq_le
  obtain ⟨TC', hJTC', hTC'C, hTC'acyc, hTC'reach⟩ :=
    C.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic (hJA.trans inf_le_right) hJacyc
  have hTC'F : TC' ⊓ F = ⊥ := by
    apply le_antisymm _ bot_le
    intro u v h
    exact False.elim (h.2.2 (hTC'C h.1))
  have hTC'card : Nat.card TC'.edgeSet = graphicRank C := by
    rw [← graphicRank_eq_edges_of_acyclic TC' hTC'acyc]
    exact graphicRank_eq_of_reachable_eq TC' C hTC'reach
  have hnewConnected : (TC' ⊔ F).Connected := by
    haveI := hG.nonempty
    constructor
    intro u v
    have hreach := reachable_sup_congr_left TC' TC F (hTC'reach.trans hTCreach.symm)
    rw [hreach, hdecomp]
    exact hT.1 u v
  have hnewTree : (TC' ⊔ F).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hnewConnected, ?_⟩
    rw [graph_edges_sup_card TC' F hTC'F, hTC'card]
    have hv : 0 < Nat.card V := by haveI := hG.nonempty; exact Nat.card_pos
    omega
  have hlocal : J ⊔ (A ⊓ F) ≤ TC' ⊔ F := sup_le
    (hJTC'.trans le_sup_left) (inf_le_right.trans le_sup_right)
  have hacyc : (J ⊔ (A ⊓ F)).IsAcyclic := hnewTree.2.anti hlocal
  have hJA' : J ⊔ (A ⊓ F) ≤ A := sup_le (hJA.trans inf_le_left) inf_le_left
  have hJAF : J ⊓ (A ⊓ F) = ⊥ := by
    apply le_antisymm _ bot_le
    intro u v h
    exact False.elim (h.2.2.2 ((hJA h.1).2))
  have hjcard : Nat.card J.edgeSet = graphicRank (A ⊓ C) := by
    rw [← graphicRank_eq_edges_of_acyclic J hJacyc]
    exact graphicRank_eq_of_reachable_eq J (A ⊓ C) hJreach
  have hb := acyclic_subgraph_edges_le_rank hacyc hJA'
  rwa [graph_edges_sup_card J (A ⊓ F) hJAF, hjcard] at hb

end GIRW
