import GIRW.TreeIncrements
import GIRW.LazyForestRank

namespace GIRW

open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V}

theorem zero_edge_iff_edgeDart (f : V → ℤ) (e : G.edgeSet) :
    e.val ∈ (zeroGraph G f).edgeSet ↔
      f (edgeDart e).snd = f (edgeDart e).fst := by
  have hd := edgeDart_edge e
  constructor
  · intro h
    have hh : (zeroGraph G f).Adj (edgeDart e).fst (edgeDart e).snd := by
      change (edgeDart e).edge ∈ (zeroGraph G f).edgeSet
      rw [hd]
      exact h
    exact hh.2.symm
  · intro h
    have hh : (zeroGraph G f).Adj (edgeDart e).fst (edgeDart e).snd :=
      ⟨(edgeDart e).adj, h.symm⟩
    rw [← hd]
    exact hh

noncomputable def zeroEdgeOptionEquiv (hT : G.IsTree) (o : V) (f : RootedLazy G o) :
    (zeroGraph G f.val).edgeSet ≃
      {e : G.edgeSet // treeLazyOptionEquiv hT o f e = none} where
  toFun e := ⟨⟨e.val, (SimpleGraph.edgeSet_subset_edgeSet.mpr (zeroGraph_le G f.val)) e.property⟩,
    (treeLazyOptionEquiv_eq_none hT o f _).mpr ((zero_edge_iff_edgeDart f.val _).mp e.property)⟩
  invFun e := ⟨e.val.val, (zero_edge_iff_edgeDart f.val e.val).mpr
    ((treeLazyOptionEquiv_eq_none hT o f e.val).mp e.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nonzeroCount_eq_card_ne_none {E : Type*} [Fintype E] (s : E → Option Bool) :
    nonzeroCount s = Nat.card {e : E // s e ≠ none} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold nonzeroCount
  congr 1
  ext e
  cases h : s e <;> simp [h]

/-- On a genuine tree, every zero edge reduces the number of components by
exactly one; nonzero increments count the edges of the contracted tree. -/
theorem tree_components_eq_nonzeroCount [Fintype V] [Fintype G.edgeSet]
    (hT : G.IsTree) (o : V) (f : RootedLazy G o) :
    Nat.card (zeroGraph G f.val).ConnectedComponent - 1 =
      nonzeroCount (treeLazyOptionEquiv hT o f) := by
  have hz : Nat.card (zeroGraph G f.val).edgeSet =
      Nat.card {e : G.edgeSet // treeLazyOptionEquiv hT o f e = none} :=
    Nat.card_congr (zeroEdgeOptionEquiv hT o f)
  have hacyc : (zeroGraph G f.val).IsAcyclic :=
    hT.2.comap (SimpleGraph.Hom.ofLE (zeroGraph_le G f.val)) Function.injective_id
  rw [components_sub_one_eq_dimension_sub_rank,
    graphicRank_eq_edges_of_acyclic _ hacyc, hz,
    nonzeroCount_eq_card_ne_none]
  have hcompl : Nat.card {e : G.edgeSet // treeLazyOptionEquiv hT o f e ≠ none} =
      Nat.card G.edgeSet - Nat.card {e : G.edgeSet // treeLazyOptionEquiv hT o f e = none} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hedge : Nat.card G.edgeSet = Nat.card V - 1 := by
    rw [← graphicRank_eq_edges_of_acyclic G hT.2, graphicRank_connected G hT.1]
  rw [hcompl, hedge]

theorem tree_lazy_card [Finite V] (hT : G.IsTree) (o : V) :
    Nat.card (RootedLazy G o) = 3 ^ Nat.card G.edgeSet := by
  rw [Nat.card_congr (treeLazyOptionEquiv hT o), Nat.card_fun]
  have hthree : Nat.card (Option Bool) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hthree]

/-- Transfer the actual uniform graph average to independent edge choices. -/
theorem tree_component_mean_eq_option_mean [Fintype V] [Fintype G.edgeSet]
    (hT : G.IsTree) (o : V) :
    lazyComponentPathMean G hT.1 o =
      (∑ s : G.edgeSet → Option Bool, PathEnvelope.b (nonzeroCount s)) /
        (3 : ℝ) ^ Nat.card G.edgeSet := by
  letI := rootedLazy_finite hT.1 o
  letI := Fintype.ofFinite (RootedLazy G o)
  unfold lazyComponentPathMean
  rw [tree_lazy_card hT o, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  apply Fintype.sum_equiv (treeLazyOptionEquiv hT o)
  intro f
  exact congrArg PathEnvelope.b (tree_components_eq_nonzeroCount hT o f)

end GIRW
