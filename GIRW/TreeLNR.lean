import GIRW.TreeComponentMean
import GIRW.TreeProductMean
import GIRW.LNR

namespace GIRW

open scoped Classical BigOperators

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Exact binomial component-count law on an actual finite tree. -/
theorem tree_component_mean_eq_binomial [Fintype V] (hT : G.IsTree) (o : V) :
    lazyComponentPathMean G hT.1 o =
      PathEnvelope.binomialMean (Finset.range (Nat.card V - 1)) (2 / 3) PathEnvelope.b := by
  letI := Fintype.ofFinite G.edgeSet
  have hw (z : Option Bool) : optionEdgeWeight 1 z = 1 := by
    cases z <;> rfl
  have hsum : (∑ s : G.edgeSet → Option Bool, PathEnvelope.b (nonzeroCount s)) =
      stepMean (fun _ : G.edgeSet => 1) PathEnvelope.b := by
    simp [stepMean, hw]
    congr <;> exact Subsingleton.elim _ _
  have hedge : Nat.card G.edgeSet = Nat.card V - 1 := by
    rw [← graphicRank_eq_edges_of_acyclic G hT.2, graphicRank_connected G hT.1]
  rw [tree_component_mean_eq_option_mean hT o, hsum, stepMean_uniform]
  simp only [← Nat.card_eq_fintype_card]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), hedge]

theorem tree_component_mean_eq_path [Fintype V] (hT : G.IsTree) (o : V) :
    lazyComponentPathMean G hT.1 o =
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 := by
  rw [tree_component_mean_eq_binomial hT o]
  have h := lazy_path_expectation_eq_binomial (Finset.range (Nat.card V - 1))
  rw [Finset.card_range] at h
  exact h.symm

/-- Proposition 5.1, including its equality characterization, independently
of BHM. All averages are over the actual rooted lazy height functions. -/
theorem lazy_component_path_comparison [Fintype V] (hc : G.Connected) (o : V) :
    lazyComponentPathMean G hc o ≤
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 := by
  by_cases ha : G.IsAcyclic
  · exact (tree_component_mean_eq_path ⟨hc, ha⟩ o).le
  · exact (lazy_component_mean_strict_path hc o ha).le

theorem lazy_component_path_eq_iff_tree [Fintype V] (hc : G.Connected) (o : V) :
    lazyComponentPathMean G hc o =
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 ↔ G.IsTree := by
  constructor
  · intro he
    refine ⟨hc, ?_⟩
    by_contra ha
    exact (ne_of_lt (lazy_component_mean_strict_path hc o ha)) he
  · intro hT
    exact tree_component_mean_eq_path hT o

/-- All finite connected graphs satisfy LNR once the BHM theorem has been
supplied: trees use exact independent increments, and cyclic graphs use the
proved strict component-count comparison. -/
theorem lnr_of_bhm [Fintype V]
    (hBHM : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) (r : W),
      HasBipartition H → standardExpectation H hH r ≤ PathEnvelope.b (Nat.card W - 1))
    (hc : G.Connected) (o : V) :
    lazyExpectation G hc o ≤
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 := by
  by_cases ha : G.IsAcyclic
  · exact (lazyExpectation_le_componentPathMean_of_bhm hBHM hc o).trans_eq
      (tree_component_mean_eq_path ⟨hc, ha⟩ o)
  · exact (lnr_cyclic_of_bhm hBHM hc o ha).le

theorem lnr_expectation_statement_of_bhm
    (hBHM : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) (r : W),
      HasBipartition H → standardExpectation H hH r ≤ PathEnvelope.b (Nat.card W - 1)) :
    LNRExpectationStatement := by
  intro n G hc
  let pathMean (k : ℕ) := lazyExpectation (SimpleGraph.pathGraph (k + 1))
    (SimpleGraph.pathGraph_connected k) 0
  have h := lnr_of_bhm hBHM hc 0
  change lazyExpectation G hc 0 ≤ pathMean (Nat.card (Fin (n + 1)) - 1) at h
  have hcard : Nat.card (Fin (n + 1)) - 1 = n := by simp [Nat.card_eq_fintype_card]
  rw [hcard] at h
  exact h

end GIRW
