import GIRW.LazyForestRank
import GIRW.ZeroConditioning
import GIRW.LazyPathMean

namespace GIRW

open scoped Classical

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The actual expected component-count path envelope is strictly below the
actual lazy path mean whenever the graph has a cycle. -/
theorem lazy_component_mean_strict_path [Fintype V] (hc : G.Connected) (o : V)
    (hcycle : ¬ G.IsAcyclic) :
    lazyComponentPathMean G hc o <
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 := by
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have h := lazy_component_mean_strict_binomial hc o hcycle T hT hTG
  rw [← lazy_path_expectation_eq_binomial, tree_edges_card T hT] at h
  exact h

/-- Explicit intermediate use of BHM on every finite connected bipartite
graph. This is a conditional theorem, not an assumed proof of BHM. -/
theorem lazyExpectation_le_componentPathMean_of_bhm [Fintype V]
    (hBHM : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) (r : W),
      HasBipartition H → standardExpectation H hH r ≤ PathEnvelope.b (Nat.card W - 1))
    (hc : G.Connected) (o : V) :
    lazyExpectation G hc o ≤ lazyComponentPathMean G hc o := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  have hquot (f : RootedLazy G o) : zeroQuotientExpectation G hc o f ≤
      PathEnvelope.b (Nat.card (zeroGraph G f.val).ConnectedComponent - 1) := by
    letI := Fintype.ofFinite (zeroGraph G f.val).ConnectedComponent
    exact hBHM (contractionGraph G (zeroGraph G f.val))
      (contractionGraph_connected hc _) ((zeroGraph G f.val).connectedComponentMk o)
      (zeroContraction_bipartite f.property.1)
  rw [lazyExpectation_zero_contraction]
  unfold weightedZeroQuotientRange lazyComponentPathMean
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun f _ => hquot f)

/-- Cyclic LNR, with its sole remaining input explicitly the BHM theorem.
All contraction, forest-probability, rank-surplus and path-distribution
arguments are supplied by proved theorems about the actual graph samples. -/
theorem lnr_cyclic_of_bhm [Fintype V]
    (hBHM : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) (r : W),
      HasBipartition H → standardExpectation H hH r ≤ PathEnvelope.b (Nat.card W - 1))
    (hc : G.Connected) (o : V) (hcycle : ¬ G.IsAcyclic) :
    lazyExpectation G hc o <
      lazyExpectation (SimpleGraph.pathGraph (Nat.card V - 1 + 1))
        (SimpleGraph.pathGraph_connected (Nat.card V - 1)) 0 :=
  (lazyExpectation_le_componentPathMean_of_bhm hBHM hc o).trans_lt
    (lazy_component_mean_strict_path hc o hcycle)

/-- Direct discharge of the labelled strict LNR target once BHM is supplied. -/
theorem lnr_strict_statement_of_bhm
    (hBHM : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) (r : W),
      HasBipartition H → standardExpectation H hH r ≤ PathEnvelope.b (Nat.card W - 1)) :
    LNRStrictStatement := by
  intro n G hc hcycle
  have hnacyc : ¬ G.IsAcyclic := by
    intro hacyc
    obtain ⟨v, p, hp⟩ := hcycle
    exact hacyc p hp
  let pathMean (k : ℕ) := lazyExpectation (SimpleGraph.pathGraph (k + 1))
    (SimpleGraph.pathGraph_connected k) 0
  have h := lnr_cyclic_of_bhm hBHM hc 0 hnacyc
  change lazyExpectation G hc 0 < pathMean (Nat.card (Fin (n + 1)) - 1) at h
  have hcard : Nat.card (Fin (n + 1)) - 1 = n := by simp [Nat.card_eq_fintype_card]
  rw [hcard] at h
  exact h

end GIRW
