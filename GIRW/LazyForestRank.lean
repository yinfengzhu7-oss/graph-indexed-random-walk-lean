import GIRW.GeneralRankSurplus
import GIRW.PathEnvelopeBounds

namespace GIRW

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

theorem uniform_forestMoment_eq_card {Ω E : Type*} [Fintype Ω] [DecidableEq E]
    (A : Ω → Finset E) (F : Finset E) :
    FiniteComparison.forestMoment Finset.univ (fun _ : Ω => 1 / (Nat.card Ω : ℝ)) A F =
      (Nat.card {ω : Ω // F ⊆ A ω} : ℝ) / Nat.card Ω := by
  unfold FiniteComparison.forestMoment
  simp_rw [one_div_mul_eq_div]
  rw [← Finset.sum_div]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

theorem zero_forest_event_iff [Fintype V] (o : V) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.edgeSet) (f : RootedLazy G o) :
    F ⊆ graphEdges (zeroGraph G f.val) ↔
      ∀ ⦃u v⦄, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Adj u v → f.val u = f.val v := by
  constructor
  · intro h u v huv
    have hz := h huv.1
    have hz' : (zeroGraph G f.val).Adj u v := by simpa only [graphEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hz
    exact hz'.2
  · intro h e he
    obtain ⟨u, v⟩ := e
    have huv : G.Adj u v := hF _ he
    have hz : (zeroGraph G f.val).Adj u v := ⟨huv, h ⟨he, huv.ne⟩⟩
    simpa only [graphEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hz

theorem lazy_uniform_forest_bound [Fintype V] (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.edgeSet) :
    (1 / 3 : ℝ) ^ F.card ≤ FiniteComparison.forestMoment Finset.univ
      (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
      (fun f => graphEdges (zeroGraph G f.val)) F := by
  rw [uniform_forestMoment_eq_card]
  have hcard : Nat.card {f : RootedLazy G o // F ⊆ graphEdges (zeroGraph G f.val)} =
      Nat.card (PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))) o) := by
    exact Nat.card_congr (Equiv.subtypeEquivRight (zero_forest_event_iff o F hF))
  rw [hcard]
  exact zero_edges_probability_bound hc o F hF

theorem lazy_uniform_mean_one [Finite V] (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] :
    PathEnvelope.mean Finset.univ
      (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ)) (fun _ => 1) = 1 := by
  letI := rootedLazy_nonempty G o
  have hn : (Nat.card (RootedLazy G o) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold PathEnvelope.mean
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_one_div_cancel hn

theorem lazy_uniform_mean_rank [Fintype V] (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] :
    PathEnvelope.mean Finset.univ
      (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
      (fun f => (graphicRank (zeroGraph G f.val) : ℝ)) = lazyRankExpectation G hc o := by
  unfold PathEnvelope.mean lazyRankExpectation lazyRankTotal
  simp_rw [one_div_mul_eq_div]
  rw [← Finset.sum_div, Nat.cast_sum]
  congr 1
  congr <;> exact Subsingleton.elim _ _

noncomputable def lazyComponentPathMean [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) : ℝ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  exact (∑ f : RootedLazy G o, PathEnvelope.b (Nat.card (zeroGraph G f.val).ConnectedComponent - 1)) /
    Nat.card (RootedLazy G o)

theorem lazy_uniform_component_mean [Fintype V] (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] :
    PathEnvelope.mean Finset.univ
      (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
      (fun f => PathEnvelope.b (Nat.card V - 1 - graphicRank (zeroGraph G f.val))) =
      lazyComponentPathMean G hc o := by
  unfold PathEnvelope.mean lazyComponentPathMean
  simp_rw [one_div_mul_eq_div, ← components_sub_one_eq_dimension_sub_rank]
  rw [← Finset.sum_div]
  congr 1
  congr <;> exact Subsingleton.elim _ _

/-- The strict component-count comparison (5.10), before applying BHM. Every
graph-theoretic and probabilistic input of the analytic theorem is discharged. -/
theorem lazy_component_mean_strict_binomial [Fintype V] (hc : G.Connected) (o : V)
    (hcycle : ¬ G.IsAcyclic) (T : SimpleGraph V) (hT : T.IsTree) (hTG : T ≤ G) :
    lazyComponentPathMean G hc o < PathEnvelope.binomialMean (graphEdges T) (2 / 3) PathEnvelope.b := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  letI := hc.nonempty
  have hforest : ∀ F ∈ (graphEdges T).powerset, (1 - (2 / 3 : ℝ)) ^ F.card ≤
      FiniteComparison.forestMoment Finset.univ
        (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
        (fun f => graphEdges (zeroGraph G f.val)) F := by
    intro F hF
    have hs : F ⊆ graphEdges T := Finset.mem_powerset.mp hF
    have hfg : ∀ e ∈ F, e ∈ G.edgeSet := by
      intro e he
      have ht : e ∈ T.edgeSet := by simpa only [graphEdges, SimpleGraph.mem_edgeFinset] using hs he
      exact (SimpleGraph.edgeSet_subset_edgeSet.mpr hTG) ht
    simpa only [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using lazy_uniform_forest_bound hc o F hfg
  have hdelta : 2 / (7 * ((graphEdges T).card : ℝ)) ≤
      PathEnvelope.mean Finset.univ
        (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
        (fun f => (graphicRank (zeroGraph G f.val) : ℝ)) -
          (1 - (2 / 3 : ℝ)) * (graphEdges T).card := by
    rw [lazy_uniform_mean_rank hc o, tree_edges_card T hT]
    convert lazyRankSurplus_not_acyclic hc o hcycle using 1
    unfold lazyRankSurplus
    ring
  have hd : 2 ≤ (graphEdges T).card := by
    rw [tree_edges_card T hT]
    have h := card_three_le_of_not_acyclic hcycle
    omega
  have h := PathEnvelope.finite_forest_strict_lazy Finset.univ
    (fun _ : RootedLazy G o => 1 / (Nat.card (RootedLazy G o) : ℝ))
    (fun _ _ => by positivity) (lazy_uniform_mean_one hc o)
    (fun f => graphEdges (zeroGraph G f.val)) (graphEdges T)
    (fun f => graphicRank (zeroGraph G f.val))
    (fun f _ => tree_intersection_edges_le_rank T (zeroGraph G f.val) hT.2)
    (fun f _ => by rw [tree_edges_card T hT]; exact graphicRank_le_card_sub_one _) hd hforest hdelta
  rw [tree_edges_card T hT, lazy_uniform_component_mean hc o] at h
  exact h

end GIRW
