import GIRW.DecimationExpectation
import GIRW.PathEnvelopeBounds
import GIRW.BinomialBalancing
import GIRW.LazyForestRank

namespace GIRW

open scoped Classical
variable {V : Type} {G : SimpleGraph V}

noncomputable def liftColorEdges (c : V → Bool)
    (F : Finset (Sym2 (ColorClass c false))) : Finset (Sym2 V) :=
  F.image (Sym2.map Subtype.val)

theorem liftColorEdges_card (c : V → Bool) (F : Finset (Sym2 (ColorClass c false))) :
    (liftColorEdges c F).card = F.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

theorem liftColorEdges_common (c : V → Bool) (F : Finset (Sym2 (ColorClass c false)))
    (hF : ∀ e ∈ F, e ∈ (commonNeighbourGraph G c false).edgeSet) :
    ∀ u v, s(u,v) ∈ liftColorEdges c F → u ≠ v ∧ ∃ w, G.Adj w u ∧ G.Adj w v := by
  intro u v huv
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp huv
  obtain ⟨x, y⟩ := e
  have hh : (commonNeighbourGraph G c false).Adj x y := hF _ he
  obtain ⟨hne, w, hx, hy⟩ := hh
  have hnval : x.val ≠ y.val := fun h => hne (Subtype.ext h)
  change s(x.val, y.val) = s(u,v) at heq
  rcases Sym2.eq_iff.mp heq with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨hnval, w, hx.symm, hy.symm⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨hnval.symm, w, hy.symm, hx.symm⟩

theorem decimation_zero_event_iff [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) (F : Finset (Sym2 (ColorClass c false)))
    (hF : ∀ e ∈ F, e ∈ (commonNeighbourGraph G c false).edgeSet)
    (f : RootedStandard G o.val) :
    F ⊆ graphEdges (zeroGraph (commonNeighbourGraph G c false)
      (decimateStandard c false o o.val f).val) ↔
      ∀ ⦃u v⦄, (SimpleGraph.fromEdgeSet (↑(liftColorEdges c F) : Set (Sym2 V))).Adj u v →
        f.val u = f.val v := by
  have heq (u v : ColorClass c false) :
      halfHeight c false o f.val u = halfHeight c false o f.val v ↔ f.val u.val = f.val v.val := by
    have hu := halfHeight_scale c hc hg false o u f.property.1
    have hv := halfHeight_scale c hc hg false o v f.property.1
    omega
  constructor
  · intro h u v huv
    obtain ⟨e, he, he'⟩ := Finset.mem_image.mp huv.1
    obtain ⟨x, y⟩ := e
    have hz : (zeroGraph (commonNeighbourGraph G c false)
        (decimateStandard c false o o.val f).val).Adj x y := by
      have hh := h he
      change s(x,y) ∈ (zeroGraph (commonNeighbourGraph G c false)
        (decimateStandard c false o o.val f).val).edgeFinset at hh
      exact SimpleGraph.mem_edgeFinset.mp hh
    have hfxy := (heq x y).mp hz.2
    change s(x.val,y.val) = s(u,v) at he'
    rcases Sym2.eq_iff.mp he' with h' | h'
    · rcases h' with ⟨rfl, rfl⟩
      exact hfxy
    · rcases h' with ⟨rfl, rfl⟩
      exact hfxy.symm
  · intro h e he
    obtain ⟨u, v⟩ := e
    have huv : (commonNeighbourGraph G c false).Adj u v := hF _ he
    have hmem : s(u.val, v.val) ∈ liftColorEdges c F :=
      Finset.mem_image.mpr ⟨s(u,v), he, rfl⟩
    have hz : (zeroGraph (commonNeighbourGraph G c false)
        (decimateStandard c false o o.val f).val).Adj u v := by
      refine ⟨huv, (heq u v).mpr ?_⟩
      exact h ⟨hmem, fun he => huv.1 (Subtype.ext he)⟩
    simpa only [graphEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hz

theorem decimation_forest_bound [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    (F : Finset (Sym2 (ColorClass c false)))
    (hF : ∀ e ∈ F, e ∈ (commonNeighbourGraph G c false).edgeSet) :
    (1 / 2 : ℝ) ^ F.card ≤ FiniteComparison.forestMoment Finset.univ
      (decimationMass G c o) (fun g => graphEdges (zeroGraph (commonNeighbourGraph G c false) g.val)) F := by
  letI := rootedStandard_finite hg o.val
  letI := Fintype.ofFinite (RootedStandard G o.val)
  have hm := decimation_mean_eq c hc hg o o.val
    (fun g => if F ⊆ graphEdges (zeroGraph (commonNeighbourGraph G c false) g.val) then 1 else 0)
  have hcard : Nat.card {f : RootedStandard G o.val //
      F ⊆ graphEdges (zeroGraph (commonNeighbourGraph G c false)
        (decimateStandard c false o o.val f).val)} =
      Nat.card (StandardPartialZeroFiber G
        (SimpleGraph.fromEdgeSet (↑(liftColorEdges c F) : Set (Sym2 V))) o.val) :=
    Nat.card_congr (Equiv.subtypeEquivRight (decimation_zero_event_iff c hc hg o F hF))
  have hsum : (∑ f : RootedStandard G o.val,
      if F ⊆ graphEdges (zeroGraph (commonNeighbourGraph G c false)
          (decimateStandard c false o o.val f).val) then (1 : ℝ) else 0) =
      (Nat.card (StandardPartialZeroFiber G
        (SimpleGraph.fromEdgeSet (↑(liftColorEdges c F) : Set (Sym2 V))) o.val) : ℝ) := by
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hsum] at hm
  have hp := standard_equal_edges_probability_bound hg o.val c hc
    (liftColorEdges c F) (liftColorEdges_common c F hF)
  rw [liftColorEdges_card] at hp
  change _ ≤ _
  exact hp.trans_eq hm

noncomputable def decimationRankSurplus [Fintype V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) : ℝ := by
  letI := rootedLazy_finite (commonNeighbour_connected c hc hg false o) o
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) o)
  exact (∑ g, decimationMass G c o g *
    (graphicRank (zeroGraph (commonNeighbourGraph G c false) g.val) : ℝ)) -
      (Nat.card (ColorClass c false) - 1 : ℕ) / 2

theorem decimation_component_strict_of_surplus [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) (hcyc : ¬ (commonNeighbourGraph G c false).IsAcyclic)
    (hdelta : 1 / (2 * (Nat.card (ColorClass c false) - 1 : ℕ)) ≤
      decimationRankSurplus G c hc hg o) :
    decimationComponentPathMean G c hc hg o <
      PathEnvelope.smooth (Nat.card (ColorClass c false) - 1) := by
  let S := commonNeighbourGraph G c false
  have hS : S.Connected := commonNeighbour_connected c hc hg false o
  letI := rootedLazy_finite hS o
  letI := Fintype.ofFinite (RootedLazy S o)
  letI := rootedStandard_finite hg o.val
  letI := Fintype.ofFinite (RootedStandard G o.val)
  letI : Nonempty (ColorClass c false) := ⟨o⟩
  obtain ⟨T, hTS, hT⟩ := hS.exists_isTree_le
  have hf : ∀ F ∈ (graphEdges T).powerset, (1 - (1 / 2 : ℝ)) ^ F.card ≤
      FiniteComparison.forestMoment Finset.univ (decimationMass G c o)
        (fun g => graphEdges (zeroGraph S g.val)) F := by
    intro F hF
    have hs : F ⊆ graphEdges T := Finset.mem_powerset.mp hF
    have hfs : ∀ e ∈ F, e ∈ S.edgeSet := by
      intro e he
      have ht : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (hs he)
      exact (SimpleGraph.edgeSet_subset_edgeSet.mpr hTS) ht
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      decimation_forest_bound c hc hg o F hfs
  have hd : 2 ≤ (graphEdges T).card := by
    rw [tree_edges_card T hT]
    have h := card_three_le_of_not_acyclic hcyc
    omega
  have hδ : 1 / (2 * ((graphEdges T).card : ℝ)) ≤
      PathEnvelope.mean Finset.univ (decimationMass G c o)
        (fun g => (graphicRank (zeroGraph S g.val) : ℝ)) -
          (1 - (1 / 2 : ℝ)) * (graphEdges T).card := by
    rw [tree_edges_card T hT]
    convert hdelta using 1
    unfold PathEnvelope.mean decimationRankSurplus
    ring
  have hm : PathEnvelope.mean Finset.univ (decimationMass G c o) (fun _ => 1) = 1 := by
    simpa only [PathEnvelope.mean, mul_one] using decimationMass_sum_one c hc hg o
  have h := PathEnvelope.finite_forest_strict_standard Finset.univ (decimationMass G c o)
    (fun g _ => decimationMass_nonneg c o g) hm
    (fun g => graphEdges (zeroGraph S g.val)) (graphEdges T)
    (fun g => graphicRank (zeroGraph S g.val))
    (fun g _ => tree_intersection_edges_le_rank T _ hT.2)
    (fun g _ => by rw [tree_edges_card T hT]; exact graphicRank_le_card_sub_one _) hd hf hδ
  rw [PathEnvelope.binomialMean_b_eq_smooth, tree_edges_card T hT] at h
  simpa only [PathEnvelope.mean, decimationComponentPathMean,
    ← components_sub_one_eq_dimension_sub_rank] using h

end GIRW
