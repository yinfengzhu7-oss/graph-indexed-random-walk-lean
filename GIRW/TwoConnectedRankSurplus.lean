import GIRW.PartialZeroProbability
import GIRW.LeafTreeDeficit
import Mathlib.Tactic.FieldSimp

namespace GIRW

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

def edgeIntersectionEquiv (T A : SimpleGraph V) :
    (T ⊓ A).edgeSet ≃ {e : T.edgeSet // e.val ∈ A.edgeSet} where
  toFun e := by
    have h : e.val ∈ T.edgeSet ∧ e.val ∈ A.edgeSet := by
      simpa only [SimpleGraph.edgeSet_inf, Set.mem_inter_iff] using e.property
    exact ⟨⟨e.val, h.1⟩, h.2⟩
  invFun e := ⟨e.val.val, by rw [SimpleGraph.edgeSet_inf]; exact ⟨e.val.property, e.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_card_subtype_comm {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) :
    (∑ a, Nat.card {b // P a b}) = ∑ b, Nat.card {a // P a b} := by
  rw [← Nat.card_sigma, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
      invFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem zero_edge_mem_count_bound [Finite V] (hc : G.Connected) (o : V)
    {T : SimpleGraph V} (hTG : T ≤ G) (e : T.edgeSet) :
    Nat.card (RootedLazy G o) ≤
      3 * Nat.card {f : RootedLazy G o // e.val ∈ (zeroGraph G f.val).edgeSet} := by
  rcases e with ⟨e, he⟩
  obtain ⟨u, v⟩ := e
  have hcard : Nat.card {f : RootedLazy G o // s(u,v) ∈ (zeroGraph G f.val).edgeSet} =
      Nat.card (ZeroEdgeEvent G o u v) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun f =>
      ⟨fun h => h.2, fun h => ⟨hTG he, h⟩⟩)
  rw [hcard]
  exact connected_zero_edge_count_bound hc o (hTG he)

/-- Linear expectation of the genuine zero-edge count on a fixed spanning
tree, derived by double counting and the already proved single-edge bound. -/
theorem tree_zero_total_lower [Fintype V] (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] (T : SimpleGraph V) (hT : T.IsTree) (hTG : T ≤ G) :
    (Nat.card V - 1) * Nat.card (RootedLazy G o) ≤
      3 * ∑ f : RootedLazy G o, Nat.card (T ⊓ zeroGraph G f.val).edgeSet := by
  have hcard : Nat.card T.edgeSet = Nat.card V - 1 := by
    rw [← graphicRank_eq_edges_of_acyclic T hT.2, graphicRank_connected T hT.1]
  have hs : (∑ f : RootedLazy G o, Nat.card (T ⊓ zeroGraph G f.val).edgeSet) =
      ∑ e : T.edgeSet, Nat.card {f : RootedLazy G o // e.val ∈ (zeroGraph G f.val).edgeSet} := by
    simp_rw [Nat.card_congr (edgeIntersectionEquiv T _)]
    exact sum_card_subtype_comm (fun (f : RootedLazy G o) (e : T.edgeSet) =>
      e.val ∈ (zeroGraph G f.val).edgeSet)
  rw [hs, Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ => zero_edge_mem_count_bound hc o hTG e)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hcard]
    using hsum

noncomputable def lazyRankTotal [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (o : V) : ℕ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  exact ∑ f : RootedLazy G o, graphicRank (zeroGraph G f.val)

noncomputable def lazyRankExpectation [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (o : V) : ℝ :=
  (lazyRankTotal G hc o : ℝ) / Nat.card (RootedLazy G o)

noncomputable def lazyRankSurplus [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (o : V) : ℝ :=
  lazyRankExpectation G hc o - (Nat.card V - 1 : ℕ) / 3

theorem lazyRank_total_vertex_two_connected [Fintype V] (hc : G.Connected) (o : V)
    (hn : 3 ≤ Nat.card V) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) :
    7 * (Nat.card V - 1) * (Nat.card V - 1) * Nat.card (RootedLazy G o) +
      6 * Nat.card (RootedLazy G o) ≤ 21 * (Nat.card V - 1) * lazyRankTotal G hc o := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  obtain ⟨S, hSG, hS⟩ := hc.exists_isTree_le
  let T := leafTreeFamily G S hSG hdel
  let m := 2 * (Nat.card V - 1)
  let N := Nat.card (RootedLazy G o)
  let I := Nat.card (PartialZeroEvent G o)
  let Q := lazyRankTotal G hc o
  let B := ∑ e : S.Dart, ∑ f : RootedLazy G o, Nat.card (T e ⊓ zeroGraph G f.val).edgeSet
  have ht : m * ((Nat.card V - 1) * N) ≤ 3 * B := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
      tree_zero_total_lower hc o (T e) (leafTreeFamily_spec G S hSG hdel e).2.1
        (leafTreeFamily_spec G S hSG hdel e).1)
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, tree_dart_card S hS,
      ← Finset.mul_sum] using hsum
  have hi : (∑ f : RootedLazy G o,
      if zeroGraph G f.val ≠ ⊥ ∧ zeroGraph G f.val ≠ G then 1 else 0) = I := by
    change _ = Nat.card {f : RootedLazy G o // zeroGraph G f.val ≠ ⊥ ∧ zeroGraph G f.val ≠ G}
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_subtype, Finset.sum_boole]
  have hq : B + I ≤ m * Q := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (f : RootedLazy G o) _ =>
      leafTreeFamily_sum_deficit S hS hSG hdel f.val)
    rw [Finset.sum_add_distrib, hi, Finset.sum_comm] at hsum
    simpa only [← Finset.mul_sum, lazyRankTotal, m, Q, B, T] using hsum
  have hp : 4 * N ≤ 7 * I := by
    by_cases hb : HasBipartition G
    · have hn4 := bipartite_vertex_deletion_connected_card hc hb hn hdel
      exact partialZeroEvent_count_four_sevenths hc o (by omega)
    · have hh := partialZeroEvent_count_six_sevenths_nonbipartite hc hb o (by omega)
      change 6 * N ≤ 7 * I at hh
      omega
  change 7 * (Nat.card V - 1) * (Nat.card V - 1) * N + 6 * N ≤ 21 * (Nat.card V - 1) * Q
  dsimp [m] at ht hq
  nlinarith

/-- Lemma 5.3 for every vertex-2-connected graph, with the actual uniform lazy
expectation of the actual graphic rank. All probabilistic inputs are proved. -/
theorem lazyRankSurplus_vertex_two_connected [Fintype V] (hc : G.Connected) (o : V)
    (hn : 3 ≤ Nat.card V) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) :
    2 / (7 * (Nat.card V - 1 : ℕ) : ℝ) ≤ lazyRankSurplus G hc o := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_nonempty G o
  have hN : (0 : ℝ) < Nat.card (RootedLazy G o) := by exact_mod_cast Nat.card_pos
  have hd : (0 : ℝ) < (Nat.card V - 1 : ℕ) := by exact_mod_cast (by omega : 0 < Nat.card V - 1)
  have hc' : (7 : ℝ) * (Nat.card V - 1 : ℕ) * (Nat.card V - 1 : ℕ) * Nat.card (RootedLazy G o) +
      6 * Nat.card (RootedLazy G o) ≤ 21 * (Nat.card V - 1 : ℕ) * lazyRankTotal G hc o := by
    exact_mod_cast lazyRank_total_vertex_two_connected hc o hn hdel
  unfold lazyRankSurplus lazyRankExpectation
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hN).mpr
  have hden : (0 : ℝ) < 21 * (Nat.card V - 1 : ℕ) := by positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  field_simp
  nlinarith

theorem lazyRank_total_lower [Fintype V] (hc : G.Connected) (o : V) :
    (Nat.card V - 1) * Nat.card (RootedLazy G o) ≤ 3 * lazyRankTotal G hc o := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (RootedLazy G o)
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have hlow := tree_zero_total_lower hc o T hT hTG
  have hpoint (f : RootedLazy G o) :
      Nat.card (T ⊓ zeroGraph G f.val).edgeSet ≤ graphicRank (zeroGraph G f.val) := by
    apply acyclic_subgraph_edges_le_rank _ inf_le_right
    exact hT.2.comap (SimpleGraph.Hom.ofLE inf_le_left) Function.injective_id
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hpoint f)
  exact hlow.trans (Nat.mul_le_mul_left 3 hsum)

/-- The baseline rank surplus is nonnegative for every connected graph,
including all bridge blocks and the single-vertex graph. -/
theorem lazyRankSurplus_nonneg [Fintype V] (hc : G.Connected) (o : V) :
    0 ≤ lazyRankSurplus G hc o := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_nonempty G o
  have hN : (0 : ℝ) < Nat.card (RootedLazy G o) := by exact_mod_cast Nat.card_pos
  have hc' : ((Nat.card V - 1 : ℕ) : ℝ) * Nat.card (RootedLazy G o) ≤
      3 * lazyRankTotal G hc o := by exact_mod_cast lazyRank_total_lower hc o
  unfold lazyRankSurplus lazyRankExpectation
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hN).mpr
  nlinarith

end GIRW
