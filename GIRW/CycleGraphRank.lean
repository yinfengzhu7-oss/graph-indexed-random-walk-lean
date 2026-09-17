import GIRW.CycleRankSurplus
import GIRW.FixedForestExtension
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped BigOperators
namespace GIRW
open SimpleGraph
attribute [local instance] Classical.propDecidable

theorem isAcyclic_of_lt_connected_isCycles {V : Type*} [Fintype V]
    {A S : SimpleGraph V} (hAS : A ≤ S) (hne : A ≠ S)
    (hS : S.Connected) (hcyc : S.IsCycles) : A.IsAcyclic := by
  classical
  intro u p hp
  let q := p.mapLe hAS
  have hq : q.IsCycle := hp.mapLe hAS
  have hall (v : V) : v ∈ q.toSubgraph.verts := by
    obtain ⟨r⟩ := hS u v
    have transport {a b : V} (r : S.Walk a b)
        (ha : a ∈ q.toSubgraph.verts) : b ∈ q.toSubgraph.verts := by
      induction r with
      | nil => exact ha
      | cons hab r ih =>
        apply ih
        exact q.toSubgraph.edge_vert
          ((hq.adj_toSubgraph_iff_of_isCycles hcyc ha _).mpr hab).symm
    exact transport r q.start_mem_verts_toSubgraph
  apply hne
  apply le_antisymm hAS
  intro a b hab
  have hqab := (hq.adj_toSubgraph_iff_of_isCycles hcyc (hall a) b).mpr hab
  exact p.toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe hAS).mp hqab)

theorem cycleGraph_isCycles (n : ℕ) : (cycleGraph (n + 3)).IsCycles := by
  intro v _
  rw [ncard_neighborSet]
  exact cycleGraph_degree_three_le

theorem cycleGraph_edge_card (n : ℕ) :
    Nat.card (cycleGraph (n + 3)).edgeSet = n + 3 := by
  classical
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, edgeFinset_card] at h
  rw [Nat.card_eq_fintype_card]
  omega

theorem cycleGraph_subgraph_rank (n : ℕ) (A : SimpleGraph (Fin (n + 3)))
    (hA : A ≤ cycleGraph (n + 3)) :
    graphicRank A = Nat.card A.edgeSet -
      if A = cycleGraph (n + 3) then 1 else 0 := by
  classical
  by_cases h : A = cycleGraph (n + 3)
  · subst A
    rw [if_pos rfl, cycleGraph_edge_card,
      graphicRank_connected _ (cycleGraph_connected (n := n + 2))]
    simp
  · rw [if_neg h, Nat.sub_zero]
    exact graphicRank_eq_edges_of_acyclic A
      (isAcyclic_of_lt_connected_isCycles hA h
        (cycleGraph_connected (n := n + 2)) (cycleGraph_isCycles n))

def cycleEdgeMap (n : ℕ) (i : Fin (n + 3)) : (cycleGraph (n + 3)).edgeSet :=
  ⟨s(i, i + 1), cycle_successor_adj (n + 1) i⟩

theorem cycleEdgeMap_injective (n : ℕ) : Function.Injective (cycleEdgeMap n) := by
  intro i j hij
  have h := Sym2.eq_iff.mp (congrArg Subtype.val hij)
  rcases h with h | h
  · exact h.1
  · have hi := congrArg Fin.val h.1
    have hj := congrArg Fin.val h.2
    simp only [Fin.val_add_one] at hi hj
    by_cases hiL : i = Fin.last (n + 2) <;>
      by_cases hjL : j = Fin.last (n + 2) <;>
      simp only [hiL, hjL, ite_true, ite_false] at hi hj <;>
      simp only [Fin.ext_iff, Fin.val_last] at hiL hjL
    all_goals try simp only [Fin.val_last] at hi hj
    all_goals omega

noncomputable def cycleEdgeEquiv (n : ℕ) :
    Fin (n + 3) ≃ (cycleGraph (n + 3)).edgeSet :=
  Equiv.ofBijective (cycleEdgeMap n) ⟨cycleEdgeMap_injective n,
    (Fintype.bijective_iff_injective_and_card (cycleEdgeMap n)).mpr
      ⟨cycleEdgeMap_injective n, by
        simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using
          (cycleGraph_edge_card n).symm⟩ |>.2⟩

noncomputable def cycleZeroCount (n : ℕ) (f : Fin (n + 3) → ℤ) : ℕ :=
  (Finset.univ.filter fun i => f i = f (i + 1)).card

def cycleZeroEdgeMap (n : ℕ) (f : Fin (n + 3) → ℤ)
    (i : {i // f i = f (i + 1)}) : (zeroGraph (cycleGraph (n + 3)) f).edgeSet :=
  ⟨s(i.val, i.val + 1), cycle_successor_adj (n + 1) i.val, i.property⟩

theorem cycleZeroEdgeMap_bijective (n : ℕ) (f : Fin (n + 3) → ℤ) :
    Function.Bijective (cycleZeroEdgeMap n f) := by
  constructor
  · intro i j hij
    apply Subtype.ext
    apply cycleEdgeMap_injective n
    have hpair : s(i.val, i.val + 1) = s(j.val, j.val + 1) :=
      congrArg (fun x : (zeroGraph (cycleGraph (n + 3)) f).edgeSet => x.val) hij
    exact Subtype.ext hpair
  · rintro ⟨e, he⟩
    obtain ⟨a, b⟩ := e
    let es : (cycleGraph (n + 3)).edgeSet := ⟨s(a, b), he.1⟩
    obtain ⟨i, hi⟩ := (cycleEdgeEquiv n).surjective es
    have hipair : s(i, i + 1) = s(a, b) := congrArg Subtype.val hi
    have hei : f i = f (i + 1) := by
      have h : s(i, i + 1) ∈ (zeroGraph (cycleGraph (n + 3)) f).edgeSet :=
        hipair.symm ▸ he
      exact h.2
    exact ⟨⟨i, hei⟩, Subtype.ext hipair⟩

theorem cycleZeroCount_eq_card (n : ℕ) (f : Fin (n + 3) → ℤ) :
    cycleZeroCount n f = Nat.card (zeroGraph (cycleGraph (n + 3)) f).edgeSet := by
  classical
  have h := Nat.card_congr (Equiv.ofBijective _ (cycleZeroEdgeMap_bijective n f))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, cycleZeroCount] using h

theorem cycleZeroCount_parity (n : ℕ) (f : Fin (n + 3) → ℤ)
    (hf : IsLazy (cycleGraph (n + 3)) f) :
    ∃ k : ℕ, n + 3 = cycleZeroCount n f + 2 * k := by
  classical
  let plus := Finset.univ.filter fun i => f (i + 1) - f i = 1
  have hsum : (∑ i, (f (i + 1) - f i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ i, f (i + 1)) = ∑ i, f i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
    omega
  have hid (i : Fin (n + 3)) :
      (1 : ℤ) = (if f i = f (i + 1) then 1 else 0) +
        2 * (if f (i + 1) - f i = 1 then 1 else 0) - (f (i + 1) - f i) := by
    have hi := hf (cycle_successor_adj (n + 1) i)
    rw [abs_le] at hi
    split_ifs <;> omega
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hid i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsum, sub_zero] at ht
  have hz : (∑ i : Fin (n + 3), if f i = f (i + 1) then (1 : ℤ) else 0) =
      cycleZeroCount n f := by simp [cycleZeroCount]
  have hp : (∑ i : Fin (n + 3), if f (i + 1) - f i = 1 then (1 : ℤ) else 0) =
      plus.card := by simp [plus]
  rw [hz, hp] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at ht
  exact ⟨plus.card, by exact_mod_cast ht⟩

theorem odd_cycleZeroCount_pos (k : ℕ) (f : Fin (2 * k + 3) → ℤ)
    (hf : IsLazy (cycleGraph (2 * k + 3)) f) : 1 ≤ cycleZeroCount (2 * k) f := by
  obtain ⟨r, hr⟩ := cycleZeroCount_parity (2 * k) f hf
  omega

theorem even_cycleZeroCount_ne_one (k : ℕ) (f : Fin (2 * k + 1 + 3) → ℤ)
    (hf : IsLazy (cycleGraph (2 * k + 1 + 3)) f) :
    cycleZeroCount (2 * k + 1) f = 0 ∨ 2 ≤ cycleZeroCount (2 * k + 1) f := by
  obtain ⟨r, hr⟩ := cycleZeroCount_parity (2 * k + 1) f hf
  omega

theorem isAcyclic_of_lt_singleComponent_isCycles {V : Type*} [Fintype V]
    {A S : SimpleGraph V} (hAS : A ≤ S) (hne : A ≠ S)
    (hS : ∀ a b c d, S.Adj a b → S.Adj c d → S.Reachable a c)
    (hcyc : S.IsCycles) : A.IsAcyclic := by
  classical
  intro u p hp
  let q := p.mapLe hAS
  have hq : q.IsCycle := hp.mapLe hAS
  have hu : S.Adj u q.snd := q.adj_snd hq.not_nil
  have hall {a b : V} (hab : S.Adj a b) : a ∈ q.toSubgraph.verts := by
    obtain ⟨r⟩ := hS u q.snd a b hu hab
    have transport {a b : V} (r : S.Walk a b)
        (ha : a ∈ q.toSubgraph.verts) : b ∈ q.toSubgraph.verts := by
      induction r with
      | nil => exact ha
      | cons hab r ih =>
        apply ih
        exact q.toSubgraph.edge_vert
          ((hq.adj_toSubgraph_iff_of_isCycles hcyc ha _).mpr hab).symm
    exact transport r q.start_mem_verts_toSubgraph
  apply hne
  apply le_antisymm hAS
  intro a b hab
  have hqab := (hq.adj_toSubgraph_iff_of_isCycles hcyc (hall hab) b).mpr hab
  exact p.toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe hAS).mp hqab)

theorem singleCycle_graphicRank {V : Type*} [Fintype V] (S : SimpleGraph V)
    (hS : ∀ a b c d, S.Adj a b → S.Adj c d → S.Reachable a c)
    (hcyc : S.IsCycles) (hnacyc : ¬S.IsAcyclic) :
    graphicRank S = Nat.card S.edgeSet - 1 := by
  classical
  obtain ⟨F, hFS, hFacyc, hreach⟩ := S.exists_isAcyclic_reachable_eq_le
  have hne : F ≠ S := fun h => hnacyc (h ▸ hFacyc)
  have hex : ∃ a b, S.Adj a b ∧ ¬F.Adj a b := by
    by_contra hh
    push_neg at hh
    exact hne (le_antisymm hFS hh)
  obtain ⟨a, b, hab, hFab⟩ := hex
  have hsup : F ⊔ edge a b = S := by
    by_contra hn
    have hsuple : F ⊔ edge a b ≤ S := sup_le hFS ((edge_le_iff S).mpr (Or.inr hab))
    have hsupacyc := isAcyclic_of_lt_singleComponent_isCycles hsuple hn hS hcyc
    have hmax := (maximal_isAcyclic_iff_reachable_eq hFS hFacyc).mpr hreach
    have hle := hmax.le_of_ge ⟨hsuple, hsupacyc⟩ le_sup_left
    exact hFab (hle (Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab.ne⟩)))
  have hcard : Nat.card S.edgeSet = Nat.card F.edgeSet + 1 := by
    rw [← hsup]
    simpa only [Nat.card_eq_fintype_card, ← edgeFinset_card] using
      F.card_edgeFinset_sup_edge hFab hab.ne
  rw [← graphicRank_eq_of_reachable_eq F S hreach,
    graphicRank_eq_edges_of_acyclic F hFacyc, hcard]
  omega

theorem singleCycle_subgraph_rank {V : Type*} [Fintype V]
    {A S : SimpleGraph V} (hAS : A ≤ S)
    (hS : ∀ a b c d, S.Adj a b → S.Adj c d → S.Reachable a c)
    (hcyc : S.IsCycles) (hnacyc : ¬S.IsAcyclic) :
    graphicRank A = Nat.card A.edgeSet - if A = S then 1 else 0 := by
  classical
  by_cases h : A = S
  · subst A
    simp only [ite_true]
    exact singleCycle_graphicRank S hS hcyc hnacyc
  · rw [if_neg h, Nat.sub_zero]
    exact graphicRank_eq_edges_of_acyclic A
      (isAcyclic_of_lt_singleComponent_isCycles hAS h hS hcyc)

theorem map_cycleGraph_isCycles {V : Type*} [Fintype V] (n : ℕ)
    (emb : Fin (n + 3) ↪ V) : ((cycleGraph (n + 3)).map emb).IsCycles := by
  classical
  rintro v ⟨w, hadj⟩
  obtain ⟨a, b, hab, ha, hb⟩ := (map_adj emb _ v w).mp hadj
  rw [← ha, ncard_neighborSet, degree_map_apply]
  exact cycleGraph_degree_three_le

theorem map_cycleGraph_edge_connected {V : Type*} (n : ℕ)
    (emb : Fin (n + 3) ↪ V) :
    ∀ a b c d, ((cycleGraph (n + 3)).map emb).Adj a b →
      ((cycleGraph (n + 3)).map emb).Adj c d →
      ((cycleGraph (n + 3)).map emb).Reachable a c := by
  intro a b c d hab hcd
  obtain ⟨a', b', _, rfl, rfl⟩ := (map_adj emb _ a b).mp hab
  obtain ⟨c', d', _, rfl, rfl⟩ := (map_adj emb _ c d).mp hcd
  exact ((cycleGraph_connected (n := n + 2)) a' c').map
    (SimpleGraph.Embedding.map emb _).toHom

theorem map_cycleGraph_not_acyclic {V : Type*} (n : ℕ)
    (emb : Fin (n + 3) ↪ V) : ¬ ((cycleGraph (n + 3)).map emb).IsAcyclic := by
  intro h
  exact h ((cycleGraph.cycle n).map (SimpleGraph.Embedding.map emb _).toHom)
    (cycleGraph.isCycle_cycle.map emb.injective)

theorem map_cycleGraph_subgraph_rank {V : Type*} [Fintype V] (n : ℕ)
    (emb : Fin (n + 3) ↪ V) (A : SimpleGraph V)
    (hA : A ≤ (cycleGraph (n + 3)).map emb) :
    graphicRank A = Nat.card A.edgeSet -
      if A = (cycleGraph (n + 3)).map emb then 1 else 0 :=
  singleCycle_subgraph_rank hA (map_cycleGraph_edge_connected n emb)
    (map_cycleGraph_isCycles n emb) (map_cycleGraph_not_acyclic n emb)

theorem map_edge_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (emb : V ↪ W) :
    Nat.card (G.map emb).edgeSet = Nat.card G.edgeSet := by
  classical
  simpa only [Nat.card_eq_fintype_card, ← edgeFinset_card] using
    card_edgeFinset_map emb G

theorem map_cycleGraph_rank {V : Type*} [Fintype V] (n : ℕ)
    (emb : Fin (n + 3) ↪ V) : graphicRank ((cycleGraph (n + 3)).map emb) = n + 2 := by
  rw [singleCycle_graphicRank _ (map_cycleGraph_edge_connected n emb)
    (map_cycleGraph_isCycles n emb) (map_cycleGraph_not_acyclic n emb),
    map_edge_card, cycleGraph_edge_card]
  omega

theorem zeroGraph_map {V W : Type*} (G : SimpleGraph V) (emb : V ↪ W) (f : W → ℤ) :
    zeroGraph (G.map emb) f = (zeroGraph G (f ∘ emb)).map emb := by
  ext a b
  simp only [zeroGraph_adj, map_adj]
  constructor
  · rintro ⟨⟨a', b', hab, rfl, rfl⟩, heq⟩
    exact ⟨a', b', ⟨hab, heq⟩, rfl, rfl⟩
  · rintro ⟨a', b', ⟨hab, heq⟩, rfl, rfl⟩
    exact ⟨⟨a', b', hab, rfl, rfl⟩, heq⟩

theorem zeroGraph_map_cycle_edge_card {V : Type*} [Fintype V] (n : ℕ)
    (emb : Fin (n + 3) ↪ V) (f : V → ℤ) :
    Nat.card (zeroGraph ((cycleGraph (n + 3)).map emb) f).edgeSet =
      cycleZeroCount n (f ∘ emb) := by
  rw [zeroGraph_map, map_edge_card, cycleZeroCount_eq_card]

theorem subgraph_eq_iff_edge_card_eq {V : Type*} [Fintype V]
    {A S : SimpleGraph V} (hAS : A ≤ S) :
    A = S ↔ Nat.card A.edgeSet = Nat.card S.edgeSet := by
  classical
  constructor
  · rintro rfl; rfl
  · intro h
    apply edgeSet_inj.mp
    exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hAS) h.ge

theorem map_cycleGraph_zero_rank_real {V : Type*} [Fintype V] (n : ℕ)
    (emb : Fin (n + 3) ↪ V) (f : V → ℤ) :
    (graphicRank (zeroGraph ((cycleGraph (n + 3)).map emb) f) : ℝ) =
      CycleArithmetic.cycleRankValue (n + 3) (cycleZeroCount n (f ∘ emb)) := by
  classical
  have hfull : zeroGraph ((cycleGraph (n + 3)).map emb) f =
      (cycleGraph (n + 3)).map emb ↔ cycleZeroCount n (f ∘ emb) = n + 3 := by
    rw [subgraph_eq_iff_edge_card_eq (zeroGraph_le _ _),
      zeroGraph_map_cycle_edge_card, map_edge_card, cycleGraph_edge_card]
  rw [map_cycleGraph_subgraph_rank n emb _ (zeroGraph_le _ _),
    zeroGraph_map_cycle_edge_card]
  by_cases h : cycleZeroCount n (f ∘ emb) = n + 3
  · rw [if_pos (hfull.mpr h), h, Nat.cast_sub (by omega)]
    simp [CycleArithmetic.cycleRankValue]
  · rw [if_neg (fun h' => h (hfull.mp h')), Nat.sub_zero]
    have hn : (cycleZeroCount n (f ∘ emb) : ℝ) ≠ n + 3 := by exact_mod_cast h
    simp [CycleArithmetic.cycleRankValue, hn]

end GIRW
