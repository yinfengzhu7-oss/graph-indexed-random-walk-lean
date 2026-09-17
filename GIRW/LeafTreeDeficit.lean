import GIRW.ZeroContraction
import GIRW.GraphicRank
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace GIRW

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Delete all edges at `v` except its edge to `w`. -/
def leafRestrictedGraph (G : SimpleGraph V) (v w : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = v → y = w) ∧ (y = v → x = w)
  symm := ⟨by rintro x y ⟨h, hx, hy⟩; exact ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨by intro x h; exact G.irrefl h.1⟩

theorem leafRestrictedGraph_le (G : SimpleGraph V) (v w : V) :
    leafRestrictedGraph G v w ≤ G := fun _ _ h => h.1

theorem leafRestrictedGraph_connected {v w : V} (hvw : G.Adj v w)
    (hdel : (G.induce {x | x ≠ v}).Connected) : (leafRestrictedGraph G v w).Connected := by
  classical
  let H := leafRestrictedGraph G v w
  haveI : Nonempty V := ⟨v⟩
  let φ : G.induce {x | x ≠ v} →g H :=
    { toFun := Subtype.val
      map_rel' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        exact ⟨hxy, fun he => False.elim (hx he), fun he => False.elim (hy he)⟩ }
  have hw : w ≠ v := hvw.ne.symm
  have hx (x : V) : H.Reachable x w := by
    by_cases he : x = v
    · subst x
      exact SimpleGraph.Adj.reachable ⟨hvw, fun _ => rfl, fun he => False.elim (hw he)⟩
    · exact (hdel ⟨x, he⟩ ⟨w, hw⟩).map φ
  constructor
  intro x y
  exact (hx x).trans (hx y).symm

/-- The required leaf tree is constructed using connectivity after deleting a
vertex, rather than being assumed as an extra property. -/
theorem exists_leaf_spanningTree {v w : V} (hvw : G.Adj v w)
    (hdel : (G.induce {x | x ≠ v}).Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x, T.Adj v x → x = w := by
  obtain ⟨T, hTH, hT⟩ := (leafRestrictedGraph_connected hvw hdel).exists_isTree_le
  exact ⟨T, hTH.trans (leafRestrictedGraph_le G v w), hT,
    fun x hx => (hTH hx).2.1 rfl⟩

theorem reachable_exists_boundary {T : SimpleGraph V} {P : V → Prop}
    {a b : V} (h : T.Reachable a b) (ha : P a) (hb : ¬ P b) :
    ∃ v w, T.Adj v w ∧ P v ∧ ¬ P w := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a x b hax p ih =>
    by_cases hx : P x
    · exact ih hx hb
    · exact ⟨a, x, hax, ha, hx⟩

/-- A forest fails to have maximal graphic rank whenever it disconnects two
vertices that are connected in the ambient zero-edge graph. -/
theorem forest_strict_rank_deficit [Fintype V] {F A : SimpleGraph V}
    (hFA : F ≤ A) (hF : F.IsAcyclic) {u v : V}
    (hA : A.Reachable u v) (hFuv : ¬ F.Reachable u v) :
    Nat.card F.edgeSet + 1 ≤ graphicRank A := by
  let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hFA)
  have hs : Function.Surjective φ := SimpleGraph.ConnectedComponent.surjective_map_ofLE hFA
  have hn : ¬ Function.Injective φ := by
    intro hi
    have he : φ (F.connectedComponentMk u) = φ (F.connectedComponentMk v) :=
      SimpleGraph.ConnectedComponent.sound hA
    exact hFuv (SimpleGraph.ConnectedComponent.exact (hi he))
  have hc : Nat.card A.ConnectedComponent < Nat.card F.ConnectedComponent := by
    by_contra hnot
    have hle : Nat.card F.ConnectedComponent ≤ Nat.card A.ConnectedComponent := by omega
    exact hn (hs.bijective_of_nat_card_le hle).1
  have heuler := acyclic_card_edges_add_components F hF
  unfold graphicRank
  omega

theorem leaf_tree_strict_rank_deficit [Fintype V] {T A : SimpleGraph V}
    (hT : T.IsTree) {v w u : V} (hleaf : ∀ x, T.Adj v x → x = w)
    (hnzero : ¬ A.Adj v w) (hvu : A.Reachable v u) (hne : v ≠ u) :
    Nat.card (T ⊓ A).edgeSet + 1 ≤ graphicRank A := by
  apply forest_strict_rank_deficit inf_le_right
    (hT.2.comap (SimpleGraph.Hom.ofLE inf_le_left) Function.injective_id) hvu
  intro hreach
  obtain ⟨x, hx⟩ := hreach.nonempty_neighborSet_left hne
  have he := hleaf x hx.1
  subst x
  exact hnzero hx.2

/-- Every nonempty proper full zero set admits a boundary dart of any fixed
spanning tree, whose initial endpoint lies in a nontrivial zero component. -/
theorem full_zero_exists_boundary_dart {S : SimpleGraph V} (hS : S.IsTree)
    (g : V → ℤ) (hne : zeroGraph G g ≠ ⊥) (hproper : zeroGraph G g ≠ G) :
    ∃ v w u, S.Adj v w ∧ ¬ (zeroGraph G g).Adj v w ∧
      (zeroGraph G g).Reachable v u ∧ v ≠ u := by
  classical
  obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have hout : ∃ b, ¬ (zeroGraph G g).Reachable x b := by
    by_contra hn
    push_neg at hn
    apply hproper
    apply le_antisymm (zeroGraph_le G g)
    intro u v huv
    exact ⟨huv, (zeroGraph_reachable_value (hn u)).symm.trans
      (zeroGraph_reachable_value (hn v))⟩
  obtain ⟨b, hb⟩ := hout
  obtain ⟨v, w, hvw, hxv, hxw⟩ := reachable_exists_boundary (hS.1 x b)
    (show (zeroGraph G g).Reachable x x from .rfl) hb
  have hvwn : ¬ (zeroGraph G g).Adj v w := fun h => hxw (hxv.trans h.reachable)
  by_cases hvx : v = x
  · subst v
    exact ⟨x, w, y, hvw, hvwn, hxy.reachable, hxy.ne⟩
  · exact ⟨v, w, x, hvw, hvwn, hxv.symm, hvx⟩

/-- All leaf trees are fixed by the original graph and the chosen spanning
tree; they do not depend on the sampled height function. -/
noncomputable def leafTreeFamily (G S : SimpleGraph V) (hSG : S ≤ G)
    (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) (e : S.Dart) : SimpleGraph V :=
  Classical.choose (exists_leaf_spanningTree (hSG e.adj) (hdel e.fst))

theorem leafTreeFamily_spec (G S : SimpleGraph V) (hSG : S ≤ G)
    (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) (e : S.Dart) :
    leafTreeFamily G S hSG hdel e ≤ G ∧
      (leafTreeFamily G S hSG hdel e).IsTree ∧
      ∀ x, (leafTreeFamily G S hSG hdel e).Adj e.fst x → x = e.snd :=
  Classical.choose_spec (exists_leaf_spanningTree (hSG e.adj) (hdel e.fst))

theorem leafTreeFamily_has_strict_deficit [Fintype V] (S : SimpleGraph V)
    (hS : S.IsTree) (hSG : S ≤ G) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected)
    (g : V → ℤ) (hne : zeroGraph G g ≠ ⊥) (hproper : zeroGraph G g ≠ G) :
    ∃ e : S.Dart, Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet + 1 ≤
      graphicRank (zeroGraph G g) := by
  obtain ⟨v, w, u, hvw, hnzero, hvu, hne⟩ := full_zero_exists_boundary_dart hS g hne hproper
  let e : S.Dart := ⟨(v, w), hvw⟩
  have ht := leafTreeFamily_spec G S hSG hdel e
  exact ⟨e, leaf_tree_strict_rank_deficit ht.2.1 ht.2.2 hnzero hvu hne⟩

theorem tree_dart_card [Fintype V] (S : SimpleGraph V)
    (hS : S.IsTree) : Fintype.card S.Dart = 2 * (Nat.card V - 1) := by
  rw [SimpleGraph.dart_card_eq_twice_card_edges]
  congr 1
  have ht := hS.card_edgeFinset
  rw [Nat.card_eq_fintype_card]
  omega

theorem leafTreeFamily_sum_deficit [Fintype V] (S : SimpleGraph V)
    (hS : S.IsTree) (hSG : S ≤ G) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected)
    (g : V → ℤ) :
    (∑ e : S.Dart, Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet) +
      (if zeroGraph G g ≠ ⊥ ∧ zeroGraph G g ≠ G then 1 else 0) ≤
        (2 * (Nat.card V - 1)) * graphicRank (zeroGraph G g) := by
  classical
  have hpoint (e : S.Dart) :
      Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet ≤
        graphicRank (zeroGraph G g) := by
    apply acyclic_subgraph_edges_le_rank _ inf_le_right
    exact (leafTreeFamily_spec G S hSG hdel e).2.1.2.comap
      (SimpleGraph.Hom.ofLE inf_le_left) Function.injective_id
  by_cases hpartial : zeroGraph G g ≠ ⊥ ∧ zeroGraph G g ≠ G
  · rw [if_pos hpartial]
    obtain ⟨e, he⟩ := leafTreeFamily_has_strict_deficit S hS hSG hdel g hpartial.1 hpartial.2
    have hstrict : (∑ e : S.Dart, Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet) <
        ∑ _e : S.Dart, graphicRank (zeroGraph G g) := by
      apply Finset.sum_lt_sum (fun e _ => hpoint e)
      exact ⟨e, Finset.mem_univ _, by omega⟩
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, tree_dart_card S hS]
      using Nat.add_one_le_iff.mpr hstrict
  · rw [if_neg hpartial, add_zero]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, tree_dart_card S hS]
      using Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpoint e)

/-- The exact deterministic pointwise inequality (5.8), over the `2d` fixed
leaf trees. The graph hypotheses construct every tree in the average. -/
theorem leafTreeFamily_mean_deficit [Fintype V] (S : SimpleGraph V)
    (hS : S.IsTree) (hSG : S ≤ G) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected)
    (hd : 0 < Nat.card V - 1) (g : V → ℤ) :
    (if zeroGraph G g ≠ ⊥ ∧ zeroGraph G g ≠ G then
      1 / (2 * (Nat.card V - 1 : ℕ) : ℝ) else 0) ≤
    (graphicRank (zeroGraph G g) : ℝ) -
      (∑ e : S.Dart, (Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet : ℝ)) /
        (2 * (Nat.card V - 1 : ℕ) : ℝ) := by
  classical
  have hm : (0 : ℝ) < 2 * (Nat.card V - 1 : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < 2) hd
  have hs := leafTreeFamily_sum_deficit S hS hSG hdel g
  by_cases hp : zeroGraph G g ≠ ⊥ ∧ zeroGraph G g ≠ G
  · rw [if_pos hp] at hs ⊢
    have hs' : (∑ e : S.Dart, (Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet : ℝ)) + 1 ≤
        (2 * (Nat.card V - 1 : ℕ) : ℝ) * graphicRank (zeroGraph G g) := by exact_mod_cast hs
    apply (le_sub_iff_add_le).mpr
    rw [← add_div]
    apply (div_le_iff₀ hm).mpr
    nlinarith
  · rw [if_neg hp] at hs ⊢
    have hs' : (∑ e : S.Dart, (Nat.card ((leafTreeFamily G S hSG hdel e) ⊓ zeroGraph G g).edgeSet : ℝ)) ≤
        (2 * (Nat.card V - 1 : ℕ) : ℝ) * graphicRank (zeroGraph G g) := by
      exact_mod_cast (by simpa only [add_zero] using hs)
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hm).mpr (by nlinarith)

end GIRW
