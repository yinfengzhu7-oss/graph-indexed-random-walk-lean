import GIRW.CycleGraphRank

open scoped BigOperators
namespace GIRW
open SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V}

theorem decimation_weighted_mean [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (F : RootedLazy (commonNeighbourGraph G c false) b₀ → ℝ) :
    (∑ g, decimationMass G c b₀ g * F g) =
      (∑ f : RootedStandard G b₀.val, F (decimateStandard c false b₀ b₀.val f)) /
        (Nat.card (RootedStandard G b₀.val) : ℝ) := by
  rw [decimation_marginal_sum c hc hg b₀]
  simp only [decimationMass, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem halfHeight_eq_iff (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b : Bool) (o u v : ColorClass c b) {f : V → ℤ} (hf : IsStandard G f) :
    halfHeight c b o f u = halfHeight c b o f v ↔ f u.val = f v.val := by
  have hu := halfHeight_scale c hc hg b o u hf
  have hv := halfHeight_scale c hc hg b o v hf
  omega

theorem decimation_equal_probability [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    {u v : ColorClass c false} (huv : (commonNeighbourGraph G c false).Adj u v) :
    (1 : ℝ) / 2 ≤ ∑ g, decimationMass G c b₀ g *
      (if g.val u = g.val v then 1 else 0) := by
  classical
  rw [decimation_weighted_mean c hc hg b₀]
  have hite (f : RootedStandard G b₀.val) :
      (if (decimateStandard c false b₀ b₀.val f).val u =
        (decimateStandard c false b₀ b₀.val f).val v then (1 : ℝ) else 0) =
      if f.val u.val = f.val v.val then 1 else 0 := by
    change (if halfHeight c false b₀ f.val u = halfHeight c false b₀ f.val v then _ else _) = _
    simp only [halfHeight_eq_iff c hc hg false b₀ u v f.property.1]
  simp_rw [hite]
  have hcard : (∑ f : RootedStandard G b₀.val,
      if f.val u.val = f.val v.val then (1 : ℝ) else 0) =
      (Nat.card (StandardEqualEvent G b₀.val u.val v.val) : ℝ) := by
    simp [StandardEqualEvent, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  obtain ⟨_, w, huw, hvw⟩ := huv
  exact common_neighbour_probability_bound hg ⟨c, hc⟩ b₀.val huw.symm hvw.symm

noncomputable def zeroEdgeEquiv {W : Type} (K : SimpleGraph W) (g : W → ℤ) :
    (zeroGraph K g).edgeSet ≃
      {e : K.edgeSet // g (boundaryEdgeSource e) = g (boundaryEdgeTarget e)} where
  toFun e := ⟨⟨e.val, edgeSet_mono (zeroGraph_le K g) e.property⟩, by
    have h := e.property
    rw [← boundaryEdge_pair e] at h
    exact h.2⟩
  invFun e := ⟨e.val.val, by
    rw [← boundaryEdge_pair e.val]
    exact ⟨boundaryEdge_adj K e.val, e.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zero_edges_sum {W : Type} [Fintype W] (K : SimpleGraph W) (g : W → ℤ)
    [Fintype K.edgeSet] :
    (Nat.card (zeroGraph K g).edgeSet : ℝ) =
      ∑ e : K.edgeSet, if g (boundaryEdgeSource e) = g (boundaryEdgeTarget e) then 1 else 0 := by
  classical
  rw [Nat.card_congr (zeroEdgeEquiv K g)]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem decimation_zero_edges_mean [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (K : SimpleGraph (ColorClass c false)) (hK : K ≤ commonNeighbourGraph G c false) :
    (Nat.card K.edgeSet : ℝ) / 2 ≤
      ∑ g, decimationMass G c b₀ g * (Nat.card (zeroGraph K g.val).edgeSet : ℝ) := by
  classical
  letI : Fintype K.edgeSet := Fintype.ofFinite _
  simp_rw [zero_edges_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (Nat.card K.edgeSet : ℝ) / 2 = ∑ _ : K.edgeSet, (1 : ℝ) / 2 := by
      simp [Nat.card_eq_fintype_card, div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      decimation_equal_probability c hc hg b₀ (hK (boundaryEdge_adj K e))

theorem zeroGraph_inf_of_le {W : Type*} {K S : SimpleGraph W} (hKS : K ≤ S)
    (f : W → ℤ) : zeroGraph S f ⊓ K = zeroGraph K f := by
  ext a b
  change ((S.Adj a b ∧ f a = f b) ∧ K.Adj a b) ↔ K.Adj a b ∧ f a = f b
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hKS h.1, h.2⟩, h.1⟩⟩

theorem decimation_cycle_surplus_transfer [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (n : ℕ) (emb : Fin (n + 3) ↪ ColorClass c false)
    (hC : (cycleGraph (n + 3)).map emb ≤ commonNeighbourGraph G c false)
    (r : ℝ) (hr : 0 < r) (hrle : r ≤ n + 2)
    (hcycle : (n + 2 : ℝ) / 2 + 1 / (2 * r) ≤
      ∑ g, decimationMass G c b₀ g *
        (graphicRank (zeroGraph ((cycleGraph (n + 3)).map emb) g.val) : ℝ)) :
    1 / (2 * (Nat.card (ColorClass c false) - 1 : ℕ)) ≤
      (∑ g, decimationMass G c b₀ g *
        (graphicRank (zeroGraph (commonNeighbourGraph G c false) g.val) : ℝ)) -
          (Nat.card (ColorClass c false) - 1 : ℕ) / 2 := by
  classical
  let S := commonNeighbourGraph G c false
  let C := (cycleGraph (n + 3)).map emb
  have hS : S.Connected := commonNeighbour_connected c hc hg false b₀
  obtain ⟨F, hFS, hFC, hFac, hcard, hpoint⟩ := fixed_forest_extension S C hS hC
  rw [map_cycleGraph_rank] at hcard
  have hFmean := decimation_zero_edges_mean c hc hg b₀ F hFS
  have hpoint' (g : RootedLazy S b₀) :
      (graphicRank (zeroGraph C g.val) : ℝ) +
        (Nat.card (zeroGraph F g.val).edgeSet : ℝ) ≤
          (graphicRank (zeroGraph S g.val) : ℝ) := by
    have h := hpoint (zeroGraph S g.val)
    rw [zeroGraph_inf_of_le hC, zeroGraph_inf_of_le hFS] at h
    exact_mod_cast h
  have hmean := Finset.sum_le_sum (s := (Finset.univ : Finset (RootedLazy S b₀)))
    (fun g _ => mul_le_mul_of_nonneg_left (hpoint' g) (decimationMass_nonneg c b₀ g))
  simp only [mul_add, Finset.sum_add_distrib] at hmean
  have hcard' : (Nat.card F.edgeSet : ℝ) + (n + 2) =
      (Nat.card (ColorClass c false) - 1 : ℕ) := by exact_mod_cast hcard
  apply CycleArithmetic.transfer_cycle_surplus
    (d := (Nat.card (ColorClass c false) - 1 : ℕ))
    (ell := n + 3) (k := r)
    (eq := ∑ g, decimationMass G c b₀ g * (graphicRank (zeroGraph S g.val) : ℝ))
    (eqCycle := ∑ g, decimationMass G c b₀ g * (graphicRank (zeroGraph C g.val) : ℝ)) hr
  · have hpos : (0 : ℝ) ≤ Nat.card F.edgeSet := Nat.cast_nonneg _
    linarith
  · simpa only [add_sub_cancel_right, show (n : ℝ) + 3 - 1 = n + 2 by ring] using hcycle
  · linarith

theorem odd_cycle_actual_rank_surplus [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (k : ℕ) (emb : Fin (2 * k + 3) ↪ ColorClass c false)
    (hC : (cycleGraph (2 * k + 3)).map emb ≤ commonNeighbourGraph G c false) :
    1 / (2 * (Nat.card (ColorClass c false) - 1 : ℕ)) ≤
      (∑ g, decimationMass G c b₀ g *
        (graphicRank (zeroGraph (commonNeighbourGraph G c false) g.val) : ℝ)) -
          (Nat.card (ColorClass c false) - 1 : ℕ) / 2 := by
  classical
  apply decimation_cycle_surplus_transfer c hc hg b₀ (2 * k) emb hC
    (2 * k + 2) (by positivity) (by norm_num)
  have hcount := decimation_zero_edges_mean c hc hg b₀ _ hC
  rw [map_edge_card, cycleGraph_edge_card] at hcount
  simp_rw [zeroGraph_map_cycle_edge_card] at hcount
  have hbound := CycleArithmetic.odd_cycle_weighted_surplus
    (decimationMass G c b₀) (fun g => (cycleZeroCount (2 * k) (g.val ∘ emb) : ℝ))
    (2 * k + 3) (decimationMass_nonneg c b₀) (decimationMass_sum_one c hc hg b₀)
    (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
    (fun g => by
      have hf : IsLazy (cycleGraph (2 * k + 3)) (g.val ∘ emb) := by
        intro a b hab
        exact g.property.1 (hC ((map_adj emb _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩))
      exact_mod_cast odd_cycleZeroCount_pos k (g.val ∘ emb) hf)
    (by exact_mod_cast hcount)
  have hrank (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
      (graphicRank (zeroGraph ((cycleGraph (2 * k + 3)).map emb) g.val) : ℝ) =
        CycleArithmetic.cycleRankValue (2 * k + 3) (cycleZeroCount (2 * k) (g.val ∘ emb)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using map_cycleGraph_zero_rank_real (2 * k) emb g.val
  simp_rw [← hrank] at hbound
  convert hbound using 1 <;> push_cast <;> ring

end GIRW
