import GIRW.CycleMarginalProbability
import GIRW.CycleEventPredicates
import GIRW.DecimationReroot
import GIRW.CycleSelection

open scoped BigOperators
namespace GIRW
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V}

theorem cycleZeroCount_reroot (n : ℕ) (emb : Fin (n + 3) ↪ V) (f : V → ℤ) (o : V) :
    cycleZeroCount n ((reroot f o) ∘ emb) = cycleZeroCount n (f ∘ emb) := by
  unfold cycleZeroCount
  congr 1
  ext i
  simp [reroot]

theorem decimation_cycle_count_event_reroot [Fintype V]
    (c : V → Bool) (o o' : ColorClass c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o')]
    (n : ℕ) (emb : Fin (n + 3) ↪ ColorClass c false) (z : ℕ) :
    (∑ g, decimationMass G c o g * (if cycleZeroCount n (g.val ∘ emb) = z then 1 else 0)) =
      ∑ g, decimationMass G c o' g * (if cycleZeroCount n (g.val ∘ emb) = z then 1 else 0) := by
  apply decimation_mean_reroot c o o'
  intro g
  change (if cycleZeroCount n ((reroot g.val o') ∘ emb) = z then _ else _) = _
  rw [cycleZeroCount_reroot]

theorem even_cycle_decimation_count_probability [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (d : ColorClass c false → Bool) (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (o : ColorClass c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    (k : ℕ) (emb : Fin (2 * k + 1 + 3) ↪ ColorClass c false)
    (hC : (cycleGraph (2 * k + 1 + 3)).map emb ≤ commonNeighbourGraph G c false) :
    2 * (∑ g, decimationMass G c o g *
      (if cycleZeroCount (2 * k + 1) (g.val ∘ emb) = 0 then 1 else 0)) ≤
      ∑ g, decimationMass G c o g *
        (if cycleZeroCount (2 * k + 1) (g.val ∘ emb) = 2 * k + 1 + 3 then 1 else 0) := by
  classical
  let S := commonNeighbourGraph G c false
  letI := rootedLazy_finite (commonNeighbour_connected c hc hg false (emb 0)) (emb 0)
  letI := Fintype.ofFinite (RootedLazy S (emb 0))
  rw [decimation_cycle_count_event_reroot c o (emb 0),
    decimation_cycle_count_event_reroot c o (emb 0)]
  have hf (g : RootedLazy S (emb 0)) :
      IsLazy (cycleGraph (2 * k + 1 + 3)) (g.val ∘ emb) := by
    intro a b hab
    exact g.property.1 (hC ((map_adj emb _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩))
  have hz (g : RootedLazy S (emb 0)) := cycleZeroCount_eq_zero_iff_standard
    (2 * k + 1) (g.val ∘ emb) (hf g)
  have hfull (g : RootedLazy S (emb 0)) := cycleZeroCount_eq_full_iff_zero
    (2 * k + 1) (g.val ∘ emb) g.property.2
  simpa only [hz, hfull, Function.comp_apply] using
    even_cycle_decimation_probability_root c hc hg d hd k emb hC

theorem even_cycle_actual_rank_surplus [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (d : ColorClass c false → Bool) (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (o : ColorClass c false)
    [Fintype (RootedStandard G o.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    (k : ℕ) (emb : Fin (2 * k + 1 + 3) ↪ ColorClass c false)
    (hC : (cycleGraph (2 * k + 1 + 3)).map emb ≤ commonNeighbourGraph G c false) :
    1 / (2 * (Nat.card (ColorClass c false) - 1 : ℕ)) ≤
      (∑ g, decimationMass G c o g *
        (graphicRank (zeroGraph (commonNeighbourGraph G c false) g.val) : ℝ)) -
          (Nat.card (ColorClass c false) - 1 : ℕ) / 2 := by
  classical
  apply decimation_cycle_surplus_transfer c hc hg o (2 * k + 1) emb hC
    (2 * k + 1) (by positivity) (by push_cast; linarith)
  have hcount := decimation_zero_edges_mean c hc hg o _ hC
  rw [map_edge_card, cycleGraph_edge_card] at hcount
  simp_rw [zeroGraph_map_cycle_edge_card] at hcount
  have hprob := even_cycle_decimation_count_probability c hc hg d hd o k emb hC
  have hz (g : RootedLazy (commonNeighbourGraph G c false) o) :
      (cycleZeroCount (2 * k + 1) (g.val ∘ emb) : ℝ) = 0 ∨
        2 ≤ (cycleZeroCount (2 * k + 1) (g.val ∘ emb) : ℝ) := by
    have hf : IsLazy (cycleGraph (2 * k + 1 + 3)) (g.val ∘ emb) := by
      intro a b hab
      exact g.property.1 (hC ((map_adj emb _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩))
    exact_mod_cast even_cycleZeroCount_ne_one k (g.val ∘ emb) hf
  have hbound := CycleArithmetic.even_cycle_weighted_surplus
    (decimationMass G c o) (fun g => (cycleZeroCount (2 * k + 1) (g.val ∘ emb) : ℝ))
    (2 * k + 4) (decimationMass_nonneg c o) (decimationMass_sum_one c hc hg o)
    (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) hz
    (by exact_mod_cast hcount)
    (by
      have he (g : RootedLazy (commonNeighbourGraph G c false) o) :
          ((cycleZeroCount (2 * k + 1) (g.val ∘ emb) : ℝ) = 2 * k + 4) ↔
            cycleZeroCount (2 * k + 1) (g.val ∘ emb) = 2 * k + 1 + 3 := by
        norm_cast
      simpa only [Nat.cast_eq_zero, he] using hprob)
  have hrank (g : RootedLazy (commonNeighbourGraph G c false) o) :
      (graphicRank (zeroGraph ((cycleGraph (2 * k + 1 + 3)).map emb) g.val) : ℝ) =
        CycleArithmetic.cycleRankValue (2 * k + 4) (cycleZeroCount (2 * k + 1) (g.val ∘ emb)) := by
    convert map_cycleGraph_zero_rank_real (2 * k + 1) emb g.val using 1 <;> push_cast <;> ring
  simp_rw [← hrank] at hbound
  convert hbound using 1 <;> push_cast <;> ring

theorem cyclic_actual_rank_surplus [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false)
    [Fintype (RootedStandard G o.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) o)]
    (hcyc : ¬(commonNeighbourGraph G c false).IsAcyclic) :
    1 / (2 * (Nat.card (ColorClass c false) - 1 : ℕ)) ≤
      (∑ g, decimationMass G c o g *
        (graphicRank (zeroGraph (commonNeighbourGraph G c false) g.val) : ℝ)) -
          (Nat.card (ColorClass c false) - 1 : ℕ) / 2 := by
  classical
  by_cases hb : HasBipartition (commonNeighbourGraph G c false)
  · obtain ⟨k, emb, hC⟩ := bipartite_cyclic_even_embedding hb hcyc
    obtain ⟨d, hd⟩ := hb
    exact even_cycle_actual_rank_surplus c hc hg d hd o k emb hC
  · obtain ⟨k, emb, hC⟩ := nonbipartite_odd_embedding
      (commonNeighbour_connected c hc hg false o) hb
    exact odd_cycle_actual_rank_surplus c hc hg o k emb hC

end GIRW
