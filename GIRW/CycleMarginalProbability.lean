import GIRW.ActualCycleSurplus

open scoped BigOperators
namespace GIRW
open SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type}

noncomputable def edgeWeight [Fintype V] (S : SimpleGraph V) (lam : S.edgeSet → ℝ)
    (f : V → ℤ) : ℝ := by
  letI := Fintype.ofFinite S.edgeSet
  exact ∏ e : S.edgeSet, nearestWeight (1 : ℤ) (lam e)
    (f (boundaryEdgeSource e) - f (boundaryEdgeTarget e))

def edgeInclusion {C S : SimpleGraph V} (hCS : C ≤ S) (e : C.edgeSet) : S.edgeSet :=
  ⟨e.val, edgeSet_mono hCS e.property⟩

noncomputable def edgePartitionEquiv (S C : SimpleGraph V) (hCS : C ≤ S) :
    S.edgeSet ≃ C.edgeSet ⊕ (S \ C).edgeSet where
  toFun e := if h : e.val ∈ C.edgeSet then Sum.inl ⟨e.val, h⟩
    else Sum.inr ⟨e.val, by simpa only [edgeSet_sdiff, Set.mem_diff] using ⟨e.property, h⟩⟩
  invFun e := match e with
    | .inl e => edgeInclusion hCS e
    | .inr e => edgeInclusion sdiff_le e
  left_inv e := by
    by_cases h : e.val ∈ C.edgeSet <;> simp [h, edgeInclusion]
  right_inv e := by
    cases e with
    | inl e => simp [edgeInclusion, e.property]
    | inr e =>
      have he : e.val ∉ C.edgeSet := by
        have h := e.property
        simp only [edgeSet_sdiff, Set.mem_sdiff] at h
        exact h.2
      simp [edgeInclusion, he]

theorem edgeWeight_partition [Fintype V] (S C : SimpleGraph V) (hCS : C ≤ S)
    (lam : S.edgeSet → ℝ) (f : V → ℤ) :
    edgeWeight S lam f =
      edgeWeight C (lam ∘ edgeInclusion hCS) f *
        edgeWeight (S \ C) (lam ∘ edgeInclusion sdiff_le) f := by
  classical
  letI := Fintype.ofFinite S.edgeSet
  letI := Fintype.ofFinite C.edgeSet
  letI := Fintype.ofFinite (S \ C).edgeSet
  unfold edgeWeight
  let F : C.edgeSet ⊕ (S \ C).edgeSet → ℝ := Sum.elim
    (fun e => nearestWeight (1 : ℤ) (lam (edgeInclusion hCS e))
      (f (boundaryEdgeSource e) - f (boundaryEdgeTarget e)))
    (fun e => nearestWeight (1 : ℤ) (lam (edgeInclusion sdiff_le e))
      (f (boundaryEdgeSource e) - f (boundaryEdgeTarget e)))
  calc
    _ = ∏ e, F e := by
      apply Fintype.prod_equiv (edgePartitionEquiv S C hCS)
      intro e
      by_cases h : e.val ∈ C.edgeSet <;>
        simp [edgePartitionEquiv, h, F, edgeInclusion, boundaryEdgeSource, boundaryEdgeTarget]
    _ = _ := Fintype.prod_sum_type F

theorem edgeWeight_standard [Fintype V] (S : SimpleGraph V) (lam : S.edgeSet → ℝ)
    (f : V → ℤ) (hf : IsStandard S f) : edgeWeight S lam f = 1 := by
  unfold edgeWeight
  apply Finset.prod_eq_one
  intro e _
  exact nearestWeight_of_abs_eq_one _ (hf (boundaryEdge_adj S e))

theorem edgeWeight_constant [Fintype V] (S : SimpleGraph V) (lam : S.edgeSet → ℝ)
    (f : V → ℤ) (hf : ∀ a b, S.Adj a b → f a = f b) :
    edgeWeight S lam f = letI := Fintype.ofFinite S.edgeSet; ∏ e, lam e := by
  unfold edgeWeight
  apply Finset.prod_congr rfl
  intro e _
  rw [hf _ _ (boundaryEdge_adj S e), sub_self]
  simp [nearestWeight]

theorem lazy_union_iff (S C : SimpleGraph V) (hCS : C ≤ S) (f : V → ℤ) :
    IsLazy S f ↔ IsLazy (S \ C) f ∧ IsLazy C f := by
  constructor
  · intro h
    exact ⟨fun _ _ ha => h ha.1, fun _ _ ha => h (hCS ha)⟩
  · rintro ⟨hH, hC⟩ a b hab
    by_cases hc : C.Adj a b
    · exact hC hc
    · exact hH ⟨hab, hc⟩

theorem standard_map_iff (C : SimpleGraph (Fin (n + 2)))
    (emb : Fin (n + 2) ↪ V) (f : V → ℤ) :
    IsStandard (C.map emb) f ↔ IsStandard C (f ∘ emb) := by
  constructor
  · intro h a b hab
    exact h ((map_adj emb _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  · intro h a b hab
    obtain ⟨a', b', hab', rfl, rfl⟩ := (map_adj emb _ _ _).mp hab
    exact h hab'

def nonzeroCycleEventEquiv (S : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) ↪ V) (hC : (cycleGraph (n + 2)).map emb ≤ S) :
    {g : RootedLazy S (emb 0) // IsStandard (cycleGraph (n + 2)) (g.val ∘ emb)} ≃
      CycleNonzeroConfigurations (S \ (cycleGraph (n + 2)).map emb) n emb where
  toFun g := ⟨g.val.val, (lazy_union_iff S _ hC g.val.val).mp g.val.property.1 |>.1,
    g.property, g.val.property.2⟩
  invFun g := ⟨⟨g.val, (lazy_union_iff S _ hC g.val).mpr
    ⟨g.property.1, isStandard_isLazy ((standard_map_iff _ emb g.val).mpr g.property.2.1)⟩,
    g.property.2.2⟩, g.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def zeroCycleEventEquiv (S : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) ↪ V) (hC : (cycleGraph (n + 2)).map emb ≤ S) :
    {g : RootedLazy S (emb 0) // ∀ i, g.val (emb i) = 0} ≃
      IntegerBoundary (S \ (cycleGraph (n + 2)).map emb) (Set.range emb) 0 where
  toFun g := ⟨g.val.val, (lazy_union_iff S _ hC g.val.val).mp g.val.property.1 |>.1,
    by rintro v ⟨i, rfl⟩; exact g.property i⟩
  invFun g := ⟨⟨g.val, (lazy_union_iff S _ hC g.val).mpr ⟨g.property.1, by
    intro a b hab
    obtain ⟨a', b', hab', rfl, rfl⟩ := (map_adj emb _ _ _).mp hab
    rw [g.property.2 _ ⟨a', rfl⟩, g.property.2 _ ⟨b', rfl⟩]
    norm_num⟩, g.property.2 (emb 0) (Set.mem_range_self 0)⟩,
    fun i => g.property.2 _ ⟨i, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_indicator_eq_subtype {A : Type*} [Fintype A] (W : A → ℝ) (P : A → Prop)
    [DecidablePred P] :
    (∑ a, W a * (if P a then 1 else 0)) = ∑ a : {a // P a}, W a.val := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) W

theorem cycle_delete_meets (S : SimpleGraph V) (hS : S.Connected) (n : ℕ)
    (emb : Fin (n + 2) ↪ V) :
    BoundaryMeetsComponents (S \ (cycleGraph (n + 2)).map emb) (Set.range emb) := by
  apply boundary_meets_of_preserves_outside S _ hS (Set.range emb) ⟨emb 0, 0, rfl⟩
  intro a b hab ha
  refine ⟨hab, ?_⟩
  intro hC
  obtain ⟨a', b', hab', ha', hb'⟩ := (map_adj emb _ _ _).mp hC
  exact ha ⟨a', ha'⟩

theorem nonzero_event_weight_eq [Fintype V] (S : SimpleGraph V) (hS : S.Connected)
    (n : ℕ) (emb : Fin (n + 2) ↪ V) (hC : (cycleGraph (n + 2)).map emb ≤ S)
    [Fintype (RootedLazy S (emb 0))] (lam : S.edgeSet → ℝ) :
    (∑ g : RootedLazy S (emb 0), edgeWeight S lam g.val *
      (if IsStandard (cycleGraph (n + 2)) (g.val ∘ emb) then 1 else 0)) =
      cycleNonzeroEventWeight (S \ (cycleGraph (n + 2)).map emb) n emb emb.injective
        (cycle_delete_meets S hS n emb) (lam ∘ edgeInclusion sdiff_le) := by
  classical
  let H := S \ (cycleGraph (n + 2)).map emb
  let hU := cycle_delete_meets S hS n emb
  letI := cycleNonzeroConfigurations_finite H n emb emb.injective hU
  letI := Fintype.ofFinite (CycleNonzeroConfigurations H n emb)
  rw [sum_indicator_eq_subtype]
  change _ = ∑ x : CycleNonzeroConfigurations H n emb,
    edgeWeight H (lam ∘ edgeInclusion sdiff_le) x.val
  apply Fintype.sum_equiv (nonzeroCycleEventEquiv S n emb hC)
  intro g
  rw [edgeWeight_partition S _ hC]
  rw [edgeWeight_standard _ _ _ ((standard_map_iff _ emb g.val.val).mpr g.property), one_mul]
  rfl

theorem zero_event_weight_eq [Fintype V] (S : SimpleGraph V) (hS : S.Connected)
    (n : ℕ) (emb : Fin (n + 2) ↪ V) (hC : (cycleGraph (n + 2)).map emb ≤ S)
    [Fintype (RootedLazy S (emb 0))] (lam : S.edgeSet → ℝ) :
    (∑ g : RootedLazy S (emb 0), edgeWeight S lam g.val *
      (if ∀ i, g.val (emb i) = 0 then 1 else 0)) =
      (letI := Fintype.ofFinite ((cycleGraph (n + 2)).map emb).edgeSet;
        ∏ e, lam (edgeInclusion hC e)) *
      boundaryExtensionWeight (S \ (cycleGraph (n + 2)).map emb)
        (lam ∘ edgeInclusion sdiff_le) (Set.range emb) (cycle_delete_meets S hS n emb) 0 := by
  classical
  let C := (cycleGraph (n + 2)).map emb
  let H := S \ C
  let hU := cycle_delete_meets S hS n emb
  letI := Fintype.ofFinite C.edgeSet
  letI := integerBoundary_finite H (Set.range emb) hU (0 : V → ℤ)
  letI := Fintype.ofFinite (IntegerBoundary H (Set.range emb) 0)
  refine (sum_indicator_eq_subtype (fun g : RootedLazy S (emb 0) => edgeWeight S lam g.val)
    (fun g => ∀ i : Fin (n + 2), g.val (emb i) = 0)).trans ?_
  change _ = (∏ e, lam (edgeInclusion hC e)) *
    ∑ x : IntegerBoundary H (Set.range emb) 0, edgeWeight H (lam ∘ edgeInclusion sdiff_le) x.val
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (zeroCycleEventEquiv S n emb hC)
  intro g
  rw [edgeWeight_partition S _ hC]
  rw [edgeWeight_constant _ _ _ (by
    intro a b hab
    obtain ⟨a', b', hab', rfl, rfl⟩ := (map_adj emb _ _ _).mp hab
    rw [g.property a', g.property b'])]
  rfl

theorem even_cycle_edgeWeight_comparison [Fintype V] (S : SimpleGraph V)
    (hS : S.Connected) (k : ℕ) (emb : Fin (2 * k + 1 + 3) ↪ V)
    (hC : (cycleGraph (2 * k + 1 + 3)).map emb ≤ S)
    [Fintype (RootedLazy S (emb 0))] (lam : S.edgeSet → ℝ) (hlam : ∀ e, 2 ≤ lam e) :
    2 * (∑ g : RootedLazy S (emb 0), edgeWeight S lam g.val *
      (if IsStandard (cycleGraph (2 * k + 1 + 3)) (g.val ∘ emb) then 1 else 0)) ≤
      ∑ g : RootedLazy S (emb 0), edgeWeight S lam g.val *
        (if ∀ i, g.val (emb i) = 0 then 1 else 0) := by
  classical
  let C := (cycleGraph (2 * k + 1 + 3)).map emb
  let H := S \ C
  let hU := cycle_delete_meets S hS (2 * k + 2) emb
  letI := Fintype.ofFinite C.edgeSet
  have hlH : ∀ e : H.edgeSet, 2 ≤ (lam ∘ edgeInclusion sdiff_le) e :=
    fun e => hlam _
  have hb := even_cycle_nonzero_weight_le_half_zero H (k + 1) emb emb.injective hU
    (lam ∘ edgeInclusion sdiff_le) hlH (fun _ => 2) (fun _ => le_rfl)
  have hz : 0 ≤ boundaryExtensionWeight H (lam ∘ edgeInclusion sdiff_le)
      (Set.range emb) hU 0 :=
    boundaryExtensionWeight_nonneg H _ (fun e => le_trans (by norm_num) (hlH e)) _ hU 0
  have hp : (2 : ℝ) ^ (2 * k + 1 + 3) ≤ ∏ e : C.edgeSet, lam (edgeInclusion hC e) := by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset C.edgeSet))
      (fun _ _ => show (0 : ℝ) ≤ 2 by norm_num) (fun e _ => hlam (edgeInclusion hC e))
    have hcard : Fintype.card C.edgeSet = 2 * k + 1 + 3 := by
      rw [← Nat.card_eq_fintype_card, map_edge_card, cycleGraph_edge_card]
    simpa only [Finset.prod_const, Finset.card_univ, hcard] using h
  rw [nonzero_event_weight_eq S hS (2 * k + 2) emb hC,
    zero_event_weight_eq S hS (2 * k + 2) emb hC]
  unfold cycleZeroEventWeight at hb
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hm := mul_le_mul_of_nonneg_right hp hz
  convert_to 2 * cycleNonzeroEventWeight H (2 * (k + 1)) emb emb.injective hU
      (lam ∘ edgeInclusion sdiff_le) ≤
    (∏ e : C.edgeSet, lam (edgeInclusion hC e)) *
      boundaryExtensionWeight H (lam ∘ edgeInclusion sdiff_le) (Set.range emb) hU 0 using 1
  nlinarith [show (2 : ℝ) ^ (2 * (k + 1) + 2) = 2 ^ (2 * k + 1 + 3) by congr 1]

theorem decimationMass_edgeWeight [Fintype V] {G : SimpleGraph V}
    (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (o : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) o) :
    decimationMass G c o g =
      (marginalLeafFactor G c / (Nat.card (RootedStandard G o.val) : ℝ)) *
        edgeWeight (commonNeighbourGraph G c false) (marginalEdgeLam G c) g.val := by
  unfold decimationMass
  rw [marginal_weight_edge_factorization c d hd g.val g.property.1]
  change marginalLeafFactor G c * edgeWeight _ _ _ / _ = _
  ring

theorem even_cycle_decimation_probability_root [Fintype V] {G : SimpleGraph V}
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (d : ColorClass c false → Bool) (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (k : ℕ) (emb : Fin (2 * k + 1 + 3) ↪ ColorClass c false)
    (hC : (cycleGraph (2 * k + 1 + 3)).map emb ≤ commonNeighbourGraph G c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) (emb 0))] :
    2 * (∑ g : RootedLazy (commonNeighbourGraph G c false) (emb 0),
      decimationMass G c (emb 0) g *
        (if IsStandard (cycleGraph (2 * k + 1 + 3)) (g.val ∘ emb) then 1 else 0)) ≤
      ∑ g : RootedLazy (commonNeighbourGraph G c false) (emb 0),
        decimationMass G c (emb 0) g * (if ∀ i, g.val (emb i) = 0 then 1 else 0) := by
  have h := even_cycle_edgeWeight_comparison (commonNeighbourGraph G c false)
    (commonNeighbour_connected c hc hg false (emb 0)) k emb hC (marginalEdgeLam G c)
    (marginalEdgeLam_ge_two c hc d hd)
  have hL : 0 ≤ marginalLeafFactor G c /
      (Nat.card (RootedStandard G (emb 0).val) : ℝ) := by
    unfold marginalLeafFactor
    positivity
  have hmul := mul_le_mul_of_nonneg_left h hL
  simp_rw [decimationMass_edgeWeight c d hd, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith

end GIRW
