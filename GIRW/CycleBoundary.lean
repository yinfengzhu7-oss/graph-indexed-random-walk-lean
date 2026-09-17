import GIRW.FourierBoundary
import GIRW.BinaryCounting
import GIRW.CycleArithmetic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open scoped BigOperators
namespace GIRW

theorem cycle_successor_adj (n : ℕ) (i : Fin (n + 2)) :
    (SimpleGraph.cycleGraph (n + 2)).Adj i (i + 1) := by
  apply SimpleGraph.cycleGraph_adj.mpr
  right
  abel

def cycleBinarySteps (n : ℕ)
    (f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0) : Fin (n + 2) → Bool :=
  fun i => decide (f.val (i + 1) - f.val i = 1)

theorem cycle_step_eq_binary (n : ℕ)
    (f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0) (i : Fin (n + 2)) :
    f.val (i + 1) - f.val i = if cycleBinarySteps n f i then 1 else -1 := by
  have ha : |f.val (i + 1) - f.val i| = 1 := f.property.1 (cycle_successor_adj n i).symm
  have hb := abs_le.mp ha.le
  have hn : f.val (i + 1) - f.val i ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  by_cases hp : f.val (i + 1) - f.val i = 1
  · simp [cycleBinarySteps, hp]
  · simp only [cycleBinarySteps, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

theorem cycleBinarySteps_sum_zero (n : ℕ)
    (f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0) :
    signedBoolSum (cycleBinarySteps n f) = 0 := by
  unfold signedBoolSum
  simp_rw [← cycle_step_eq_binary]
  rw [Finset.sum_sub_distrib]
  have hs : (∑ i, f.val (i + 1)) = ∑ i, f.val i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 2))) _ _ (fun _ => rfl)
  rw [hs, sub_self]

theorem cycleBinarySteps_injective (n : ℕ) : Function.Injective (cycleBinarySteps n) := by
  intro f g hfg
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact f.property.2.trans g.property.2.symm
  | succ i ih =>
    have hf := cycle_step_eq_binary n f i.castSucc
    have hg := cycle_step_eq_binary n g i.castSucc
    rw [Fin.coeSucc_eq_succ] at hf hg
    have hs := congrFun hfg i.castSucc
    rw [hs] at hf
    omega

/-- The actual number of rooted standard configurations on a cycle is bounded
by the number of balanced sign sequences, without an independence assumption. -/
theorem standard_cycle_card_le_binomial (k : ℕ) :
    Nat.card (RootedStandard (SimpleGraph.cycleGraph (2 * k + 2)) 0) ≤
      (2 * k + 2).choose (k + 1) := by
  let emb : RootedStandard (SimpleGraph.cycleGraph (2 * k + 2)) 0 →
      {s : Fin (2 * k + 2) → Bool // signedBoolSum s = 0} :=
    fun f => ⟨cycleBinarySteps (2 * k) f, cycleBinarySteps_sum_zero _ _⟩
  have hi : Function.Injective emb := by
    intro f g h
    exact cycleBinarySteps_injective (2 * k) (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective emb hi
  have he : Nat.card {s : Fin (2 * k + 2) → Bool // signedBoolSum s = 0} =
      (2 * k + 2).choose (k + 1) := by
    rw [Nat.card_eq_fintype_card]
    convert balanced_binary_card (k + 1) using 1 <;> omega
  exact hc.trans_eq he

/-- Configurations whose edges in the displayed cycle are all nonzero. The
remaining graph H may be disconnected. -/
def CycleNonzeroConfigurations {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) :=
  {x : V → ℤ // IsLazy H x ∧
    IsStandard (SimpleGraph.cycleGraph (n + 2)) (fun i => x (emb i)) ∧ x (emb 0) = 0}

noncomputable def cycleBoundaryExtension {V : Type} {n : ℕ}
    (emb : Fin (n + 2) → V) (f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0) : V → ℤ :=
  Function.extend emb f.val 0

def CycleBoundaryFamily {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) :=
  Σ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
    IntegerBoundary H (Set.range emb) (cycleBoundaryExtension emb f)

noncomputable def glueCycleBoundary {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (hemb : Function.Injective emb) :
    CycleBoundaryFamily H n emb → CycleNonzeroConfigurations H n emb := by
  intro p
  have hb (i : Fin (n + 2)) : p.2.val (emb i) = p.1.val i := by
    rw [p.2.property.2 (emb i) ⟨i, rfl⟩]
    exact hemb.extend_apply p.1.val 0 i
  refine ⟨p.2.val, p.2.property.1, ?_, ?_⟩
  · intro i j hij
    simpa only [hb] using p.1.property.1 hij
  · rw [hb]
    exact p.1.property.2

theorem glueCycleBoundary_bijective {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (hemb : Function.Injective emb) :
    Function.Bijective (glueCycleBoundary H n emb hemb) := by
  constructor
  · rintro ⟨f, x⟩ ⟨g, y⟩ he
    have hxy : x.val = y.val := congrArg Subtype.val he
    have hfg : f = g := by
      apply Subtype.ext
      funext i
      have hx := x.property.2 (emb i) ⟨i, rfl⟩
      have hy := y.property.2 (emb i) ⟨i, rfl⟩
      simp only [cycleBoundaryExtension, hemb.extend_apply] at hx hy
      rw [hxy] at hx
      exact hx.symm.trans hy
    subst g
    have hexy : x = y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    let f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0 :=
      ⟨fun i => x.val (emb i), x.property.2⟩
    have hx : ∀ v ∈ Set.range emb, x.val v = cycleBoundaryExtension emb f v := by
      rintro v ⟨i, rfl⟩
      exact (hemb.extend_apply f.val 0 i).symm
    exact ⟨⟨f, ⟨x.val, x.property.1, hx⟩⟩, rfl⟩

noncomputable def cycleBoundaryFamilyEquiv {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (hemb : Function.Injective emb) :
    CycleBoundaryFamily H n emb ≃ CycleNonzeroConfigurations H n emb :=
  Equiv.ofBijective _ (glueCycleBoundary_bijective H n emb hemb)

theorem cycleBoundaryFamily_finite {V : Type} [Fintype V] (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (hU : BoundaryMeetsComponents H (Set.range emb)) :
    Finite (CycleBoundaryFamily H n emb) := by
  letI := rootedStandard_finite (SimpleGraph.cycleGraph_connected (n := n + 1))
    (0 : Fin (n + 2))
  letI : ∀ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
      Finite (IntegerBoundary H (Set.range emb) (cycleBoundaryExtension emb f)) :=
    fun f => integerBoundary_finite H (Set.range emb) hU _
  unfold CycleBoundaryFamily
  infer_instance

theorem cycleNonzeroConfigurations_finite {V : Type} [Fintype V] (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb)) :
    Finite (CycleNonzeroConfigurations H n emb) := by
  letI := cycleBoundaryFamily_finite H n emb hU
  exact Finite.of_equiv _ (cycleBoundaryFamilyEquiv H n emb hemb)

/-- Total unnormalised weight of the actual all-nonzero cycle event. Cycle
edge factors are one, leaving the product of the remaining graph's factors. -/
noncomputable def cycleNonzeroEventWeight {V : Type} [Fintype V]
    (H : SimpleGraph V) (n : ℕ) (emb : Fin (n + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb)) (lam : H.edgeSet → ℝ) : ℝ := by
  letI := Fintype.ofFinite H.edgeSet
  letI := cycleNonzeroConfigurations_finite H n emb hemb hU
  letI := Fintype.ofFinite (CycleNonzeroConfigurations H n emb)
  exact ∑ x : CycleNonzeroConfigurations H n emb,
    ∏ e : H.edgeSet, nearestWeight (1 : ℤ) (lam e)
      (x.val (boundaryEdgeSource e) - x.val (boundaryEdgeTarget e))

theorem cycleNonzeroEventWeight_eq_boundary_sum {V : Type} [Fintype V]
    (H : SimpleGraph V) (n : ℕ) (emb : Fin (n + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb)) (lam : H.edgeSet → ℝ) :
    cycleNonzeroEventWeight H n emb hemb hU lam =
      letI := rootedStandard_finite (SimpleGraph.cycleGraph_connected (n := n + 1))
        (0 : Fin (n + 2))
      letI := Fintype.ofFinite (RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0)
      ∑ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
        boundaryExtensionWeight H lam (Set.range emb) hU (cycleBoundaryExtension emb f) := by
  classical
  letI := Fintype.ofFinite H.edgeSet
  letI := rootedStandard_finite (SimpleGraph.cycleGraph_connected (n := n + 1))
    (0 : Fin (n + 2))
  letI := Fintype.ofFinite (RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0)
  letI := cycleBoundaryFamily_finite H n emb hU
  letI := cycleNonzeroConfigurations_finite H n emb hemb hU
  letI := Fintype.ofFinite (CycleNonzeroConfigurations H n emb)
  letI : ∀ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
      Finite (IntegerBoundary H (Set.range emb) (cycleBoundaryExtension emb f)) :=
    fun f => integerBoundary_finite H (Set.range emb) hU _
  letI : ∀ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
      Fintype (IntegerBoundary H (Set.range emb) (cycleBoundaryExtension emb f)) :=
    fun _ => Fintype.ofFinite _
  letI : Fintype (CycleBoundaryFamily H n emb) := inferInstanceAs
    (Fintype (Σ f : RootedStandard (SimpleGraph.cycleGraph (n + 2)) 0,
      IntegerBoundary H (Set.range emb) (cycleBoundaryExtension emb f)))
  unfold cycleNonzeroEventWeight boundaryExtensionWeight integerBoundaryPartition
  calc
    _ = ∑ p : CycleBoundaryFamily H n emb, ∏ e : H.edgeSet,
        nearestWeight (1 : ℤ) (lam e)
          (p.2.val (boundaryEdgeSource e) - p.2.val (boundaryEdgeTarget e)) :=
      (Fintype.sum_equiv (cycleBoundaryFamilyEquiv H n emb hemb) _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma _

theorem boundaryExtensionWeight_nonneg {V : Type} [Fintype V]
    (H : SimpleGraph V) (lam : H.edgeSet → ℝ) (hlam : ∀ e, 0 ≤ lam e)
    (U : Set V) (hU : BoundaryMeetsComponents H U) (h : V → ℤ) :
    0 ≤ boundaryExtensionWeight H lam U hU h := by
  classical
  unfold boundaryExtensionWeight integerBoundaryPartition
  apply Finset.sum_nonneg
  intro x _
  exact Finset.prod_nonneg fun e _ => nearestWeight_nonneg _ _ (hlam e) _

/-- The zero-cycle event has one boundary configuration, and every cycle edge
contributes its zero-height factor. -/
noncomputable def cycleZeroEventWeight {V : Type} [Fintype V]
    (H : SimpleGraph V) (n : ℕ) (emb : Fin (n + 2) → V)
    (hU : BoundaryMeetsComponents H (Set.range emb)) (lam : H.edgeSet → ℝ)
    (cycleLam : Fin (n + 2) → ℝ) : ℝ :=
  (∏ i, cycleLam i) * boundaryExtensionWeight H lam (Set.range emb) hU 0

/-- The actual all-nonzero event, summed over integer height functions, is
bounded by the binomial number of boundaries times the zero-boundary weight. -/
theorem even_cycle_nonzero_weight_le {V : Type} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) (emb : Fin (2 * k + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb))
    (lam : H.edgeSet → ℝ) (hlam : ∀ e, 2 ≤ lam e) :
    cycleNonzeroEventWeight H (2 * k) emb hemb hU lam ≤
      ((2 * k + 2).choose (k + 1) : ℝ) * boundaryExtensionWeight H lam (Set.range emb) hU 0 := by
  classical
  letI := rootedStandard_finite (SimpleGraph.cycleGraph_connected (n := 2 * k + 1))
    (0 : Fin (2 * k + 2))
  letI := Fintype.ofFinite (RootedStandard (SimpleGraph.cycleGraph (2 * k + 2)) 0)
  have hz : 0 ≤ boundaryExtensionWeight H lam (Set.range emb) hU 0 :=
    boundaryExtensionWeight_nonneg H lam (fun e => by have := hlam e; linarith) _ hU 0
  rw [cycleNonzeroEventWeight_eq_boundary_sum]
  calc
    _ ≤ ∑ _ : RootedStandard (SimpleGraph.cycleGraph (2 * k + 2)) 0,
        boundaryExtensionWeight H lam (Set.range emb) hU 0 := by
      apply Finset.sum_le_sum
      intro f _
      exact constant_boundary_maximizes H lam hlam _ hU _
    _ = (Nat.card (RootedStandard (SimpleGraph.cycleGraph (2 * k + 2)) 0) : ℝ) *
        boundaryExtensionWeight H lam (Set.range emb) hU 0 := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast standard_cycle_card_le_binomial k) hz

/-- Equation (4.9), for the genuine integer configuration sums of a cycle
attached to an arbitrary graph. Both the boundary comparison and combinatorial
count are proved internally. -/
theorem even_cycle_nonzero_weight_le_half_zero {V : Type} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) (emb : Fin (2 * k + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb))
    (lam : H.edgeSet → ℝ) (hlam : ∀ e, 2 ≤ lam e)
    (cycleLam : Fin (2 * k + 2) → ℝ) (hc : ∀ i, 2 ≤ cycleLam i) :
    cycleNonzeroEventWeight H (2 * k) emb hemb hU lam ≤
      cycleZeroEventWeight H (2 * k) emb hU lam cycleLam / 2 := by
  classical
  have hz : 0 ≤ boundaryExtensionWeight H lam (Set.range emb) hU 0 :=
    boundaryExtensionWeight_nonneg H lam (fun e => by have := hlam e; linarith) _ hU 0
  have hcprod : (2 : ℝ) ^ (2 * k + 2) ≤ ∏ i, cycleLam i := by
    have hp : (∏ _ : Fin (2 * k + 2), (2 : ℝ)) ≤ ∏ i, cycleLam i :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hc i)
    simpa using hp
  have hchoose : ((2 * k + 2).choose (k + 1) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast Nat.choose_succ_le_two_pow (2 * k + 1) (k + 1)
  have hcoef : ((2 * k + 2).choose (k + 1) : ℝ) ≤ (∏ i, cycleLam i) / 2 := by
    have hp : (2 : ℝ) ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
    nlinarith
  have hb := even_cycle_nonzero_weight_le H k emb hemb hU lam hlam
  have hm := mul_le_mul_of_nonneg_right hcoef hz
  unfold cycleZeroEventWeight
  nlinarith

/-- Deleting edges lying entirely inside a boundary cannot create a component
disjoint from that boundary. This discharges Lemma 4.1's hypothesis when the
edges of a cycle are removed from a connected graph. -/
theorem boundary_meets_of_preserves_outside {V : Type*}
    (G H : SimpleGraph V) (hc : G.Connected) (U : Set V) (hU : U.Nonempty)
    (hkeep : ∀ u v, G.Adj u v → u ∉ U → H.Adj u v) : BoundaryMeetsComponents H U := by
  classical
  have walkMeet {u v : V} (p : G.Walk u v) (hv : v ∈ U) :
      ∃ w ∈ U, H.Reachable u w := by
    induction p with
    | nil => exact ⟨_, hv, SimpleGraph.Reachable.refl _⟩
    | @cons u v z huv p ih =>
      by_cases hu : u ∈ U
      · exact ⟨u, hu, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨w, hw, hvw⟩ := ih hv
        have huvH : H.Reachable u v := ⟨SimpleGraph.Walk.cons (hkeep u v huv hu) .nil⟩
        exact ⟨w, hw, huvH.trans hvw⟩
  intro v
  obtain ⟨u, hu⟩ := hU
  obtain ⟨w, hw, hvw⟩ := walkMeet (hc v u).some hu
  exact ⟨w, hw, hvw.symm⟩

theorem boundary_meets_after_edge_deletion {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (U : Set V) (hU : U.Nonempty)
    (edges : Set (Sym2 V)) (hinside : ∀ e ∈ edges, ∀ v ∈ e, v ∈ U) :
    BoundaryMeetsComponents (G.deleteEdges edges) U := by
  apply boundary_meets_of_preserves_outside G (G.deleteEdges edges) hc U hU
  intro u v huv hu
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨huv, ?_⟩
  intro he
  exact hu (hinside s(u, v) he u (Sym2.mem_mk_left _ _))

theorem nearestWeight_of_abs_eq_one (lam : ℝ) {z : ℤ} (hz : |z| = 1) :
    nearestWeight (1 : ℤ) lam z = 1 := by
  have hb := abs_le.mp hz.le
  have hn : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have he : z = 1 ∨ z = -1 := by omega
  rcases he with rfl | rfl <;> simp [nearestWeight]

theorem nonzero_cycle_factor_eq_one {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (cycleLam : Fin (n + 2) → ℝ)
    (x : CycleNonzeroConfigurations H n emb) :
    (∏ i, nearestWeight (1 : ℤ) (cycleLam i) (x.val (emb (i + 1)) - x.val (emb i))) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact nearestWeight_of_abs_eq_one _ (x.property.2.1 (cycle_successor_adj n i).symm)

theorem zero_cycle_factor_eq_product {V : Type} (H : SimpleGraph V) (n : ℕ)
    (emb : Fin (n + 2) → V) (cycleLam : Fin (n + 2) → ℝ)
    (x : IntegerBoundary H (Set.range emb) 0) :
    (∏ i, nearestWeight (1 : ℤ) (cycleLam i) (x.val (emb (i + 1)) - x.val (emb i))) =
      ∏ i, cycleLam i := by
  apply Finset.prod_congr rfl
  intro i _
  rw [x.property.2 _ ⟨i + 1, rfl⟩, x.property.2 _ ⟨i, rfl⟩]
  simp [nearestWeight]

/-- Dividing the two actual event weights by any common positive partition
function gives the probability comparison used in Proposition 4.3. -/
theorem even_cycle_probability_ratio {V : Type} [Fintype V]
    (H : SimpleGraph V) (k : ℕ) (emb : Fin (2 * k + 2) → V) (hemb : Function.Injective emb)
    (hU : BoundaryMeetsComponents H (Set.range emb))
    (lam : H.edgeSet → ℝ) (hlam : ∀ e, 2 ≤ lam e)
    (cycleLam : Fin (2 * k + 2) → ℝ) (hc : ∀ i, 2 ≤ cycleLam i)
    (Z : ℝ) (hZ : 0 < Z) :
    cycleNonzeroEventWeight H (2 * k) emb hemb hU lam / Z ≤
      (cycleZeroEventWeight H (2 * k) emb hU lam cycleLam / Z) / 2 := by
  have hb := even_cycle_nonzero_weight_le_half_zero H k emb hemb hU lam hlam cycleLam hc
  have hd := div_le_div_of_nonneg_right hb hZ.le
  convert hd using 1 <;> ring

end GIRW
