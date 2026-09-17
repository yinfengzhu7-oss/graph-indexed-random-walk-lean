import GIRW.ZeroContraction
import GIRW.CommonNeighbourReflection

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

theorem component_value_eq {A : SimpleGraph V} {C : Type*} (c : V → C)
    (ha : ∀ ⦃u v⦄, A.Adj u v → c u = c v) {u v : V}
    (h : A.connectedComponentMk u = A.connectedComponentMk v) : c u = c v := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
  clear h
  induction p with
  | nil => rfl
  | cons h p ih => exact (ha h).trans ih

/-- Identifying only vertices of the same colour never contracts an original edge. -/
theorem component_ne_of_proper {A : SimpleGraph V} (c : V → Bool)
    (hc : ProperTwoColor G c) (ha : ∀ ⦃u v⦄, A.Adj u v → c u = c v)
    {u v : V} (huv : G.Adj u v) : A.connectedComponentMk u ≠ A.connectedComponentMk v := by
  intro he
  exact hc huv (component_value_eq c ha he)

def StandardPartialZeroFiber (G A : SimpleGraph V) (o : V) :=
  {f : RootedStandard G o // ∀ ⦃u v⦄, A.Adj u v → f.val u = f.val v}

instance standardPartialZeroFiber_finite (G A : SimpleGraph V) (o : V)
    [Finite (RootedStandard G o)] : Finite (StandardPartialZeroFiber G A o) := by
  unfold StandardPartialZeroFiber
  infer_instance

def standardPartialDescend {A : SimpleGraph V} {o : V} (f : StandardPartialZeroFiber G A o) :
    A.ConnectedComponent → ℤ :=
  Quot.lift f.val.val (fun _ _ h => component_value_eq f.val.val f.property
    (SimpleGraph.ConnectedComponent.sound h))

@[simp] theorem standardPartialDescend_mk {A : SimpleGraph V} {o : V}
    (f : StandardPartialZeroFiber G A o) (v : V) :
    standardPartialDescend f (A.connectedComponentMk v) = f.val.val v := rfl

def standardPartialToStandard {A : SimpleGraph V} {o : V} (f : StandardPartialZeroFiber G A o) :
    RootedStandard (contractionGraph G A) (A.connectedComponentMk o) := by
  refine ⟨standardPartialDescend f, ?_, f.val.property.2⟩
  rintro c d ⟨_, u, v, huv, rfl, rfl⟩
  exact f.val.property.1 huv

def standardPartialPullback {A : SimpleGraph V} {o : V}
    (hsep : ∀ ⦃u v⦄, G.Adj u v → A.connectedComponentMk u ≠ A.connectedComponentMk v)
    (h : RootedStandard (contractionGraph G A) (A.connectedComponentMk o)) :
    StandardPartialZeroFiber G A o := by
  refine ⟨⟨fun v => h.val (A.connectedComponentMk v), ?_, h.property.2⟩, ?_⟩
  · intro u v huv
    exact h.property.1 (contractionGraph_adj_mk A huv (hsep huv))
  · intro u v huv
    change h.val (A.connectedComponentMk u) = h.val (A.connectedComponentMk v)
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]

def standardPartialEquiv (G A : SimpleGraph V) (o : V)
    (hsep : ∀ ⦃u v⦄, G.Adj u v → A.connectedComponentMk u ≠ A.connectedComponentMk v) :
    StandardPartialZeroFiber G A o ≃
      RootedStandard (contractionGraph G A) (A.connectedComponentMk o) where
  toFun := standardPartialToStandard
  invFun := standardPartialPullback hsep
  left_inv f := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv h := by
    apply Subtype.ext
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v => rfl

def standardPartialEdgeEquiv (G A : SimpleGraph V) (o u v : V)
    (hsep : ∀ ⦃u v⦄, G.Adj u v → A.connectedComponentMk u ≠ A.connectedComponentMk v) :
    {f : StandardPartialZeroFiber G A o // f.val.val u = f.val.val v} ≃
      StandardEqualEvent (contractionGraph G A) (A.connectedComponentMk o)
        (A.connectedComponentMk u) (A.connectedComponentMk v) :=
  (standardPartialEquiv G A o hsep).subtypeEquiv (fun _ => Iff.rfl)

/-- The common-neighbour bound survives arbitrary prior same-colour identifications. -/
theorem standard_partial_common_neighbour_count_bound [Finite V] (hc : G.Connected)
    (A : SimpleGraph V) (o : V) (c : V → Bool) (hcolor : ProperTwoColor G c)
    (ha : ∀ ⦃u v⦄, A.Adj u v → c u = c v)
    {u v w : V} (hwu : G.Adj w u) (hwv : G.Adj w v) :
    Nat.card (StandardPartialZeroFiber G A o) ≤
      2 * Nat.card {f : StandardPartialZeroFiber G A o // f.val.val u = f.val.val v} := by
  have hsep : ∀ ⦃x y⦄, G.Adj x y → A.connectedComponentMk x ≠ A.connectedComponentMk y :=
    fun _ _ h => component_ne_of_proper c hcolor ha h
  rw [Nat.card_congr (standardPartialEquiv G A o hsep),
    Nat.card_congr (standardPartialEdgeEquiv G A o u v hsep)]
  exact common_neighbour_count_bound (contractionGraph_connected hc A) _
    (contractionGraph_adj_mk A hwu (hsep hwu)) (contractionGraph_adj_mk A hwv (hsep hwv))

def standardPartialBotEquiv (G : SimpleGraph V) (o : V) :
    StandardPartialZeroFiber G ⊥ o ≃ RootedStandard G o where
  toFun := Subtype.val
  invFun f := ⟨f, by intro u v h; exact False.elim h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def standardPartialInsertEquiv [DecidableEq V] (G : SimpleGraph V) (o : V)
    (s : Finset (Sym2 V)) {u v : V} (hne : u ≠ v) :
    StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑(insert s(u,v) s) : Set (Sym2 V))) o ≃
      {f : StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o //
        f.val.val u = f.val.val v} where
  toFun f := ⟨⟨f.val, ((zero_constraints_insert_iff s f.val.val hne).mp f.property).1⟩,
    ((zero_constraints_insert_iff s f.val.val hne).mp f.property).2⟩
  invFun f := ⟨f.val.val, (zero_constraints_insert_iff s f.val.val.val hne).mpr
    ⟨f.val.property, f.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem common_neighbour_same_color (c : V → Bool) (hc : ProperTwoColor G c)
    {u v w : V} (hwu : G.Adj w u) (hwv : G.Adj w v) : c u = c v := by
  have h₁ := hc hwu
  have h₂ := hc hwv
  cases hw : c w <;> cases hu : c u <;> cases hv : c v <;> simp_all

/-- The count form of the standard-model forest bound (2.6). The bound actually
holds for every edge set in a common-neighbour graph, without acyclicity. -/
theorem standard_equal_edges_count_bound [Finite V] [DecidableEq V]
    (hc : G.Connected) (o : V) (c : V → Bool) (hcolor : ProperTwoColor G c)
    (s : Finset (Sym2 V))
    (hs : ∀ u v, s(u,v) ∈ s → u ≠ v ∧ ∃ w, G.Adj w u ∧ G.Adj w v) :
    Nat.card (RootedStandard G o) ≤ 2 ^ s.card *
      Nat.card (StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.coe_empty,
      SimpleGraph.fromEdgeSet_empty, Nat.card_congr (standardPartialBotEquiv G o)]
    exact le_rfl
  | @insert e s hnot ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hne, w, hwu, hwv⟩ := hs u v (Finset.mem_insert_self _ _)
    have hsub : ∀ x y, s(x,y) ∈ s → x ≠ y ∧ ∃ w, G.Adj w x ∧ G.Adj w y :=
      fun x y hxy => hs x y (Finset.mem_insert_of_mem hxy)
    have ha : ∀ ⦃x y⦄, (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))).Adj x y → c x = c y := by
      rintro x y hxy
      obtain ⟨_, w, hwx, hwy⟩ := hsub x y hxy.1
      exact common_neighbour_same_color c hcolor hwx hwy
    have hstep := standard_partial_common_neighbour_count_bound hc
      (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o c hcolor ha hwu hwv
    rw [← Nat.card_congr (standardPartialInsertEquiv G o s hne)] at hstep
    calc
      Nat.card (RootedStandard G o) ≤ 2 ^ s.card *
          Nat.card (StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) :=
        ih hsub
      _ ≤ 2 ^ s.card * (2 * Nat.card (StandardPartialZeroFiber G
          (SimpleGraph.fromEdgeSet (↑(insert s(u,v) s) : Set (Sym2 V))) o)) :=
        Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [Finset.card_insert_of_notMem hnot, pow_succ, Nat.mul_assoc]

/-- The exact probability bound (2.6), as a statement about the uniform
standard height-function sample space of the original graph. -/
theorem standard_equal_edges_probability_bound [Finite V] [DecidableEq V]
    (hc : G.Connected) (o : V) (c : V → Bool) (hcolor : ProperTwoColor G c)
    (s : Finset (Sym2 V))
    (hs : ∀ u v, s(u,v) ∈ s → u ≠ v ∧ ∃ w, G.Adj w u ∧ G.Adj w v) :
    (1 / 2 : ℝ) ^ s.card ≤
      (Nat.card (StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) : ℝ) /
        (Nat.card (RootedStandard G o) : ℝ) := by
  letI := rootedStandard_finite hc o
  letI := rootedStandard_nonempty ⟨c, hcolor⟩ o
  have hpos : 0 < (Nat.card (RootedStandard G o) : ℝ) := by exact_mod_cast Nat.card_pos
  have hc' : (Nat.card (RootedStandard G o) : ℝ) ≤ (2 : ℝ) ^ s.card *
      (Nat.card (StandardPartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) : ℝ) := by
    exact_mod_cast standard_equal_edges_count_bound hc o c hcolor s hs
  apply (le_div_iff₀ hpos).mpr
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s.card)).mpr
  simpa only [one_mul, mul_comm] using hc'

end GIRW
