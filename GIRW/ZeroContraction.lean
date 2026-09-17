import GIRW.GraphModel
import GIRW.RangeTransport
import GIRW.ProbabilityBounds

/-! Full-zero-set contraction, Lemma 2.1 of the manuscript.

The quotient vertices are actual connected components of the spanning zero-edge
graph. All statements concern the original height-function sample spaces.
-/

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

/-- The spanning graph containing exactly the zero edges of a height function. -/
def zeroGraph (G : SimpleGraph V) (f : V → ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u = f v
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro u h; exact G.irrefl h.1⟩

@[simp] theorem zeroGraph_adj (G : SimpleGraph V) (f : V → ℤ) (u v : V) :
    (zeroGraph G f).Adj u v ↔ G.Adj u v ∧ f u = f v := Iff.rfl

theorem zeroGraph_le (G : SimpleGraph V) (f : V → ℤ) : zeroGraph G f ≤ G :=
  fun _ _ h => h.1

theorem zeroGraph_reachable_value {f : V → ℤ} {u v : V}
    (h : (zeroGraph G f).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact h.2.trans ih

/-- Contract a spanning graph, discarding loops and repeated edges. -/
def contractionGraph (G A : SimpleGraph V) : SimpleGraph A.ConnectedComponent where
  Adj c d := c ≠ d ∧ ∃ u v, G.Adj u v ∧ A.connectedComponentMk u = c ∧
    A.connectedComponentMk v = d
  symm := ⟨by
    rintro c d ⟨hne, u, v, h, hu, hv⟩
    exact ⟨hne.symm, v, u, h.symm, hv, hu⟩⟩
  loopless := ⟨by intro c h; exact h.1 rfl⟩

theorem contractionGraph_adj_mk (A : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hne : A.connectedComponentMk u ≠ A.connectedComponentMk v) :
    (contractionGraph G A).Adj (A.connectedComponentMk u) (A.connectedComponentMk v) :=
  ⟨hne, u, v, huv, rfl, rfl⟩

theorem contractionGraph_reachable (A : SimpleGraph V) {u v : V}
    (h : G.Reachable u v) :
    (contractionGraph G A).Reachable (A.connectedComponentMk u) (A.connectedComponentMk v) := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons u v w huv p ih =>
    by_cases he : A.connectedComponentMk u = A.connectedComponentMk v
    · simpa only [he] using ih
    · exact (contractionGraph_adj_mk A huv he).reachable.trans ih

theorem contractionGraph_connected (hc : G.Connected) (A : SimpleGraph V) :
    (contractionGraph G A).Connected := by
  haveI : Nonempty V := hc.nonempty
  constructor
  intro c d
  induction c using SimpleGraph.ConnectedComponent.ind with | _ u =>
    induction d using SimpleGraph.ConnectedComponent.ind with | _ v =>
      exact contractionGraph_reachable A (hc u v)

/-- Descend any function to the components of its full zero graph. -/
def zeroDescend (G : SimpleGraph V) (f : V → ℤ) :
    (zeroGraph G f).ConnectedComponent → ℤ :=
  Quot.lift f (fun _ _ h => zeroGraph_reachable_value h)

@[simp] theorem zeroDescend_mk (G : SimpleGraph V) (f : V → ℤ) (v : V) :
    zeroDescend G f ((zeroGraph G f).connectedComponentMk v) = f v := rfl

theorem zeroDescend_standard {f : V → ℤ} (hf : IsLazy G f) :
    IsStandard (contractionGraph G (zeroGraph G f)) (zeroDescend G f) := by
  rintro c d ⟨hne, u, v, huv, rfl, rfl⟩
  have hneval : f u ≠ f v := by
    intro he
    exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨huv, he⟩)
  have hh := hf huv
  change |f u - f v| = 1
  have hh0 : 0 ≤ |f u - f v| := abs_nonneg _
  have hhne : |f u - f v| ≠ 0 := by
    intro hz
    have := abs_le.mp (le_of_eq hz)
    omega
  omega

theorem isStandard_hasBipartition {f : V → ℤ} (hf : IsStandard G f) :
    HasBipartition G := by
  classical
  refine ⟨fun v => decide (f v % 2 = 0), ?_⟩
  intro u v huv he
  have hh := hf huv
  have he' : (f u % 2 = 0) ↔ (f v % 2 = 0) := by simpa using he
  have hcases := abs_eq (show (0 : ℤ) ≤ 1 by omega) |>.mp hh
  omega

theorem zeroContraction_bipartite {f : V → ℤ} (hf : IsLazy G f) :
    HasBipartition (contractionGraph G (zeroGraph G f)) :=
  isStandard_hasBipartition (zeroDescend_standard hf)

/-- A fibre of the full zero-edge graph, indexed by an actual sample. -/
def ZeroFiber (G : SimpleGraph V) (o : V) (g : RootedLazy G o) :=
  {f : RootedLazy G o // zeroGraph G f.val = zeroGraph G g.val}

instance zeroFiber_finite (G : SimpleGraph V) (o : V) (g : RootedLazy G o)
    [Finite (RootedLazy G o)] : Finite (ZeroFiber G o g) := by
  unfold ZeroFiber
  infer_instance

theorem zeroFiber_constant {o : V} {g : RootedLazy G o} (f : ZeroFiber G o g)
    {u v : V} (h : (zeroGraph G g.val).Reachable u v) : f.val.val u = f.val.val v := by
  rw [← f.property] at h
  exact zeroGraph_reachable_value h

def zeroFiberDescend {o : V} {g : RootedLazy G o} (f : ZeroFiber G o g) :
    (zeroGraph G g.val).ConnectedComponent → ℤ :=
  Quot.lift f.val.val (fun _ _ h => zeroFiber_constant f h)

@[simp] theorem zeroFiberDescend_mk {o : V} {g : RootedLazy G o}
    (f : ZeroFiber G o g) (v : V) :
    zeroFiberDescend f ((zeroGraph G g.val).connectedComponentMk v) = f.val.val v := rfl

theorem zeroFiberDescend_standard {o : V} {g : RootedLazy G o} (f : ZeroFiber G o g) :
    IsStandard (contractionGraph G (zeroGraph G g.val)) (zeroFiberDescend f) := by
  rintro c d ⟨hne, u, v, huv, rfl, rfl⟩
  have hneval : f.val.val u ≠ f.val.val v := by
    intro he
    have hz : (zeroGraph G f.val.val).Adj u v := ⟨huv, he⟩
    rw [f.property] at hz
    exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hz)
  have hh := f.val.property.1 huv
  change |f.val.val u - f.val.val v| = 1
  have hh0 : 0 ≤ |f.val.val u - f.val.val v| := abs_nonneg _
  have hhne : |f.val.val u - f.val.val v| ≠ 0 := by
    intro hz
    have := abs_le.mp (le_of_eq hz)
    omega
  omega

def zeroFiberToStandard {o : V} {g : RootedLazy G o} (f : ZeroFiber G o g) :
    RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o) :=
  ⟨zeroFiberDescend f, zeroFiberDescend_standard f, f.val.property.2⟩

def zeroStandardPullback {o : V} {g : RootedLazy G o}
    (h : RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o)) : V → ℤ :=
  fun v => h.val ((zeroGraph G g.val).connectedComponentMk v)

theorem zeroStandardPullback_lazy {o : V} {g : RootedLazy G o}
    (h : RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o)) :
    IsLazy G (zeroStandardPullback h) := by
  classical
  intro u v huv
  by_cases he : (zeroGraph G g.val).connectedComponentMk u =
      (zeroGraph G g.val).connectedComponentMk v
  · simp [zeroStandardPullback, he]
  · exact le_of_eq (h.property.1 (contractionGraph_adj_mk _ huv he))

theorem zeroStandardPullback_zeroGraph {o : V} {g : RootedLazy G o}
    (h : RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o)) :
    zeroGraph G (zeroStandardPullback h) = zeroGraph G g.val := by
  classical
  ext u v
  constructor
  · rintro ⟨huv, he⟩
    refine ⟨huv, ?_⟩
    by_cases hc : (zeroGraph G g.val).connectedComponentMk u =
        (zeroGraph G g.val).connectedComponentMk v
    · exact zeroGraph_reachable_value (SimpleGraph.ConnectedComponent.exact hc)
    · have hs := h.property.1 (contractionGraph_adj_mk _ huv hc)
      change |zeroStandardPullback h u - zeroStandardPullback h v| = 1 at hs
      rw [he, sub_self, abs_zero] at hs
      omega
  · intro hz
    refine ⟨hz.1, ?_⟩
    change h.val _ = h.val _
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hz]

def zeroStandardToFiber {o : V} {g : RootedLazy G o}
    (h : RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o)) : ZeroFiber G o g :=
  ⟨⟨zeroStandardPullback h, zeroStandardPullback_lazy h, h.property.2⟩,
    zeroStandardPullback_zeroGraph h⟩

/-- Lemma 2.1: the full-zero-set fibre is the entire standard sample space. -/
def zeroFiberEquiv (G : SimpleGraph V) (o : V) (g : RootedLazy G o) :
    ZeroFiber G o g ≃ RootedStandard (contractionGraph G (zeroGraph G g.val))
      ((zeroGraph G g.val).connectedComponentMk o) where
  toFun := zeroFiberToStandard
  invFun := zeroStandardToFiber
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv h := by
    apply Subtype.ext
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v => rfl

theorem zeroFiberEquiv_range [Fintype V] {o : V} {g : RootedLazy G o}
    [Fintype (zeroGraph G g.val).ConnectedComponent] (f : ZeroFiber G o g) :
    heightRange o f.val.val =
      heightRange ((zeroGraph G g.val).connectedComponentMk o)
        (zeroFiberEquiv G o g f).val :=
  heightRange_comp_surjective (zeroGraph G g.val).connectedComponentMk
    (show Function.Surjective (zeroGraph G g.val).connectedComponentMk from Quot.mk_surjective)
    o (zeroFiberEquiv G o g f).val

/-- The genuine uniform conditional average on a full-zero-set fibre. -/
noncomputable def zeroFiberExpectation [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (g : RootedLazy G o) : ℝ := by
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (ZeroFiber G o g)
  exact (∑ f : ZeroFiber G o g, (heightRange o f.val.val : ℝ)) /
    (Fintype.card (ZeroFiber G o g) : ℝ)

noncomputable def zeroQuotientExpectation [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (g : RootedLazy G o) : ℝ := by
  letI := Fintype.ofFinite (zeroGraph G g.val).ConnectedComponent
  exact standardExpectation (contractionGraph G (zeroGraph G g.val))
    (contractionGraph_connected hc _) ((zeroGraph G g.val).connectedComponentMk o)

/-- The conditional expectation conclusion of Lemma 2.1, for actual finite
sample spaces and the actual max-minus-min range. -/
theorem zeroFiberExpectation_eq_quotient [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (o : V) (g : RootedLazy G o) :
    zeroFiberExpectation G hc o g = zeroQuotientExpectation G hc o g := by
  classical
  letI := rootedLazy_finite hc o
  letI := Fintype.ofFinite (ZeroFiber G o g)
  letI := Fintype.ofFinite (zeroGraph G g.val).ConnectedComponent
  let Q := contractionGraph G (zeroGraph G g.val)
  let q := (zeroGraph G g.val).connectedComponentMk o
  letI := rootedStandard_finite (contractionGraph_connected hc (zeroGraph G g.val)) q
  letI := Fintype.ofFinite (RootedStandard Q q)
  have hn : Fintype.card (ZeroFiber G o g) = Fintype.card (RootedStandard Q q) :=
    Fintype.card_congr (zeroFiberEquiv G o g)
  have hs : (∑ f : ZeroFiber G o g, (heightRange o f.val.val : ℝ)) =
      ∑ h : RootedStandard Q q, (heightRange q h.val : ℝ) := by
    apply Fintype.sum_equiv (zeroFiberEquiv G o g)
    intro f
    exact congrArg Int.cast (zeroFiberEquiv_range f)
  unfold zeroFiberExpectation zeroQuotientExpectation standardExpectation
  rw [hs, hn]

/-- Conditioning specified edges to be zero, without requiring that these are
all zero edges. This is the contraction needed for the forest bound (5.5). -/
def PartialZeroFiber (G A : SimpleGraph V) (o : V) :=
  {f : RootedLazy G o // ∀ ⦃u v⦄, A.Adj u v → f.val u = f.val v}

instance partialZeroFiber_finite (G A : SimpleGraph V) (o : V)
    [Finite (RootedLazy G o)] : Finite (PartialZeroFiber G A o) := by
  unfold PartialZeroFiber
  infer_instance

theorem partialZeroFiber_constant {A : SimpleGraph V} {o : V}
    (f : PartialZeroFiber G A o) {u v : V} (h : A.Reachable u v) :
    f.val.val u = f.val.val v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (f.property h).trans ih

def partialZeroDescend {A : SimpleGraph V} {o : V} (f : PartialZeroFiber G A o) :
    A.ConnectedComponent → ℤ :=
  Quot.lift f.val.val (fun _ _ h => partialZeroFiber_constant f h)

@[simp] theorem partialZeroDescend_mk {A : SimpleGraph V} {o : V}
    (f : PartialZeroFiber G A o) (v : V) :
    partialZeroDescend f (A.connectedComponentMk v) = f.val.val v := rfl

def partialZeroToLazy {A : SimpleGraph V} {o : V} (f : PartialZeroFiber G A o) :
    RootedLazy (contractionGraph G A) (A.connectedComponentMk o) := by
  refine ⟨partialZeroDescend f, ?_, f.val.property.2⟩
  rintro c d ⟨_, u, v, huv, rfl, rfl⟩
  exact f.val.property.1 huv

def partialZeroPullback {A : SimpleGraph V} {o : V}
    (h : RootedLazy (contractionGraph G A) (A.connectedComponentMk o)) :
    PartialZeroFiber G A o := by
  classical
  refine ⟨⟨fun v => h.val (A.connectedComponentMk v), ?_, h.property.2⟩, ?_⟩
  · intro u v huv
    by_cases he : A.connectedComponentMk u = A.connectedComponentMk v
    · simp [he]
    · exact h.property.1 (contractionGraph_adj_mk A huv he)
  · intro u v huv
    change h.val (A.connectedComponentMk u) = h.val (A.connectedComponentMk v)
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]

/-- Conditioning any fixed collection of zero constraints produces exactly the
uniform lazy model on the contracted graph. -/
def partialZeroEquiv (G A : SimpleGraph V) (o : V) :
    PartialZeroFiber G A o ≃ RootedLazy (contractionGraph G A) (A.connectedComponentMk o) where
  toFun := partialZeroToLazy
  invFun := partialZeroPullback
  left_inv f := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv h := by
    apply Subtype.ext
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v => rfl

def partialZeroEdgeEquiv (G A : SimpleGraph V) (o u v : V) :
    {f : PartialZeroFiber G A o // f.val.val u = f.val.val v} ≃
      ZeroEdgeEvent (contractionGraph G A) (A.connectedComponentMk o)
        (A.connectedComponentMk u) (A.connectedComponentMk v) :=
  (partialZeroEquiv G A o).subtypeEquiv (fun _ => Iff.rfl)

theorem zero_edge_self_card (G : SimpleGraph V) (o u : V) :
    Nat.card (ZeroEdgeEvent G o u u) = Nat.card (RootedLazy G o) := by
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun f => ⟨f, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Each additional zero-edge constraint costs at most a factor three, even
after arbitrary previous zero-edge constraints. Redundant constraints cost one. -/
theorem partial_zero_edge_count_bound [Finite V] (hc : G.Connected)
    (A : SimpleGraph V) (o : V) {u v : V} (huv : G.Adj u v) :
    Nat.card (PartialZeroFiber G A o) ≤
      3 * Nat.card {f : PartialZeroFiber G A o // f.val.val u = f.val.val v} := by
  classical
  rw [Nat.card_congr (partialZeroEquiv G A o), Nat.card_congr (partialZeroEdgeEquiv G A o u v)]
  by_cases he : A.connectedComponentMk u = A.connectedComponentMk v
  · rw [he, zero_edge_self_card]
    omega
  · exact connected_zero_edge_count_bound (contractionGraph_connected hc A) _
      (contractionGraph_adj_mk A huv he)

def partialZeroBotEquiv (G : SimpleGraph V) (o : V) :
    PartialZeroFiber G ⊥ o ≃ RootedLazy G o where
  toFun := Subtype.val
  invFun f := ⟨f, by intro u v h; exact False.elim h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zero_constraints_insert_iff [DecidableEq V] (s : Finset (Sym2 V))
    (f : V → ℤ) {u v : V} (hne : u ≠ v) :
    (∀ ⦃x y⦄, (SimpleGraph.fromEdgeSet (↑(insert s(u,v) s) : Set (Sym2 V))).Adj x y →
      f x = f y) ↔
    (∀ ⦃x y⦄, (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))).Adj x y → f x = f y) ∧
      f u = f v := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact h ⟨Finset.mem_insert_of_mem hxy.1, hxy.2⟩
    · exact h ⟨Finset.mem_insert_self _ _, hne⟩
  · rintro ⟨h, huv⟩ x y ⟨hxy, hne'⟩
    rcases Finset.mem_insert.mp hxy with he | he
    · rcases Sym2.eq_iff.mp he with hxy | hxy
      · simpa only [hxy.1, hxy.2] using huv
      · simpa only [hxy.1, hxy.2] using huv.symm
    · exact h ⟨he, hne'⟩

def partialZeroInsertEquiv [DecidableEq V] (G : SimpleGraph V) (o : V)
    (s : Finset (Sym2 V)) {u v : V} (hne : u ≠ v) :
    PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑(insert s(u,v) s) : Set (Sym2 V))) o ≃
      {f : PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o //
        f.val.val u = f.val.val v} where
  toFun f := ⟨⟨f.val, ((zero_constraints_insert_iff s f.val.val hne).mp f.property).1⟩,
    ((zero_constraints_insert_iff s f.val.val hne).mp f.property).2⟩
  invFun f := ⟨f.val.val, (zero_constraints_insert_iff s f.val.val.val hne).mpr
    ⟨f.val.property, f.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The count form of (5.5). In fact acyclicity is unnecessary: every prescribed
set of `k` edges is simultaneously zero with probability at least `3⁻ᵏ`. -/
theorem zero_edges_count_bound [Finite V] [DecidableEq V] (hc : G.Connected)
    (o : V) (s : Finset (Sym2 V)) (hs : ∀ e ∈ s, e ∈ G.edgeSet) :
    Nat.card (RootedLazy G o) ≤ 3 ^ s.card *
      Nat.card (PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.coe_empty,
      SimpleGraph.fromEdgeSet_empty, Nat.card_congr (partialZeroBotEquiv G o)]
    exact le_rfl
  | @insert e s hnot ih =>
    obtain ⟨u, v⟩ := e
    have huv : G.Adj u v := hs _ (Finset.mem_insert_self _ _)
    have hsub : ∀ e ∈ s, e ∈ G.edgeSet := fun e he => hs e (Finset.mem_insert_of_mem he)
    have hstep := partial_zero_edge_count_bound hc
      (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o huv
    have heq := Nat.card_congr (partialZeroInsertEquiv G o s huv.ne)
    rw [← heq] at hstep
    calc
      Nat.card (RootedLazy G o) ≤ 3 ^ s.card *
          Nat.card (PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) := ih hsub
      _ ≤ 3 ^ s.card * (3 * Nat.card (PartialZeroFiber G
          (SimpleGraph.fromEdgeSet (↑(insert s(u,v) s) : Set (Sym2 V))) o)) :=
        Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [Finset.card_insert_of_notMem hnot, pow_succ, Nat.mul_assoc]

/-- Equation (5.5) in probability form, including every forest as a special
case, without any independence assumption. -/
theorem zero_edges_probability_bound [Finite V] [DecidableEq V] (hc : G.Connected)
    (o : V) (s : Finset (Sym2 V)) (hs : ∀ e ∈ s, e ∈ G.edgeSet) :
    (1 / 3 : ℝ) ^ s.card ≤
      (Nat.card (PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) : ℝ) /
        (Nat.card (RootedLazy G o) : ℝ) := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_nonempty G o
  have hpos : 0 < (Nat.card (RootedLazy G o) : ℝ) := by exact_mod_cast Nat.card_pos
  have hc' : (Nat.card (RootedLazy G o) : ℝ) ≤ (3 : ℝ) ^ s.card *
      (Nat.card (PartialZeroFiber G (SimpleGraph.fromEdgeSet (↑s : Set (Sym2 V))) o) : ℝ) := by
    exact_mod_cast zero_edges_count_bound hc o s hs
  apply (le_div_iff₀ hpos).mpr
  rw [div_pow, one_pow]
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) s.card)).mpr
  simpa only [one_mul, mul_comm] using hc'

end GIRW
