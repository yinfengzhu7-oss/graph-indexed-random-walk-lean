import GIRW.TwoConnectedRankSurplus

namespace GIRW

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A decomposition into two induced graphs meeting at one specified vertex.
The closure conditions state that edges between the two sides must touch the root. -/
structure VertexSeparation (G : SimpleGraph V) (o : V) where
  left : Set V
  right : Set V
  left_root : o ∈ left
  right_root : o ∈ right
  cover : ∀ x, x ∈ left ∨ x ∈ right
  overlap : ∀ x, x ∈ left → x ∈ right → x = o
  left_closed : ∀ ⦃x y⦄, G.Adj x y → x ∈ left → x ≠ o → y ∈ left
  right_closed : ∀ ⦃x y⦄, G.Adj x y → x ∈ right → x ≠ o → y ∈ right

noncomputable def rootRetraction (o : V) (S : Set V) (ho : o ∈ S) (x : V) : S :=
  if hx : x ∈ S then ⟨x, hx⟩ else ⟨o, ho⟩

@[simp] theorem rootRetraction_val (o : V) (S : Set V) (ho : o ∈ S) (x : S) :
    rootRetraction o S ho x.val = x := by
  simp [rootRetraction, x.property]

@[simp] theorem rootRetraction_root (o : V) (S : Set V) (ho : o ∈ S) :
    rootRetraction o S ho o = ⟨o, ho⟩ := by simp [rootRetraction, ho]

theorem rootRetraction_adj_or_eq (o : V) (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S)
    {x y : V} (hxy : G.Adj x y) :
    rootRetraction o S ho x = rootRetraction o S ho y ∨
      (G.induce S).Adj (rootRetraction o S ho x) (rootRetraction o S ho y) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · right
    simp only [rootRetraction, hx, hy, ↓reduceDIte]
    exact hxy
  · have hxo : x = o := by
      by_contra hn
      exact hy (hclosed hxy hx hn)
    left
    apply Subtype.ext
    simp [rootRetraction, hx, hy, hxo, ho]
  · have hyo : y = o := by
      by_contra hn
      exact hx (hclosed hxy.symm hy hn)
    left
    apply Subtype.ext
    simp [rootRetraction, hx, hy, hyo, ho]
  · left
    simp [rootRetraction, hx, hy]

theorem rootRetraction_reachable (o : V) (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S)
    {x y : V} (hxy : G.Reachable x y) :
    (G.induce S).Reachable (rootRetraction o S ho x) (rootRetraction o S ho y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .rfl
  | cons h p ih =>
    rcases rootRetraction_adj_or_eq o S ho hclosed h with he | he
    · simpa only [he] using ih
    · exact he.reachable.trans ih

theorem rootRetraction_connected (hc : G.Connected) (o : V) (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S) :
    (G.induce S).Connected := by
  letI : Nonempty S := ⟨⟨o, ho⟩⟩
  constructor
  intro x y
  simpa only [rootRetraction_val] using rootRetraction_reachable o S ho hclosed (hc x.val y.val)

namespace VertexSeparation

variable {o : V} (s : VertexSeparation G o)

abbrev leftGraph : SimpleGraph s.left := G.induce s.left
abbrev rightGraph : SimpleGraph s.right := G.induce s.right
def leftRoot : s.left := ⟨o, s.left_root⟩
def rightRoot : s.right := ⟨o, s.right_root⟩

theorem left_connected (hc : G.Connected) : s.leftGraph.Connected :=
  rootRetraction_connected hc o s.left s.left_root s.left_closed

theorem right_connected (hc : G.Connected) : s.rightGraph.Connected :=
  rootRetraction_connected hc o s.right s.right_root s.right_closed

def restrictLazy (f : RootedLazy G o) :
    RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot :=
  (⟨fun x => f.val x.val, fun _ _ h => f.property.1 h, f.property.2⟩,
    ⟨fun x => f.val x.val, fun _ _ h => f.property.1 h, f.property.2⟩)

noncomputable def glueLazyValue
    (f : RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot) (x : V) : ℤ :=
  if hx : x ∈ s.left then f.1.val ⟨x, hx⟩ else f.2.val ⟨x, (s.cover x).resolve_left hx⟩

theorem glueLazyValue_left
    (f : RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot) (x : s.left) :
    s.glueLazyValue f x.val = f.1.val x := by simp [glueLazyValue, x.property]

theorem glueLazyValue_right
    (f : RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot) (x : s.right) :
    s.glueLazyValue f x.val = f.2.val x := by
  by_cases hx : x.val ∈ s.left
  · have he : x.val = o := s.overlap x.val hx x.property
    have hl : (⟨x.val, hx⟩ : s.left) = s.leftRoot := Subtype.ext he
    have hr : x = s.rightRoot := Subtype.ext he
    unfold glueLazyValue
    rw [dif_pos hx, hl, hr, f.1.property.2, f.2.property.2]
  · simp [glueLazyValue, hx]

noncomputable def glueLazy
    (f : RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot) : RootedLazy G o := by
  refine ⟨s.glueLazyValue f, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ s.left
    · by_cases hy : y ∈ s.left
      · rw [s.glueLazyValue_left f ⟨x, hx⟩, s.glueLazyValue_left f ⟨y, hy⟩]
        exact f.1.property.1 hxy
      · have hxo : x = o := by
          by_contra hn
          exact hy (s.left_closed hxy hx hn)
        have hxr : x ∈ s.right := hxo ▸ s.right_root
        have hyr := (s.cover y).resolve_left hy
        rw [s.glueLazyValue_right f ⟨x, hxr⟩, s.glueLazyValue_right f ⟨y, hyr⟩]
        exact f.2.property.1 hxy
    · have hxr := (s.cover x).resolve_left hx
      by_cases hy : y ∈ s.right
      · rw [s.glueLazyValue_right f ⟨x, hxr⟩, s.glueLazyValue_right f ⟨y, hy⟩]
        exact f.2.property.1 hxy
      · have hxo : x = o := by
          by_contra hn
          exact hy (s.right_closed hxy hxr hn)
        exact False.elim (hx (hxo ▸ s.left_root))
  · change s.glueLazyValue f s.leftRoot.val = 0
    rw [s.glueLazyValue_left]
    exact f.1.property.2

/-- Rooting at the common vertex identifies the complete lazy sample space
with the product of the two complete induced-side sample spaces. -/
noncomputable def lazyEquiv : RootedLazy G o ≃
    RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot where
  toFun := s.restrictLazy
  invFun := s.glueLazy
  left_inv f := by
    apply Subtype.ext
    funext x
    change s.glueLazyValue (s.restrictLazy f) x = f.val x
    unfold glueLazyValue
    split <;> rfl
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      exact s.glueLazyValue_left f x
    · apply Subtype.ext
      funext x
      exact s.glueLazyValue_right f x

def componentInclusion (S : Set V) : (G.induce S).ConnectedComponent → G.ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.induce S).toHom

noncomputable def componentRetraction (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S) :
    G.ConnectedComponent → (G.induce S).ConnectedComponent :=
  Quot.lift (fun x => (G.induce S).connectedComponentMk (rootRetraction o S ho x))
    (fun _ _ h => SimpleGraph.ConnectedComponent.sound (rootRetraction_reachable o S ho hclosed h))

@[simp] theorem componentRetraction_inclusion (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S)
    (c : (G.induce S).ConnectedComponent) :
    componentRetraction S ho hclosed (componentInclusion S c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x =>
    change (G.induce S).connectedComponentMk (rootRetraction o S ho x.val) = _
    rw [rootRetraction_val]

theorem componentInclusion_injective (S : Set V) (ho : o ∈ S)
    (hclosed : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → x ≠ o → y ∈ S) :
    Function.Injective (componentInclusion (G := G) S) :=
  (show Function.LeftInverse (componentRetraction S ho hclosed) (componentInclusion S) from
    componentRetraction_inclusion S ho hclosed).injective

theorem rightRetraction_left (x : s.left) :
    rootRetraction o s.right s.right_root x.val = s.rightRoot := by
  by_cases hx : x.val ∈ s.right
  · have he := s.overlap x.val x.property hx
    simp [rootRetraction, hx, he, s.right_root, rightRoot]
  · simp [rootRetraction, hx, rightRoot]

theorem componentRightRetraction_left (c : s.leftGraph.ConnectedComponent) :
    componentRetraction s.right s.right_root s.right_closed (componentInclusion s.left c) =
      s.rightGraph.connectedComponentMk s.rightRoot := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x =>
    change s.rightGraph.connectedComponentMk (rootRetraction o s.right s.right_root x.val) = _
    rw [s.rightRetraction_left]

def componentUnionMap : s.leftGraph.ConnectedComponent ⊕
    {c : s.rightGraph.ConnectedComponent // c ≠ s.rightGraph.connectedComponentMk s.rightRoot} →
      G.ConnectedComponent
  | .inl c => componentInclusion s.left c
  | .inr c => componentInclusion s.right c.val

theorem componentUnionMap_bijective : Function.Bijective s.componentUnionMap := by
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg Sum.inl (componentInclusion_injective s.left s.left_root s.left_closed he)
      | inr b =>
        have hh := congrArg (componentRetraction s.right s.right_root s.right_closed) he
        change componentRetraction s.right s.right_root s.right_closed (componentInclusion s.left a) =
          componentRetraction s.right s.right_root s.right_closed (componentInclusion s.right b.val) at hh
        rw [s.componentRightRetraction_left, componentRetraction_inclusion] at hh
        exact False.elim (b.property hh.symm)
    | inr a =>
      cases b with
      | inl b =>
        have hh := congrArg (componentRetraction s.right s.right_root s.right_closed) he
        change componentRetraction s.right s.right_root s.right_closed (componentInclusion s.right a.val) =
          componentRetraction s.right s.right_root s.right_closed (componentInclusion s.left b) at hh
        rw [s.componentRightRetraction_left, componentRetraction_inclusion] at hh
        exact False.elim (a.property hh)
      | inr b =>
        apply congrArg Sum.inr
        exact Subtype.ext (componentInclusion_injective s.right s.right_root s.right_closed he)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ x =>
      rcases s.cover x with hx | hx
      · exact ⟨.inl (s.leftGraph.connectedComponentMk ⟨x, hx⟩), rfl⟩
      · by_cases he : s.rightGraph.connectedComponentMk ⟨x, hx⟩ = s.rightGraph.connectedComponentMk s.rightRoot
        · refine ⟨.inl (s.leftGraph.connectedComponentMk s.leftRoot), ?_⟩
          exact (congrArg (componentInclusion (G := G) s.right) he).symm
        · exact ⟨.inr ⟨s.rightGraph.connectedComponentMk ⟨x, hx⟩, he⟩, rfl⟩

def vertexUnionMap : s.left ⊕ {x : s.right // x ≠ s.rightRoot} → V
  | .inl x => x.val
  | .inr x => x.val.val

theorem vertexUnionMap_bijective : Function.Bijective s.vertexUnionMap := by
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        change a.val = b.val.val at he
        have hl : b.val.val ∈ s.left := he ▸ a.property
        exact False.elim (b.property (Subtype.ext (s.overlap b.val.val hl b.val.property)))
    | inr a =>
      cases b with
      | inl b =>
        change a.val.val = b.val at he
        have hl : a.val.val ∈ s.left := he.symm ▸ b.property
        exact False.elim (a.property (Subtype.ext (s.overlap a.val.val hl a.val.property)))
      | inr b => exact congrArg Sum.inr (Subtype.ext (Subtype.ext he))
  · intro x
    rcases s.cover x with hx | hx
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · by_cases he : x = o
      · exact ⟨.inl s.leftRoot, he.symm⟩
      · exact ⟨.inr ⟨⟨x, hx⟩, fun h => he (congrArg Subtype.val h)⟩, rfl⟩

theorem card_ne_point {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  letI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x => x = a)]
  simp [Nat.card_eq_fintype_card]

theorem card_components [Finite V] :
    Nat.card G.ConnectedComponent + 1 =
      Nat.card s.leftGraph.ConnectedComponent + Nat.card s.rightGraph.ConnectedComponent := by
  have he := Nat.card_eq_of_bijective s.componentUnionMap s.componentUnionMap_bijective
  rw [Nat.card_sum, card_ne_point] at he
  letI : Nonempty s.rightGraph.ConnectedComponent := ⟨s.rightGraph.connectedComponentMk s.rightRoot⟩
  have hp : 0 < Nat.card s.rightGraph.ConnectedComponent := Nat.card_pos
  omega

theorem card_vertices [Finite V] : Nat.card V + 1 = Nat.card s.left + Nat.card s.right := by
  have he := Nat.card_eq_of_bijective s.vertexUnionMap s.vertexUnionMap_bijective
  rw [Nat.card_sum, card_ne_point] at he
  letI : Nonempty s.right := ⟨s.rightRoot⟩
  have hp : 0 < Nat.card s.right := Nat.card_pos
  omega

/-- Graphic rank is additive across a one-vertex graph union. -/
theorem graphicRank_add [Finite V] :
    graphicRank G = graphicRank s.leftGraph + graphicRank s.rightGraph := by
  have hv := s.card_vertices
  have hc := s.card_components
  have hl := graphicRank_add_components s.leftGraph
  have hr := graphicRank_add_components s.rightGraph
  have hg := graphicRank_add_components G
  omega

/-- Every spanning subgraph inherits the same separation. -/
def mono {A : SimpleGraph V} (hAG : A ≤ G) : VertexSeparation A o where
  left := s.left
  right := s.right
  left_root := s.left_root
  right_root := s.right_root
  cover := s.cover
  overlap := s.overlap
  left_closed := fun _ _ h => s.left_closed (hAG h)
  right_closed := fun _ _ h => s.right_closed (hAG h)

theorem zeroGraph_rank_add [Finite V] (f : RootedLazy G o) :
    graphicRank (zeroGraph G f.val) =
      graphicRank (zeroGraph s.leftGraph (s.restrictLazy f).1.val) +
      graphicRank (zeroGraph s.rightGraph (s.restrictLazy f).2.val) := by
  exact (s.mono (zeroGraph_le G f.val)).graphicRank_add

theorem dimension_add [Finite V] :
    Nat.card V - 1 = (Nat.card s.left - 1) + (Nat.card s.right - 1) := by
  have h := s.card_vertices
  letI : Nonempty s.left := ⟨s.leftRoot⟩
  letI : Nonempty s.right := ⟨s.rightRoot⟩
  have hl : 0 < Nat.card s.left := Nat.card_pos
  have hr : 0 < Nat.card s.right := Nat.card_pos
  omega

theorem lazy_card_mul [Finite V] (hc : G.Connected) :
    Nat.card (RootedLazy G o) =
      Nat.card (RootedLazy s.leftGraph s.leftRoot) * Nat.card (RootedLazy s.rightGraph s.rightRoot) := by
  letI := rootedLazy_finite (s.left_connected hc) s.leftRoot
  letI := rootedLazy_finite (s.right_connected hc) s.rightRoot
  rw [Nat.card_congr s.lazyEquiv, Nat.card_prod]

theorem lazyRankTotal_add [Fintype V] (hc : G.Connected) :
    lazyRankTotal G hc o =
      lazyRankTotal s.leftGraph (s.left_connected hc) s.leftRoot *
        Nat.card (RootedLazy s.rightGraph s.rightRoot) +
      Nat.card (RootedLazy s.leftGraph s.leftRoot) *
        lazyRankTotal s.rightGraph (s.right_connected hc) s.rightRoot := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_finite (s.left_connected hc) s.leftRoot
  letI := rootedLazy_finite (s.right_connected hc) s.rightRoot
  letI := Fintype.ofFinite (RootedLazy G o)
  letI := Fintype.ofFinite (RootedLazy s.leftGraph s.leftRoot)
  letI := Fintype.ofFinite (RootedLazy s.rightGraph s.rightRoot)
  have he : (∑ f : RootedLazy G o, graphicRank (zeroGraph G f.val)) =
      ∑ p : RootedLazy s.leftGraph s.leftRoot × RootedLazy s.rightGraph s.rightRoot,
        (graphicRank (zeroGraph s.leftGraph p.1.val) + graphicRank (zeroGraph s.rightGraph p.2.val)) := by
    apply Fintype.sum_equiv s.lazyEquiv
    exact s.zeroGraph_rank_add
  unfold lazyRankTotal
  rw [he]
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, Nat.card_eq_fintype_card]
  ring

/-- The actual uniform expected graphic rank is additive over the two sides. -/
theorem lazyRankExpectation_add [Fintype V] (hc : G.Connected) :
    lazyRankExpectation G hc o =
      lazyRankExpectation s.leftGraph (s.left_connected hc) s.leftRoot +
        lazyRankExpectation s.rightGraph (s.right_connected hc) s.rightRoot := by
  letI := rootedLazy_finite (s.left_connected hc) s.leftRoot
  letI := rootedLazy_finite (s.right_connected hc) s.rightRoot
  letI := rootedLazy_nonempty s.leftGraph s.leftRoot
  letI := rootedLazy_nonempty s.rightGraph s.rightRoot
  have hl : (Nat.card (RootedLazy s.leftGraph s.leftRoot) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hr : (Nat.card (RootedLazy s.rightGraph s.rightRoot) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold lazyRankExpectation
  rw [s.lazyRankTotal_add hc, s.lazy_card_mul hc]
  push_cast
  field_simp <;> ring

/-- This is the two-block form of equation (5.9), including the dimension correction. -/
theorem lazyRankSurplus_add [Fintype V] (hc : G.Connected) :
    lazyRankSurplus G hc o =
      lazyRankSurplus s.leftGraph (s.left_connected hc) s.leftRoot +
        lazyRankSurplus s.rightGraph (s.right_connected hc) s.rightRoot := by
  unfold lazyRankSurplus
  rw [s.lazyRankExpectation_add hc, s.dimension_add, Nat.cast_add]
  ring

theorem edge_same_side {u v : V} (huv : G.Adj u v) :
    (u ∈ s.left ∧ v ∈ s.left) ∨ (u ∈ s.right ∧ v ∈ s.right) := by
  by_cases hu : u ∈ s.left
  · by_cases hv : v ∈ s.left
    · exact Or.inl ⟨hu, hv⟩
    · have huo : u = o := by
        by_contra hn
        exact hv (s.left_closed huv hu hn)
      exact Or.inr ⟨huo ▸ s.right_root, (s.cover v).resolve_left hv⟩
  · have hur := (s.cover u).resolve_left hu
    have hno : u ≠ o := fun he => hu (he ▸ s.left_root)
    exact Or.inr ⟨hur, s.right_closed huv hur hno⟩

def dartUnionMap : s.leftGraph.Dart ⊕ s.rightGraph.Dart → G.Dart
  | .inl e => ⟨(e.fst.val, e.snd.val), e.adj⟩
  | .inr e => ⟨(e.fst.val, e.snd.val), e.adj⟩

theorem dartUnionMap_bijective : Function.Bijective s.dartUnionMap := by
  constructor
  · intro a b he
    have hfst := congrArg (fun e : G.Dart => e.fst) he
    have hsnd := congrArg (fun e : G.Dart => e.snd) he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply SimpleGraph.Dart.ext
        exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
      | inr b =>
        change a.fst.val = b.fst.val at hfst
        change a.snd.val = b.snd.val at hsnd
        have hu := s.overlap a.fst.val a.fst.property (hfst.symm ▸ b.fst.property)
        have hv := s.overlap a.snd.val a.snd.property (hsnd.symm ▸ b.snd.property)
        exact False.elim (a.adj.ne (Subtype.ext (hu.trans hv.symm)))
    | inr a =>
      cases b with
      | inl b =>
        change a.fst.val = b.fst.val at hfst
        change a.snd.val = b.snd.val at hsnd
        have hu := s.overlap a.fst.val (hfst.symm ▸ b.fst.property) a.fst.property
        have hv := s.overlap a.snd.val (hsnd.symm ▸ b.snd.property) a.snd.property
        exact False.elim (a.adj.ne (Subtype.ext (hu.trans hv.symm)))
      | inr b =>
        apply congrArg Sum.inr
        apply SimpleGraph.Dart.ext
        exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
  · intro e
    rcases s.edge_same_side e.adj with he | he
    · exact ⟨.inl ⟨(⟨e.fst, he.1⟩, ⟨e.snd, he.2⟩), e.adj⟩, rfl⟩
    · exact ⟨.inr ⟨(⟨e.fst, he.1⟩, ⟨e.snd, he.2⟩), e.adj⟩, rfl⟩

theorem card_edges [Fintype V] :
    Nat.card G.edgeSet = Nat.card s.leftGraph.edgeSet + Nat.card s.rightGraph.edgeSet := by
  have he := Nat.card_eq_of_bijective s.dartUnionMap s.dartUnionMap_bijective
  rw [Nat.card_sum] at he
  simp only [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_twice_card_edges,
    SimpleGraph.edgeFinset_card] at he ⊢
  omega

/-- A cycle cannot be assembled from two acyclic graphs glued at one vertex. -/
theorem acyclic_of_sides [Fintype V] (hc : G.Connected)
    (hl : s.leftGraph.IsAcyclic) (hr : s.rightGraph.IsAcyclic) : G.IsAcyclic := by
  have htl : s.leftGraph.IsTree := ⟨s.left_connected hc, hl⟩
  have htr : s.rightGraph.IsTree := ⟨s.right_connected hc, hr⟩
  have hlc := (SimpleGraph.isTree_iff_connected_and_card.mp htl).2
  have hrc := (SimpleGraph.isTree_iff_connected_and_card.mp htr).2
  have he := s.card_edges
  have hv := s.card_vertices
  exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, by omega⟩).2

theorem not_acyclic_side [Fintype V] (hc : G.Connected) (hcycle : ¬ G.IsAcyclic) :
    ¬ s.leftGraph.IsAcyclic ∨ ¬ s.rightGraph.IsAcyclic := by
  by_contra hh
  apply hcycle
  have hl : s.leftGraph.IsAcyclic := by tauto
  have hr : s.rightGraph.IsAcyclic := by tauto
  exact s.acyclic_of_sides hc hl hr

end VertexSeparation

@[simp] theorem zeroGraph_reroot (G : SimpleGraph V) (f : V → ℤ) (o : V) :
    zeroGraph G (reroot f o) = zeroGraph G f := by
  ext u v
  simp [reroot]

theorem lazyRankTotal_reroot [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (o o' : V) :
    lazyRankTotal G hc o = lazyRankTotal G hc o' := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_finite hc o'
  letI := Fintype.ofFinite (RootedLazy G o)
  letI := Fintype.ofFinite (RootedLazy G o')
  unfold lazyRankTotal
  apply Fintype.sum_equiv (rerootLazyEquiv G o o')
  intro f
  change graphicRank (zeroGraph G f.val) = graphicRank (zeroGraph G (reroot f.val o'))
  rw [zeroGraph_reroot]

theorem lazyRankSurplus_reroot [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (o o' : V) :
    lazyRankSurplus G hc o = lazyRankSurplus G hc o' := by
  unfold lazyRankSurplus lazyRankExpectation
  rw [lazyRankTotal_reroot G hc o o', Nat.card_congr (rerootLazyEquiv G o o')]

end GIRW
