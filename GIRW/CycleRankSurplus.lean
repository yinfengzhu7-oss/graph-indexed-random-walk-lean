import GIRW.CycleBoundary
import GIRW.DecimationMarginal
import GIRW.GraphicRank
import GIRW.StandardContraction

open scoped BigOperators
namespace GIRW

variable {V : Type} {G : SimpleGraph V}

theorem commonNeighbour_bipartite_neighbour_pair (c : V → Bool)
    (d : ColorClass c false → Bool) (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (w : ColorClass c true) {a b : ColorClass c false} (hab : a ≠ b)
    (ha : G.Adj a.val w.val) (hb : G.Adj b.val w.val)
    {z : ColorClass c false} (hz : G.Adj z.val w.val) : z = a ∨ z = b := by
  by_contra hn
  have hza : z ≠ a := fun h => hn (Or.inl h)
  have hzb : z ≠ b := fun h => hn (Or.inr h)
  have hdab := hd ⟨hab, w.val, ha, hb⟩
  have hdza := hd ⟨hza, w.val, hz, ha⟩
  have hdzb := hd ⟨hzb, w.val, hz, hb⟩
  cases hda : d a <;> cases hdb : d b <;> cases hdz : d z <;> simp_all

def WhiteOverEdge (c : V → Bool) (e : (commonNeighbourGraph G c false).edgeSet)
    (w : ColorClass c true) : Prop :=
  G.Adj (boundaryEdgeSource e).val w.val ∧ G.Adj (boundaryEdgeTarget e).val w.val

theorem boundaryEdge_pair {W : Type} {S : SimpleGraph W} (e : S.edgeSet) :
    s(boundaryEdgeSource e, boundaryEdgeTarget e) = e.val := by
  exact e.val.out_eq

theorem whiteOverEdge_unique (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    {e f : (commonNeighbourGraph G c false).edgeSet} {w : ColorClass c true}
    (he : WhiteOverEdge (G := G) c e w) (hf : WhiteOverEdge (G := G) c f w) : e = f := by
  have hene := (boundaryEdge_adj (commonNeighbourGraph G c false) e).1
  have hfne := (boundaryEdge_adj (commonNeighbourGraph G c false) f).1
  have hs := commonNeighbour_bipartite_neighbour_pair c d hd w hene he.1 he.2 hf.1
  have ht := commonNeighbour_bipartite_neighbour_pair c d hd w hene he.1 he.2 hf.2
  apply Subtype.ext
  rw [← boundaryEdge_pair e, ← boundaryEdge_pair f]
  apply Sym2.eq_iff.mpr
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact False.elim (hfne (hs.trans ht.symm))
  · exact Or.inl ⟨hs.symm, ht.symm⟩
  · exact Or.inr ⟨ht.symm, hs.symm⟩
  · exact False.elim (hfne (hs.trans ht.symm))

noncomputable def whiteAssignedEdge (G : SimpleGraph V) (c : V → Bool)
    (w : ColorClass c true) : Option (commonNeighbourGraph G c false).edgeSet := by
  classical
  exact if h : ∃ e, WhiteOverEdge (G := G) c e w then some h.choose else none

theorem whiteAssignedEdge_some_iff (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (e : (commonNeighbourGraph G c false).edgeSet) (w : ColorClass c true) :
    whiteAssignedEdge G c w = some e ↔ WhiteOverEdge (G := G) c e w := by
  classical
  unfold whiteAssignedEdge
  split_ifs with h
  · constructor
    · intro he
      have heq := Option.some.inj he
      exact heq ▸ h.choose_spec
    · intro he
      exact congrArg some (whiteOverEdge_unique c d hd h.choose_spec he)
  · constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h ⟨e, he⟩)

theorem whiteAssignedEdge_none_constant (c : V → Bool) (g : ColorClass c false → ℤ)
    (w : ColorClass c true) (hw : whiteAssignedEdge G c w = none) :
    NeighbourConstant (G := G) c g w := by
  classical
  have hn : ¬ ∃ e, WhiteOverEdge (G := G) c e w := by
    intro he
    simp [whiteAssignedEdge, he] at hw
  intro a b ha hb
  by_cases hab : a = b
  · exact congrArg g hab
  · exfalso
    let e : (commonNeighbourGraph G c false).edgeSet :=
      ⟨s(a, b), ⟨hab, w.val, ha, hb⟩⟩
    have he : WhiteOverEdge (G := G) c e w := by
      have hp : s(boundaryEdgeSource e, boundaryEdgeTarget e) = s(a, b) := boundaryEdge_pair e
      rcases Sym2.eq_iff.mp hp with hp | hp
      · exact ⟨hp.1 ▸ ha, hp.2 ▸ hb⟩
      · exact ⟨hp.1 ▸ hb, hp.2 ▸ ha⟩
    exact hn ⟨e, he⟩

theorem whiteAssignedEdge_constant_iff (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (g : ColorClass c false → ℤ) (w : ColorClass c true)
    (e : (commonNeighbourGraph G c false).edgeSet) (hw : whiteAssignedEdge G c w = some e) :
    NeighbourConstant (G := G) c g w ↔ g (boundaryEdgeSource e) = g (boundaryEdgeTarget e) := by
  have he := (whiteAssignedEdge_some_iff c d hd e w).mp hw
  constructor
  · intro h
    exact h _ _ he.1 he.2
  · intro h a b ha hb
    have hab := (boundaryEdge_adj (commonNeighbourGraph G c false) e).1
    have ha' := commonNeighbour_bipartite_neighbour_pair c d hd w hab he.1 he.2 ha
    have hb' := commonNeighbour_bipartite_neighbour_pair c d hd w hab he.1 he.2 hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all

noncomputable def whiteEdgeMultiplicity [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (q : Option (commonNeighbourGraph G c false).edgeSet) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : ColorClass c true => whiteAssignedEdge G c w = q)).card

noncomputable def marginalEdgeLam [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (e : (commonNeighbourGraph G c false).edgeSet) : ℝ :=
  2 ^ whiteEdgeMultiplicity G c (some e)

noncomputable def marginalLeafFactor [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  2 ^ whiteEdgeMultiplicity G c none

noncomputable def whiteAssignedFactor (c : V → Bool) (g : ColorClass c false → ℤ) :
    Option (commonNeighbourGraph G c false).edgeSet → ℝ
  | none => 2
  | some e => nearestWeight (1 : ℤ) 2 (g (boundaryEdgeSource e) - g (boundaryEdgeTarget e))

theorem nearestWeight_eq_if_zero (lam : ℝ) {z : ℤ} (hz : |z| ≤ 1) :
    nearestWeight (1 : ℤ) lam z = if z = 0 then lam else 1 := by
  classical
  have h : z = 0 ∨ z = 1 ∨ z = -1 := by have h := abs_le.mp hz; omega
  rcases h with rfl | rfl | rfl <;> simp [nearestWeight]

theorem nearestWeight_pow (lam : ℝ) (n : ℕ) {z : ℤ} (hz : |z| ≤ 1) :
    (nearestWeight (1 : ℤ) lam z) ^ n = nearestWeight (1 : ℤ) (lam ^ n) z := by
  rw [nearestWeight_eq_if_zero _ hz, nearestWeight_eq_if_zero _ hz]
  split_ifs <;> simp

theorem whiteAssignedFactor_eq (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (g : ColorClass c false → ℤ) (hg : IsLazy (commonNeighbourGraph G c false) g)
    (w : ColorClass c true) :
    whiteAssignedFactor c g (whiteAssignedEdge G c w) =
      (whiteChoiceCount (G := G) c g w : ℝ) := by
  classical
  unfold whiteChoiceCount
  push_cast
  cases he : whiteAssignedEdge G c w with
  | none =>
    simp [whiteAssignedFactor, whiteAssignedEdge_none_constant c g w he]
  | some e =>
    rw [whiteAssignedEdge_constant_iff c d hd g w e he]
    simp only [whiteAssignedFactor]
    rw [nearestWeight_eq_if_zero _ (hg (boundaryEdge_adj _ e))]
    simp only [sub_eq_zero]
    split_ifs <;> norm_num

/-- The actual marginal weight 2^t factors into a constant leaf contribution
and nearest-neighbour interactions on the auxiliary graph's genuine edges. -/
theorem marginal_weight_edge_factorization [Fintype V]
    (c : V → Bool) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (g : ColorClass c false → ℤ) (hg : IsLazy (commonNeighbourGraph G c false) g) :
    (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g =
      letI := Fintype.ofFinite (commonNeighbourGraph G c false).edgeSet
      marginalLeafFactor G c * ∏ e : (commonNeighbourGraph G c false).edgeSet,
        nearestWeight (1 : ℤ) (marginalEdgeLam G c e)
          (g (boundaryEdgeSource e) - g (boundaryEdgeTarget e)) := by
  classical
  letI := Fintype.ofFinite (commonNeighbourGraph G c false).edgeSet
  have hp : (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g =
      ∏ w : ColorClass c true, whiteAssignedFactor c g (whiteAssignedEdge G c w) := by
    simp_rw [whiteAssignedFactor_eq c d hd g hg]
    simp [whiteChoiceCount, constantNeighbourhoodCount, Finset.prod_ite]
  rw [hp]
  calc
    _ = ∏ q : Option (commonNeighbourGraph G c false).edgeSet,
        whiteAssignedFactor c g q ^ whiteEdgeMultiplicity G c q := by
      simpa only [Finset.prod_const, whiteEdgeMultiplicity] using
        (Finset.prod_fiberwise' Finset.univ (whiteAssignedEdge G c) (whiteAssignedFactor c g)).symm
    _ = _ := by
      rw [Fintype.prod_option]
      congr 1
      apply Finset.prod_congr rfl
      intro e _
      exact nearestWeight_pow 2 _ (hg (boundaryEdge_adj _ e))

theorem marginalEdgeLam_ge_two [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (d : ColorClass c false → Bool)
    (hd : ProperTwoColor (commonNeighbourGraph G c false) d)
    (e : (commonNeighbourGraph G c false).edgeSet) : 2 ≤ marginalEdgeLam G c e := by
  classical
  obtain ⟨hne, w, hs, ht⟩ := boundaryEdge_adj (commonNeighbourGraph G c false) e
  have hw : c w = true := by
    have hh := hc hs
    have hb := (boundaryEdgeSource e).property
    cases he : c w <;> simp_all
  let w' : ColorClass c true := ⟨w, hw⟩
  have hassign : whiteAssignedEdge G c w' = some e :=
    (whiteAssignedEdge_some_iff c d hd e w').mpr ⟨hs, ht⟩
  have hm : 0 < whiteEdgeMultiplicity G c (some e) := by
    apply Finset.card_pos.mpr
    exact ⟨w', by simp [hassign]⟩
  unfold marginalEdgeLam
  have hp : (2 : ℝ) ^ 1 ≤ 2 ^ whiteEdgeMultiplicity G c (some e) :=
    pow_le_pow_right₀ (by norm_num) hm
  simpa using hp

def decimationActualFiberEquiv (c : V → Bool) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
    {f : RootedStandard G b₀.val // decimateStandard c false b₀ b₀.val f = g} ≃
      DecimationFiber G c b₀ g where
  toFun f := ⟨f.val, congrArg Subtype.val f.property⟩
  invFun f := ⟨f.val, Subtype.ext f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact pushforward identity from the uniform original standard model to
the auxiliary lazy model with its actual 2^t weights. -/
theorem decimation_marginal_sum [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (F : RootedLazy (commonNeighbourGraph G c false) b₀ → ℝ) :
    (∑ f : RootedStandard G b₀.val, F (decimateStandard c false b₀ b₀.val f)) =
      ∑ g : RootedLazy (commonNeighbourGraph G c false) b₀,
        (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g.val * F g := by
  classical
  rw [← Fintype.sum_fiberwise (decimateStandard c false b₀ b₀.val)
    (fun f => F (decimateStandard c false b₀ b₀.val f))]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = ∑ _ : {f : RootedStandard G b₀.val // decimateStandard c false b₀ b₀.val f = g}, F g := by
      apply Finset.sum_congr rfl
      intro f _
      rw [f.property]
    _ = (Nat.card {f : RootedStandard G b₀.val //
        decimateStandard c false b₀ b₀.val f = g} : ℝ) * F g := by
      simp [Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Nat.card_congr (decimationActualFiberEquiv c b₀ g), decimationFiber_card c hc hg]
      norm_cast

noncomputable def decimationMass [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (b₀ : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) b₀) : ℝ :=
  (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g.val /
    (Nat.card (RootedStandard G b₀.val) : ℝ)

theorem decimationMass_nonneg [Fintype V] (c : V → Bool) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀) : 0 ≤ decimationMass G c b₀ g := by
  unfold decimationMass
  positivity

theorem decimationMass_sum_one [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)] :
    (∑ g, decimationMass G c b₀ g) = 1 := by
  haveI := rootedStandard_nonempty ⟨c, hc⟩ b₀.val
  have hp : (Nat.card (RootedStandard G b₀.val) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := RootedStandard G b₀.val)).ne'
  have hs := decimation_marginal_sum c hc hg b₀ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at hs
  simp only [decimationMass, div_eq_mul_inv, ← Finset.sum_mul, ← hs, mul_inv_cancel₀ hp]

end GIRW
