import GIRW.CycleRankSurplus
import GIRW.ZeroConditioning
import GIRW.PathEnvelope

namespace GIRW

open scoped Classical BigOperators
variable {V : Type} {G : SimpleGraph V}

theorem halfHeight_reroot (c : V → Bool) (b : Bool) (o : ColorClass c b)
    (r : V) (f : V → ℤ) :
    halfHeight c b o (reroot f r) = halfHeight c b o f := by
  funext v
  simp [halfHeight, reroot]

theorem decimation_marginal_sum_root [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (r : V)
    [Fintype (RootedStandard G r)] [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (F : RootedLazy (commonNeighbourGraph G c false) b₀ → ℝ) :
    (∑ f : RootedStandard G r, F (decimateStandard c false b₀ r f)) =
      ∑ g : RootedLazy (commonNeighbourGraph G c false) b₀,
        (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g.val * F g := by
  trans ∑ f : RootedStandard G b₀.val, F (decimateStandard c false b₀ b₀.val f)
  · apply Fintype.sum_equiv (rerootStandardEquiv G r b₀.val)
    intro f
    congr 1
    apply Subtype.ext
    exact (halfHeight_reroot c false b₀ b₀.val f.val).symm
  · exact decimation_marginal_sum c hc hg b₀ F

noncomputable def marginalZeroWeight [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (A : SimpleGraph (ColorClass c false)) : ℝ :=
  2 ^ (Finset.univ.filter (fun w : ColorClass c true =>
    ∀ u v : ColorClass c false, G.Adj u.val w.val → G.Adj v.val w.val →
      u = v ∨ A.Adj u v)).card

theorem marginalZeroWeight_eq [Fintype V] (c : V → Bool)
    (g : ColorClass c false → ℤ) :
    marginalZeroWeight G c (zeroGraph (commonNeighbourGraph G c false) g) =
      (2 : ℝ) ^ constantNeighbourhoodCount (G := G) c g := by
  unfold marginalZeroWeight constantNeighbourhoodCount
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u v hu hv
    rcases h u v hu hv with rfl | hzero
    · rfl
    · exact hzero.2
  · intro h u v hu hv
    by_cases he : u = v
    · exact Or.inl he
    · exact Or.inr ⟨⟨he, w.val, hu, hv⟩, h u v hu hv⟩

theorem finiteFiberMean_zeroGraph [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (o : V)
    [Fintype (RootedLazy G o)] (f : RootedLazy G o) :
    finiteFiberMean (fun g : RootedLazy G o => zeroGraph G g.val)
      (fun g => (heightRange o g.val : ℝ)) (zeroGraph G f.val) =
      zeroQuotientExpectation G hc o f := by
  letI := Fintype.ofFinite (ZeroFiber G o f)
  rw [← zeroFiberExpectation_eq_quotient G hc o f]
  unfold finiteFiberMean zeroFiberExpectation
  congr 1
  · convert (Fintype.sum_equiv (Equiv.refl (ZeroFiber G o f))
      (fun g => (heightRange o g.val.val : ℝ))
      (fun g => (heightRange o g.val.val : ℝ)) (fun _ => rfl)) using 1 <;>
      congr <;> exact Subsingleton.elim _ _
  · exact congrArg Nat.cast (Fintype.card_congr (Equiv.refl (ZeroFiber G o f)))

theorem decimation_conditional_mean [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false)
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)] :
    (∑ g, decimationMass G c b₀ g * (heightRange b₀ g.val : ℝ)) =
      ∑ g, decimationMass G c b₀ g * zeroQuotientExpectation
        (commonNeighbourGraph G c false) (commonNeighbour_connected c hc hg false b₀) b₀ g := by
  have he (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
      decimationMass G c b₀ g =
        marginalZeroWeight G c (zeroGraph (commonNeighbourGraph G c false) g.val) /
          (Nat.card (RootedStandard G b₀.val) : ℝ) := by
    rw [marginalZeroWeight_eq]
    rfl
  simp_rw [he]
  rw [weighted_sum_finiteFiberMean
    (fun g : RootedLazy (commonNeighbourGraph G c false) b₀ =>
      zeroGraph (commonNeighbourGraph G c false) g.val)
    (fun g => (heightRange b₀ g.val : ℝ))
    (fun A => marginalZeroWeight G c A / (Nat.card (RootedStandard G b₀.val) : ℝ))]
  apply Finset.sum_congr rfl
  intro g _
  rw [finiteFiberMean_zeroGraph _ (commonNeighbour_connected c hc hg false b₀)]

theorem decimation_mean_eq [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (r : V)
    [Fintype (RootedStandard G r)] [Fintype (RootedStandard G b₀.val)]
    [Fintype (RootedLazy (commonNeighbourGraph G c false) b₀)]
    (F : RootedLazy (commonNeighbourGraph G c false) b₀ → ℝ) :
    (∑ f : RootedStandard G r, F (decimateStandard c false b₀ r f)) /
      (Nat.card (RootedStandard G r) : ℝ) =
      ∑ g, decimationMass G c b₀ g * F g := by
  rw [decimation_marginal_sum_root c hc hg b₀ r F,
    Nat.card_congr (rerootStandardEquiv G r b₀.val), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  unfold decimationMass
  ring

def colorClassSumEquiv (c : V → Bool) : V ≃ ColorClass c false ⊕ ColorClass c true where
  toFun v := if h : c v = false then Sum.inl ⟨v, h⟩ else
    Sum.inr ⟨v, by cases hv : c v <;> simp_all⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp; split <;> rfl
  right_inv v := by
    cases v with
    | inl v =>
      dsimp only [Sum.elim]
      rw [dif_pos v.property]
      rfl
    | inr v =>
      dsimp only [Sum.elim]
      rw [dif_neg (by simp [v.property])]
      rfl

theorem colorClass_card_sum [Fintype V] (c : V → Bool) :
    Nat.card (ColorClass c false) + Nat.card (ColorClass c true) = Nat.card V := by
  rw [Nat.card_congr (colorClassSumEquiv c)]
  simp [Nat.card_eq_fintype_card]

def flippedColor (c : V → Bool) : V → Bool := fun v => !(c v)

theorem flippedColor_proper (c : V → Bool) (hc : ProperTwoColor G c) :
    ProperTwoColor G (flippedColor c) := by
  intro u v huv he
  apply hc huv
  simpa [flippedColor] using he

def flippedColorEquiv (c : V → Bool) : ColorClass c true ≃ ColorClass (flippedColor c) false where
  toFun v := ⟨v.val, by simp [flippedColor, v.property]⟩
  invFun v := ⟨v.val, by simpa [flippedColor] using v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfHeight_flipped_range [Fintype V] (c : V → Bool)
    (w₀ : ColorClass c true) (f : V → ℤ) :
    heightRange w₀ (halfHeight c true w₀ f) =
      heightRange (flippedColorEquiv c w₀)
        (halfHeight (flippedColor c) false (flippedColorEquiv c w₀) f) :=
  heightRange_comp_surjective (flippedColorEquiv c) (flippedColorEquiv c).surjective w₀
    (halfHeight (flippedColor c) false (flippedColorEquiv c w₀) f)

noncomputable def decimationRangeMean [Fintype V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) : ℝ := by
  letI := rootedLazy_finite (commonNeighbour_connected c hc hg false o) o
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) o)
  exact ∑ g, decimationMass G c o g * (heightRange o g.val : ℝ)

noncomputable def decimationComponentPathMean [Fintype V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false) : ℝ := by
  letI := rootedLazy_finite (commonNeighbour_connected c hc hg false o) o
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) o)
  exact ∑ g, decimationMass G c o g *
    PathEnvelope.b (Nat.card (zeroGraph (commonNeighbourGraph G c false) g.val).ConnectedComponent - 1)

theorem decimationRangeMean_le_components [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false)
    (hq : ∀ g : RootedLazy (commonNeighbourGraph G c false) o,
      zeroQuotientExpectation (commonNeighbourGraph G c false)
        (commonNeighbour_connected c hc hg false o) o g ≤
        PathEnvelope.b (Nat.card
          (zeroGraph (commonNeighbourGraph G c false) g.val).ConnectedComponent - 1)) :
    decimationRangeMean G c hc hg o ≤ decimationComponentPathMean G c hc hg o := by
  unfold decimationRangeMean decimationComponentPathMean
  rw [decimation_conditional_mean c hc hg]
  exact Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hq g)
    (decimationMass_nonneg c o g))

theorem standardExpectation_decimation [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (w₀ : ColorClass c true) (r : V) :
    standardExpectation G hg r = 1 + decimationRangeMean G c hc hg b₀ +
      decimationRangeMean G (flippedColor c) (flippedColor_proper c hc) hg
        (flippedColorEquiv c w₀) := by
  letI := rootedStandard_finite hg r
  letI := Fintype.ofFinite (RootedStandard G r)
  letI := rootedStandard_finite hg b₀.val
  letI := Fintype.ofFinite (RootedStandard G b₀.val)
  letI := rootedStandard_finite hg w₀.val
  letI := Fintype.ofFinite (RootedStandard G w₀.val)
  letI := rootedLazy_finite (commonNeighbour_connected c hc hg false b₀) b₀
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c false) b₀)
  let c' := flippedColor c
  let o' := flippedColorEquiv c w₀
  letI := rootedStandard_finite hg o'.val
  letI := Fintype.ofFinite (RootedStandard G o'.val)
  letI := rootedLazy_finite (commonNeighbour_connected c' (flippedColor_proper c hc) hg false o') o'
  letI := Fintype.ofFinite (RootedLazy (commonNeighbourGraph G c' false) o')
  have hb := decimation_mean_eq c hc hg b₀ r
    (fun g => (heightRange b₀ g.val : ℝ))
  have hw := decimation_mean_eq c' (flippedColor_proper c hc) hg o' r
    (fun g => (heightRange o' g.val : ℝ))
  simp only [decimateStandard] at hb hw
  have hsum : (∑ f : RootedStandard G r, (heightRange r f.val : ℝ)) =
      (Nat.card (RootedStandard G r) : ℝ) +
        (∑ f : RootedStandard G r, (heightRange b₀ (halfHeight c false b₀ f.val) : ℝ)) +
        (∑ f : RootedStandard G r, (heightRange o' (halfHeight c' false o' f.val) : ℝ)) := by
    calc
      _ = ∑ f : RootedStandard G r,
          (1 + (heightRange b₀ (halfHeight c false b₀ f.val) : ℝ) +
            (heightRange o' (halfHeight c' false o' f.val) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro f _
        have h := decimation_range_identity c hc hg b₀ w₀ r f.property.1
        rw [halfHeight_flipped_range] at h
        exact_mod_cast h
      _ = _ := by simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]
  letI := rootedStandard_nonempty ⟨c, hc⟩ r
  have hn : (Nat.card (RootedStandard G r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := RootedStandard G r)).ne'
  unfold standardExpectation
  rw [← Nat.card_eq_fintype_card, hsum, add_div, add_div, div_self hn]
  change 1 + _ + _ = _
  rw [hb, hw]
  rfl

end GIRW
