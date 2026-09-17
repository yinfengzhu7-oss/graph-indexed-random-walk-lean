import GIRW.Decimation
import Mathlib.Data.Set.Card

namespace GIRW

def CompatibleHeights {I : Type*} (h : I → ℤ) := {z : ℤ // ∀ i, |2 * h i - z| = 1}

theorem compatibleHeights_finite {I : Type*} (h : I → ℤ) (o : I) :
    Finite (CompatibleHeights h) := by
  change {z : ℤ | ∀ i, |2 * h i - z| = 1}.Finite
  apply (Set.finite_Icc (2 * h o - 1) (2 * h o + 1)).subset
  intro z hz
  have he := abs_le.mp (hz o).le
  constructor <;> omega

theorem compatibleHeights_set {I : Type*} (h : I → ℤ) {lo hi : ℤ}
    (he : Extrema h lo hi) (hwidth : hi - lo ≤ 1) :
    {z : ℤ | ∀ i, |2 * h i - z| = 1} =
      if lo = hi then {2 * lo - 1, 2 * lo + 1} else {2 * lo + 1} := by
  obtain ⟨iLo, hiLo⟩ := he.attains_lower
  obtain ⟨iHi, hiHi⟩ := he.attains_upper
  have hlohi : lo ≤ hi := by have hh := he.upper iLo; omega
  ext z
  by_cases heq : lo = hi
  · simp only [heq, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hh := hz iHi
      rcases le_total (2 * hi) z with h | h
      · rw [abs_of_nonpos (by omega)] at hh
        omega
      · rw [abs_of_nonneg (by omega)] at hh
        omega
    · intro hz i
      have hh : h i = hi := by have hl := he.lower i; have hu := he.upper i; omega
      rcases hz with rfl | rfl <;> simp [hh]
  · simp only [heq, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hhi : hi = lo + 1 := by omega
    constructor
    · intro hz
      have hl := abs_le.mp (hz iLo).le
      have hu := abs_le.mp (hz iHi).le
      omega
    · rintro rfl i
      have hh : h i = lo ∨ h i = lo + 1 := by
        have hl := he.lower i
        have hu := he.upper i
        omega
      rcases hh with hh | hh
      · simp [hh]
      · rw [hh]
        have hval : 2 * (lo + 1) - (2 * lo + 1) = 1 := by omega
        rw [hval, abs_one]

theorem compatibleHeights_card {I : Type*} [Fintype I] (o : I) (h : I → ℤ)
    (hclose : ∀ i j, |h i - h j| ≤ 1) :
    Nat.card (CompatibleHeights h) = if ∀ i j, h i = h j then 2 else 1 := by
  classical
  obtain ⟨lo, hi, he⟩ := exists_extrema o h
  obtain ⟨iLo, hiLo⟩ := he.attains_lower
  obtain ⟨iHi, hiHi⟩ := he.attains_upper
  have hwidth : hi - lo ≤ 1 := by
    have hh := (abs_le.mp (hclose iHi iLo)).2
    omega
  have hconst : (∀ i j, h i = h j) ↔ lo = hi := by
    constructor
    · intro hc
      have h := hc iLo iHi
      omega
    · intro heq i j
      have hi₁ := he.lower i
      have hi₂ := he.upper i
      have hj₁ := he.lower j
      have hj₂ := he.upper j
      omega
  change ({z : ℤ | ∀ i, |2 * h i - z| = 1} : Set ℤ).ncard = _
  rw [compatibleHeights_set h he hwidth]
  simp only [hconst]
  by_cases heq : lo = hi
  · simp only [heq, ↓reduceIte]
    exact Set.ncard_pair (by omega)
  · simp [heq]

variable {V : Type*} {G : SimpleGraph V}

def WhiteChoices (c : V → Bool) (g : ColorClass c false → ℤ)
    (w : ColorClass c true) :=
  {z : ℤ // ∀ b : ColorClass c false, G.Adj b.val w.val → |2 * g b - z| = 1}

def NeighbourConstant (c : V → Bool) (g : ColorClass c false → ℤ)
    (w : ColorClass c true) : Prop :=
  ∀ b₁ b₂ : ColorClass c false,
    G.Adj b₁.val w.val → G.Adj b₂.val w.val → g b₁ = g b₂

noncomputable def whiteChoiceCount (c : V → Bool) (g : ColorClass c false → ℤ)
    (w : ColorClass c true) : ℕ := by
  classical
  exact if NeighbourConstant (G := G) c g w then 2 else 1

def whiteChoicesEquiv (c : V → Bool) (g : ColorClass c false → ℤ)
    (w : ColorClass c true) :
    WhiteChoices (G := G) c g w ≃
      CompatibleHeights (fun b : {b : ColorClass c false // G.Adj b.val w.val} => g b.val) where
  toFun z := ⟨z.val, fun b => z.property b.val b.property⟩
  invFun z := ⟨z.val, fun b hb => z.property ⟨b, hb⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem whiteChoices_card [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (g : ColorClass c false → ℤ) (hl : IsLazy (commonNeighbourGraph G c false) g)
    (w : ColorClass c true) :
    Nat.card (WhiteChoices (G := G) c g w) = whiteChoiceCount (G := G) c g w := by
  classical
  obtain ⟨b, hb⟩ := colorClass_neighbour c hc hg true w
  let o : {b : ColorClass c false // G.Adj b.val w.val} := ⟨b, hb.symm⟩
  rw [Nat.card_congr (whiteChoicesEquiv c g w)]
  have hclose (i j : {b : ColorClass c false // G.Adj b.val w.val}) :
      |g i.val - g j.val| ≤ 1 := by
    by_cases heq : i.val = j.val
    · simp [heq]
    · exact hl ⟨heq, w.val, i.property, j.property⟩
  rw [compatibleHeights_card o _ hclose]
  unfold whiteChoiceCount
  congr 1
  simp only [NeighbourConstant, Subtype.forall]
  apply propext
  constructor
  · intro h a b hab hbc
    exact h a hab b hbc
  · intro h a hab b hbc
    exact h a b hab hbc

def extendClassHeights (c : V → Bool) (g : ColorClass c false → ℤ)
    (a : ∀ w : ColorClass c true, WhiteChoices (G := G) c g w) (v : V) : ℤ :=
  if hv : c v = false then 2 * g ⟨v, hv⟩ else
    (a ⟨v, by cases h : c v <;> simp_all⟩).val

@[simp] theorem extendClassHeights_black (c : V → Bool) (g : ColorClass c false → ℤ)
    (a : ∀ w : ColorClass c true, WhiteChoices (G := G) c g w) (b : ColorClass c false) :
    extendClassHeights c g a b.val = 2 * g b := by
  rcases b with ⟨v, hv⟩
  simp [extendClassHeights, hv]

@[simp] theorem extendClassHeights_white (c : V → Bool) (g : ColorClass c false → ℤ)
    (a : ∀ w : ColorClass c true, WhiteChoices (G := G) c g w) (w : ColorClass c true) :
    extendClassHeights c g a w.val = (a w).val := by
  rcases w with ⟨v, hv⟩
  simp [extendClassHeights, hv]

theorem extendClassHeights_standard (c : V → Bool) (hc : ProperTwoColor G c)
    (g : ColorClass c false → ℤ)
    (a : ∀ w : ColorClass c true, WhiteChoices (G := G) c g w) :
    IsStandard G (extendClassHeights c g a) := by
  intro u v huv
  have hcv := hc huv
  cases hu : c u <;> cases hv : c v
  · exact False.elim (hcv (hu.trans hv.symm))
  · simpa [extendClassHeights, hu, hv] using (a ⟨v, hv⟩).property ⟨u, hu⟩ huv
  · simpa [extendClassHeights, hu, hv, abs_sub_comm] using (a ⟨u, hu⟩).property ⟨v, hv⟩ huv.symm
  · exact False.elim (hcv (hu.trans hv.symm))

def DecimationFiber (G : SimpleGraph V) (c : V → Bool) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀) :=
  {f : RootedStandard G b₀.val // halfHeight c false b₀ f.val = g.val}

theorem decimationFiber_black (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀)
    (f : DecimationFiber G c b₀ g) (b : ColorClass c false) :
    f.val.val b.val = 2 * g.val b := by
  have hs := halfHeight_scale c hc hg false b₀ b f.val.property.1
  rw [f.property, f.val.property.2] at hs
  omega

def decimationFiberToWhite (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀)
    (f : DecimationFiber G c b₀ g) :
    ∀ w : ColorClass c true, WhiteChoices (G := G) c g.val w :=
  fun w => ⟨f.val.val w.val, by
    intro b hb
    rw [← decimationFiber_black c hc hg b₀ g f b]
    exact f.val.property.1 hb⟩

def whiteToDecimationFiber (c : V → Bool) (hc : ProperTwoColor G c)
    (b₀ : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) b₀)
    (a : ∀ w : ColorClass c true, WhiteChoices (G := G) c g.val w) :
    DecimationFiber G c b₀ g := by
  refine ⟨⟨extendClassHeights c g.val a, extendClassHeights_standard c hc g.val a, ?_⟩, ?_⟩
  · simp [g.property.2]
  · funext b
    simp [halfHeight, g.property.2]

/-- Every choice at a white vertex is independent once black heights are prescribed. -/
def decimationFiberEquiv (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b₀ : ColorClass c false)
    (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
    DecimationFiber G c b₀ g ≃
      (∀ w : ColorClass c true, WhiteChoices (G := G) c g.val w) where
  toFun := decimationFiberToWhite c hc hg b₀ g
  invFun := whiteToDecimationFiber c hc b₀ g
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change extendClassHeights c g.val (decimationFiberToWhite c hc hg b₀ g f) v = _
    cases hv : c v
    · simpa [extendClassHeights, hv] using (decimationFiber_black c hc hg b₀ g f ⟨v, hv⟩).symm
    · simp [extendClassHeights, hv, decimationFiberToWhite]
  right_inv a := by
    funext w
    apply Subtype.ext
    exact extendClassHeights_white c g.val a w

noncomputable def constantNeighbourhoodCount [Fintype V]
    (c : V → Bool) (g : ColorClass c false → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (NeighbourConstant (G := G) c g)).card

/-- The exact extension count in Lemma 2.2, with distinct white vertices retained. -/
theorem decimationFiber_card [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
    Nat.card (DecimationFiber G c b₀ g) =
      2 ^ constantNeighbourhoodCount (G := G) c g.val := by
  classical
  rw [Nat.card_congr (decimationFiberEquiv c hc hg b₀ g), Nat.card_pi]
  simp_rw [whiteChoices_card c hc hg g.val g.property.1]
  simp [whiteChoiceCount, constantNeighbourhoodCount, Finset.prod_ite]

theorem decimationFiber_nonempty [Fintype V] [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (g : RootedLazy (commonNeighbourGraph G c false) b₀) :
    Nonempty (DecimationFiber G c b₀ g) := by
  have h : 0 < Nat.card (DecimationFiber G c b₀ g) := by
    rw [decimationFiber_card c hc hg b₀ g]
    exact Nat.two_pow_pos _
  exact (Nat.card_pos_iff.mp h).1

theorem neighbourConstant_iff_of_zeroPattern
    (c : V → Bool) (g h : ColorClass c false → ℤ)
    (hzero : ∀ ⦃u v⦄, (commonNeighbourGraph G c false).Adj u v →
      (g u = g v ↔ h u = h v)) (w : ColorClass c true) :
    NeighbourConstant (G := G) c g w ↔ NeighbourConstant (G := G) c h w := by
  have heq (u v : ColorClass c false) (hu : G.Adj u.val w.val)
      (hv : G.Adj v.val w.val) : g u = g v ↔ h u = h v := by
    by_cases huv : u = v
    · simp [huv]
    · exact hzero ⟨huv, w.val, hu, hv⟩
  constructor
  · intro hg u v hu hv
    exact (heq u v hu hv).mp (hg u v hu hv)
  · intro hh u v hu hv
    exact (heq u v hu hv).mpr (hh u v hu hv)

theorem constantNeighbourhoodCount_eq_of_zeroPattern [Fintype V]
    (c : V → Bool) (g h : ColorClass c false → ℤ)
    (hzero : ∀ ⦃u v⦄, (commonNeighbourGraph G c false).Adj u v →
      (g u = g v ↔ h u = h v)) :
    constantNeighbourhoodCount (G := G) c g = constantNeighbourhoodCount (G := G) c h := by
  classical
  unfold constantNeighbourhoodCount
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact neighbourConstant_iff_of_zeroPattern c g h hzero w

end GIRW

