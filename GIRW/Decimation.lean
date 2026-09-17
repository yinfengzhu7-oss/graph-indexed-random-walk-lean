import GIRW.RangeTransport

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

def ProperTwoColor (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

def ColorClass (c : V → Bool) (b : Bool) := {v // c v = b}

noncomputable instance colorClass_fintype [Fintype V] (c : V → Bool) (b : Bool) :
    Fintype (ColorClass c b) := by
  classical
  exact inferInstanceAs (Fintype {v // c v = b})

/-- The common-neighbour graph on a specified class, including isolated singleton classes. -/
def commonNeighbourGraph (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    SimpleGraph (ColorClass c b) where
  Adj u v := u ≠ v ∧ ∃ w, G.Adj u.val w ∧ G.Adj v.val w
  symm := ⟨by rintro u v ⟨hne, w, hu, hv⟩; exact ⟨hne.symm, w, hv, hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

theorem commonNeighbour_reachable (c : V → Bool) (hc : ProperTwoColor G c)
    (b : Bool) {u v : V} (p : G.Walk u v) (hu : c u = b) (hv : c v = b) :
    (commonNeighbourGraph G c b).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  cases p with
  | nil => exact .rfl
  | @cons u w v huw p =>
    cases p with
    | nil => exact False.elim (hc huw (hu.trans hv.symm))
    | @cons w x v hwx p =>
      have hx : c x = b := by
        have h₁ := hc huw
        have h₂ := hc hwx
        cases hcu : c u <;> cases hcw : c w <;> cases hcx : c x <;>
          simp_all
      have hux : (commonNeighbourGraph G c b).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
        by_cases heq : u = x
        · subst x
          exact .rfl
        · exact SimpleGraph.Adj.reachable ⟨fun h => heq (congrArg Subtype.val h),
            w, huw, hwx.symm⟩
      exact hux.trans (commonNeighbour_reachable c hc b p hx hv)
termination_by p.length

theorem commonNeighbour_connected (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b : Bool) (o : ColorClass c b) :
    (commonNeighbourGraph G c b).Connected := by
  let : Nonempty (ColorClass c b) := ⟨o⟩
  refine ⟨?_⟩
  intro u v
  exact commonNeighbour_reachable c hc b (hg u.val v.val).some u.property v.property

theorem twoColor_walk_match (c d : V → Bool)
    (hc : ProperTwoColor G c) (hd : ProperTwoColor G d)
    {u v : V} (p : G.Walk u v) : c u = c v ↔ d u = d v := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have h₁ := hc huv
    have h₂ := hd huv
    cases hcu : c u <;> cases hcv : c v <;> cases hcw : c w <;>
      cases hdu : d u <;> cases hdv : d v <;> cases hdw : d w <;> simp_all

def heightParity (f : V → ℤ) (v : V) : Bool := decide (f v % 2 = 0)

theorem heightParity_proper {f : V → ℤ} (hf : IsStandard G f) :
    ProperTwoColor G (heightParity f) := by
  intro u v huv h
  have hdiff := hf huv
  have hbound := abs_le.mp hdiff.le
  have hne : f u ≠ f v := by intro he; simp [he] at hdiff
  simp only [heightParity, decide_eq_decide] at h
  omega

theorem standard_same_color_even (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) {f : V → ℤ} (hf : IsStandard G f)
    {u v : V} (huv : c u = c v) : (f u - f v) % 2 = 0 := by
  have h := (twoColor_walk_match c (heightParity f) hc (heightParity_proper hf)
    (hg u v).some).mp huv
  simp only [heightParity, decide_eq_decide] at h
  omega

def halfHeight (c : V → Bool) (b : Bool) (o : ColorClass c b)
    (f : V → ℤ) : ColorClass c b → ℤ := fun v => (f v.val - f o.val) / 2

theorem halfHeight_scale (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b : Bool) (o v : ColorClass c b)
    {f : V → ℤ} (hf : IsStandard G f) :
    2 * halfHeight c b o f v = f v.val - f o.val := by
  have h := standard_same_color_even c hc hg hf (v.property.trans o.property.symm)
  dsimp [halfHeight]
  omega

theorem halfHeight_lazy (c : V → Bool) (b : Bool) (o : ColorClass c b)
    {f : V → ℤ} (hf : IsStandard G f) :
    IsLazy (commonNeighbourGraph G c b) (halfHeight c b o f) := by
  rintro u v ⟨_, w, huw, hvw⟩
  have hu := abs_le.mp (hf huw).le
  have hv := abs_le.mp (hf hvw).le
  apply abs_le.mpr
  dsimp [halfHeight]
  constructor <;> omega

def decimateStandard (c : V → Bool) (b : Bool) (o : ColorClass c b)
    (r : V) (f : RootedStandard G r) : RootedLazy (commonNeighbourGraph G c b) o :=
  ⟨halfHeight c b o f.val, halfHeight_lazy c b o f.property.1, by simp [halfHeight]⟩

theorem standard_distinct_color_ne (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) {f : V → ℤ} (hf : IsStandard G f)
    {u v : V} (huv : c u ≠ c v) : f u ≠ f v := by
  intro heq
  apply huv
  apply (twoColor_walk_match c (heightParity f) hc (heightParity_proper hf)
    (hg u v).some).mpr
  simp [heightParity, heq]

theorem colorClass_neighbour [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b : Bool) (u : ColorClass c b) :
    ∃ v : ColorClass c (!b), G.Adj u.val v.val := by
  obtain ⟨v, hv⟩ := hg.preconnected.exists_adj_of_nontrivial u.val
  have hcuv := hc hv
  have hvcolor : c v = !b := by
    have hu := u.property
    cases hcu : c u.val <;> cases hcv : c v <;> cases b <;> simp_all
  exact ⟨⟨v, hvcolor⟩, hv⟩

theorem halfHeight_extrema (c : V → Bool) (hc : ProperTwoColor G c)
    (hg : G.Connected) (b : Bool) (o : ColorClass c b)
    {f : V → ℤ} (hf : IsStandard G f) {lo hi : ℤ}
    (he : Extrema (halfHeight c b o f) lo hi) :
    Extrema (fun v : ColorClass c b => f v.val)
      (2 * lo + f o.val) (2 * hi + f o.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have h := he.lower v
    have hs := halfHeight_scale c hc hg b o v hf
    omega
  · intro v
    have h := he.upper v
    have hs := halfHeight_scale c hc hg b o v hf
    omega
  · obtain ⟨v, hv⟩ := he.attains_lower
    exact ⟨v, by have hs := halfHeight_scale c hc hg b o v hf; omega⟩
  · obtain ⟨v, hv⟩ := he.attains_upper
    exact ⟨v, by have hs := halfHeight_scale c hc hg b o v hf; omega⟩

theorem bipartite_extrema_gap [Nontrivial V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    {f : V → ℤ} (hf : IsStandard G f) {loB hiB loW hiW : ℤ}
    (hB : Extrema (fun v : ColorClass c false => f v.val) loB hiB)
    (hW : Extrema (fun v : ColorClass c true => f v.val) loW hiW) :
    |hiB - hiW| = 1 ∧ |loB - loW| = 1 := by
  obtain ⟨bMax, hbMax⟩ := hB.attains_upper
  obtain ⟨wMax, hwMax⟩ := hW.attains_upper
  obtain ⟨bMin, hbMin⟩ := hB.attains_lower
  obtain ⟨wMin, hwMin⟩ := hW.attains_lower
  obtain ⟨w₁, hw₁⟩ := colorClass_neighbour c hc hg false bMax
  obtain ⟨b₁, hb₁⟩ := colorClass_neighbour c hc hg true wMax
  obtain ⟨w₂, hw₂⟩ := colorClass_neighbour c hc hg false bMin
  obtain ⟨b₂, hb₂⟩ := colorClass_neighbour c hc hg true wMin
  have h₁ := abs_le.mp (hf hw₁).le
  have h₂ := abs_le.mp (hf hb₁).le
  have h₃ := abs_le.mp (hf hw₂).le
  have h₄ := abs_le.mp (hf hb₂).le
  have h₅ := hW.upper w₁
  have h₆ := hB.upper b₁
  have h₇ := hW.lower w₂
  have h₈ := hB.lower b₂
  have hmaxne := standard_distinct_color_ne c hc hg hf (u := bMax.val) (v := wMax.val)
    (by rw [bMax.property, wMax.property]; decide)
  have hminne := standard_distinct_color_ne c hc hg hf (u := bMin.val) (v := wMin.val)
    (by rw [bMin.property, wMin.property]; decide)
  constructor
  · rcases le_total hiW hiB with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  · rcases le_total loW loB with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

theorem extrema_of_colorClasses (c : V → Bool) {f : V → ℤ}
    {loB hiB loW hiW : ℤ}
    (hB : Extrema (fun v : ColorClass c false => f v.val) loB hiB)
    (hW : Extrema (fun v : ColorClass c true => f v.val) loW hiW) :
    Extrema f (min loB loW) (max hiB hiW) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    cases hv : c v
    · exact (min_le_left _ _).trans (hB.lower ⟨v, hv⟩)
    · exact (min_le_right _ _).trans (hW.lower ⟨v, hv⟩)
  · intro v
    cases hv : c v
    · exact (hB.upper ⟨v, hv⟩).trans (le_max_left _ _)
    · exact (hW.upper ⟨v, hv⟩).trans (le_max_right _ _)
  · rcases le_total loB loW with h | h
    · obtain ⟨v, hv⟩ := hB.attains_lower
      exact ⟨v.val, by simpa [min_eq_left h] using hv⟩
    · obtain ⟨v, hv⟩ := hW.attains_lower
      exact ⟨v.val, by simpa [min_eq_right h] using hv⟩
  · rcases le_total hiW hiB with h | h
    · obtain ⟨v, hv⟩ := hB.attains_upper
      exact ⟨v.val, by simpa [max_eq_left h] using hv⟩
    · obtain ⟨v, hv⟩ := hW.attains_upper
      exact ⟨v.val, by simpa [max_eq_right h] using hv⟩

/-- Proposition 2.3, now for the actual functions on the actual colour classes. -/
theorem decimation_range_identity [Fintype V]
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (b₀ : ColorClass c false) (w₀ : ColorClass c true) (r : V)
    {f : V → ℤ} (hf : IsStandard G f) :
    heightRange r f = 1 + heightRange b₀ (halfHeight c false b₀ f) +
      heightRange w₀ (halfHeight c true w₀ f) := by
  classical
  let : Nontrivial V := ⟨⟨b₀.val, w₀.val, by
    intro h
    have h' := congrArg c h
    rw [b₀.property, w₀.property] at h'
    contradiction⟩⟩
  obtain ⟨loB, hiB, hB⟩ := exists_extrema b₀ (halfHeight c false b₀ f)
  obtain ⟨loW, hiW, hW⟩ := exists_extrema w₀ (halfHeight c true w₀ f)
  have hB' := halfHeight_extrema c hc hg false b₀ hf hB
  have hW' := halfHeight_extrema c hc hg true w₀ hf hW
  have hgap := bipartite_extrema_gap c hc hg hf hB' hW'
  rw [heightRange_eq_of_extrema r (extrema_of_colorClasses c hB' hW'),
    heightRange_eq_of_extrema b₀ hB, heightRange_eq_of_extrema w₀ hW]
  apply range_decomposition_scalar _ _ _ _ _ _ hgap.1 hgap.2 <;> omega

end GIRW
