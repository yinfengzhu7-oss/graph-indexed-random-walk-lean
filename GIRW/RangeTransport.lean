import GIRW.GraphModel

namespace GIRW

theorem exists_extrema {V : Type*} [Fintype V] (o : V) (f : V → ℤ) :
    ∃ lo hi, Extrema f lo hi := by
  classical
  let : Nonempty V := ⟨o⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty f,
    Finset.univ.sup' Finset.univ_nonempty f, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun v => Finset.inf'_le f (Finset.mem_univ v)
  · exact fun v => Finset.le_sup' f (Finset.mem_univ v)
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨v, hv.symm⟩
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨v, hv.symm⟩

/-- A surjective vertex quotient preserves the actual max-minus-min range. -/
theorem heightRange_comp_surjective {V W : Type*} [Fintype V] [Fintype W]
    (p : V → W) (hp : Function.Surjective p) (o : V) (h : W → ℤ) :
    heightRange o (h ∘ p) = heightRange (p o) h := by
  classical
  unfold heightRange
  rw [Finset.sup'_comp_eq_image, Finset.inf'_comp_eq_image]
  simp only [Finset.image_univ_of_surjective hp]

/-- Extrema certify the same range as the definition used by the main statements. -/
theorem heightRange_eq_of_extrema {V : Type*} [Fintype V]
    (o : V) {f : V → ℤ} {lo hi : ℤ} (he : Extrema f lo hi) :
    heightRange o f = hi - lo := by
  classical
  let : Nonempty V := ⟨o⟩
  unfold heightRange
  congr 1
  · apply le_antisymm
    · exact Finset.sup'_le _ _ (fun v _ => he.upper v)
    · obtain ⟨v, hv⟩ := he.attains_upper
      exact hv ▸ Finset.le_sup' f (Finset.mem_univ v)
  · apply le_antisymm
    · obtain ⟨v, hv⟩ := he.attains_lower
      exact hv ▸ Finset.inf'_le f (Finset.mem_univ v)
    · exact Finset.le_inf' _ _ (fun v _ => he.lower v)

theorem heightRange_reroot {V : Type*} [Fintype V]
    (o o' : V) (f : V → ℤ) :
    heightRange o' (reroot f o') = heightRange o f := by
  classical
  let : Nonempty V := ⟨o⟩
  let lo := Finset.univ.inf' Finset.univ_nonempty f
  let hi := Finset.univ.sup' Finset.univ_nonempty f
  have he : Extrema f lo hi := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun v => Finset.inf'_le f (Finset.mem_univ v)
    · exact fun v => Finset.le_sup' f (Finset.mem_univ v)
    · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
      exact ⟨v, hv.symm⟩
    · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      exact ⟨v, hv.symm⟩
  rw [heightRange_eq_of_extrema o' (he.reroot o'), heightRange_eq_of_extrema o he]
  omega

theorem lazyExpectation_reroot {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (o o' : V) :
    lazyExpectation G hc o = lazyExpectation G hc o' := by
  classical
  let : Finite (RootedLazy G o) := rootedLazy_finite hc o
  let : Finite (RootedLazy G o') := rootedLazy_finite hc o'
  let : Fintype (RootedLazy G o) := Fintype.ofFinite _
  let : Fintype (RootedLazy G o') := Fintype.ofFinite _
  let e := rerootLazyEquiv G o o'
  have hn : Fintype.card (RootedLazy G o) = Fintype.card (RootedLazy G o') :=
    Fintype.card_congr e
  have hs : (∑ f : RootedLazy G o, (heightRange o f.val : ℝ)) =
      ∑ f : RootedLazy G o', (heightRange o' f.val : ℝ) := by
    apply Fintype.sum_equiv e
    intro f
    exact congrArg Int.cast (heightRange_reroot o o' f.val).symm
  unfold lazyExpectation
  rw [hs, hn]

theorem standardExpectation_reroot {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (o o' : V) :
    standardExpectation G hc o = standardExpectation G hc o' := by
  classical
  let : Finite (RootedStandard G o) := rootedStandard_finite hc o
  let : Finite (RootedStandard G o') := rootedStandard_finite hc o'
  let : Fintype (RootedStandard G o) := Fintype.ofFinite _
  let : Fintype (RootedStandard G o') := Fintype.ofFinite _
  let e := rerootStandardEquiv G o o'
  have hn : Fintype.card (RootedStandard G o) = Fintype.card (RootedStandard G o') :=
    Fintype.card_congr e
  have hs : (∑ f : RootedStandard G o, (heightRange o f.val : ℝ)) =
      ∑ f : RootedStandard G o', (heightRange o' f.val : ℝ) := by
    apply Fintype.sum_equiv e
    intro f
    exact congrArg Int.cast (heightRange_reroot o o' f.val).symm
  unfold standardExpectation
  rw [hs, hn]

end GIRW

