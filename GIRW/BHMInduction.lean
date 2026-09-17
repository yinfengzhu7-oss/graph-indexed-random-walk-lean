import GIRW.DecimationExpectation
import GIRW.BinomialBalancing
import GIRW.PathRange

namespace GIRW

open scoped Classical

/-- The single-class comparison which is the last graph-specific input to
the induction. Kept explicit until the tree and cyclic cases discharge it. -/
def SingleClassComponentBound : Prop :=
  ∀ {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected)
    (o : ColorClass c false),
    decimationComponentPathMean G c hc hg o ≤
      PathEnvelope.smooth (Nat.card (ColorClass c false) - 1)

theorem colorClasses_nonempty {V : Type} [Nontrivial V] {G : SimpleGraph V}
    (c : V → Bool) (hc : ProperTwoColor G c) (hg : G.Connected) (r : V) :
    Nonempty (ColorClass c false) ∧ Nonempty (ColorClass c true) := by
  obtain ⟨v, hv⟩ := hg.preconnected.exists_adj_of_nontrivial r
  have hne := hc hv
  cases hr : c r <;> cases hv' : c v
  · exact False.elim (hne (hr.trans hv'.symm))
  · exact ⟨⟨⟨r, hr⟩⟩, ⟨⟨v, hv'⟩⟩⟩
  · exact ⟨⟨⟨v, hv'⟩⟩, ⟨⟨r, hr⟩⟩⟩
  · exact False.elim (hne (hr.trans hv'.symm))

theorem standardExpectation_subsingleton {V : Type} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (hc : G.Connected) (r : V) : standardExpectation G hc r = 0 := by
  have hr (f : RootedStandard G r) : heightRange r f.val = 0 := by
    have he : Extrema f.val 0 0 := by
      have h (v : V) : f.val v = 0 := (congrArg f.val (Subsingleton.elim v r)).trans f.property.2
      exact ⟨fun v => (h v).ge, fun v => (h v).le, ⟨r, f.property.2⟩, ⟨r, f.property.2⟩⟩
    simpa using heightRange_eq_of_extrema r he
  unfold standardExpectation
  simp only [hr, Int.cast_zero, Finset.sum_const_zero, zero_div]

/-- The full strong induction, with only Proposition 4.4 supplied as a named
intermediate hypothesis. Quotient sizes and bipartiteness are proved here. -/
theorem bhm_of_singleClass (hSC : SingleClassComponentBound)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (r : V)
    (hb : HasBipartition G) :
    standardExpectation G hc r ≤ PathEnvelope.b (Nat.card V - 1) := by
  suffices h : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W)
      (hH : H.Connected) (o : W), HasBipartition H → Nat.card W = n →
      standardExpectation H hH o ≤ PathEnvelope.b (Nat.card W - 1) from
    h (Nat.card V) V G hc r hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H hH o hb hn
    cases subsingleton_or_nontrivial W with
    | inl hs =>
      letI := hs
      rw [standardExpectation_subsingleton]
      unfold PathEnvelope.b
      exact Finset.sum_nonneg (fun k _ => le_of_lt (PathEnvelope.increment_pos k))
    | inr ht =>
      letI := ht
      obtain ⟨c, hc'⟩ := hb
      obtain ⟨hb0, hw0⟩ := colorClasses_nonempty c hc' hH o
      letI := hb0
      letI := hw0
      let b₀ : ColorClass c false := Classical.choice hb0
      let w₀ : ColorClass c true := Classical.choice hw0
      have hcard := colorClass_card_sum c
      have hbpos := Nat.card_pos (α := ColorClass c false)
      have hwpos := Nat.card_pos (α := ColorClass c true)
      have hbsmall : Nat.card (ColorClass c false) < n := by omega
      have hwsmall : Nat.card (ColorClass (flippedColor c) false) < n := by
        rw [← Nat.card_congr (flippedColorEquiv c)]
        omega
      have hclass (d : W → Bool) (hd : ProperTwoColor H d) (s : ColorClass d false)
          (hsmall : Nat.card (ColorClass d false) < n) :
          decimationRangeMean H d hd hH s ≤
            PathEnvelope.smooth (Nat.card (ColorClass d false) - 1) := by
        apply (decimationRangeMean_le_components d hd hH s ?_).trans (hSC H d hd hH s)
        intro g
        let A := zeroGraph (commonNeighbourGraph H d false) g.val
        letI := Fintype.ofFinite A.ConnectedComponent
        have hle : Nat.card A.ConnectedComponent ≤ Nat.card (ColorClass d false) :=
          Nat.card_le_card_of_surjective A.connectedComponentMk Quot.mk_surjective
        exact ih (Nat.card A.ConnectedComponent) (hle.trans_lt hsmall) A.ConnectedComponent
          (contractionGraph (commonNeighbourGraph H d false) A)
          (contractionGraph_connected (commonNeighbour_connected d hd hH false s) A)
          (A.connectedComponentMk s) (zeroContraction_bipartite g.property.1) rfl
      rw [standardExpectation_decimation c hc' hH b₀ w₀ o]
      calc
        _ ≤ 1 + PathEnvelope.smooth (Nat.card (ColorClass c false) - 1) +
            PathEnvelope.smooth (Nat.card (ColorClass (flippedColor c) false) - 1) := by
          linarith [hclass c hc' b₀ hbsmall,
            hclass (flippedColor c) (flippedColor_proper c hc') (flippedColorEquiv c w₀) hwsmall]
        _ ≤ PathEnvelope.b (Nat.card W - 1) := by
          rw [← Nat.card_congr (flippedColorEquiv c), ← hcard]
          exact PathEnvelope.bipartition_balancing _ _ hbpos hwpos

theorem bhm_statement_of_singleClass (hSC : SingleClassComponentBound) :
    BHMExpectationStatement := by
  intro n G hc hb
  rw [standard_path_expectation_eq_b]
  simpa [Nat.card_eq_fintype_card] using bhm_of_singleClass hSC G hc 0 hb

end GIRW
