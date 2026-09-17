import GIRW.ZeroContraction
import GIRW.GraphicRank
import Mathlib.Data.Fintype.Option

namespace GIRW

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

noncomputable def standardEdgeSigns (G T : SimpleGraph V) (o : V)
    (f : RootedStandard G o) : T.edgeSet → Bool :=
  fun e => decide (f.val e.val.out.1 < f.val e.val.out.2)

theorem standard_edge_diff_of_signs {T : SimpleGraph V} (hTG : T ≤ G) {o : V}
    (f g : RootedStandard G o) (he : standardEdgeSigns G T o f = standardEdgeSigns G T o g)
    {u v : V} (huv : T.Adj u v) : f.val u - f.val v = g.val u - g.val v := by
  let e : T.edgeSet := ⟨s(u,v), huv⟩
  have hout : s(e.val.out.1, e.val.out.2) = s(u,v) := e.val.out_eq
  have hsign := congrFun he e
  change decide (f.val e.val.out.1 < f.val e.val.out.2) =
    decide (g.val e.val.out.1 < g.val e.val.out.2) at hsign
  have hsign' : (f.val e.val.out.1 < f.val e.val.out.2) ↔
      (g.val e.val.out.1 < g.val e.val.out.2) := by simpa using hsign
  have hf := f.property.1 (hTG huv)
  have hg := g.property.1 (hTG huv)
  have hfb := abs_le.mp hf.le
  have hgb := abs_le.mp hg.le
  have hfn : f.val u ≠ f.val v := by intro h; simp [h] at hf
  have hgn : g.val u ≠ g.val v := by intro h; simp [h] at hg
  rcases Sym2.eq_iff.mp hout with h | h
  · rw [h.1, h.2] at hsign'
    omega
  · rw [h.1, h.2] at hsign'
    omega

theorem standardEdgeSigns_injective {T : SimpleGraph V} (hT : T.Connected) (hTG : T ≤ G)
    (o : V) : Function.Injective (standardEdgeSigns G T o) := by
  intro f g he
  apply Subtype.ext
  funext v
  have hp (u v : V) (p : T.Walk u v) : f.val u - g.val u = f.val v - g.val v := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have hh := standard_edge_diff_of_signs hTG f g he h
      omega
  have hv := hp o v (hT o v).some
  rw [f.property.2, g.property.2] at hv
  omega

/-- The actual standard sample count is at most `2^d`, by recording its signs
on one spanning tree. Surjectivity of the sign map is not needed. -/
theorem rootedStandard_card_le_pow [Fintype V] (hc : G.Connected) (o : V) :
    Nat.card (RootedStandard G o) ≤ 2 ^ (Nat.card V - 1) := by
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have hi := Nat.card_le_card_of_injective (standardEdgeSigns G T o)
    (standardEdgeSigns_injective hT.1 hTG o)
  have hcT : Nat.card T.edgeSet = Nat.card V - 1 := by
    rw [← graphicRank_eq_edges_of_acyclic T hT.2, graphicRank_connected T hT.1]
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  simpa only [Nat.card_fun, hcT, hb] using hi

/-- One binary choice at every non-root vertex. -/
def RootedBinary (V : Type*) (o : V) := {v : V // v ≠ o} → Bool

instance rootedBinary_finite [Finite V] (o : V) : Finite (RootedBinary V o) := by
  unfold RootedBinary
  infer_instance

noncomputable def binaryHeight (o : V) (b : RootedBinary V o) (v : V) : ℤ :=
  if h : v = o then 0 else if b ⟨v, h⟩ then 1 else 0

@[simp] theorem binaryHeight_root (o : V) (b : RootedBinary V o) : binaryHeight o b o = 0 := by
  simp [binaryHeight]

theorem binaryHeight_bounds (o : V) (b : RootedBinary V o) (v : V) :
    0 ≤ binaryHeight o b v ∧ binaryHeight o b v ≤ 1 := by
  unfold binaryHeight
  split
  · omega
  · split_ifs <;> omega

theorem binaryHeight_injective (o : V) : Function.Injective (binaryHeight o) := by
  intro b c h
  funext ⟨v, hv⟩
  have he := congrFun h v
  simp only [binaryHeight, hv, ↓reduceDIte] at he
  cases hb : b ⟨v, hv⟩ <;> cases hc : c ⟨v, hv⟩ <;> simp_all

noncomputable def binaryLazy (G : SimpleGraph V) (o : V) (b : RootedBinary V o) : RootedLazy G o :=
  ⟨binaryHeight o b, by
    intro u v _
    have hu := binaryHeight_bounds o b u
    have hv := binaryHeight_bounds o b v
    apply abs_le.mpr
    omega, binaryHeight_root o b⟩

def zeroBinary (V : Type*) (o : V) : RootedBinary V o := fun _ => false

@[simp] theorem binaryHeight_zero (o : V) : binaryHeight o (zeroBinary V o) = 0 := by
  funext v
  simp [binaryHeight, zeroBinary]

theorem rootedBinary_card [Fintype V] (o : V) :
    Nat.card (RootedBinary V o) = 2 ^ (Nat.card V - 1) := by
  have hnonroot : Nat.card {v : V // v ≠ o} = Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v => v = o)]
    simp [Nat.card_eq_fintype_card]
  unfold RootedBinary
  rw [Nat.card_fun, hnonroot]
  simp [Nat.card_eq_fintype_card]

/-- Two-valued lazy functions of either sign, with the common zero function
represented only in the positive family. -/
def SignedBinary (V : Type*) (o : V) :=
  RootedBinary V o ⊕ {b : RootedBinary V o // b ≠ zeroBinary V o}

instance signedBinary_finite [Finite V] (o : V) : Finite (SignedBinary V o) := by
  unfold SignedBinary RootedBinary
  infer_instance

noncomputable def signedBinaryLazy (G : SimpleGraph V) (o : V) : SignedBinary V o → RootedLazy G o
  | .inl b => binaryLazy G o b
  | .inr b => ⟨fun v => -binaryHeight o b.val v,
      isLazy_neg (binaryLazy G o b.val).property.1, by simp⟩

theorem signedBinaryLazy_injective (G : SimpleGraph V) (o : V) :
    Function.Injective (signedBinaryLazy G o) := by
  intro a b he
  have hev := congrArg Subtype.val he
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (binaryHeight_injective o hev)
    | inr b =>
      exfalso
      apply b.property
      apply binaryHeight_injective o
      funext v
      have hv := congrFun hev v
      have ha := binaryHeight_bounds o a v
      have hb := binaryHeight_bounds o b.val v
      change binaryHeight o a v = -binaryHeight o b.val v at hv
      rw [binaryHeight_zero]
      change binaryHeight o b.val v = 0
      omega
  | inr a =>
    cases b with
    | inl b =>
      exfalso
      apply a.property
      apply binaryHeight_injective o
      funext v
      have hv := congrFun hev v
      have ha := binaryHeight_bounds o a.val v
      have hb := binaryHeight_bounds o b v
      change -binaryHeight o a.val v = binaryHeight o b v at hv
      rw [binaryHeight_zero]
      change binaryHeight o a.val v = 0
      omega
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply binaryHeight_injective o
      funext v
      have hv := congrFun hev v
      change -binaryHeight o a.val v = -binaryHeight o b.val v at hv
      omega

theorem signedBinary_card [Fintype V] (o : V) :
    Nat.card (SignedBinary V o) = 2 ^ (Nat.card V - 1 + 1) - 1 := by
  have h : Nat.card {b : RootedBinary V o // b ≠ zeroBinary V o} =
      Nat.card (RootedBinary V o) - 1 := by
    letI : Fintype (RootedBinary V o) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun b => b = zeroBinary V o)]
    simp [Nat.card_eq_fintype_card]
  rw [SignedBinary, Nat.card_sum, h, rootedBinary_card, pow_succ]
  have hp : 0 < 2 ^ (Nat.card V - 1) := Nat.two_pow_pos _
  omega

theorem standard_zeroGraph_bot {f : V → ℤ} (hf : IsStandard G f) : zeroGraph G f = ⊥ := by
  ext u v
  constructor
  · rintro ⟨h, he⟩
    have hh := hf h
    rw [he, sub_self, abs_zero] at hh
    omega
  · intro h
    exact False.elim h

theorem lazy_standard_of_zeroGraph_bot {f : V → ℤ} (hf : IsLazy G f)
    (hz : zeroGraph G f = ⊥) : IsStandard G f := by
  intro u v huv
  have hh := hf huv
  have hn : f u ≠ f v := by
    intro he
    have h : (zeroGraph G f).Adj u v := ⟨huv, he⟩
    rw [hz] at h
    exact h
  have hp := abs_nonneg (f u - f v)
  have hzero : |f u - f v| ≠ 0 := by
    intro hz
    have := abs_le.mp hz.le
    omega
  omega

def noZeroLazyEquivStandard (G : SimpleGraph V) (o : V) :
    {f : RootedLazy G o // zeroGraph G f.val = ⊥} ≃ RootedStandard G o where
  toFun f := ⟨f.val.val, lazy_standard_of_zeroGraph_bot f.val.property.1 f.property,
    f.val.property.2⟩
  invFun f := ⟨⟨f.val, isStandard_isLazy f.property.1, f.property.2⟩,
    standard_zeroGraph_bot f.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem allZeroLazy_value (hc : G.Connected) {o : V} (f : RootedLazy G o)
    (hz : zeroGraph G f.val = G) : f.val = 0 := by
  funext v
  have hr : (zeroGraph G f.val).Reachable o v := by rw [hz]; exact hc o v
  have hh := zeroGraph_reachable_value hr
  rw [f.property.2] at hh
  exact hh.symm

def allZeroLazyEquivUnit (G : SimpleGraph V) (hc : G.Connected) (o : V) :
    {f : RootedLazy G o // zeroGraph G f.val = G} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨fun _ => 0, by intro u v h; simp, rfl⟩, by ext u v; simp⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    exact (allZeroLazy_value hc f.val f.property).symm
  right_inv u := by cases u; rfl

def PartialZeroEvent (G : SimpleGraph V) (o : V) :=
  {f : RootedLazy G o // zeroGraph G f.val ≠ ⊥ ∧ zeroGraph G f.val ≠ G}

instance partialZeroEvent_finite (G : SimpleGraph V) (o : V)
    [Finite (RootedLazy G o)] : Finite (PartialZeroEvent G o) := by
  unfold PartialZeroEvent
  infer_instance

theorem binary_nozero_unique (hc : G.Connected) {o : V} (a b : RootedBinary V o)
    (ha : zeroGraph G (binaryHeight o a) = ⊥) (hb : zeroGraph G (binaryHeight o b) = ⊥) : a = b := by
  apply binaryHeight_injective o
  funext v
  have hfa := lazy_standard_of_zeroGraph_bot (binaryLazy G o a).property.1 ha
  have hfb := lazy_standard_of_zeroGraph_bot (binaryLazy G o b).property.1 hb
  have hv (u v : V) (p : G.Walk u v) :
      binaryHeight o a u = binaryHeight o b u → binaryHeight o a v = binaryHeight o b v := by
    induction p with
    | nil => exact id
    | @cons u x v hux p ih =>
      intro hu
      apply ih
      have ha' := hfa hux
      have hb' := hfb hux
      change |binaryHeight o a u - binaryHeight o a x| = 1 at ha'
      change |binaryHeight o b u - binaryHeight o b x| = 1 at hb'
      have hau := binaryHeight_bounds o a u
      have hax := binaryHeight_bounds o a x
      have hbu := binaryHeight_bounds o b u
      have hbx := binaryHeight_bounds o b x
      rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp ha' with ha' | ha' <;>
        rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hb' with hb' | hb' <;> omega
  exact hv o v (hc o v).some (by simp)

@[simp] theorem zeroGraph_neg (G : SimpleGraph V) (f : V → ℤ) :
    zeroGraph G (fun v => -f v) = zeroGraph G f := by
  ext u v
  simp

def signedBinarySign {o : V} : SignedBinary V o → Bool
  | .inl _ => false
  | .inr _ => true

theorem signedBinary_nozero_sign_injective (hc : G.Connected) (o : V) :
    Function.Injective (fun f : {b : SignedBinary V o //
      zeroGraph G (signedBinaryLazy G o b).val = ⊥} => signedBinarySign f.val) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  apply Subtype.ext
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (binary_nozero_unique hc a b ha hb)
    | inr b => exact False.elim (Bool.false_ne_true he)
  | inr a =>
    cases b with
    | inl b => exact False.elim (Bool.false_ne_true he.symm)
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      change zeroGraph G (fun v => -binaryHeight o a.val v) = ⊥ at ha
      change zeroGraph G (fun v => -binaryHeight o b.val v) = ⊥ at hb
      rw [zeroGraph_neg] at ha hb
      exact binary_nozero_unique hc a.val b.val ha hb

theorem finite_threeway_card_le {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card α ≤ Nat.card {x // P x} + Nat.card {x // Q x} +
      Nat.card {x // ¬ P x ∧ ¬ Q x} := by
  let f : α → {x // P x} ⊕ {x // Q x} ⊕ {x // ¬ P x ∧ ¬ Q x} := fun x =>
    if hp : P x then .inl ⟨x, hp⟩ else
    if hq : Q x then .inr (.inl ⟨x, hq⟩) else .inr (.inr ⟨x, hp, hq⟩)
  let r : {x // P x} ⊕ {x // Q x} ⊕ {x // ¬ P x ∧ ¬ Q x} → α
    | .inl x => x.val
    | .inr (.inl x) => x.val
    | .inr (.inr x) => x.val
  have hrf : Function.LeftInverse r f := by
    intro x
    simp only [f]
    split_ifs <;> rfl
  have hi := Nat.card_le_card_of_injective f hrf.injective
  simpa only [Nat.card_sum, Nat.add_assoc] using hi

theorem lazy_count_le_partial_add_standard [Fintype V] (hc : G.Connected) (o : V) :
    Nat.card (RootedLazy G o) ≤ Nat.card (PartialZeroEvent G o) +
      Nat.card (RootedStandard G o) + 1 := by
  letI := rootedLazy_finite hc o
  have h := finite_threeway_card_le (fun f : RootedLazy G o => zeroGraph G f.val = ⊥)
    (fun f => zeroGraph G f.val = G)
  rw [Nat.card_congr (noZeroLazyEquivStandard G o),
    Nat.card_congr (allZeroLazyEquivUnit G hc o)] at h
  have hu : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card]; rfl
  change Nat.card (RootedLazy G o) ≤ Nat.card (RootedStandard G o) + Nat.card Unit +
    Nat.card (PartialZeroEvent G o) at h
  rw [hu] at h
  omega

/-- The two signed binary families contain at most two functions with no zero
edge and exactly one constant function, leaving at least `2^(d+1)-4` partial
zero sets in the original lazy sample space. -/
theorem partialZeroEvent_card_lower [Fintype V] (hc : G.Connected) (o : V) :
    2 ^ (Nat.card V - 1 + 1) ≤ Nat.card (PartialZeroEvent G o) + 4 := by
  letI := rootedLazy_finite hc o
  have h := finite_threeway_card_le
    (fun b : SignedBinary V o => zeroGraph G (signedBinaryLazy G o b).val = ⊥)
    (fun b => zeroGraph G (signedBinaryLazy G o b).val = G)
  have hno : Nat.card {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val = ⊥} ≤ 2 := by
    have hi := Nat.card_le_card_of_injective _ (signedBinary_nozero_sign_injective hc o)
    simpa [Nat.card_eq_fintype_card] using hi
  have hall : Nat.card {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val = G} ≤ 1 := by
    let f : {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val = G} →
        {f : RootedLazy G o // zeroGraph G f.val = G} := fun b => ⟨signedBinaryLazy G o b.val, b.property⟩
    have hi : Function.Injective f := by
      intro a b he
      exact Subtype.ext (signedBinaryLazy_injective G o (congrArg Subtype.val he))
    have hh := Nat.card_le_card_of_injective f hi
    rw [Nat.card_congr (allZeroLazyEquivUnit G hc o)] at hh
    simpa [Nat.card_eq_fintype_card] using hh
  have hpart : Nat.card {b : SignedBinary V o //
      zeroGraph G (signedBinaryLazy G o b).val ≠ ⊥ ∧
      zeroGraph G (signedBinaryLazy G o b).val ≠ G} ≤ Nat.card (PartialZeroEvent G o) := by
    let f : {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val ≠ ⊥ ∧
        zeroGraph G (signedBinaryLazy G o b).val ≠ G} → PartialZeroEvent G o :=
      fun b => ⟨signedBinaryLazy G o b.val, b.property⟩
    apply Nat.card_le_card_of_injective f
    intro a b he
    exact Subtype.ext (signedBinaryLazy_injective G o (congrArg Subtype.val he))
  rw [signedBinary_card] at h
  change 2 ^ (Nat.card V - 1 + 1) - 1 ≤
    Nat.card {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val = ⊥} +
    Nat.card {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val = G} +
    Nat.card {b : SignedBinary V o // zeroGraph G (signedBinaryLazy G o b).val ≠ ⊥ ∧
      zeroGraph G (signedBinaryLazy G o b).val ≠ G} at h
  omega

theorem partialZeroEvent_count_four_sevenths [Fintype V] (hc : G.Connected) (o : V)
    (hd : 3 ≤ Nat.card V - 1) :
    4 * Nat.card (RootedLazy G o) ≤ 7 * Nat.card (PartialZeroEvent G o) := by
  have hn := lazy_count_le_partial_add_standard hc o
  have hm := rootedStandard_card_le_pow hc o
  have hi := partialZeroEvent_card_lower hc o
  rw [pow_succ] at hi
  have hp : 8 ≤ 2 ^ (Nat.card V - 1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd
    norm_num at this ⊢
    exact this
  omega

/-- Equation (5.7) for graphs with at least four vertices. Bipartiteness is
unnecessary for this branch of the counting argument. -/
theorem partialZeroEvent_probability_four_sevenths [Fintype V] (hc : G.Connected) (o : V)
    (hd : 3 ≤ Nat.card V - 1) :
    (4 / 7 : ℝ) ≤ (Nat.card (PartialZeroEvent G o) : ℝ) /
      (Nat.card (RootedLazy G o) : ℝ) := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_nonempty G o
  have hn : 0 < (Nat.card (RootedLazy G o) : ℝ) := by exact_mod_cast Nat.card_pos
  have hi : (4 : ℝ) * Nat.card (RootedLazy G o) ≤ 7 * Nat.card (PartialZeroEvent G o) := by
    exact_mod_cast partialZeroEvent_count_four_sevenths hc o hd
  exact (div_le_div_iff₀ (by norm_num) hn).mpr (by simpa only [mul_comm] using hi)

theorem rootedLazy_card_lower [Fintype V] (hc : G.Connected) (o : V) :
    2 ^ (Nat.card V - 1 + 1) - 1 ≤ Nat.card (RootedLazy G o) := by
  letI := rootedLazy_finite hc o
  have hi := Nat.card_le_card_of_injective _ (signedBinaryLazy_injective G o)
  simpa only [signedBinary_card] using hi

theorem partialZeroEvent_count_six_sevenths_nonbipartite [Fintype V]
    (hc : G.Connected) (hb : ¬ HasBipartition G) (o : V) (hd : 2 ≤ Nat.card V - 1) :
    6 * Nat.card (RootedLazy G o) ≤ 7 * Nat.card (PartialZeroEvent G o) := by
  haveI : IsEmpty (RootedStandard G o) :=
    ⟨fun f => hb (isStandard_hasBipartition f.property.1)⟩
  have hm : Nat.card (RootedStandard G o) = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hn := lazy_count_le_partial_add_standard hc o
  rw [hm, Nat.add_zero] at hn
  have hl := rootedLazy_card_lower hc o
  have hp : 8 ≤ 2 ^ (Nat.card V - 1 + 1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ Nat.card V - 1 + 1)
    norm_num at this ⊢
    exact this
  omega

theorem partialZeroEvent_probability_six_sevenths_nonbipartite [Fintype V]
    (hc : G.Connected) (hb : ¬ HasBipartition G) (o : V) (hd : 2 ≤ Nat.card V - 1) :
    (6 / 7 : ℝ) ≤ (Nat.card (PartialZeroEvent G o) : ℝ) /
      (Nat.card (RootedLazy G o) : ℝ) := by
  letI := rootedLazy_finite hc o
  letI := rootedLazy_nonempty G o
  have hn : 0 < (Nat.card (RootedLazy G o) : ℝ) := by exact_mod_cast Nat.card_pos
  have hi : (6 : ℝ) * Nat.card (RootedLazy G o) ≤ 7 * Nat.card (PartialZeroEvent G o) := by
    exact_mod_cast partialZeroEvent_count_six_sevenths_nonbipartite hc hb o hd
  exact (div_le_div_iff₀ (by norm_num) hn).mpr (by simpa only [mul_comm] using hi)

theorem exists_vertex_outside_pair [Fintype V] (hn : 3 ≤ Nat.card V) (v w : V) :
    ∃ u : V, u ≠ v ∧ u ≠ w := by
  classical
  by_contra h
  have hsub : (Finset.univ : Finset V) ⊆ {v, w} := by
    intro u _
    by_cases huv : u = v
    · simp [huv]
    · have huw : u = w := by
        by_contra hnw
        exact h ⟨u, huv, hnw⟩
      simp [huw]
  have hc := Finset.card_le_card hsub
  have htwo : ({v, w} : Finset V).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  omega

theorem exists_other_neighbor_of_vertex_deletion_connected [Fintype V]
    (hn : 3 ≤ Nat.card V) (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected)
    {v w : V} (hvw : v ≠ w) : ∃ x, G.Adj v x ∧ x ≠ w := by
  obtain ⟨u, huv, huw⟩ := exists_vertex_outside_pair hn v w
  have hr := hdel w ⟨v, hvw⟩ ⟨u, huw⟩
  have hne : (⟨v, hvw⟩ : {x // x ≠ w}) ≠ ⟨u, huw⟩ := by
    intro he
    exact huv (congrArg Subtype.val he).symm
  obtain ⟨x, hx⟩ := hr.nonempty_neighborSet_left hne
  exact ⟨x.val, hx, x.property⟩

/-- A bipartite graph on at least three vertices that stays connected after
every vertex deletion has at least four vertices. -/
theorem bipartite_vertex_deletion_connected_card [Fintype V]
    (hc : G.Connected) (hb : HasBipartition G) (hn : 3 ≤ Nat.card V)
    (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) : 4 ≤ Nat.card V := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u, huv, _⟩ := exists_vertex_outside_pair hn v v
  obtain ⟨w, hvw⟩ := (hc v u).nonempty_neighborSet_left huv.symm
  obtain ⟨x, hvx, hxw⟩ := exists_other_neighbor_of_vertex_deletion_connected hn hdel hvw.ne
  obtain ⟨y, hwy, hyv⟩ := exists_other_neighbor_of_vertex_deletion_connected hn hdel hvw.ne.symm
  obtain ⟨c, hcolor⟩ := hb
  have hxy : x ≠ y := by
    intro he
    subst y
    have h₁ := hcolor hvw
    have h₂ := hcolor hvx
    have h₃ := hcolor hwy
    cases hc_v : c v <;> cases hc_w : c w <;> cases hc_x : c x <;> simp_all
  have hf : ({v, w, x, y} : Finset V).card = 4 := by
    simp [hvw.ne, hvx.ne, hyv.symm, hxw.symm, hwy.ne, hxy]
  have hle := Finset.card_le_card (show ({v, w, x, y} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
  rw [hf, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- The full graph-theoretic hypothesis of the 2-connected case now supplies
the dimension restriction in both branches of (5.7). -/
theorem partialZeroEvent_probability_vertex_two_connected [Fintype V]
    (hc : G.Connected) (o : V) (hn : 3 ≤ Nat.card V)
    (hdel : ∀ v, (G.induce {x | x ≠ v}).Connected) :
    (4 / 7 : ℝ) ≤ (Nat.card (PartialZeroEvent G o) : ℝ) /
      (Nat.card (RootedLazy G o) : ℝ) := by
  by_cases hb : HasBipartition G
  · have hn4 := bipartite_vertex_deletion_connected_card hc hb hn hdel
    exact partialZeroEvent_probability_four_sevenths hc o (by omega)
  · exact (by norm_num : (4 / 7 : ℝ) ≤ 6 / 7).trans
      (partialZeroEvent_probability_six_sevenths_nonbipartite hc hb o (by omega))

end GIRW
