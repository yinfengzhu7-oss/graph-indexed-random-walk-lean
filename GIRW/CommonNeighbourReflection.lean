import GIRW.Decimation
import Mathlib.Basic.Finite.Sum

namespace GIRW

variable {V : Type*} {G : SimpleGraph V}

def nonzeroGraph (G : SimpleGraph V) (f : V → ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u ≠ 0 ∧ f v ≠ 0
  symm := ⟨by rintro u v ⟨h, hu, hv⟩; exact ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨by intro u h; exact h.1.ne rfl⟩

noncomputable def reflectNonzero (G : SimpleGraph V) (f : V → ℤ) (v x : V) : ℤ := by
  classical
  exact if (nonzeroGraph G f).Reachable v x then -f x else f x

@[simp] theorem reflectNonzero_eq_zero (G : SimpleGraph V) (f : V → ℤ) (v x : V) :
    reflectNonzero G f v x = 0 ↔ f x = 0 := by
  classical
  unfold reflectNonzero
  split <;> simp

theorem nonzeroGraph_reflect (G : SimpleGraph V) (f : V → ℤ) (v : V) :
    nonzeroGraph G (reflectNonzero G f v) = nonzeroGraph G f := by
  ext x y
  change (G.Adj x y ∧ reflectNonzero G f v x ≠ 0 ∧ reflectNonzero G f v y ≠ 0) ↔ _
  simp only [ne_eq, reflectNonzero_eq_zero]
  rfl

theorem reflectNonzero_involutive (G : SimpleGraph V) (v : V) :
    Function.Involutive (fun f => reflectNonzero G f v) := by
  classical
  intro f
  funext x
  change reflectNonzero G (reflectNonzero G f v) v x = f x
  rw [reflectNonzero, nonzeroGraph_reflect]
  by_cases hx : (nonzeroGraph G f).Reachable v x <;> simp [reflectNonzero, hx]

theorem reflectNonzero_standard {f : V → ℤ} (hf : IsStandard G f) (v : V) :
    IsStandard G (reflectNonzero G f v) := by
  classical
  intro x y hxy
  have h := hf hxy
  have hcross : ¬ ((nonzeroGraph G f).Reachable v x ↔
      (nonzeroGraph G f).Reachable v y) → f x = 0 ∨ f y = 0 := by
    intro hc
    by_contra hn
    simp only [not_or] at hn
    have ha : (nonzeroGraph G f).Adj x y := ⟨hxy, hn⟩
    exact hc ⟨fun hx => hx.trans ha.reachable, fun hy => hy.trans ha.symm.reachable⟩
  unfold reflectNonzero
  by_cases hx : (nonzeroGraph G f).Reachable v x <;>
    by_cases hy : (nonzeroGraph G f).Reachable v y <;> simp only [hx, hy, ↓reduceIte]
  · calc
      |-f x - -f y| = |-(f x - f y)| := congrArg abs (by omega)
      _ = |f x - f y| := abs_neg _
      _ = 1 := h
  · rcases hcross (by simp [hx, hy]) with hz | hz <;> simpa [hz] using h
  · rcases hcross (by simp [hx, hy]) with hz | hz <;> simpa [hz] using h
  · exact h

theorem nonzero_reachable_sign {f : V → ℤ} (hf : IsStandard G f)
    {u v : V} (h : (nonzeroGraph G f).Reachable u v) :
    (0 < f u ↔ 0 < f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v huw p ih =>
    have he := abs_le.mp (hf huw.1).le
    have hz := huw.2
    have heq : (0 < f u ↔ 0 < f w) := by omega
    exact heq.trans ih

noncomputable def reflectRootedStandard (G : SimpleGraph V) (o v : V) (f : RootedStandard G o) :
    RootedStandard G o :=
  ⟨reflectNonzero G f.val v, reflectNonzero_standard f.property.1 v,
    (reflectNonzero_eq_zero G f.val v o).mpr f.property.2⟩

theorem reflectRootedStandard_injective (G : SimpleGraph V) (o v : V) :
    Function.Injective (reflectRootedStandard G o v) := by
  intro f g heq
  apply Subtype.ext
  exact (reflectNonzero_involutive G v).injective (congrArg Subtype.val heq)

def StandardEqualEvent (G : SimpleGraph V) (o u v : V) :=
  {f : RootedStandard G o // f.val u = f.val v}

def StandardUnequalEvent (G : SimpleGraph V) (o u v : V) :=
  {f : RootedStandard G o // f.val u ≠ f.val v}

theorem reflected_neighbours_equal {o u v : V} (hou : G.Adj o u) (hov : G.Adj o v)
    (f : RootedStandard G o) (hne : f.val u ≠ f.val v) :
    (reflectRootedStandard G o v f).val u = (reflectRootedStandard G o v f).val v := by
  classical
  have hu : |f.val u| = 1 := by simpa [f.property.2] using f.property.1 hou
  have hv : |f.val v| = 1 := by simpa [f.property.2] using f.property.1 hov
  have hnu : f.val u ≠ 0 := by intro hz; simp [hz] at hu
  have hnv : f.val v ≠ 0 := by intro hz; simp [hz] at hv
  have hbu := abs_le.mp hu.le
  have hbv := abs_le.mp hv.le
  have hreach : ¬ (nonzeroGraph G f.val).Reachable v u := by
    intro hp
    have hs := nonzero_reachable_sign f.property.1 hp
    omega
  change reflectNonzero G f.val v u = reflectNonzero G f.val v v
  simp only [reflectNonzero, hreach, ↓reduceIte, SimpleGraph.Reachable.refl]
  omega

noncomputable def standardUnequalToEqual {o u v : V} (hou : G.Adj o u) (hov : G.Adj o v)
    (f : StandardUnequalEvent G o u v) : StandardEqualEvent G o u v :=
  ⟨reflectRootedStandard G o v f.val, reflected_neighbours_equal hou hov f.val f.property⟩

theorem standardUnequalToEqual_injective {o u v : V} (hou : G.Adj o u) (hov : G.Adj o v) :
    Function.Injective (standardUnequalToEqual hou hov) := by
  intro f g h
  apply Subtype.ext
  exact reflectRootedStandard_injective G o v (congrArg Subtype.val h)

instance standardEqualEvent_finite (G : SimpleGraph V) (o u v : V)
    [Finite (RootedStandard G o)] : Finite (StandardEqualEvent G o u v) :=
  inferInstanceAs (Finite {f : RootedStandard G o // f.val u = f.val v})

instance standardUnequalEvent_finite (G : SimpleGraph V) (o u v : V)
    [Finite (RootedStandard G o)] : Finite (StandardUnequalEvent G o u v) :=
  inferInstanceAs (Finite {f : RootedStandard G o // f.val u ≠ f.val v})

theorem rooted_common_neighbour_count_bound {o u v : V}
    [Finite (RootedStandard G o)] (hou : G.Adj o u) (hov : G.Adj o v) :
    Nat.card (RootedStandard G o) ≤ 2 * Nat.card (StandardEqualEvent G o u v) := by
  classical
  have hsplit : Nat.card (StandardEqualEvent G o u v) +
      Nat.card (StandardUnequalEvent G o u v) = Nat.card (RootedStandard G o) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun f : RootedStandard G o => f.val u = f.val v))
  have hinj := Nat.card_le_card_of_injective _ (standardUnequalToEqual_injective hou hov)
  omega

def standardEqualRerootEquiv (G : SimpleGraph V) (o w u v : V) :
    StandardEqualEvent G o u v ≃ StandardEqualEvent G w u v where
  toFun f := ⟨rerootStandardEquiv G o w f.val, by
    change f.val.val u - f.val.val w = f.val.val v - f.val.val w
    rw [f.property]⟩
  invFun f := ⟨rerootStandardEquiv G w o f.val, by
    change f.val.val u - f.val.val o = f.val.val v - f.val.val o
    rw [f.property]⟩
  left_inv f := by
    apply Subtype.ext
    exact (rerootStandardEquiv G o w).left_inv f.val
  right_inv f := by
    apply Subtype.ext
    exact (rerootStandardEquiv G o w).right_inv f.val

theorem common_neighbour_count_bound [Finite V]
    (hc : G.Connected) (o : V) {u v w : V} (hwu : G.Adj w u) (hwv : G.Adj w v) :
    Nat.card (RootedStandard G o) ≤ 2 * Nat.card (StandardEqualEvent G o u v) := by
  let := rootedStandard_finite hc w
  rw [Nat.card_congr (standardEqualRerootEquiv G o w u v),
    Nat.card_congr (rerootStandardEquiv G o w)]
  exact rooted_common_neighbour_count_bound hwu hwv

/-- Equation (2.5), as a uniform probability for the original standard model. -/
theorem common_neighbour_probability_bound [Finite V]
    (hc : G.Connected) (hb : HasBipartition G) (o : V)
    {u v w : V} (hwu : G.Adj w u) (hwv : G.Adj w v) :
    (1 : ℝ) / 2 ≤ (Nat.card (StandardEqualEvent G o u v) : ℝ) /
      (Nat.card (RootedStandard G o) : ℝ) := by
  let := rootedStandard_finite hc o
  let := rootedStandard_nonempty hb o
  have hpos : 0 < (Nat.card (RootedStandard G o) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := RootedStandard G o))
  have hcount : (Nat.card (RootedStandard G o) : ℝ) ≤
      2 * (Nat.card (StandardEqualEvent G o u v) : ℝ) := by
    exact_mod_cast common_neighbour_count_bound hc o hwu hwv
  apply (div_le_div_iff₀ (by norm_num) hpos).2
  simpa only [one_mul, mul_one, mul_comm] using hcount

end GIRW
