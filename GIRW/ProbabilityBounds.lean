import GIRW.GraphModel
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The single-edge probability bound in Lemma 5.2

The definitions here are the actual rooted lazy height-function spaces, rather
than abstract variables standing for their counts. Negation identifies opposite
fibres. The proved switching injection supplies log-concavity. At an adjacent
vertex, the three fibres with values -1, 0 and 1 exhaust the sample space.
-/

namespace GIRW

variable {V : Type*}

/-- Negating every height gives an equivalence between opposite fibres. -/
def heightFiberNegEquiv (G : SimpleGraph V) (u v : V) (j : ℤ) :
    HeightFiber G u v j ≃ HeightFiber G u v (-j) where
  toFun f := ⟨⟨fun x => -f.val.val x, isLazy_neg f.val.property.1,
    by simp [f.val.property.2]⟩, by simp [f.property]⟩
  invFun f := ⟨⟨fun x => -f.val.val x, isLazy_neg f.val.property.1,
    by simp [f.val.property.2]⟩, by simp [f.property]⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact neg_neg _
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact neg_neg _

theorem heightFiber_card_neg (G : SimpleGraph V) (u v : V) (j : ℤ) :
    Nat.card (HeightFiber G u v (-j)) = Nat.card (HeightFiber G u v j) :=
  Nat.card_congr (heightFiberNegEquiv G u v j).symm

/-- Fibre log-concavity and negation symmetry imply that the zero fibre is at
least as large as the fibre at one. -/
theorem heightFiber_one_le_zero (G : SimpleGraph V) (u v : V)
    [Finite (RootedLazy G u)] :
    Nat.card (HeightFiber G u v 1) ≤ Nat.card (HeightFiber G u v 0) := by
  have h := heightFiber_logConcavity G u v 0
  norm_num only [zero_add, zero_sub] at h
  rw [heightFiber_card_neg G u v 1] at h
  nlinarith

/-- An adjacent vertex has one of exactly these three possible integer heights
when the initial endpoint is the root. -/
theorem adjacent_height_cases {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (f : RootedLazy G u) : f.val v = -1 ∨ f.val v = 0 ∨ f.val v = 1 := by
  have h := f.property.1 huv
  rw [f.property.2] at h
  simp only [zero_sub, abs_neg] at h
  have hb := abs_le.mp h
  omega

/-- The three height fibres form an exact partition, encoded as a sum-type
equivalence so that no counting assumption is hidden. -/
def adjacentHeightFiberEquiv {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    RootedLazy G u ≃
      HeightFiber G u v (-1) ⊕ HeightFiber G u v 0 ⊕ HeightFiber G u v 1 where
  toFun f :=
    if hneg : f.val v = -1 then Sum.inl ⟨f, hneg⟩
    else if hzero : f.val v = 0 then Sum.inr (Sum.inl ⟨f, hzero⟩)
    else Sum.inr (Sum.inr ⟨f, by
      rcases adjacent_height_cases huv f with h | h | h
      · exact False.elim (hneg h)
      · exact False.elim (hzero h)
      · exact h⟩)
  invFun f := match f with
    | Sum.inl f => f.val
    | Sum.inr (Sum.inl f) => f.val
    | Sum.inr (Sum.inr f) => f.val
  left_inv f := by
    dsimp
    split_ifs <;> rfl
  right_inv f := by
    rcases f with f | f | f
    · simp [f.property]
      rfl
    · simp [f.property]
      rfl
    · simp [f.property]
      rfl

/-- The exact denominator decomposition in the final calculation of (5.4). -/
theorem rootedLazy_card_eq_adjacent_fibers {G : SimpleGraph V} {u v : V}
    [Finite (RootedLazy G u)] (huv : G.Adj u v) :
    Nat.card (RootedLazy G u) = Nat.card (HeightFiber G u v (-1)) +
      Nat.card (HeightFiber G u v 0) + Nat.card (HeightFiber G u v 1) := by
  rw [Nat.card_congr (adjacentHeightFiberEquiv huv), Nat.card_sum, Nat.card_sum]
  omega

/-- Lemma 5.2, equation (5.4), in integer-count form for every finite rooted
lazy sample space. -/
theorem adjacent_zero_count_bound {G : SimpleGraph V} {u v : V}
    [Finite (RootedLazy G u)] (huv : G.Adj u v) :
    Nat.card (RootedLazy G u) ≤ 3 * Nat.card (HeightFiber G u v 0) := by
  have hcount := rootedLazy_card_eq_adjacent_fibers huv
  rw [heightFiber_card_neg G u v 1] at hcount
  have hmax := heightFiber_one_le_zero G u v
  omega

/-- Dividing by the positive sample-space size gives exactly the uniform
single-edge probability lower bound in equation (5.4). -/
theorem adjacent_zero_probability_bound {G : SimpleGraph V} {u v : V}
    [Finite (RootedLazy G u)] (huv : G.Adj u v) :
    (1 : ℝ) / 3 ≤ (Nat.card (HeightFiber G u v 0) : ℝ) /
      (Nat.card (RootedLazy G u) : ℝ) := by
  let _ := rootedLazy_nonempty G u
  have hpos : 0 < (Nat.card (RootedLazy G u) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := RootedLazy G u))
  have hcount : (Nat.card (RootedLazy G u) : ℝ) ≤
      3 * (Nat.card (HeightFiber G u v 0) : ℝ) := by
    exact_mod_cast adjacent_zero_count_bound huv
  apply (div_le_div_iff₀ (by norm_num) hpos).2
  nlinarith

/-- The graph-theoretic hypotheses in the paper supply finiteness, so no
external sample-space-finiteness assumption is needed here. -/
theorem connected_adjacent_zero_count_bound [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (huv : G.Adj u v) :
    Nat.card (RootedLazy G u) ≤ 3 * Nat.card (HeightFiber G u v 0) := by
  let _ := rootedLazy_finite hc u
  exact adjacent_zero_count_bound huv

theorem connected_adjacent_zero_probability_bound [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (huv : G.Adj u v) :
    (1 : ℝ) / 3 ≤ (Nat.card (HeightFiber G u v 0) : ℝ) /
      (Nat.card (RootedLazy G u) : ℝ) := by
  let _ := rootedLazy_finite hc u
  exact adjacent_zero_probability_bound huv

/-- The zero-edge event for an arbitrary root, as in the manuscript. -/
def ZeroEdgeEvent (G : SimpleGraph V) (o u v : V) :=
  {f : RootedLazy G o // f.val u = f.val v}

instance zeroEdgeEvent_finite (G : SimpleGraph V) (o u v : V)
    [Finite (RootedLazy G o)] : Finite (ZeroEdgeEvent G o u v) := by
  unfold ZeroEdgeEvent
  infer_instance

/-- Rerooting at one endpoint identifies the arbitrary-root zero-edge event
with the zero-height fibre used in the switching proof. -/
def zeroEdgeRerootEquiv (G : SimpleGraph V) (o u v : V) :
    ZeroEdgeEvent G o u v ≃ HeightFiber G u v 0 where
  toFun f := ⟨rerootLazyEquiv G o u f.val, by
    change f.val.val v - f.val.val u = 0
    rw [f.property]
    exact sub_self _⟩
  invFun f := ⟨rerootLazyEquiv G u o f.val, by
    change f.val.val u - f.val.val o = f.val.val v - f.val.val o
    rw [f.val.property.2, f.property]⟩
  left_inv f := by
    apply Subtype.ext
    exact (rerootLazyEquiv G o u).left_inv f.val
  right_inv f := by
    apply Subtype.ext
    exact (rerootLazyEquiv G o u).right_inv f.val

/-- Equation (5.4), in integer-count form and with an arbitrary root. -/
theorem connected_zero_edge_count_bound [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) (o : V) {u v : V} (huv : G.Adj u v) :
    Nat.card (RootedLazy G o) ≤ 3 * Nat.card (ZeroEdgeEvent G o u v) := by
  rw [Nat.card_congr (zeroEdgeRerootEquiv G o u v),
    Nat.card_congr (rerootLazyEquiv G o u)]
  exact connected_adjacent_zero_count_bound hc huv

/-- The complete arbitrary-root uniform probability assertion (5.4). Its
numerator and denominator are cardinalities of the actual height spaces. -/
theorem connected_zero_edge_probability_bound [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) (o : V) {u v : V} (huv : G.Adj u v) :
    (1 : ℝ) / 3 ≤ (Nat.card (ZeroEdgeEvent G o u v) : ℝ) /
      (Nat.card (RootedLazy G o) : ℝ) := by
  rw [Nat.card_congr (zeroEdgeRerootEquiv G o u v),
    Nat.card_congr (rerootLazyEquiv G o u)]
  exact connected_adjacent_zero_probability_bound hc huv

end GIRW
