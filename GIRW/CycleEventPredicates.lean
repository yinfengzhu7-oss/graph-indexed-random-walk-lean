import GIRW.CycleGraphRank

namespace GIRW

open SimpleGraph

theorem cycleZeroCount_eq_zero_iff_zeroGraph_bot (n : ℕ) (f : Fin (n + 3) → ℤ) :
    cycleZeroCount n f = 0 ↔ zeroGraph (cycleGraph (n + 3)) f = ⊥ := by
  rw [cycleZeroCount_eq_card]
  constructor
  · intro h
    apply Eq.symm
    apply (subgraph_eq_iff_edge_card_eq (A := ⊥) (S := zeroGraph (cycleGraph (n + 3)) f) bot_le).mpr
    simpa using h.symm
  · intro h
    rw [h]
    simp

theorem cycleZeroCount_eq_full_iff_zeroGraph_full (n : ℕ) (f : Fin (n + 3) → ℤ) :
    cycleZeroCount n f = n + 3 ↔ zeroGraph (cycleGraph (n + 3)) f = cycleGraph (n + 3) := by
  rw [subgraph_eq_iff_edge_card_eq (zeroGraph_le _ _),
    cycleGraph_edge_card, cycleZeroCount_eq_card]

theorem cycleZeroCount_eq_zero_iff_standard (n : ℕ) (f : Fin (n + 3) → ℤ)
    (hf : IsLazy (cycleGraph (n + 3)) f) :
    cycleZeroCount n f = 0 ↔ IsStandard (cycleGraph (n + 3)) f := by
  rw [cycleZeroCount_eq_zero_iff_zeroGraph_bot]
  constructor
  · intro hz u v huv
    have hn : f u ≠ f v := by
      intro he
      have hh : (zeroGraph (cycleGraph (n + 3)) f).Adj u v := ⟨huv, he⟩
      rw [hz] at hh
      exact hh
    have hle := hf huv
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hn)
    omega
  · intro hs
    ext u v
    constructor
    · rintro ⟨huv, he⟩
      have h := hs huv
      rw [he, sub_self, abs_zero] at h
      omega
    · intro h
      exact False.elim h

/-- Full zero cycle event is exactly the single zero boundary vector when
the cycle is rooted at vertex zero. No independence assumption is used. -/
theorem cycleZeroCount_eq_full_iff_zero (n : ℕ) (f : Fin (n + 3) → ℤ)
    (hroot : f 0 = 0) :
    cycleZeroCount n f = n + 3 ↔ ∀ i, f i = 0 := by
  rw [cycleZeroCount_eq_full_iff_zeroGraph_full]
  constructor
  · intro hz i
    have hr : (zeroGraph (cycleGraph (n + 3)) f).Reachable 0 i := by
      rw [hz]
      exact cycleGraph_connected (n := n + 2) 0 i
    have he := zeroGraph_reachable_value hr
    exact he.symm.trans hroot
  · intro h
    ext u v
    simp [zeroGraph, h]

end GIRW
