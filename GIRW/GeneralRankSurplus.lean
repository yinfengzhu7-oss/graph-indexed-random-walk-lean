import GIRW.VertexSeparation

namespace GIRW

open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

def cutComponentSet (G : SimpleGraph V) (v : V) (a : {x : V // x ≠ v}) : Set V :=
  {x | ∃ hx : x ≠ v, (G.induce {x | x ≠ v}).Reachable a ⟨x, hx⟩}

theorem root_not_cutComponentSet (G : SimpleGraph V) (v : V) (a : {x : V // x ≠ v}) :
    v ∉ cutComponentSet G v a := by
  rintro ⟨hv, _⟩
  exact hv rfl

theorem cutComponentSet_edge {v x y : V} {a : {x : V // x ≠ v}}
    (hxy : G.Adj x y) (hy : y ≠ v) (hx : x ∈ cutComponentSet G v a) :
    y ∈ cutComponentSet G v a := by
  rcases hx with ⟨hxn, hreach⟩
  exact ⟨hy, hreach.trans (show (G.induce {x | x ≠ v}).Adj ⟨x, hxn⟩ ⟨y, hy⟩ from hxy).reachable⟩

/-- The two sides obtained by taking one component of `G-v`, putting the cut
vertex back on each side, and collecting every other component on the right. -/
def cutSeparation (G : SimpleGraph V) (v : V) (a : {x : V // x ≠ v}) : VertexSeparation G v where
  left := {x | x = v ∨ x ∈ cutComponentSet G v a}
  right := (cutComponentSet G v a)ᶜ
  left_root := Or.inl rfl
  right_root := root_not_cutComponentSet G v a
  cover x := by
    by_cases hx : x ∈ cutComponentSet G v a
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  overlap x hl hr := by
    rcases hl with h | h
    · exact h
    · exact False.elim (hr h)
  left_closed := by
    rintro x y hxy hx hxn
    by_cases hy : y = v
    · exact Or.inl hy
    · exact Or.inr (cutComponentSet_edge hxy hy (hx.resolve_left hxn))
  right_closed := by
    intro x y hxy hx hxn hy
    exact hx (cutComponentSet_edge hxy.symm hxn hy)

theorem card_set_lt_of_missing [Fintype V] (S : Set V) (x : V) (hx : x ∉ S) :
    Nat.card S < Nat.card V := by
  have hi : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  have hn : ¬ Function.Surjective (Subtype.val : S → V) := by
    intro hs
    obtain ⟨y, hy⟩ := hs x
    exact hx (hy ▸ y.property)
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective _ hi hn

theorem exists_smaller_cutSeparation [Fintype V] (hn : 3 ≤ Nat.card V) (v : V)
    (hdel : ¬ (G.induce {x | x ≠ v}).Connected) :
    ∃ s : VertexSeparation G v, Nat.card s.left < Nat.card V ∧ Nat.card s.right < Nat.card V := by
  obtain ⟨a, han, _⟩ := exists_vertex_outside_pair hn v v
  letI : Nonempty {x : V // x ≠ v} := ⟨⟨a, han⟩⟩
  have hpair : ∃ a b : {x : V // x ≠ v}, ¬ (G.induce {x | x ≠ v}).Reachable a b := by
    by_contra hp
    apply hdel
    refine { preconnected := ?_, nonempty := ⟨⟨a, han⟩⟩ }
    intro a b
    by_contra hab
    exact hp ⟨a, b, hab⟩
  obtain ⟨a, b, hab⟩ := hpair
  refine ⟨cutSeparation G v a, ?_, ?_⟩
  · apply card_set_lt_of_missing _ b.val
    rintro (hb | ⟨hb, hr⟩)
    · exact b.property hb
    · exact hab hr
  · apply card_set_lt_of_missing _ a.val
    intro ha
    exact ha ⟨a.property, .rfl⟩

theorem card_three_le_of_not_acyclic [Fintype V] (hcycle : ¬ G.IsAcyclic) : 3 ≤ Nat.card V := by
  by_contra hn
  apply hcycle
  apply SimpleGraph.IsAcyclic.of_card_le_two
  rw [ENat.card_eq_coe_fintype_card]
  have hc : Fintype.card V ≤ 2 := by rw [← Nat.card_eq_fintype_card]; omega
  exact_mod_cast hc

/-- Lemma 5.3 on every connected graph containing a cycle. Strong induction
at cut vertices replaces the manuscript's simultaneous decomposition into all
blocks; the proved sample-product and graphic-rank identities make this the
same additive argument. -/
theorem lazyRankSurplus_not_acyclic [Fintype V] (hc : G.Connected) (o : V)
    (hcycle : ¬ G.IsAcyclic) :
    2 / (7 * (Nat.card V - 1 : ℕ) : ℝ) ≤ lazyRankSurplus G hc o := by
  have main : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W)
      (hconn : H.Connected) (r : W), Nat.card W = n → ¬ H.IsAcyclic →
      2 / (7 * (Nat.card W - 1 : ℕ) : ℝ) ≤ lazyRankSurplus H hconn r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W instW H hconn r hn hcyc
      have hcard := card_three_le_of_not_acyclic hcyc
      by_cases hdel : ∀ v, (H.induce {x | x ≠ v}).Connected
      · exact lazyRankSurplus_vertex_two_connected hconn r hcard hdel
      · have hex : ∃ v, ¬ (H.induce {x | x ≠ v}).Connected := by
          by_contra hh
          apply hdel
          intro v
          by_contra hv
          exact hh ⟨v, hv⟩
        obtain ⟨v, hv⟩ := hex
        obtain ⟨s, hlcard, hrcard⟩ := exists_smaller_cutSeparation hcard v hv
        rw [lazyRankSurplus_reroot H hconn r v, s.lazyRankSurplus_add hconn]
        rcases s.not_acyclic_side hconn hcyc with hlcyc | hrcyc
        · have hleft := ih (Nat.card s.left) (by omega) s.left s.leftGraph
            (s.left_connected hconn) s.leftRoot rfl hlcyc
          have hleftcard := card_three_le_of_not_acyclic hlcyc
          have hdleft : (0 : ℝ) < 7 * (Nat.card s.left - 1 : ℕ) := by
            exact_mod_cast (by omega : 0 < 7 * (Nat.card s.left - 1))
          have hdle : (7 * (Nat.card s.left - 1 : ℕ) : ℝ) ≤
              7 * (Nat.card W - 1 : ℕ) := by exact_mod_cast (by omega :
                7 * (Nat.card s.left - 1) ≤ 7 * (Nat.card W - 1))
          have hcompare := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdleft hdle
          exact (hcompare.trans hleft).trans
            (le_add_of_nonneg_right (lazyRankSurplus_nonneg (s.right_connected hconn) s.rightRoot))
        · have hright := ih (Nat.card s.right) (by omega) s.right s.rightGraph
            (s.right_connected hconn) s.rightRoot rfl hrcyc
          have hrightcard := card_three_le_of_not_acyclic hrcyc
          have hdright : (0 : ℝ) < 7 * (Nat.card s.right - 1 : ℕ) := by
            exact_mod_cast (by omega : 0 < 7 * (Nat.card s.right - 1))
          have hdle : (7 * (Nat.card s.right - 1 : ℕ) : ℝ) ≤
              7 * (Nat.card W - 1 : ℕ) := by exact_mod_cast (by omega :
                7 * (Nat.card s.right - 1) ≤ 7 * (Nat.card W - 1))
          have hcompare := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdright hdle
          exact (hcompare.trans hright).trans
            (le_add_of_nonneg_left (lazyRankSurplus_nonneg (s.left_connected hconn) s.leftRoot))
  exact main (Nat.card V) V G hc o rfl hcycle

theorem lazyRankSurplus_cyclic [Fintype V] (hc : G.Connected) (o : V)
    (hcycle : ∃ (v : V) (p : G.Walk v v), p.IsCycle) :
    2 / (7 * (Nat.card V - 1 : ℕ) : ℝ) ≤ lazyRankSurplus G hc o := by
  apply lazyRankSurplus_not_acyclic hc o
  intro ha
  obtain ⟨v, p, hp⟩ := hcycle
  exact ha p hp

end GIRW
