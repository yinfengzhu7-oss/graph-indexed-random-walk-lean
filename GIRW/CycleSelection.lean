import GIRW.CycleGraphRank
import GIRW.TreeColor

namespace GIRW

open SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

theorem walk_color_parity (c : V → Bool) (hc : ProperTwoColor G c)
    {u v : V} (p : G.Walk u v) : p.length % 2 = 0 ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have hne := hc huv
    simp only [Walk.length_cons]
    cases hu : c u <;> cases hv : c v <;> cases hw : c w <;>
      simp_all <;> omega

theorem cycle_embedding_of_cycle {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (n : ℕ) (hn : p.length = n) :
    ∃ e : Fin n ↪ V, (cycleGraph n).map e ≤ G := by
  have hn3 : 2 < n := by have h := hp.three_le_length; omega
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hn3).mpr ⟨v, p, hp, hn⟩
  refine ⟨f.toEmbedding, ?_⟩
  intro a b hab
  obtain ⟨a', b', hab', rfl, rfl⟩ := (map_adj _ _ _ _).mp hab
  exact f.toHom.map_rel' hab'

theorem cyclic_exists_cycle_embedding (hcyc : ¬ G.IsAcyclic) :
    ∃ (n : ℕ) (e : Fin (n + 3) ↪ V), (cycleGraph (n + 3)).map e ≤ G := by
  have hex : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
    by_contra h
    apply hcyc
    intro v p hp
    exact h ⟨v, p, hp⟩
  obtain ⟨v, p, hp⟩ := hex
  have hn : p.length = (p.length - 3) + 3 := by have h := hp.three_le_length; omega
  obtain ⟨e, he⟩ := cycle_embedding_of_cycle p hp (p.length - 3 + 3) hn
  exact ⟨p.length - 3, e, he⟩

theorem bipartite_cyclic_even_embedding (hb : HasBipartition G) (hcyc : ¬ G.IsAcyclic) :
    ∃ (k : ℕ) (e : Fin (2 * k + 4) ↪ V), (cycleGraph (2 * k + 4)).map e ≤ G := by
  have hex : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
    by_contra h
    apply hcyc
    intro v p hp
    exact h ⟨v, p, hp⟩
  obtain ⟨v, p, hp⟩ := hex
  obtain ⟨c, hc⟩ := hb
  have hpar := (walk_color_parity c hc p).mpr rfl
  have hlen := hp.three_le_length
  have hn : p.length = 2 * ((p.length - 4) / 2) + 4 := by omega
  obtain ⟨e, he⟩ := cycle_embedding_of_cycle p hp _ hn
  exact ⟨(p.length - 4) / 2, e, he⟩

theorem nonbipartite_odd_embedding_of_tree
    (T : SimpleGraph V) (hT : T.IsTree) (hTG : T ≤ G)
    (c : V → Bool) (hc : ProperTwoColor T c) (hnb : ¬ HasBipartition G) :
    ∃ (k : ℕ) (e : Fin (2 * k + 3) ↪ V), (cycleGraph (2 * k + 3)).map e ≤ G := by
  have he : ∃ u v, G.Adj u v ∧ c u = c v := by
    by_contra h
    apply hnb
    exact ⟨c, fun {u v} huv heq => h ⟨u, v, huv, heq⟩⟩
  obtain ⟨u, v, huv, heq⟩ := he
  obtain ⟨p, hp⟩ := hT.1.exists_isPath v u
  have hpar := (walk_color_parity c hc p).mpr heq.symm
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv.ne.symm)
  let q : G.Walk u u := .cons huv (p.mapLe hTG)
  have hq : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · dsimp only [q]
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr (hp.mapLe hTG)
    · simp only [q, Walk.length_cons, Walk.length_mapLe]
      omega
  have hlen : q.length = 2 * ((p.length - 2) / 2) + 3 := by
    simp only [q, Walk.length_cons, Walk.length_mapLe]
    omega
  obtain ⟨e, he⟩ := cycle_embedding_of_cycle q hq _ hlen
  exact ⟨(p.length - 2) / 2, e, he⟩

theorem nonbipartite_odd_embedding (hg : G.Connected) (hnb : ¬ HasBipartition G) :
    ∃ (k : ℕ) (e : Fin (2 * k + 3) ↪ V), (cycleGraph (2 * k + 3)).map e ≤ G := by
  obtain ⟨T, hTG, hT⟩ := hg.exists_isTree_le
  exact nonbipartite_odd_embedding_of_tree T hT hTG (treeColor hT) (treeColor_proper hT) hnb

end GIRW
