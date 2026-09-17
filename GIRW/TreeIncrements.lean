import GIRW.GraphModel
import GIRW.GraphicRank
import GIRW.LazyPath

namespace GIRW

open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V}

def dartIntegral (D : G.Dart → ℤ) : {u v : V} → G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) h p => D ⟨(u, w), h⟩ + dartIntegral D p

theorem dartIntegral_concat (D : G.Dart → ℤ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    dartIntegral D (p.concat h) = dartIntegral D p + D ⟨(v, w), h⟩ := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat, dartIntegral]
  | @cons a b c hab p ih =>
    change D ⟨(a, b), hab⟩ + dartIntegral D (p.concat h) = _
    rw [ih h]
    simp only [dartIntegral]
    ring

noncomputable def treeRootPath (hT : G.IsTree) (o v : V) : G.Walk o v :=
  Classical.choose (hT.1.exists_isPath o v)

theorem treeRootPath_isPath (hT : G.IsTree) (o v : V) : (treeRootPath hT o v).IsPath :=
  Classical.choose_spec (hT.1.exists_isPath o v)

theorem treeRootPath_self (hT : G.IsTree) (o : V) : treeRootPath hT o o = .nil := by
  exact Subtype.mk.inj ((hT.2.subsingleton_path o o).elim
    (⟨_, treeRootPath_isPath hT o o⟩ : G.Path o o) ⟨.nil, by simp⟩)

noncomputable def treePotential (hT : G.IsTree) (o : V) (D : G.Dart → ℤ) (v : V) : ℤ :=
  dartIntegral D (treeRootPath hT o v)

theorem treePotential_root (hT : G.IsTree) (o : V) (D : G.Dart → ℤ) :
    treePotential hT o D o = 0 := by rw [treePotential, treeRootPath_self]; rfl

theorem treePotential_difference (hT : G.IsTree) (o : V) (D : G.Dart → ℤ)
    (hD : ∀ e : G.Dart, D e.symm = -D e) {u v : V} (huv : G.Adj u v) :
    treePotential hT o D v - treePotential hT o D u = D ⟨(u, v), huv⟩ := by
  classical
  by_cases hu : u ∈ (treeRootPath hT o v).support
  · have hp := hT.2.path_concat (treeRootPath_isPath hT o u) (treeRootPath_isPath hT o v) huv hu
    unfold treePotential
    rw [hp, dartIntegral_concat]
    ring
  · have hv := hT.2.mem_support_of_ne_mem_support_of_adj_of_isPath
      (treeRootPath_isPath hT o u) (treeRootPath_isPath hT o v) huv hu
    have hp := hT.2.path_concat (treeRootPath_isPath hT o v) (treeRootPath_isPath hT o u) huv.symm hv
    unfold treePotential
    rw [hp, dartIntegral_concat]
    have he := hD (⟨(u, v), huv⟩ : G.Dart)
    change D ⟨(v, u), huv.symm⟩ = -D ⟨(u, v), huv⟩ at he
    rw [he]
    ring

theorem dartIntegral_gradient (f : V → ℤ) {u v : V} (p : G.Walk u v) :
    dartIntegral (fun e => f e.snd - f e.fst) p = f v - f u := by
  induction p with
  | nil => simp [dartIntegral]
  | cons h p ih => simp only [dartIntegral, ih]; ring

theorem exists_edgeDart (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | hf u v => exact ⟨⟨(u, v), he⟩, rfl⟩

noncomputable def edgeDart (e : G.edgeSet) : G.Dart := Classical.choose (exists_edgeDart e)

theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.val :=
  Classical.choose_spec (exists_edgeDart e)

def dartEdge (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

theorem dartEdge_symm (d : G.Dart) : dartEdge d.symm = dartEdge d := by
  apply Subtype.ext
  exact d.edge_symm

theorem dartEdge_edgeDart (e : G.edgeSet) : dartEdge (edgeDart e) = e := by
  apply Subtype.ext
  exact edgeDart_edge e

noncomputable def orientEdgeValues (z : G.edgeSet → ℤ) (d : G.Dart) : ℤ :=
  if d = edgeDart (dartEdge d) then z (dartEdge d) else -z (dartEdge d)

theorem orientEdgeValues_symm (z : G.edgeSet → ℤ) (d : G.Dart) :
    orientEdgeValues z d.symm = -orientEdgeValues z d := by
  classical
  unfold orientEdgeValues
  rw [dartEdge_symm]
  by_cases hd : d = edgeDart (dartEdge d)
  · have hn : d.symm ≠ edgeDart (dartEdge d) := by rw [← hd]; exact d.symm_ne
    simp only [if_pos hd, if_neg hn]
  · have hsame : d.edge = (edgeDart (dartEdge d)).edge := (edgeDart_edge (dartEdge d)).symm
    have hr : d = (edgeDart (dartEdge d)).symm := (SimpleGraph.dart_edge_eq_iff _ _).mp hsame |>.resolve_left hd
    have he : d.symm = edgeDart (dartEdge d) :=
      (congrArg SimpleGraph.Dart.symm hr).trans (SimpleGraph.Dart.symm_symm _)
    simp only [if_neg hd, if_pos he, neg_neg]

theorem orientEdgeValues_at_edgeDart (z : G.edgeSet → ℤ) (e : G.edgeSet) :
    orientEdgeValues z (edgeDart e) = z e := by
  simp [orientEdgeValues, dartEdge_edgeDart]

theorem orientEdgeValues_abs (z : G.edgeSet → ℤ) (d : G.Dart) :
    |orientEdgeValues z d| = |z (dartEdge d)| := by
  unfold orientEdgeValues
  split_ifs <;> simp

theorem orientEdgeValues_gradient (f : V → ℤ) (d : G.Dart) :
    orientEdgeValues (fun e => f (edgeDart e).snd - f (edgeDart e).fst) d = f d.snd - f d.fst := by
  classical
  have hsame : d.edge = (edgeDart (dartEdge d)).edge := (edgeDart_edge (dartEdge d)).symm
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp hsame with hd | hd
  · unfold orientEdgeValues
    rw [if_pos hd]
    dsimp only
    rw [← congrArg (fun e : G.Dart => e.snd) hd, ← congrArg (fun e : G.Dart => e.fst) hd]
  · have hne : d ≠ edgeDart (dartEdge d) := by
      intro h
      have hs : (edgeDart (dartEdge d)).symm = edgeDart (dartEdge d) := hd.symm.trans h
      exact (edgeDart (dartEdge d)).symm_ne hs
    unfold orientEdgeValues
    rw [if_neg hne]
    conv_rhs => rw [hd]
    change -(f (edgeDart (dartEdge d)).snd - f (edgeDart (dartEdge d)).fst) =
      f (edgeDart (dartEdge d)).fst - f (edgeDart (dartEdge d)).snd
    ring

noncomputable def treeFromEdgeSteps (hT : G.IsTree) (o : V)
    (z : G.edgeSet → {k : ℤ // |k| ≤ 1}) : RootedLazy G o := by
  let D := orientEdgeValues (fun e => (z e).val)
  refine ⟨treePotential hT o D, ?_, treePotential_root hT o D⟩
  intro u v huv
  rw [abs_sub_comm, treePotential_difference hT o D (orientEdgeValues_symm _) huv,
    orientEdgeValues_abs]
  exact (z _).property

noncomputable def treeToEdgeSteps (f : RootedLazy G o) : G.edgeSet → {k : ℤ // |k| ≤ 1} :=
  fun e => ⟨f.val (edgeDart e).snd - f.val (edgeDart e).fst, f.property.1 (edgeDart e).adj.symm⟩

/-- A tree's rooted lazy functions are in bijection with independently chosen
increments on its actual edges.  The inverse integrates along unique root paths. -/
noncomputable def treeLazyEdgeEquiv (hT : G.IsTree) (o : V) :
    RootedLazy G o ≃ (G.edgeSet → {k : ℤ // |k| ≤ 1}) where
  toFun := treeToEdgeSteps
  invFun := treeFromEdgeSteps hT o
  left_inv f := by
    apply Subtype.ext
    funext v
    change dartIntegral
      (orientEdgeValues (fun e => f.val (edgeDart e).snd - f.val (edgeDart e).fst))
      (treeRootPath hT o v) = f.val v
    have he : orientEdgeValues (fun e => f.val (edgeDart e).snd - f.val (edgeDart e).fst) =
        fun e : G.Dart => f.val e.snd - f.val e.fst := by
      funext e
      exact orientEdgeValues_gradient f.val e
    rw [he, dartIntegral_gradient, f.property.2, sub_zero]
  right_inv z := by
    funext e
    apply Subtype.ext
    change treePotential hT o (orientEdgeValues (fun e => (z e).val)) (edgeDart e).snd -
      treePotential hT o (orientEdgeValues (fun e => (z e).val)) (edgeDart e).fst = (z e).val
    rw [treePotential_difference hT o _ (orientEdgeValues_symm _) (edgeDart e).adj]
    have he : (⟨((edgeDart e).fst, (edgeDart e).snd), (edgeDart e).adj⟩ : G.Dart) = edgeDart e :=
      SimpleGraph.Dart.ext _ _ rfl
    rw [he, orientEdgeValues_at_edgeDart]

noncomputable def treeLazyOptionEquiv (hT : G.IsTree) (o : V) :
    RootedLazy G o ≃ (G.edgeSet → Option Bool) :=
  (treeLazyEdgeEquiv hT o).trans (Equiv.piCongrRight fun _ => lazyStepEquiv)

theorem treeLazyOptionEquiv_eq_none (hT : G.IsTree) (o : V) (f : RootedLazy G o)
    (e : G.edgeSet) :
    treeLazyOptionEquiv hT o f e = none ↔ f.val (edgeDart e).snd = f.val (edgeDart e).fst := by
  change (if f.val (edgeDart e).snd - f.val (edgeDart e).fst = 0 then none else
    some (decide (f.val (edgeDart e).snd - f.val (edgeDart e).fst = 1))) = none ↔ _
  split_ifs with h <;> simp_all [sub_eq_zero]

noncomputable def nonzeroCount {E : Type*} [Fintype E] (s : E → Option Bool) : ℕ :=
  (Finset.univ.filter (fun e => (s e).isSome)).card

end GIRW
