import GIRW.RangeTransport
import Mathlib.Data.Finset.Sort

namespace GIRW

def heightFromSteps {n : ℕ} (s : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), s i

@[simp] theorem heightFromSteps_zero {n : ℕ} (s : Fin n → ℤ) :
    heightFromSteps s 0 = 0 := by simp [heightFromSteps]

theorem heightFromSteps_succ {n : ℕ} (s : Fin n → ℤ) (k : Fin n) :
    heightFromSteps s k.succ = heightFromSteps s k.castSucc + s k := by
  have hset : Finset.univ.filter (fun i : Fin n => i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin n => i.val < k.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  unfold heightFromSteps
  rw [hset, Finset.sum_insert (by simp)]
  omega

theorem path_standard_of_steps {n : ℕ} (s : Fin n → ℤ) (hs : ∀ i, |s i| = 1) :
    IsStandard (SimpleGraph.pathGraph (n + 1)) (heightFromSteps s) := by
  intro u v huv
  rcases SimpleGraph.pathGraph_adj.mp huv with h | h
  · let k : Fin n := ⟨u.val, by have hv := v.isLt; omega⟩
    have hu : k.castSucc = u := Fin.ext rfl
    have hv : k.succ = v := Fin.ext h
    have he := heightFromSteps_succ s k
    rw [hu, hv] at he
    rw [he, show heightFromSteps s u - (heightFromSteps s u + s k) = -s k by omega,
      abs_neg, hs]
  · let k : Fin n := ⟨v.val, by have hu := u.isLt; omega⟩
    have hv : k.castSucc = v := Fin.ext rfl
    have hu : k.succ = u := Fin.ext h
    have he := heightFromSteps_succ s k
    rw [hu, hv] at he
    rw [he, add_sub_cancel_left, hs]

def pathSteps {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin n) : ℤ :=
  f i.succ - f i.castSucc

@[simp] theorem pathSteps_heightFromSteps {n : ℕ} (s : Fin n → ℤ) :
    pathSteps (heightFromSteps s) = s := by
  funext i
  simp [pathSteps, heightFromSteps_succ]

theorem heightFromSteps_pathSteps {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : f 0 = 0) :
    heightFromSteps (pathSteps f) = f := by
  funext i
  induction i using Fin.induction with
  | zero => simpa using hf.symm
  | succ i ih =>
    rw [heightFromSteps_succ, ih]
    simp [pathSteps]

def UnitStep := {z : ℤ // |z| = 1}

def unitStepBoolEquiv : UnitStep ≃ Bool where
  toFun z := decide (z.val = 1)
  invFun b := ⟨if b then 1 else -1, by cases b <;> decide⟩
  left_inv z := by
    apply Subtype.ext
    have hb := abs_le.mp z.property.le
    have hn : z.val ≠ 0 := by intro hz; have h := z.property; simp [hz] at h
    by_cases h : z.val = 1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  right_inv b := by cases b <;> decide

def pathStandardStepsEquiv (n : ℕ) :
    RootedStandard (SimpleGraph.pathGraph (n + 1)) 0 ≃ (Fin n → UnitStep) where
  toFun f i := ⟨pathSteps f.val i, by
    apply f.property.1
    apply SimpleGraph.pathGraph_adj.mpr
    exact Or.inr rfl⟩
  invFun s := ⟨heightFromSteps (fun i => (s i).val),
    path_standard_of_steps _ (fun i => (s i).property), heightFromSteps_zero _⟩
  left_inv f := by
    apply Subtype.ext
    exact heightFromSteps_pathSteps f.val f.property.2
  right_inv s := by
    funext i
    apply Subtype.ext
    exact congrFun (pathSteps_heightFromSteps (fun j => (s j).val)) i

def pathStandardBoolEquiv (n : ℕ) :
    RootedStandard (SimpleGraph.pathGraph (n + 1)) 0 ≃ (Fin n → Bool) :=
  (pathStandardStepsEquiv n).trans (Equiv.piCongrRight fun _ => unitStepBoolEquiv)

theorem path_standard_card (n : ℕ) :
    Nat.card (RootedStandard (SimpleGraph.pathGraph (n + 1)) 0) = 2 ^ n := by
  rw [Nat.card_congr (pathStandardBoolEquiv n), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

def boolStep (b : Bool) : ℤ := if b then 1 else -1

noncomputable def boolWalkRange {n : ℕ} (s : Fin n → Bool) : ℤ :=
  heightRange 0 (heightFromSteps (fun i => boolStep (s i)))

/-- The path sample space really is the uniformly sampled simple random walk. -/
theorem path_expectation_eq_binary_average (n : ℕ) :
    standardExpectation (SimpleGraph.pathGraph (n + 1)) (SimpleGraph.pathGraph_connected n) 0 =
      (∑ s : Fin n → Bool, (boolWalkRange s : ℝ)) / (2 : ℝ) ^ n := by
  classical
  let := rootedStandard_finite (SimpleGraph.pathGraph_connected n) (0 : Fin (n + 1))
  let : Fintype (RootedStandard (SimpleGraph.pathGraph (n + 1)) 0) := Fintype.ofFinite _
  have hsum : (∑ s : Fin n → Bool, (boolWalkRange s : ℝ)) =
      ∑ f : RootedStandard (SimpleGraph.pathGraph (n + 1)) 0,
        (heightRange 0 f.val : ℝ) := by
    apply Fintype.sum_equiv (pathStandardBoolEquiv n).symm
    intro s
    rfl
  unfold standardExpectation
  rw [← hsum, ← Nat.card_eq_fintype_card, path_standard_card]
  norm_cast

theorem path_standard_iff_steps {n : ℕ} (f : Fin (n + 1) → ℤ) :
    IsStandard (SimpleGraph.pathGraph (n + 1)) f ↔ ∀ i : Fin n, |pathSteps f i| = 1 := by
  constructor
  · intro hf i
    exact hf (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
  · intro hs u v huv
    rcases SimpleGraph.pathGraph_adj.mp huv with h | h
    · let k : Fin n := ⟨u.val, by have hv := v.isLt; omega⟩
      have hu : k.castSucc = u := Fin.ext rfl
      have hv : k.succ = v := Fin.ext h
      have he := hs k
      simpa [pathSteps, hu, hv, abs_sub_comm] using he
    · let k : Fin n := ⟨v.val, by have hu := u.isLt; omega⟩
      have hv : k.castSucc = v := Fin.ext rfl
      have hu : k.succ = u := Fin.ext h
      have he := hs k
      simpa [pathSteps, hu, hv] using he

def extendPath {n : ℕ} (f : RootedStandard (SimpleGraph.pathGraph (n + 1)) 0)
    (s : UnitStep) : RootedStandard (SimpleGraph.pathGraph (n + 2)) 0 := by
  refine ⟨Fin.snoc f.val (f.val (Fin.last n) + s.val), ?_, ?_⟩
  · apply (path_standard_iff_steps _).mpr
    intro i
    induction i using Fin.lastCases with
    | last => simpa [pathSteps] using s.property
    | cast i =>
      simpa only [pathSteps, Fin.succ_castSucc, Fin.snoc_castSucc] using
        (path_standard_iff_steps f.val).mp f.property.1 i
  · simpa using f.property.2

def restrictPath {n : ℕ} (f : RootedStandard (SimpleGraph.pathGraph (n + 2)) 0) :
    RootedStandard (SimpleGraph.pathGraph (n + 1)) 0 := by
  refine ⟨fun i => f.val i.castSucc, ?_, ?_⟩
  · intro u v huv
    apply f.property.1
    simpa only [SimpleGraph.pathGraph_adj, Fin.val_castSucc] using
      SimpleGraph.pathGraph_adj.mp huv
  · simpa using f.property.2

@[simp] theorem extendPath_castSucc {n : ℕ}
    (f : RootedStandard (SimpleGraph.pathGraph (n + 1)) 0) (s : UnitStep) (i : Fin (n + 1)) :
    (extendPath f s).val i.castSucc = f.val i := by simp [extendPath]

@[simp] theorem extendPath_last {n : ℕ}
    (f : RootedStandard (SimpleGraph.pathGraph (n + 1)) 0) (s : UnitStep) :
    (extendPath f s).val (Fin.last (n + 1)) = f.val (Fin.last n) + s.val := by simp [extendPath]

@[simp] theorem restrictPath_extendPath {n : ℕ}
    (f : RootedStandard (SimpleGraph.pathGraph (n + 1)) 0) (s : UnitStep) :
    restrictPath (extendPath f s) = f := by
  apply Subtype.ext
  funext i
  exact extendPath_castSucc f s i

def lastPathStep {n : ℕ} (f : RootedStandard (SimpleGraph.pathGraph (n + 2)) 0) : UnitStep :=
  ⟨f.val (Fin.last (n + 1)) - f.val (Fin.last n).castSucc,
    f.property.1 (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))⟩

@[simp] theorem extendPath_restrictPath {n : ℕ}
    (f : RootedStandard (SimpleGraph.pathGraph (n + 2)) 0) :
    extendPath (restrictPath f) (lastPathStep f) = f := by
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [extendPath_last]
    simp [lastPathStep, restrictPath]
  | cast i =>
    rw [extendPath_castSucc]
    rfl

def pathLastStepEquiv (n : ℕ) :
    RootedStandard (SimpleGraph.pathGraph (n + 2)) 0 ≃
      RootedStandard (SimpleGraph.pathGraph (n + 1)) 0 × UnitStep where
  toFun f := (restrictPath f, lastPathStep f)
  invFun fs := extendPath fs.1 fs.2
  left_inv := extendPath_restrictPath
  right_inv fs := by
    apply Prod.ext
    · exact restrictPath_extendPath fs.1 fs.2
    · apply Subtype.ext
      simp [lastPathStep]

end GIRW
