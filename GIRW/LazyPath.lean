import GIRW.PathRange

namespace GIRW

open scoped Classical

def wordHeight : {n : ℕ} → (Fin n → ℤ) → Fin (n + 1) → ℤ
  | 0, _ => fun _ => 0
  | _ + 1, s => Fin.cons 0 (fun i => s 0 + wordHeight (fun j => s j.succ) i)

@[simp] theorem wordHeight_zero {n : ℕ} (s : Fin n → ℤ) : wordHeight s 0 = 0 := by
  cases n <;> simp [wordHeight]

theorem wordHeight_steps {n : ℕ} (s : Fin n → ℤ) : pathSteps (wordHeight s) = s := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    induction i using Fin.cases with
    | zero => simp [pathSteps, wordHeight, wordHeight_zero]
    | succ i =>
      have h := congrFun (ih (fun j => s j.succ)) i
      simpa only [pathSteps, wordHeight, Fin.cons_succ, Fin.castSucc_succ,
        add_sub_add_left_eq_sub] using h

theorem wordHeight_eq_heightFromSteps {n : ℕ} (s : Fin n → ℤ) :
    wordHeight s = heightFromSteps s := by
  simpa only [wordHeight_steps] using
    (heightFromSteps_pathSteps (wordHeight s) (wordHeight_zero s)).symm

def wordLo : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, s => min 0 (s 0 + wordLo (fun i => s i.succ))

def wordHi : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, s => max 0 (s 0 + wordHi (fun i => s i.succ))

theorem wordLo_nonpos {n : ℕ} (s : Fin n → ℤ) : wordLo s ≤ 0 := by
  cases n
  · rfl
  · exact min_le_left _ _

theorem wordHi_nonneg {n : ℕ} (s : Fin n → ℤ) : 0 ≤ wordHi s := by
  cases n
  · rfl
  · exact le_max_left _ _

theorem Extrema.cons {n : ℕ} {f : Fin n → ℤ} {lo hi : ℤ}
    (he : Extrema f lo hi) (z : ℤ) :
    Extrema (Fin.cons z f) (min z lo) (max z hi) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact min_le_left _ _
    | succ i => exact (min_le_right _ _).trans (he.lower i)
  · intro i
    induction i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ i => exact (he.upper i).trans (le_max_right _ _)
  · rcases le_total z lo with h | h
    · exact ⟨0, by simp [min_eq_left h]⟩
    · obtain ⟨i, hi⟩ := he.attains_lower
      exact ⟨i.succ, by simp [hi, min_eq_right h]⟩
  · rcases le_total hi z with h | h
    · exact ⟨0, by simp [max_eq_left h]⟩
    · obtain ⟨i, hi⟩ := he.attains_upper
      exact ⟨i.succ, by simp [hi, max_eq_right h]⟩

theorem word_extrema {n : ℕ} (s : Fin n → ℤ) :
    Extrema (wordHeight s) (wordLo s) (wordHi s) := by
  induction n with
  | zero => exact ⟨fun _ => le_rfl, fun _ => le_rfl, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ n ih =>
    have he := (ih (fun j => s j.succ)).add_const (s 0)
    have he' : Extrema (fun i => s 0 + wordHeight (fun j => s j.succ) i)
        (s 0 + wordLo (fun j => s j.succ))
        (s 0 + wordHi (fun j => s j.succ)) := by
      simpa only [add_comm] using he
    exact he'.cons 0

def wordRange {n : ℕ} (s : Fin n → ℤ) : ℤ := wordHi s - wordLo s

theorem heightRange_word {n : ℕ} (s : Fin n → ℤ) :
    heightRange 0 (heightFromSteps s) = wordRange s := by
  rw [← wordHeight_eq_heightFromSteps]
  exact heightRange_eq_of_extrema 0 (word_extrema s)

def lazyStep (s : Option Bool) : ℤ := match s with
  | none => 0
  | some b => boolStep b

theorem lazyStep_bound (s : Option Bool) : |lazyStep s| ≤ 1 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

theorem path_lazy_of_steps {n : ℕ} (s : Fin n → ℤ) (hs : ∀ i, |s i| ≤ 1) :
    IsLazy (SimpleGraph.pathGraph (n + 1)) (heightFromSteps s) := by
  intro u v huv
  rcases SimpleGraph.pathGraph_adj.mp huv with h | h
  · let k : Fin n := ⟨u.val, by have hv := v.isLt; omega⟩
    have hu : k.castSucc = u := Fin.ext rfl
    have hv : k.succ = v := Fin.ext h
    have he := heightFromSteps_succ s k
    rw [hu, hv] at he
    rw [he, show heightFromSteps s u - (heightFromSteps s u + s k) = -s k by omega,
      abs_neg]
    exact hs k
  · let k : Fin n := ⟨v.val, by have hu := u.isLt; omega⟩
    have hv : k.castSucc = v := Fin.ext rfl
    have hu : k.succ = u := Fin.ext h
    have he := heightFromSteps_succ s k
    rw [hu, hv] at he
    rw [he, add_sub_cancel_left]
    exact hs k

def lazyStepEquiv : {z : ℤ // |z| ≤ 1} ≃ Option Bool where
  toFun z := if z.val = 0 then none else some (decide (z.val = 1))
  invFun s := ⟨lazyStep s, lazyStep_bound s⟩
  left_inv z := by
    apply Subtype.ext
    have hz := abs_le.mp z.property
    by_cases h0 : z.val = 0
    · simp [h0, lazyStep]
    · by_cases h1 : z.val = 1
      · simp [h0, h1, lazyStep, boolStep]
      · have hm : z.val = -1 := by omega
        simp [hm, lazyStep, boolStep]
  right_inv s := by
    cases s with
    | none => rfl
    | some b => cases b <;> rfl

def pathLazyStepsEquiv (n : ℕ) :
    RootedLazy (SimpleGraph.pathGraph (n + 1)) 0 ≃ (Fin n → {z : ℤ // |z| ≤ 1}) where
  toFun f i := ⟨pathSteps f.val i,
    f.property.1 (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))⟩
  invFun s := ⟨heightFromSteps (fun i => (s i).val),
    path_lazy_of_steps _ (fun i => (s i).property), heightFromSteps_zero _⟩
  left_inv f := by
    apply Subtype.ext
    exact heightFromSteps_pathSteps f.val f.property.2
  right_inv s := by
    funext i
    apply Subtype.ext
    exact congrFun (pathSteps_heightFromSteps (fun j => (s j).val)) i

def pathLazyOptionEquiv (n : ℕ) :
    RootedLazy (SimpleGraph.pathGraph (n + 1)) 0 ≃ (Fin n → Option Bool) :=
  (pathLazyStepsEquiv n).trans (Equiv.piCongrRight fun _ => lazyStepEquiv)

theorem path_lazy_card (n : ℕ) :
    Nat.card (RootedLazy (SimpleGraph.pathGraph (n + 1)) 0) = 3 ^ n := by
  rw [Nat.card_congr (pathLazyOptionEquiv n), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

def eraseZeroSteps : {n : ℕ} → (Fin n → Option Bool) → (k : ℕ) × (Fin k → Bool)
  | 0, _ => ⟨0, Fin.elim0⟩
  | _ + 1, s =>
    let t := eraseZeroSteps (fun i => s i.succ)
    match s 0 with
    | none => t
    | some b => ⟨t.1 + 1, Fin.cons b t.2⟩

theorem wordHi_erase {n : ℕ} (s : Fin n → Option Bool) :
    wordHi (fun i => lazyStep (s i)) =
      wordHi (fun i => boolStep ((eraseZeroSteps s).2 i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => s i.succ)
    cases hs : s 0 with
    | none =>
      simp only [eraseZeroSteps, hs]
      change max 0 (lazyStep (s 0) + wordHi (fun i => lazyStep (s i.succ))) = _
      rw [hs]
      change max 0 (0 + wordHi (fun i => lazyStep (s i.succ))) = _
      rw [zero_add]
      rw [max_eq_right (wordHi_nonneg _)]
      exact h
    | some b =>
      have he : eraseZeroSteps s =
          ⟨(eraseZeroSteps (fun i => s i.succ)).1 + 1,
            Fin.cons b (eraseZeroSteps (fun i => s i.succ)).2⟩ := by
        unfold eraseZeroSteps
        rw [hs]
      rw [he]
      simp only [wordHi, hs, Fin.cons_zero, Fin.cons_succ]
      rw [h]
      rfl

theorem wordLo_erase {n : ℕ} (s : Fin n → Option Bool) :
    wordLo (fun i => lazyStep (s i)) =
      wordLo (fun i => boolStep ((eraseZeroSteps s).2 i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => s i.succ)
    cases hs : s 0 with
    | none =>
      simp only [eraseZeroSteps, hs]
      change min 0 (lazyStep (s 0) + wordLo (fun i => lazyStep (s i.succ))) = _
      rw [hs]
      change min 0 (0 + wordLo (fun i => lazyStep (s i.succ))) = _
      rw [zero_add]
      rw [min_eq_right (wordLo_nonpos _)]
      exact h
    | some b =>
      have he : eraseZeroSteps s =
          ⟨(eraseZeroSteps (fun i => s i.succ)).1 + 1,
            Fin.cons b (eraseZeroSteps (fun i => s i.succ)).2⟩ := by
        unfold eraseZeroSteps
        rw [hs]
      rw [he]
      simp only [wordLo, hs, Fin.cons_zero, Fin.cons_succ]
      rw [h]
      rfl

theorem lazy_range_erase {n : ℕ} (s : Fin n → Option Bool) :
    heightRange 0 ((pathLazyOptionEquiv n).symm s).val =
      boolWalkRange (eraseZeroSteps s).2 := by
  change heightRange 0 (heightFromSteps (fun i => lazyStep (s i))) = _
  rw [heightRange_word]
  unfold boolWalkRange
  rw [heightRange_word]
  exact congrArg₂ (· - ·) (wordHi_erase s) (wordLo_erase s)

end GIRW
