import LoVe.LoVelib
--set_option autoImplicit false
--set_option linter.unusedVariables false
--set_option linter.unnecessarySeqFocus false
--set_option linter.tacticAnalysis.introMerge false

inductive Sorted : List ℕ → Prop where
  | nil : Sorted []
  | single (x : ℕ) : Sorted [x]
  | two_or_more (x y : ℕ) {zs : List ℕ}
      (hle : x ≤ y)
      (hsorted : Sorted (y :: zs)) :
      Sorted (x :: y :: zs)

def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x ≤ y then
      x :: (y :: ys)
    else
      y :: (insertSorted x ys)

def insertSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (insertSort xs)

#eval insertSort [3, 1, 2]

theorem insertSorted_Sorted :
    ∀x : ℕ, ∀xs : List ℕ,
      Sorted xs → Sorted (insertSorted x xs) :=
  by
    intro x xs h
    induction h with
    | nil =>
      simp [insertSorted]
      exact Sorted.single x
    | single y =>
      simp [insertSorted]
      cases Classical.em (x ≤ y) with
      | inl h =>
        simp [h]
        apply Sorted.two_or_more x y h
        exact Sorted.single y
      | inr h =>
        simp [h]
        apply Sorted.two_or_more y x
        · simp at h
          linarith
        · exact Sorted.single x
    | @two_or_more y z zs hle hsorted ih =>
      have hyzzssorted : Sorted (y :: z :: zs) :=
        Sorted.two_or_more y z hle hsorted
      cases Classical.em (x ≤ y) with
      | inl h =>
        simp [insertSorted, h]
        apply Sorted.two_or_more x y
        · exact h
        · exact hyzzssorted
      | inr h =>
        simp [insertSorted, h]
        cases Classical.em (x ≤ z) with
        | inl h1 =>
          simp [h1]
          apply Sorted.two_or_more
          · simp at h
            linarith
          . apply Sorted.two_or_more
            · exact h1
            · exact hsorted
        | inr h1 =>
          simp [insertSorted, h1] at ih
          simp [h1]
          apply Sorted.two_or_more
          · exact hle
          · exact ih

theorem Sorted_insertSort :
    ∀xs : List ℕ, Sorted (insertSort xs) :=
  by
    intro xs
    induction xs with
    | nil =>
      simp [insertSort]
      exact Sorted.nil
    | cons x xs ih =>
      simp [insertSort, ih, insertSorted_Sorted]

theorem Perm_insertSorted_lem:
    ∀x : ℕ, ∀xs : List ℕ,
      List.Perm (x :: xs) (insertSorted x xs) :=
  by
    intro x xs
    induction xs with
    | nil =>
      apply List.Perm.cons
      exact List.Perm.nil
    | cons y ys ih =>
      have h1 : List.Perm (y :: x :: ys) (y :: (insertSorted x ys)) :=
        List.Perm.cons y ih
      cases Classical.em (x > y) with
      | inl hxgty =>
        rw [insertSorted]
        have h2 : ¬x ≤ y :=
          Nat.not_le_of_gt hxgty
        simp [h2]
        apply List.Perm.trans _ h1
        exact List.Perm.swap y x ys
      | inr hxley =>
        simp at hxley
        simp [insertSorted, hxley]

theorem Perm_insertSorted :
    ∀x : ℕ, ∀ys zs : List ℕ,
      List.Perm ys zs → List.Perm (x :: ys) (insertSorted x zs) :=
  by
    intro x ys zs hyszs
    apply List.Perm.trans
    · apply List.Perm.cons
      exact hyszs
    · apply Perm_insertSorted_lem x zs

theorem Perm_insertSort :
    ∀xs : List ℕ, List.Perm xs (insertSort xs) :=
  by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      apply Perm_insertSorted
      exact ih

theorem insertSort_correct :
    ∀xs : List ℕ,
      Sorted (insertSort xs) ∧ List.Perm xs (insertSort xs) :=
  by
    simp [Sorted_insertSort, Perm_insertSort]

def inList {α : Type} [DecidableEq α] : α → List α → Bool
  | _, [] => false
  | x, (y :: ys) =>
    if x = y then
      true
    else
      inList x ys

#print List.Perm
#eval (List.Perm [1, 2] [2, 1])

#eval inList 1 [3, 1, 2]
