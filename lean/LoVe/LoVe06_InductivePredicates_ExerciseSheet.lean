/- Copyright © 2018–2026 Anne Baanen, Alexander Bentkamp, Jasmin Blanchette,
Xavier Généreux, Johannes Hölzl, and Jannis Limperg. See `LICENSE.txt`. -/

import LoVe.LoVe06_InductivePredicates_Demo


/- # LoVe Exercise 6: Inductive Predicates

Replace the placeholders (e.g., `:= sorry`) with your solutions. -/


set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.tacticAnalysis.introMerge false

namespace LoVe


/- ## Question 1: Even and Odd

The `Even` predicate is `True` for even numbers and `False` for odd numbers. -/

#check Even

/- We define `Odd` as the negation of `Even`: -/

def Odd (n : ℕ) : Prop :=
  ¬ Even n

/- 1.1. Prove that 1 is odd and register this fact as a simp rule.

Hint: `cases` or `induction` is useful to reason about hypotheses of the form
`Even …`. -/

@[simp] theorem Odd_1 :
    Odd 1 :=
  by
    rw [Odd]
    intro he1
    cases he1

/- 1.2. Prove that 3 and 5 are odd. -/

theorem Odd_3 :
    Odd 3 :=
  by
    rw [Odd]
    intro he3
    cases he3 with
    | add_two _ he1 =>
      simp at he1
      apply Odd_1 he1

theorem Odd_3' :
    Odd 3 :=
  by
    simp [Odd]
    intro he3
    cases he3 with
    | add_two _ he1 =>
      simp at he1
      revert he1
      exact Odd_1

theorem Odd_5 :
    Odd 5 :=
  by
    rw [Odd]
    intro he5
    cases he5 with
    | add_two _ he3 =>
      simp at he3
      exact Odd_3 he3

#print Not

/- 1.3. Complete the following proof by structural induction. -/

theorem Even_two_times :
    ∀m : ℕ, Even (2 * m)
  | 0     => Even.zero
  | m + 1 =>
    by
      rw [mul_add]
      simp
      apply Even.add_two
      simp [Even_two_times]


/- ## Question 2: Tennis Games

Recall the inductive type of tennis scores from the demo: -/

#check Score
#print Score

/- 2.1. Define an inductive predicate that returns `True` if the server is
ahead of the receiver and that returns `False` otherwise. -/

inductive ServAhead : Score → Prop where
  | vs       : ∀m n : ℕ, m > n → ServAhead (Score.vs m n)
  | advServ  : ServAhead (Score.advServ)
  | gameServ : ServAhead (Score.gameServ)

/- 2.2. Validate your predicate definition by proving the following theorems. -/

theorem ServAhead_vs {m n : ℕ} (hgt : m > n) :
    ServAhead (Score.vs m n) :=
  ServAhead.vs m n hgt

theorem ServAhead_advServ :
    ServAhead Score.advServ :=
  ServAhead.advServ

theorem not_ServAhead_advRecv :
    ¬ ServAhead Score.advRecv :=
  by
    intro h
    cases h

theorem ServAhead_gameServ :
    ServAhead Score.gameServ :=
  ServAhead.gameServ

theorem not_ServAhead_gameRecv :
    ¬ ServAhead Score.gameRecv :=
  by
    intro h
    cases h

/- 2.3. Compare the above theorem statements with your definition. What do you
observe? -/

-- enter your answer here
/-
ServAhead acts like a wrapper (Score → Prop) for the desired constructors from Score.
-/

/- ## Question 3: Binary Trees

3.1. Prove the converse of `IsFull_mirror`. You may exploit already proved
theorems (e.g., `IsFull_mirror`, `mirror_mirror`). -/

#check IsFull_mirror
#check mirror_mirror

theorem mirror_IsFull {α : Type} :
    ∀t : Tree α, IsFull (mirror t) → IsFull t :=
  sorry

/- 3.2. Define a `map` function on binary trees, similar to `List.map`. -/

def Tree.map {α β : Type} (f : α → β) : Tree α → Tree β :=
  sorry

/- 3.3. Prove the following theorem by case distinction. -/

theorem Tree.map_eq_empty_iff {α β : Type} (f : α → β) :
    ∀t : Tree α, Tree.map f t = Tree.nil ↔ t = Tree.nil :=
  sorry

/- 3.4 (**optional**). Prove the following theorem by rule induction. -/

theorem map_mirror {α β : Type} (f : α → β) :
    ∀t : Tree α, IsFull t → IsFull (Tree.map f t) :=
  sorry

end LoVe
