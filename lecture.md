
---

**2026-11-07**

### Review of the chapter 1 (redo) and chapter 2 exercises

Both sheets build clean (`lake build`). The only `sorry`s are the three
intended statement-only theorems: `simplify_correct`, `map_id`, `map_comp`.

- **Ch.1:** all six terms are fine. `projSnd` really is different from
  `projFst`. `someNonsense` ignores `f` and `b`, and the alternative noted
  in the comment also type-checks. The 8-step derivation of `C` is correct:
  every App step uses the same context, and the three Fun steps discharge
  `a`, `b`, `f` from the right of the context, as they should.
- **Ch.2 Q1/Q3:** `pred`, `map`, `map_id` and `map_comp` are all correct.
  `map_comp` is as general as `map` allows: three independent type
  variables. Truly universe-polymorphic statements would need
  `map` itself at `Type u`.
- **Ch.2 Q2.2 `simplify`:** every new rule preserves `eval`. Tested
  exhaustively on all 90,150 expressions of depth ≤ 2 over leaves
  {0, 1, −1, 2, x, z} under 3 environments: no counterexample. Two rules are
  *only* sound because of Lean's totalization convention, so they
  exercise exactly the issue flagged in the ch.2 briefing:
  `e / 0 ↦ 0` (true because `x / 0 = 0` in ℤ, not mathematically) and,
  less obviously, `0 / e ↦ 0`, which is true even when `e` evaluates to 0
  only because of the same convention. Leaving out `0 - e` was correct,
  since subtraction isn't commutative.
- **Nits:** Q2.1 asks "what happens if you divide by zero?". The `#eval`
  shows 0, but write the answer as a comment. Lean style is camelCase for
  defs (`aexpAddXY`, not `aexp_add_xy`), and continuation lines of a theorem
  statement are indented 4 spaces.

---

**2026-11-08**

### Review of the chapter 1 and chapter 2 homework sheets

Both build clean. The only `sorry`s are the five intended statement-only
theorems in ch.2.

- **Ch.1 1.1/1.2:** all seven terms are correct (Lean type-checks them).
  `weakPeirce` is right: the trick is to build `α → β` by sending `a` to
  `f (fun _ ↦ a)`. The constant function `fun _ ↦ a` inhabits
  `((α → β) → α) → α` without using its argument.
- **Ch.1 2.1 (`B`):** correct derivation.
- **Ch.1 2.2 (`S`):** step order and rule use are correct. **Typo in step
  8**: `f : (α → b → γ)` has a lowercase `b`, a term variable rather than a
  type. As written, the judgment isn't well formed. It should be
  `α → β → γ`.
- **Both derivations, a rigour point:** the lambdas lost their binder
  annotations (`fun g ↦ …` instead of `fun g : γ ↦ …`). In the book's
  system, the Fun rule's conclusion is `Γ ⊢ (fun x : σ ↦ t) : σ → τ`, with
  σ read off the binder. Unannotated terms need type *inference*, which is
  a different (and harder) problem. Steps like 7's `fun f g ↦ …` are also
  multi-binder sugar for `fun f : γ → α ↦ fun g : γ ↦ …`. The ch.1 exercise
  version had the annotations. Keep them.
- **Ch.1 naming nit:** the sheet asks for `a : α`, `b : β`, `c : γ`.
  Calling an element of `γ` `g` (in `B`, `nonsense1`, `nonsense3`) makes it
  read like a function.
- **Ch.2:** `snoc`, `minusTwo`, `sum` and all five theorem statements are
  correct. Nits: `append_append` names the *shape* of the statement, not
  the *property*. Lean core and mathlib call it `append_assoc` (cf.
  `List.append_assoc`, `List.reverse_append`). Also add `-- expected:`
  comments to your own `#eval` tests, so a wrong output stands out.

### Q&A: type checking vs. type inference

They are two different *problems* about the same judgment `Γ ⊢ t : σ`:

- **Type checking:** given `Γ`, `t` **and** `σ`, decide whether
  `Γ ⊢ t : σ` is derivable. Output: yes/no.
- **Type inference:** given `Γ` and `t` only, *find* a `σ` with
  `Γ ⊢ t : σ`, or report that none exists. Output: a type.

**Why binder annotations decide which problem you're solving.** With
annotated binders (Church-style λ-calculus, the book's ch.1 system), every
rule is syntax-directed. The type in each conclusion is determined by the
types in the premises, and the Fun rule reads σ off `fun x : σ ↦ t`. So
inference is a simple bottom-up computation, and checking is "infer, then
compare". The term alone determines its derivation.

Unannotated (Curry-style), `fun x ↦ x` has *infinitely many* types: `σ → σ`
for every σ. Nothing in the term tells the Fun rule which σ to use. Then:
- inference must invent an unknown for `x`'s type and solve the constraints
  the term generates by unification. (Hindley–Milner does this for ML and
  returns a principal type `?a → ?a`.)
- a derivation for an unannotated term contains types that aren't in the
  term. It's a certificate for a different system, which is why the
  ch.1 homework derivations should carry annotations.

**What Lean does.** Lean's *elaborator* is bidirectional. When an expected
type is available it pushes it inward (checking mode). Otherwise it infers,
creating metavariables `?m` for anything missing (omitted binder types, `_`,
implicit arguments) and solving them by unification. The output is a fully
annotated Church-style term, and that is all the *kernel* ever sees. Checked
with this repo's toolchain:

    #check fun (x : Nat) ↦ x          -- fun x => x : ℕ → ℕ        (inferred)
    #check fun x ↦ x                  -- fun x => x : ?m.1 → ?m.1  (unsolved metavariable)
    example : Nat → Nat := fun x ↦ x  -- fine: expected type supplies x : ℕ (checking)
    #eval reverse []                  -- error: don't know how to synthesize
                                      --   implicit argument `α`

The last one is exactly why ch.2 HW 4.1 writes `reverse ([] : List ℕ)`.
Your `def B : (α → β) → … := fun h f c ↦ …` also elaborates without
annotations only because the signature supplies the expected type.

(Footnote for the logician: for simple type theory both problems are
decidable, book §1.3. In dependent type theory, checking needs to decide
*definitional equality*, since a term can have type `σ` and be checked
against `σ'` with `σ ≡ σ'` only up to computation. That's where the
difficulty lives. Lean's full defeq is in fact known to be undecidable in
corner cases, and the elaborator/kernel use incomplete but practical
algorithms.)

### Re-check of homework edits

- Ch.1 2.2 (`S`): fixed. Typo gone, all binders annotated and fully
  curried. ✔
- Ch.1 2.1 (`B`): **not yet updated**. It still uses `g : γ` (the term now
  says `c`) and unannotated `fun g ↦ …`, `fun f g ↦ …`.
- Ch.1 names (`c : γ`): fixed. ✔ Ch.2 `append_assoc`, `-- expected:`
  comments: fixed. ✔ Both sheets still build clean.

- Ch.1 2.1 (`B`): fixed on the third pass. Renamed to `c : γ`, binders
  annotated, and the body in steps 6–8 corrected from `h (f g)` to
  `h (f c)`. (The leftover `g` was a free variable, so those three
  judgments weren't derivable.) ✔ **Chapters 1–2 closed.**

---

**2026-11-08**

## Chapter 3: Backward Proofs

(Book pp.23–36.) You know backward proof, natural deduction and
intro/elim rules cold, so this briefing covers only Lean's *mechanics* and
the places where your HOL4 instincts will mislead you. Every behavioural
claim below was checked against this repo's toolchain.

**1. Definitional equality lives inside the logic.** This is the biggest
change from HOL4. In HOL4 a definition is just a theorem you rewrite with,
and `REFL_TAC` needs α-equivalence. In Lean, `rfl`, `exact`, `apply` and
unification all work *up to computation*: β, δ (unfold definitions),
ι (match/recursor reduction), ζ (`let`), η. So
`example : add 2 2 = 4 := by rfl` goes through with no lemmas at all.
"By definition" steps cost nothing. The flip side is that `exact h` can
succeed even when the goal and `h` look different on screen.

**2. Tactics build proof terms. The goal *is* a typed hole.** If you think
in Agda terms: `Γ ⊢ P` is a metavariable `?g : P` in context `Γ`.
- `intro h` fills it with `fun h ↦ ?g'`.
- `apply f` fills it with `f ?_ … ?_`, and each `?_` becomes a new goal.
- `exact t` fills it completely.
- That's why `→` and `∀` have no named intro/elim rules (book p.30). They
  are both function types (Π-types). Introduction is `fun`, elimination
  is application, so `h 5` instantiates `h : ∀n, f n = n`.
- `¬a` is literally `a → False`, so `intro` works on a `¬` goal directly.
  You don't need `rw [Not]`.
- Ch.4 (propositions as types) makes this official. For now, read every
  tactic as "which term does this build?".

**3. False friends from HOL4.**
- **Lean `rw` is NOT HOL4 `rw`.** HOL4's `rw[]` is simp-based and
  exhaustive. Lean's `rw [h]` finds the *first* subterm matching `h`'s
  left-hand side, fixes `h`'s variables to that instance, rewrites every
  occurrence of *that instance*, and then tries only a cheap
  (reducible-transparency) `rfl`. Two checked consequences:
  - With `hf : ∀x, f x = x` on the goal `f a + f b = a + b`, `rw [hf]`
    rewrites `f a` only. You are left with `a + f b = a + b`.
  - With `h : n = 0`, `rw [h]` turns `add n 0 = 0` into `add 0 0 = 0` and
    stops. The cheap `rfl` won't unfold `add`. (The book's "will also apply
    `rfl`" means only this cheap version.)
  To rewrite at a particular spot, instantiate the lemma yourself, e.g.
  `rw [mul_comm _ l]`. Exercise 2.3 is built around exactly this.
- **Lean `simp` is the closer analogue of HOL4 `simp[]`/`rw[]`.** It
  rewrites to a normal form using the simp set plus whatever you list.
  Writing a definition's name, as in `simp [add]`, adds its defining
  equations. It does **not** use hypotheses unless you give them
  (`simp [h]`, `simp [*]`, `simp [*] at *`). A `simp` that changes nothing
  is an **error** ("simp made no progress"), not a no-op.
- Rough correspondences: `intro` ≈ `gen_tac`/`disch_tac`; `apply` ≈
  `irule`/`MATCH_MP_TAC`, but up to definitional equality; `exact` ≈
  `ACCEPT_TAC`; `assumption` ≈ `first_assum ACCEPT_TAC`.

**4. Metavariables in goals and unsafe `apply`.** `apply And.right` on
`⊢ b` gives `⊢ ?left.a ∧ b`. The `?left.a` is an unknown that the next
`exact hab` fills by unification. You may also see stray `⊢ Prop` goals
for such unknowns. Ignore them; they disappear once the unknown is filled.
To avoid metavariables altogether, take a small forward step:
`exact And.right hab`. `apply`, `Or.inl`/`Or.inr` and `Exists.intro` are
unsafe: they can leave you with a goal you can't prove, so backtrack.

**5. Syntax and layout.**
- Tactic blocks are whitespace-sensitive: one tactic per line, all at the
  same column under `by`.
- `·` focuses on the first goal and **must close it**. If it doesn't, you
  get an error at the bullet. Use bullets whenever more than one goal is
  open.
- Induction: `induction n with | zero => … | succ n' ih => …`. The case
  labels are constructor names. Note that the goals display as `0` and
  `n' + 1`, *not* `Nat.zero` and `Nat.succ n'` as the book text shows.
- `trace_state` prints the goals mid-proof. That's useful when you read
  errors from `lake build` rather than from VS Code's info view.

**6. Induction heuristic (the book's, and it's right).** Do induction on
the argument the function recurses on. In this book `add` and `mul`
recurse on their **second** argument. If the base case is hard, you
probably picked the wrong variable or need a lemma first. That's why the
sheet asks for `mul_zero` and `mul_succ` before `mul_comm`.

**Task:** `lean/LoVe/LoVe03_BackwardProofs_ExerciseSheet.lean`.
- Q1: connectives, using basic tactics only. 1.3 `forall_and` is flagged
  as tricky.
- Q2: induction on `mul`: `mul_zero`, `mul_succ`, `mul_comm`, `mul_assoc`,
  then `add_mul` by `rw`.
- Q3 (optional, recommended for you as a logician): EM → Peirce → DN,
  without `Classical`.
Build with `lake build LoVe.LoVe03_BackwardProofs_ExerciseSheet`.

---

**2026-11-22**

### Review of the chapter 3 homework sheet

Builds clean and `sorry`-free. `#print axioms` on `EM_of_DN`,
`EM_of_Peirce`, `Peirce_of_DN`, `DN_of_EM`, `herman` and `weak_peirce`
reports **no axioms at all**: no `sorryAx`, no `Classical.choice`, no
`propext`. So the whole EM/Peirce/DN equivalence was proved
intuitionistically, as the sheet intends. The ch.3 exercise sheet is also
`sorry`-free.

- `EM_of_DN`: the standard proof, with the key move of using
  `hnaa : ¬(a ∨ ¬a)` twice. The part after `apply dn` is an intuitionistic
  proof of `¬¬(a ∨ ¬a)`. `herman` (`¬¬(¬¬a → a)`) is the same phenomenon:
  the double negation of each classical principle's instance is
  intuitionistically provable (Glivenko-style). `dn` itself is used only once.
- 2.4: each missing implication is a composite of two of the three base
  theorems, so the reasoning isn't circular.
- Style nits: the standard bullet is `·` (Lean also accepts `.`). Unused
  intro'd hypotheses (`haba'` in `weak_peirce`, `hnna'` in `herman`) are
  conventionally named `_`. `rw [Not]` / `rw [Not] at h` are never needed,
  since `¬p` is definitionally `p → False`, so `intro`/`apply`/`exact` see
  through it. `S` could be one line: `exact habc ha (hab ha)`.

### Q&A: typing `·`

In the Lean VS Code extension, type `\.` (or `\cdot`), followed by a space or
Tab, and it turns into `·`. This was verified against the abbreviation table
in the installed extension v0.0.242. System-wide on a US macOS keyboard,
Option+Shift+9 also gives `·` (U+00B7). Lean also accepts plain `.` as a
bullet.

### Q&A: does `herman` illustrate "classical ⇒ ¬¬ intuitionistic"?

Yes, but only for **propositional** logic. That's **Glivenko's theorem**: if
`P` is a classical *propositional* tautology, then `¬¬P` is intuitionistically
provable. `herman` (`¬¬(¬¬a → a)`) and the inner part of `EM_of_DN`
(`¬¬(a ∨ ¬a)`) are instances of it, each checked in Lean without axioms.
The usual proof shape: assume `¬P`, then use that hypothesis to refute
both the "positive" and the "negative" way `P` could hold. That's why `hnaa`
was used twice.

It **fails once quantifiers are involved**. `∀x, ¬¬(p x ∨ ¬p x)` is
intuitionistically provable, but moving the `¬¬` outside the `∀`
(`¬¬∀x, (p x ∨ ¬p x)`) needs the double-negation shift, which isn't
intuitionistically valid in general. Note that the sheet's
`ExcludedMiddle := ∀a : Prop, a ∨ ¬a` *is* such a quantified statement, so
Glivenko does not give you `¬¬ExcludedMiddle`. Only each instance is
covered. The uniform fix for first-order logic is a negative translation
(Gödel–Gentzen, or Kuroda's, which inserts `¬¬` after every `∀`) instead of
a single outer `¬¬`.

### Review of the chapter 3 exercise sheet

Builds clean and `sorry`-free. `Peirce_of_EM`, `DN_of_Peirce` and
`forall_and` use no axioms.

- **`proj_fst'` is actually the second projection.** `#print` shows
  `fun a ha => I a`, and `I a : a → a` returns the *second* argument. So
  it's `proj_snd` in disguise, not a variant of `proj_fst`. (The sheet's
  "different answer" request applies to `proj_snd`, which you did solve
  properly.) In `Prop` all proofs of the same statement are equal anyway
  (proof irrelevance, ch.12), so "different" only means a different proof
  *term*.
- `some_nonsense''` (intro only three, then `apply habc; exact ha`) is a
  nice η-reduced proof term `fun … ↦ habc ha`.
- `forall_and`: correct. Right-to-left uses `apply And.left hallpallq`,
  which unifies `∀x, p x` with `p x`. That's the forward step the hint
  meant.
- Q2: all correct. `add_mul` by `rw [mul_comm _ n, mul_add]` is exactly the
  intended "instantiate to aim the rewrite" trick: `mul ?x n` only matches
  the right-hand side's `mul (add l m) n`. `mul_comm` depends on `propext`
  and `Quot.sound` (introduced by `simp`). Those are *not* classical
  axioms; only `Classical.choice` is (ch.12).
- Layout nit: the usual Lean style for a multi-tactic case is to start a
  new line after `=>` and indent, rather than aligning continuation lines
  under the first tactic.
- You also filled in `SorryTheorems.EM_of_DN`, which is harmless and
  matches your homework proof.

---

**2026-11-23**

### Re-check of the chapter 3 exercise sheet

Builds clean. Layout fixed (new line after `=>`) ✔. Unused hypotheses now
`_` ✔. **But `proj_fst'` is *still* the second projection.** The new proof
`intro ha _; assumption` elaborates to `fun a ha a✝ => a✝`, confirmed
with `set_option pp.raw true`. Two Lean mechanics explain it:

1. `intro _` does **not** discard the hypothesis. It stays in the context
   with an *inaccessible* name `a✝` (shown as `ha a✝ : a`). You can't
   refer to it by name, but automation can still use it.
2. `assumption` searches the context **from the most recent hypothesis
   backwards**, so it picks `a✝` (the second argument) before `ha`.

Moral: `assumption`, `simp`, etc. may choose a *different* proof than the
one you intend. In `Prop` that never matters for correctness (proof
irrelevance), but it does matter when, as here, the exercise is about which
term you build. `#print` shows you what you actually built.

- Second re-check: `proj_fst'` = `intro ha _; apply ha` now elaborates to
  `fun a ha _ => ha`, the first projection ✔. Note that this is the
  *identical* term to `proj_fst`'s (`exact ha`). Different tactics can
  build the same term. A genuinely different term would route through a
  lemma, e.g. `fun a ha _ => I a ha`. Optional; the sheet's actual
  requirement is met by `proj_snd`. **Ch.3 exercise sheet closed.**

---

**2026-11-23**

## Chapter 4: Forward Proofs

(Book pp.37–54.) The chapter has two halves. The structured-proof syntax
(`fix`/`assume`/`have`/`show`/`calc`) is mechanical. Dependent types and
the **PAT principle** (§4.6–4.8) are the conceptual core, so slow down there.
Every behavioural claim below was checked with this repo's toolchain.

### 1. PAT, compared with what you already know

**Coming from Agda:** you already work with propositions-as-types, so
nothing is new in principle. Two Lean-specific differences matter:
- **`Prop` is impredicative.** `∀ a : Prop, a → a` has type `Prop`, even
  though it quantifies over all of `Prop`. Compare
  `(α : Type) → α → α : Type 1`, which is predicative and goes up a
  universe, as in Agda's `Set`. This is why ch.3's
  `ExcludedMiddle := ∀a : Prop, a ∨ ¬a` was an ordinary proposition you
  could assume and prove things about.
- **Proof irrelevance:** any two proofs of the same `P : Prop` are
  definitionally equal (ch.12). That's why `theorem` bodies are opaque,
  and why the "different proof of `proj_fst`" exercise was only about
  syntax.

**Coming from HOL4:** this is the real shift.
- In LCF-style HOL4, a theorem is a value of the abstract ML type `thm`.
  Proofs are *not* objects of the logic, and soundness comes from the
  inference rules being `thm`'s only constructors.
- In Lean, a **proof is a term of the logic**, and the kernel is just a
  **type checker**. Tactics are untrusted programs that output a term,
  which the kernel re-checks: a small checker verifies every proof (the
  de Bruijn criterion), instead of trust coming from an abstract type.
- HOL's `∀` is a constant applied to a λ-abstraction. Lean's `∀` is
  *the dependent function type itself*: `∀x : σ, Q x` **is**
  `(x : σ) → Q x`. (`#check (n : ℕ) → n = n` prints `∀ (n : ℕ), n = n`.)
- That's the reason, promised in ch.3, that `→` and `∀` have no named
  intro/elim rules. Introduction is `fun` (rule Fun′) and elimination is
  application (rule App′). Modus ponens is `hab ha`, and instantiation is
  `h 5`.

**The dictionary (book §4.7 table), read as term constructors:**

| tactic        | structured               | raw term          |
|---------------|--------------------------|-------------------|
| `intro x`     | `fix x : σ`              | `fun x ↦ …`       |
| `intro h`     | `assume h : P`           | `fun h ↦ …`       |
| `have k := H` | `have k : Q := H`        | `(fun k ↦ …) H`   |
| `exact H`     | `show P from H`          | `(H : P)`         |

So a structured proof is a proof term with readable syntax. `#print` your
ch.3 tactic proofs next to your ch.4 structured ones: they should often
produce the *same* term.

### 2. Dependent types: the ch.1 rules, generalized

Fun′ and App′ are ch.1's Fun/App with the codomain allowed to mention the
bound variable: `(x : σ) → τ[x]`, and application substitutes, giving
`τ[u]`. `σ → τ` is just `(_ : σ) → τ`. This also finishes the
well-typed/well-formed discussion: the types on the right of `:` are
checked by the same rules.

### 3. Mechanical gotchas (all verified)

- **`fix` and `assume` exist only in LoVelib**, as macros that expand to
  `fun x : σ ↦ …`. Standard Lean writes `fun` (or `intro` in tactics). In
  this LoVelib:
  - the **type annotation is mandatory** (`fix x; …` is a parse error,
    "expected ':'"), despite the book saying types are often omitted;
  - **`assume` takes exactly one name** (`assume ha hb : a` fails), while
    `fix x y : σ` may bind several names of the same type.
- **Layout:** each `fix`/`assume`/`have` line must be followed by a line
  break or `;`. Wrap subproofs passed as arguments in parentheses, as in
  the book's `Iff.intro (assume … ) (assume … )`.
- **`have` forgets, `let` remembers.** `let n := 2` followed by
  `(rfl : n = 2)` checks, but `have n := 2` followed by the same thing
  fails, because `n` is opaque. It's the same distinction as
  `theorem`/`def`. Use `have` for proofs and `let` for data.
- **`show P from H`** may restate the goal *up to computation*, e.g. a
  `¬a` goal can be shown as `a → False`.
- **`calc`:** `calc a = b := proof₁` then `_ = c := proof₂`, where the `_`
  stands for the previous right-hand side. `=`, `≤`, `<` can be mixed.
  `calc`, `have` and `let` also work as **tactics** inside `by`, so you
  can mix forward and backward steps.
- **Precedence (useful for Q2.1):** `2 * a * b` parses as
  `(2 * a) * b`. `*` and `+` associate to the left.

### 4. Induction by pattern matching = a recursive proof term

```lean
theorem reverse_append {α : Type} : ∀xs ys : List α, … 
  | [], ys      => …
  | x :: xs, ys => … reverse_append xs …   -- the IH is the theorem itself
```

By PAT, an inductive proof *is* a recursive function into proofs. The
"induction hypothesis" is a recursive call, and Lean's termination checker
plays the role of the induction principle. A circular call is rejected:
`| n + 1 => bad (n + 1)` gives "fail to show termination … failed to
eliminate recursive application". Structural recursion compiles to the
recursor (`Nat.brecOn`, which you saw in `#print mul`'s output). This is
more flexible than `induction` (matching several arguments at once,
well-founded recursion), but it isn't available for inductive predicates
(ch.6).

**∃ in structured style:** `Exists.intro t proof` introduces, and
`Exists.elim hex (fix x : α; assume hx : P x; …)` eliminates. The
elimination rule takes a *function* (a ∀-proof) as its second argument.
That's PAT again.

**Task:** `lean/LoVe/LoVe04_ForwardProofs_ExerciseSheet.lean`.
- Q1: structured proofs of ch.3's Q1 theorems, plus `forall_and`; 1.4 is
  optional. Compare `#print`s against your ch.3 versions.
- Q2: `binomial_square` by `calc`. The sheet says it's hard; mind the
  precedence point above.
- Q3 (optional, recommended for a logician): derive `False` from two
  *wrongly stated* one-point-rule axioms. It's a concrete demonstration of
  why `axiom` (and `sorry`) can make the logic inconsistent.

Build with `lake build LoVe.LoVe04_ForwardProofs_ExerciseSheet`.

### Q&A: `zero` vs `Nat.zero` vs `ℕ.zero` (practice.lean)

All behaviour below was checked with this repo's toolchain.

**Background:** the constructors of `inductive Nat` are declared *inside the
namespace `Nat`*. Their real names are `Nat.zero` and `Nat.succ`, just as
`List.nil` and `Option.none` live in their types' namespaces. A bare `zero`
resolves only if you are inside `namespace Nat` or have written `open Nat`.
`practice.lean` is in `namespace mine`, so neither applies.

**1. Bare `zero`/`succ` in a `def` pattern.**
- On the right-hand side, `zero` is simply "Unknown identifier `zero`".
- In a pattern it's worse. A bare identifier that doesn't resolve to a
  constructor is read as a **new pattern variable**. So `| _, zero => …`
  matches *every* number, and Lean warns: "Local variable 'zero' resembles
  constructor 'Nat.zero' – write '.zero' (with a dot) or 'Nat.zero'".
- `succ n` is an application, so it has to be a constructor. That gives
  "Invalid pattern: Expected a constructor…".

Short alternatives that work:
- `.zero` / `.succ n`: the leading dot means "look this name up in the
  namespace of the expected type", here `Nat`. This also works on the
  right-hand side: `| _, .zero => .zero`.
- `open Nat` (in a `section`), then bare `zero`/`succ`.
- Idiomatic for `Nat` specifically: numerals `0` and `n + 1`.

**2. `ℕ.zero`.** `ℕ` is **notation** for the term `Nat`, not a name or
namespace. Notation rewrites terms, but namespaces are looked up by name,
so `ℕ.zero` is read as a name in a nonexistent namespace `ℕ`: "Unknown
identifier `«ℕ».zero`".

**3. Why `induction … with | zero | succ` *requires* the short names.** The
alternatives of `induction`/`cases` are not patterns or terms. They are
**labels** for the cases of the recursor `Nat.rec`, one per constructor.
Lean already knows from `n` that the type is `Nat`, so it expects the bare
constructor names. `| Nat.zero => …` is rejected: "Invalid alternative name
`Nat.zero`: Expected `zero` or `succ`". By contrast, `def`/`match` patterns
are real terms (constructor applications) and go through ordinary name
resolution. That's the asymmetry you noticed.

### Follow-up: is the `Nat` in `Nat.zero` the namespace or the type?

**Both, because in Lean they are the same string.** Lean names are
hierarchical (`Nat.zero` is the name with components `Nat` and `zero`), and
a **namespace is nothing but a name prefix**. It's not an object in the
logic. `inductive Nat` declares a constant named `Nat` (the type) and puts
its constructors and recursor under that prefix: `Nat.zero`, `Nat.succ`,
`Nat.rec`. So the type's name and the namespace coincide *by convention of
the `inductive` command*. They aren't the same kind of thing.

Evidence (checked):
- A namespace can exist with no constant of that name: after
  `namespace Foo  def bar …  end Foo`, `#check Foo.bar` works but
  `#check Foo` gives "Unknown identifier `Foo`".
- You can add to the `Nat` namespace yourself:
  `def Nat.double (n : ℕ) : ℕ := n + n`.
- Inside `namespace Nat … end Nat`, bare `zero` and `double` resolve.
- The link is used *from the type to the namespace*. For `x : Nat`, dot
  notation `x.double` means `Nat.double x` (`(3 : ℕ).double` evaluates to
  6), and the shorthand `.zero` with expected type `Nat` means `Nat.zero`.
  Lean takes the *head constant's name* of the type (`Nat`) and uses it as
  the prefix.

That also explains `ℕ.zero` failing. `ℕ` is notation that *elaborates to*
the constant `Nat`, but there's no name `ℕ`, so no prefix `ℕ`. The
parser reads `ℕ.zero` as a single identifier (Lean shows it as
`«ℕ».zero`), so the `ℕ` notation never gets a chance to apply.

### Q&A: what is `by?`

`by?` is a Lean-core macro (`Init/Tactics.lean`):
`by? tacs` ≡ `show_term by tacs`. It runs the tactic block normally *and*
prints the **proof term the tactics built**, as a clickable "Try this:"
suggestion that replaces the `by` block with that term. In other words,
it's PAT made visible: you watch tactics turn into a term. Checked outputs:

    theorem C … := by? intro habc hb ha; apply habc; · exact ha; · exact hb
      -- Try this: fun habc hb ha => habc ha hb
    theorem And_swap … := by? intro hab; apply And.intro; · exact And.right hab; · exact And.left hab
      -- Try this: fun hab => ⟨hab.right, hab.left⟩
    example (n : Nat) : n + 0 = n := by? simp
      -- Try this: of_eq_true (Eq.trans (congrArg (fun x => x = n) (add_zero n)) (eq_self n))

Notes:
- `⟨…, …⟩` is *anonymous constructor* notation (here `And.intro`), and
  `hab.right` is dot notation for `And.right hab`. That's the
  namespace-prefix mechanism from the previous Q&A, since `hab : And a b`.
- `simp`'s terms are unreadable, so `by?` is most useful on short
  intro/apply/exact proofs.
- **vs `#print`:** `#print thm` shows the term of a *finished* declaration
  after the fact. `by?` works on the block in place, offers the replacement,
  and also works for a sub-block (`show_term tac` inside a proof).
- The `?` suffix is a convention for "suggest something". **Don't confuse
  `by?` with `exact?`/`apply?`**, which *search the library* for a lemma
  closing the goal (e.g. `exact?` on `m + n = n + m` suggests
  `exact Nat.add_comm m n`). `by?` searches nothing. It only reports what
  your own tactics produced.
- Useful for the ch.4 sheet: write a ch.3-style tactic proof, use `by?` to
  see its term, and compare it with your structured proof.

### Q&A: is `fun … ↦ … show … from …` standard Lean?

Yes. `practice.lean`'s `fst_of_two_props''` (`fun a b : Prop ↦ fun ha : a
↦ fun _ : b ↦ show a from ha`) compiles in a file with **no imports at all**
(core `Init` only). `fun`, `↦` (interchangeable with `=>`), the `_` binder,
and `show … from …` are all core syntax. In the same import-free file,
the LoVelib version fails at `fix` ("Unknown identifier `fix`"), which
confirms that `fix`/`assume` are LoVelib-only.

`#print` shows that `show a from ha` is itself sugar:
`fun a b ha x => have this := ha; this`. So `show P from e` means
`have this : P := e; this`, a type ascription done via `have`. It's
erased in effect, but it makes Lean check `e` against `P` (up to
computation). Standard-Lean style would usually write the multi-binder
form `fun (a b : Prop) (ha : a) (_ : b) ↦ ha`, i.e. your
`fst_of_two_props'''`.

---

**2026-11-25**

### Review of the chapter 4 exercise and homework sheets

Both build clean and `sorry`-free. Homework 3.3 (`Peirce_of_DN`,
`EM_of_Peirce`, `dn_of_em`) uses no axioms. The two Q3 `proof_of_False`
theorems depend on exactly the intended bad axiom (plus `propext` /
`Quot.sound` from `simp`).

**"There is an easy way" (HW 1.1, 2.1).** By PAT, a tactical proof is
already a term, so there are two easy routes:
1. **The name of a theorem is a proof term** (book §4.2, the
   `this_time_with_feeling` example). So
   `theorem about_Impl_term : … := about_Impl` is a legitimate term proof.
   Checked: it compiles, and so does `weak_peirce_term … := weak_peirce`.
   That's almost certainly the joke intended.
2. The honest-but-mechanical route: ask Lean for the term the tactics built
   (`#print about_Impl`, or `by?`) and paste it. `#print` gives
   `fun a b hor ha => Or.elim hor (fun hna => False.elim (hna ha)) fun hb => hb`
   and `fun a b habaab => habaab fun habaa => habaa fun ha => habaab fun haba => ha`.
   Your hand-written `about_Impl_term` and `weak_peirce_term` are exactly
   these terms, up to binder annotations. (`about_Impl_term'` is a
   genuinely different term: it pushes `ha` into each branch.)

**Exercise sheet.**
- Q1.1–1.3: all correct. `contrapositive` correctly uses `assume ha : a`
  against a `¬a` goal, because `¬a` is definitionally `a → False`.
  `forall_and` is clean.
- 1.4: all three versions correct. The first omits the parentheses around
  the `Exists.elim` argument. It works because `fun` extends as far right
  as possible, but the parenthesized `'` version is more robust.
- Q2: `binomial_square` and `binomial_square₂` are correct. The last step
  (`add_assoc (a * a)`, `← Nat.two_mul`, `← mul_assoc`) is a nice
  `ac_rfl`-free finish. `binomial_square₂`'s
  `Eq.trans (Eq.trans (Eq.trans …))` could also be written
  `heq1.trans (heq2.trans (heq3.trans heq4))` (dot notation again).
- Q3: both correct, with nicely chosen instances over `Bool`. Observation:
  the predicate barely matters.
  - 3.1's axiom is refuted by *any* type with two distinct elements and any
    `P` with `P t` true (even `fun _ ↦ True`), because the left-hand side
    forces every `x` to equal `t`.
  - 3.2's is refuted by `P := fun _ ↦ False` plus any witness `x ≠ t`,
    which makes `x = t → P x` hold vacuously.
  - The `--alternatively: rw []` comment is stale.

**Homework sheet.**
- Q1, Q2: correct. In 1.2, `( fun hb => hb)` could be
  `(assume hb : b; hb)` to stick to the requested `fix`/`assume`/`show`
  style. Cosmetic.
- Q3.1, 3.2: correct, and they use only the intro/elim rules, as required.
- Q3.3: correct and non-circular. Naming nit: `dn_of_em` breaks the
  `DN_of_EM` convention used by the other five.

---

**2026-11-26**

### Q&A: Lean equivalents of HOL4's `m`, `f`, `mm`, `ff`, `fm`, `mf`

(HOL4 cheatsheet: `m` = `Hol_pp.print_apropos`, a subterm-pattern search;
`f` = `Hol_pp.print_find`, a theorem-name search; the two-letter versions
chain two searches.) All commands below were checked in this repo.

**Loogle covers all six with one query language.** Filters separated by
commas are conjoined:

| HOL4 | Loogle filter | example |
|---|---|---|
| `f "str"` | `"str"` (substring of the lemma name) | `"two_mul"` |
| `m ‘pat’` | subterm pattern, `_` = anything, `?a` = named/non-linear | `_ * (_ + _)` |
| — | conclusion pattern | `\|- _ < _ → _` |
| — | mentions constant | `List.map` |
| `mm`/`ff`/`fm`/`mf` | comma-combine any of the above | `"add", ?a * (?b + ?c) = ?a * ?b + ?a * ?c` |

The last query returned `Nat.mul_add`, `Int.mul_add`, `Rat.mul_add`, ….

Three ways to run it:
- **VS Code**: Command Palette → "Lean 4: Loogle: Search With Loogle…"
  (command `lean4.loogle.search`, built into the installed extension). It
  needs no import, so it's the closest thing to having `m`/`f` at hand.
- **In a file**: `#loogle <query>` after `import Mathlib.Tactic.Common`.
- **Web**: loogle.lean-lang.org.

Caveats:
- Loogle queries a **server-side, current Mathlib**, not this repo's pinned
  Mathlib or LoVe's own definitions (e.g. LoVe's `add`/`mul`). Names can
  differ slightly between versions. It also needs network access.
- Gotcha: a constant filter refers to the *constant*, not the notation.
  `a * b` on ℕ elaborates to `HMul.hMul`, not `Nat.mul`, so
  `#loogle Nat.mul, …` found nothing. Use a pattern (`_ * _`) instead.

**Offline / local alternatives:**
- `#find <pattern>` (`Mathlib.Tactic.Common`) is a local `m`, but noisy.
  `#find _ * (_ + _) = _ * _ + _ * _` hit `mul_add`/`left_distrib`, along
  with lots of junk that unifies loosely, and then the result cap.
- `#print prefix Nat.two_mul` (`import Batteries.Tactic.PrintPrefix`) lists
  every declaration whose name starts with that prefix. It's a local
  prefix-only `f`.
- **Name completion** in VS Code: type `Nat.mul_` and press Ctrl+Space.
  This is the everyday Lean `f`.

**Goal-directed search** (what Lean users reach for most, with no exact
HOL4-cheatsheet analogue):
- `exact?` proves the goal from one library lemma. On
  `a * (b + c) = a * b + a * c` it suggests `exact Nat.mul_add a b c`.
- `apply?` and `rw?` do the same for apply and rewrite steps. (`rw?`
  suggested `rw [h]`.)
- `simp?` runs `simp` and reports the `simp only [...]` lemma list it used.

### Q&A: Loogle query for `a * b = b * a` on ℕ

Checked with `#loogle` from this repo:

| query | result |
|---|---|
| `(?a : ℕ) * ?b = ?b * ?a` | exactly `Nat.mul_comm (n m : ℕ) : n * m = m * n` |
| `⊢ (?a : ℕ) * ?b = ?b * ?a` | same, `Nat.mul_comm` only |
| `(_ : ℕ) * _ = _ * _` | `Nat.mul_comm`, plus `Nat.mul_assoc`, `Nat.mul_left_comm`, `Nat.eq_of_mul_eq_mul_left`, … |
| `⊢ ?a * ?b = ?b * ?a` | `Nat/Int/Fin/Rat.mul_comm`, `Lean.Grind.CommSemiring.mul_comm`, … |
| `?a * ?b = ?b * ?a` | failed (server timeout: too general without `⊢`) |

Lessons:
- **`?a`/`?b` are essential.** They're non-linear, so `?a` must be the same
  term in both places. `_` is linear (each `_` independent), so
  `_ * _ = _ * _` also matches associativity and cancellation lemmas.
- **The type ascription `(?a : ℕ)` restricts to ℕ.** Without it you get
  every commutative type.
- **`⊢` (or `|-`) matches only the conclusion.** It's more precise, and
  in practice it also keeps the unrestricted query from timing out.
- `#loogle` prints only the first few hits. The VS Code command and the
  website show the full list.

`Nat.mul_comm` is the ℕ-specific lemma. The generic Mathlib `mul_comm :
∀ {G} [CommMagma G] (a b : G), a * b = b * a` also applies to ℕ via type
classes (checked: `example (a b : ℕ) : a * b = b * a := mul_comm a b`).
That's the one used in ch.4's `rw [mul_comm b a]`. Type classes are ch.5.

---

**2026-11-26**

## Chapter 5: Functional Programming

(Book pp.57–77.) Most of this chapter (inductive types, structural
recursion, pattern matching, lists, trees) is ML/HOL4/Agda material you
know. The genuinely new part is **type classes**. Then there are a handful
of Lean mechanics around `cases`, induction and `if`. Every behavioural
claim below was checked against this repo's toolchain.

### 1. Type classes: the new idea

- **What they are:** a `class` is just a `structure`, and an `instance` is
  a value of that structure *registered* in a global table. An argument
  written `[C α]` is *instance-implicit*: Lean fills it by **instance
  search**, a Prolog-like backward search through the registered instances
  that can chain them. For example, `inferInstance : Inhabited (ℕ → List ℕ)`
  is found by combining the `Fun.Inhabited` and `List.Inhabited` instances.
- **Your background:**
  - Agda's instance arguments `{{…}}` are the closest analogue.
  - HOL4 has nothing like it. `overload_on` is purely syntactic, and
    algebra is done with predicates on records (`Group g`).
  - The book's footnote is apt: Lean's mechanism is closer to Scala's
    implicits than to Haskell's classes.
- **Syntactic classes** (`Add`, `Mul`, `Zero`, `One`, …) give notation:
  `a + b` *is* `HAdd.hAdd a b`, with the instance chosen by type. That's
  the "constants vs notation" Loogle gotcha from earlier.
  **Semantic classes** also carry proofs (`Std.Commutative`; Mathlib's
  `CommMagma`, `Monoid`, `Ring`, …).
- **This explains the generic `mul_comm`:**
  `mul_comm : ∀ {G} [CommMagma G] (a b : G), a * b = b * a` works on ℕ
  because `#synth CommMagma ℕ` finds `Nat.instCommSemigroup.toCommMagma`.
  The instance is reached through the `extends` hierarchy: one lemma serves
  every type with an instance. That's Mathlib's whole design (ch.13).
- **Tools:**
  - `#synth C τ` shows which instance Lean picks.
  - `@f …` lets you pass an instance explicitly.
  - If several instances apply, the most recently declared (or
    higher-priority) one wins. In the demo, `#synth Inhabited ℕ` returns the
    demo's own `Nat.Inhabited`, not core's.
- **`Decidable` is a type class too, and it governs `if`.**
  `if p then … else …` needs a `Decidable p` instance, so
  `def g (p : Prop) : ℕ := if p then 1 else 0` fails with "failed to
  synthesize Decidable p".
  - That's the computational boundary. A *program* can only branch on
    decidable propositions. A *proof* may split on any proposition
    classically (`Classical.em p`, or the idiomatic tactic `by_cases h : p`).
  - The dependent form `if h : p then … else …` gives you `h : p` /
    `h : ¬p` in the branches.

### 2. `Bool` vs `Prop`

`Bool` is data with two values (`true`/`false`, `&&`, `||`, `!`), used
in programs. `Prop` is for specifications. Pattern matching works on
`Bool`, not on `Prop`. Lean silently coerces between them (`b` becomes
`b = true`). The book advises not relying on that.

### 3. Structures

`structure RGB where red : ℕ …` is a one-constructor inductive type plus
projections `RGB.red`.
- `c.red` is dot notation (the namespace-prefix mechanism again).
- `{ c with alpha := … }` is functional update.
- `⟨r, g, b⟩` is the anonymous constructor (you saw it in `by?` output).
- `extends` adds fields.

This is nearly identical to HOL4 records (`<| red := … |>`, `with`).

### 4. `cases`, constructor facts, and generalizing the induction

- **`cases t`** splits into one case per constructor, without induction
  hypotheses. Applied to an *equation* between constructors, it uses
  injectivity and distinctness:
  - `h : x :: xs = y :: ys` gets unified away (`y := x`, `ys := xs`);
  - `h : [] = x :: xs` closes the goal outright.
  `simp` knows the same facts: `simp at h` turns the first `h` into
  `x = y ∧ xs = ys`. This is HOL4's `list_11` / `NOT_NIL_CONS` being in
  `srw_ss`.
- **`induction` does not generalize other variables for you.** In the
  demo's `length_zip`, plain `induction xs` yields
  `ih : length (zip xs' ys) = …` for the *same fixed* `ys` (checked), which
  is useless because the step needs the tail of `ys`.
  `induction xs generalizing ys` makes it `ih : ∀ys, …`. It's the same
  trick as quantifying `ys` before `Induct_on` in HOL4.
  - Pattern-matching proofs avoid this: state the theorem with `∀xs ys`,
    and the recursive call may take any arguments (`map_zip`).
  - **Exercise 1.1 is exactly this situation**: the accumulator must be
    generalized.

### 5. Termination, `axiom`, and testing definitions

- A `def` must terminate. Structural recursion is accepted automatically.
  `illegal n = illegal n + 1` is rejected (this is HOL4's TFL obligation).
- The same equation stated with `opaque` + `axiom` *is* accepted and proves
  `False`. That's ch.4 Q3 again.
- The book's `fact` (with `| 0 => 0`) is deliberately wrong. It returns 0
  everywhere, which is a reminder to `#eval` your definitions.

### 6. Mechanics you'll use in the sheet

- **`@[simp] theorem …`** adds the theorem to the simp set. It's HOL4's
  `Theorem foo[simp]` / `export_rewrites`. Exercise 2.2 does this.
- **Overlapping patterns are tried top to bottom.** Prefer
  non-overlapping, constructor-shaped patterns that mirror the definition
  (`drop`/`take`'s three cases), because proofs then follow the same three
  cases.
- **Name clash gotcha:** `open LoVe` *outside* the namespace makes `min`
  ambiguous between `LoVe.min` and root `Min.min` ("Ambiguous term"). Inside
  `namespace LoVe … end LoVe`, the local name wins. Keep that in mind for
  `practice.lean`.

### 7. Dependent inductive types (`Vec`), skim only

These will feel familiar from Agda. The book marks them "not exam
material". The usual pain applies: `Vec α (m + n)` vs `Vec α (n + m)` are
not definitionally equal. `match` must also match the index
(`| _, Vec.cons a u => …`), which `cases` does for you.

**Task:** `lean/LoVe/LoVe05_FunctionalProgramming_ExerciseSheet.lean`.
- Q1: `reverseAccu`. Generalize over the accumulator in 1.1, derive 1.2,
  and do 1.3 in one line without induction. 1.4 is a careful paper proof,
  so state each case's IH and goal.
- Q2: define `take`, then prove the `@[simp]` lemmas and `drop_drop` /
  `take_take` / `take_drop`, each with three cases mirroring the
  definition.
- Q3: an inductive type of untyped λ-terms. 3.2 (optional) is your first
  type class *instance* (`Repr`).

Build with `lake build LoVe.LoVe05_FunctionalProgramming_ExerciseSheet`.

---

**2026-11-28**

### Q&A: `[Inhabited β]` in an `instance`, and several instances for one type

All checked in Lean, inside `namespace LoVe` after importing the ch.5 demo.

**1. Yes, `[Inhabited β]` in `instance Fun.Inhabited` is an instance-implicit
argument, exactly as in `def head`.** An `instance` is just a `def` with an
attribute that registers it in the instance table. `#print Fun.Inhabited`
literally prints `def LoVe.Fun.Inhabited`.

    @head          : {α : Type} → [Inhabited α] → List α → α
    @Fun.Inhabited : {α β : Type} → [Inhabited β] → Inhabited (α → β)

So `Fun.Inhabited` is a *function* that turns an `Inhabited β` instance
into an `Inhabited (α → β)` instance. During instance search it acts like
a Horn clause, `Inhabited (α → β) ⇐ Inhabited β`. To solve
`Inhabited (ℕ → ℕ)`, Lean picks `Fun.Inhabited` and recursively solves its
argument `[Inhabited ℕ]`. That recursive search is what makes the
mechanism Prolog-like. (`#synth Inhabited (ℕ → ℕ)` reports
`Fun.Inhabited`.)

**2. Several instances for one type: yes, just declare more than one.**
- The name `T.Inhabited` is only a *naming convention*. Instances are found
  by their **type** (`Inhabited ℕ`), never by their name. The demo's
  instance is actually called `LoVe.Nat.Inhabited` (it's inside
  `namespace LoVe`), and an instance can have any name, or none (Lean then
  generates one, e.g. core's `instInhabitedNat`).
- Core already has `instInhabitedNat : Inhabited ℕ` (default `0`). The demo
  adds `Nat.Inhabited`, so ℕ already has **two** instances in scope.
  `#synth Inhabited ℕ` picks the demo's: the most recently declared
  instance is tried first.
- Both default to `0`, so the difference is invisible. A third,
  `instance seven : Inhabited ℕ := { default := 7 }`, makes it visible:
  `#synth` now says `seven`, and `#eval head ([] : List ℕ)` prints **7**.
- To override the choice, pass the instance explicitly with `@`:
  `@head ℕ Nat.Inhabited []` and `@head ℕ instInhabitedNat []` both give
  `0`.
- `instance (priority := low) fortytwo : …` is declared later but still
  loses to `seven`, because priority beats recency.
- Instances can also overlap *structurally*: different chains of instances
  can produce instances for the same type, e.g. through Mathlib's
  `extends` hierarchy (the "diamonds").

Moral: the meaning of `head []` depends on which instances are in scope.
That's why Mathlib insists on **one canonical instance per type**, and on
any two instance paths being definitionally equal ("coherence"). It's
also why redeclaring instances for standard types, as this demo does for
teaching, is avoided in real code.

### Follow-up: what is a "nameless" instance?

That was imprecise. Every declaration in Lean's environment has a name.
What you can do is **omit the name in the source**: `instance : C T := …`.
Lean then **generates** one from the class and the type. Checked:

    namespace Demo
    instance : Inhabited Color := { default := ⟨0⟩ }
      -- #synth Inhabited Color   ⇒ instInhabitedColor   (full name Demo.instInhabitedColor)
    instance {α} [Inhabited α] : Inhabited (Option α × α) := …
      -- #synth …                 ⇒ instInhabitedProdOption__stdin

Core's `instInhabitedNat` is exactly such a generated name. Since instances
are found by type, the name matters only when *you* refer to the instance:
passing it with `@`, `#print`ing it, or setting its priority/attributes.
Generated names for compound types get awkward (note the `__stdin` suffix
from the file it was compiled in), so **name an instance explicitly if you
ever intend to mention it**. Otherwise, anonymous is the norm in Mathlib.

---

**2026-12-12**

### Review of the chapter 5 exercise and homework sheets

Both build clean. The only warnings are from the demo, so all Lean proofs
are accepted.

**Main issue: the two inductive paper proofs never state the induction
hypothesis.** The guidelines require, for each case, the IH assumed and
the goal to be proved, and the IH's invocation to be explicit.
- Ex 1.4 says "generalizing `as`" and later "by the induction hypothesis",
  but never writes the IH. Its *generalized* form,
  `∀as', reverseAccu as' xs = reverse xs ++ as'`, and its instantiation
  at `as' := x :: as` are the whole point of the exercise.
- HW 3.3 goes from `sumUpToOfFun (fun i ↦ f i + g i) m` to
  `sumUpToOfFun f m + sumUpToOfFun g m` without naming the IH at all.
  Also, "can be proved by `linarith`" is a tool, not a reason. The
  reason is associativity and commutativity of `+`, which you do mention.

By contrast, HW 1.4 (`insort_Neq_nil`) correctly argues *by cases*, with
no IH, matching the Lean proof that never recurses. "Obviously not `[]`"
should cite constructor distinctness ("no confusion": `_ :: _ ≠ []`).

**Exercise sheet.**
- 1.1: four valid proofs: `generalizing`, pattern matching, `match`
  inside `by`, and `revert` + `induction`. The `revert` version shows what
  `generalizing` does under the hood. 1.2 and 1.3 are correct, and 1.3 is
  inductionless as asked.
- 2.1 `take`: correct, mirroring `drop`.
- 2.2:
  - The `induction` versions never use the IH. The book's advice (§5.7):
    if you don't need it, write `cases`, to document that fact.
  - `drop_nil'''`/`take_nil'''` (`by simp`) only work because the
    unprimed versions are already `@[simp]`, so they're not independent
    proofs.
  - Tagging four copies of the same lemma `@[simp]` puts duplicates into
    the simp set. Keep the attribute on one.
- 2.3: correct, with three cases mirroring the definitions. Style (book
  §4.8): the recursive calls are passed to `simp` bare (`simp [drop,
  drop_drop]`). Passing the intended instance, e.g. `drop_drop m n xs`,
  documents which recursive case you need and avoids relying on the
  termination checker to reject circular uses.
- 3.1: correct. 3.2: the output is `(λ.x ((y x) x))`. The dot is on the
  wrong side of the variable, since the target is `(λx. ((y x) x))`.

**Homework sheet.**
- Q1 (`weight`, `unite`, `insort_Neq_nil`): correct. The tactic-level
  `if h : … then … else …` works. A shorter alternative (checked):
  `simp [insort]; split <;> simp`. After `simp [insort]` the goal is
  `¬(if … then t :: u :: us else u :: insort t us) = []`, and `split`
  splits on the `if`.
- 2.1, 2.2: correct calc proofs. 2.1's recursive call is again bare
  (`simp [reverse_append_calc]`). 2.2 passes `reverse_reverse_calc xs`
  explicitly, which is the better style.
- 3.1 (Gauss) and 3.2: correct.

---

**2026-12-12** (re-check of ch.5, after revisions)

**Q:** Check again. Let me know any issue(s), even small.

**A:** Both sheets build cleanly. The Repr output is now `(λx. ((y x) x))`. Both
paper proofs now state their IH and goal per case, so the main issue is fixed.
Remaining items, all small:

Exercise sheet
1. 1.4 paper proof (correct now). Nits:
   - The IH binds a variable also called `as`, which shadows the `as` in the
     goal. Write `∀as', reverseAccu as' xs = reverse xs ++ as'` and instantiate
     `as' := x :: as`.
   - Because `as` was generalized, start each case with "let `as` be
     arbitrary".
   - There's a missing full stop after "generalizing `as`".
   - (Checked: `++` is `infixl`, so `reverse xs ++ [x] ++ as` really is
     `(reverse xs ++ [x]) ++ as`, and your associativity step is right.)
2. Line 89: `#print List.append` is a leftover debug command. It dumps output
   on every build, so remove it.
3. 2.2, unchanged from last time:
   - `drop_nil`/`take_nil` still use `induction` with the IH unused
     (`succ _ _`). Use `cases`.
   - All four `take_nil` variants are still tagged `@[simp]`.
   - `drop_nil''''`/`'''''`: the `0 < n` branch closes by `simp` only via the
     `drop_nil` simp lemma, so the case split does no work.
4. 2.3, unchanged: the recursive calls are still bare (`simp [drop,
   drop_drop]`, etc.). Also, `simp [drop_nil]` in `drop_drop` is redundant,
   since `drop_nil` is already `@[simp]`.
5. 3.2: `fun t prec ↦` has an unused `prec`. Write `fun t _ ↦`.

Homework sheet
1. 1.4 paper proof:
   - Typo "iis" (l.88).
   - Case `[]`: "The left-hand side of the goal is `[t]` … by the definition"
     should read "is `insort t []`, which equals `[t]` by the definition of
     `insort`".
   - Optionally, say why no IH is needed: the recursive call `insort t us` is
     never analysed, since its head `u` already decides the matter.
2. 2.1:
   - The recursive call now names `xs` explicitly, which is good.
   - The first calc step `x :: xs ++ ys = x :: (xs ++ ys)` holds by
     definition, so `rfl` suffices. `simp [List.cons_append]` works but hides
     that.
3. 2.2: `by calc` works, but 2.1 uses term-mode `calc`. Pick one style.
4. 3.1:
   - The six-step chain works but is fragile. Checked alternative:
     `| m + 1 => by simp [sumUpToOfFun, mul_add, sumUpToOfFun_eq m]; ring`.
   - The parentheses in the `(m + 1)` pattern are unnecessary.
5. 3.2: the two separate `simp`s can merge. Checked alternative:
   `simp [sumUpToOfFun, ih]; ac_rfl`.
6. 3.3 paper proof (correct now). Nits:
   - Typos "of the is goal" (l.214) and "trhe" (l.224).
   - The RHS unfolding (l.222–223) lacks its justification "by the definition
     of `sumUpToOfFun`". The guidelines ask you to be explicit about every
     definition used.
   - State the final rearrangement as `(a + b) + (c + d) = (a + c) + (b + d)`
     by associativity and commutativity of `+`. "by `linarith`" is then
     optional.

Verdict: ch.5 is complete. Items above are polish.

---

**2026-12-12** (third check of ch.5)

**Q:** Check again.

**A:** Both sheets build cleanly. Fixed since last round:
- Ex 1.4: `as'` renaming, "let `as` be arbitrary", the full stop.
- Ex: `#print` removed; duplicate `@[simp]` removed; `take_take`/`take_drop`
  now pass explicit instances.
- HW 1.4: wording and typo fixed, plus why cases suffices.
- HW 2.1: `rfl`.
- HW 3.2: merged `simp` + `ac_rfl`.
- HW 3.3: typos fixed and every definition use cited.

Both paper proofs are now exam-grade.

Still open (all optional polish):
1. Ex 2.3 `drop_drop`, third case: the call is still bare
   (`simp [drop, drop_drop]`). Hint: name the variables in the pattern and
   pass the one instance the IH needs, as you did for `take_take`. (Checked:
   it closes with `simp [drop, …]` and no `add_assoc`.) The second case's
   `[drop_nil]` is redundant, since it's already `@[simp]`.
2. Ex 2.2:
   - `drop_nil`/`take_nil` still use `induction` with an IH they never use
     (`succ _ _`). The same proof with `cases` would show that no IH is
     needed.
   - `drop_nil''''`/`'''''`: the `0 < n` branch closes only via the
     `drop_nil` simp lemma, so the case split is ornamental.
3. Ex 3.2: `fun t prec ↦` has an unused `prec`. Use `fun t _ ↦`.
4. HW 1.4, case `[]`: in "…, an abbreviation for `t :: []`, by the definition
   of `insort`, which is not equal to `[]`", the "which" is ambiguous. Split
   it into two sentences.
5. HW 2.2:
   - `by calc` is still inconsistent with 2.1's term-mode `calc`.
   - The first step (`by simp [reverse]`) is also definitional, so it can be
     `rfl` like 2.1's.
6. HW 3.1: the six-tactic chain is unchanged. That's fine, it was only a
   suggestion.

Chapter 5 is closed.

---

**2026-12-12** (Chapter 6 briefing)

**Q:** Let's proceed to chapter 6.

**A:**

# Chapter 6: Inductive Predicates (book pp.79–97, PDF pp.89–107)

You know this mathematically from HOL4's `Hol_reln` (rules/ind/cases) and
from Agda's indexed families. What follows covers only how Lean differs.
Every claim marked ✓ was checked on our toolchain (Lean 4.24).

## 1. One mechanism for types and predicates
`inductive Even : ℕ → Prop` is the same `inductive` command as for `List`,
just landing in `Prop`. The introduction rules are constructors.
- **Agda:** the same picture as `data Even : ℕ → Set`.
- **HOL4:** quite different. `Hol_reln` defines the relation impredicatively,
  as the intersection of all closed relations, and *derives* the theorems
  `Even_rules`, `Even_ind` and `Even_cases`.
- **In Lean:** the rules are primitive. The constructors are the rules,
  `Even.rec` is the induction principle, and the kernel's inductive types
  replace Knaster–Tarski.

Note: an inductive predicate has no definition to unfold. `simp [Even]`
does nothing useful. You only have the introduction rules (constructors)
and elimination (`cases`, `induction`, `match`).

## 2. Parameters vs indices (the Agda distinction, which matters for tactics)
In `inductive Star {α} (R : α → α → Prop) : α → α → Prop`, `α` and `R` sit
left of the colon and are *parameters*: fixed in every rule. The two `α`
arguments to the right are *indices*: they vary between rules.

## 3. Your HOL4 tactics, translated
| HOL4 | Lean |
|---|---|
| `Even_rules` / `irule` / `metis_tac[Even_rules]` | `apply Even.add_two`, `exact Even.add_two _ h`, constructor terms |
| `Induct_on ‘Even’` / `ho_match_mp_tac Even_ind` | `induction h with \| zero => … \| add_two k hk ih => …` |
| `fs[Once Even_cases]`, i.e. inversion | `cases h with …` (no IH) |
| the `Even_cases` theorem itself | not generated by default; write `Even_Iff` by hand, or tag the definition `@[mk_iff]` (Mathlib) ✓ |

`@[mk_iff] inductive Ev …` generates
`ev_iff : ∀ a, Ev a ↔ a = 0 ∨ ∃ k, Ev k ∧ a = k + 2` ✓.
That is exactly HOL4's `_cases` theorem. (It needs
`import Mathlib.Tactic.MkIffOfInductiveProp`, which LoVe doesn't import by
default.)

**`cases` does index unification for you.** It unifies each rule's
conclusion with the hypothesis's indices. It drops impossible cases (by
constructor distinctness) and substitutes in the possible ones.
- `¬ Even 1` is just `intro h; cases h` ✓. Both rules fail to unify with `1`.
- `no_Step_to_0_0` and `Not_Sorted_17_13` work the same way.
- **In HOL4:** this takes `fs[Once Even_cases]` followed by arithmetic
  cleanup.

## 4. The index pitfall (§6.7): `induction` needs variables as indices
✓ `h : Even (2 * n + 1) ⊢ False`, then `induction h`, gives:
```
Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)
```
The fix:
1. State the theorem with a fresh `m` and a hypothesis `hm : m = 2*n+1`.
2. Write `induction h generalizing n`, so the IH is `∀ n, …` and you can
   instantiate it at `n - 1`.

This is the same "strengthen the motive" lesson as `reverseAccu`, now
forced on you by index unification.
- **HOL4:** `Induct_on` silently inserts the equations for you.
- **Lean:** you do it by hand. (Mathlib's `induction'` / `generalize` /
  `cases h; …` are other ways out.)

## 5. Book is out of date: rule induction *by pattern matching* now works
The book (p.88) says recursion on proofs of inductive predicates is not
allowed. Since Lean ≈4.12 that is no longer true. ✓ This compiles:
```lean
theorem mod2 : ∀ {n : ℕ}, Even n → n % 2 = 0
  | _, Even.zero         => rfl
  | _, Even.add_two k hk => by simp [mod2 hk]
```
It is structural recursion on the proof `hk`, which is the Agda-style
proof. The exercises still expect `induction`, which is the recommended
style here anyway.

## 6. Logical symbols are inductive predicates (§6.2)
`And`, `Or`, `Iff`, `Exists`, `True`, `False` and `Eq` are all inductive
types in `Prop`. `False` has no constructors. Only `∀`/`→` are primitive
(Π).
- **Agda:** this is how it already works.
- **HOL4:** different. Everything is defined from `=`, `@` and `⇒`, and
  `∃` is defined via Hilbert choice.

The consequence for HOL4 users (✓ checked): you **cannot** extract a
witness from `∃` to build data. This fails:
```lean
def wit (h : ∃ n : ℕ, n > 3) : ℕ := by cases h with | intro n _ => exact n
```
The error is "motive … of sort `Type 1` but is expected … `Prop`". Proofs
in `Prop` can only be eliminated into `Prop`, which is what keeps proof
irrelevance consistent. (Ch.12 covers this "subsingleton elimination"; the
way out is `Classical.choose`, the analogue of HOL4's `@`.) In proofs,
`cases`/`obtain` on `∃` is fine.

## 7. Strict positivity (§6.1.4)
Lean, like Agda, rejects `Illegal : ¬Illegal → Illegal`: "non positive
occurrence".
- **Lean's check:** syntactic *strict* positivity.
- **HOL4's check:** `Hol_reln` instead asks for *monotonicity*, which can be
  proved with registered monotonicity lemmas. That is more liberal in
  principle.
- **Nested occurrences:** Lean accepts nesting under `∀ x ∈ xs, P x` (see
  `WellFormed`), because it is still strictly positive.

## 8. `funext`/`propext` (§6.3)
The book says they are available "because Lean's logic is classical".
That needs correcting ✓:
- `#print axioms propext` gives `[propext]`: a primitive axiom.
- `#print axioms funext` gives `[Quot.sound]`: funext is a *theorem* derived
  from quotient types.
- Neither one needs `Classical.choice`.
- **In HOL4:** both come for free. **In Agda:** neither holds unless you use
  Cubical.

## 9. Arithmetic: `linarith` vs `omega`
- `linarith` (Mathlib) works over ordered fields, Fourier–Motzkin style. On
  ℕ it is weak with truncated subtraction ✓: `n ≥ 1 ⊢ n - 1 + 1 = n` makes
  linarith fail.
- `omega` (core Lean) decides linear arithmetic over ℕ/ℤ, including
  truncated `-`, and `/` and `%` by literals ✓. It treats `x*y` as an atom
  (proves `x*y > 0 → x*y ≥ 1`), but fails on genuinely nonlinear goals
  (`x>0 → y>0 → x*y>0`) ✓.
- Rough HOL4 analogues: `omega` ≈ `intLib.ARITH_TAC` / `DECIDE_TAC`;
  `linarith` ≈ `RealArith.REAL_ARITH_TAC`.
- The book's `Not_Even_two_mul_add_one` simplifies with `omega` to ✓:
  ```lean
  induction h generalizing n with
  | zero => omega
  | add_two k hk ih => exact ih (n - 1) (by omega)
  ```

## 10. Choosing a style: inductive predicate vs recursive Bool vs plain definition
This is the same trade-off as HOL4's `Hol_reln` vs `Define`:
- **Inductive predicate:** no termination obligation, rules are modular, no
  `#eval`.
- **Recursive `Bool` function:** computes, so `rfl`/`decide`/`simp` work.
- `Palindrome` shows something only the inductive style can say:
  `[x] ++ xs ++ [x]` is not a constructor pattern.

## Watch for in the sheets
- **Ex Q1:** `Odd` is a *definition* (`¬ Even n`) and must be unfolded.
- **Ex Q2 (`ServAhead`) / HW Q1 (`IsLam`, `IsApp`, `IsLamFree`):** you design
  the rules yourself. The validation theorems test both directions: the
  positive ones by intro rules, the negative ones by `cases`.
- **HW Q2 (`TCV1`/`TCV2`/`TCV3`):** three definitions of transitive closure.
  Proving them equivalent needs rule induction, and you will need to pick
  which hypothesis to induct on and what to generalize.

---

**2026-12-15**

**Q:** I don't understand this sentence on page 80 of the Hitchhiker's Guide:
"...inductively defined symbols have no definition. Thus, we cannot unfold their
definition using simp."

**A:** The point is that Lean has two different ways to introduce a constant,
and only the first one leaves you a right-hand side you can rewrite with.

**`def` introduces a name together with a body.** (Output checked with `#print`.)
```
def LoVe.evenNonrec : ℕ → Prop :=
fun k => k % 2 = 0
```
- The kernel may replace `evenNonrec` by its body (δ-reduction).
- Lean also generates an equation lemma,
  `evenNonrec.eq_1 : evenNonrec k = (k % 2 = 0)`.
- That equation is what `simp [evenNonrec]` / `unfold evenNonrec` rewrite
  with. So `evenNonrec 4` unfolds to `4 % 2 = 0`, which then computes. ✓
- This is "unfolding a definition", like `rw [f_def]` in HOL4.

**`inductive` introduces a name with no body.**
```
inductive LoVe.Even : ℕ → Prop
constructors:
LoVe.Even.zero : Even 0
LoVe.Even.add_two : ∀ (k : ℕ), Even k → Even (k + 2)
```
`Even` is a new primitive constant, like `Nat` or `List`. It is not an
abbreviation for anything. There is no term `t` with `Even = t`, so there is no
`Even.eq_1` and nothing to rewrite `Even 4` *to*. ✓
- `simp [Even]` on the goal `Even 4` fails with "`simp` made no progress".
- `unfold Even` fails with "failed to unfold `Even`".

What you get instead of a definition:
- **introduction:** the constructors, used to *prove* `Even …`:
  `Even.add_two _ (Even.add_two _ Even.zero) : Even 4`;
- **elimination:** `cases` / `induction` / `match`, used to *use* a hypothesis
  `h : Even n` (this is the recursor `Even.rec`, which gives minimality).

**The "unfold one step" you might want** is the inversion theorem, i.e. a
*theorem*, not a definition:
`Even_Iff : Even n ↔ n = 0 ∨ ∃ m, n = m + 2 ∧ Even m` from the book (§6.5), or
the one `@[mk_iff]` generates. ✓ `rw [Even_Iff]` turns the goal `Even 4` into
`4 = 0 ∨ ∃ m, 4 = m + 2 ∧ Even m`. Note that `Even` reappears on the right, so
`simp [Even_Iff]` could loop. That reflects the fact that `Even` is a fixpoint,
not an explicit formula.

**Contrast with your two systems:**
- **HOL4:** `Hol_reln` *does* produce a definition, `Even_def`: the
  impredicative "for all `P` closed under the rules, `P n`". You could rewrite
  with it, but nobody does. You use `Even_rules` / `Even_ind` / `Even_cases`.
  In Lean that impredicative definition doesn't exist at all. The kernel
  provides the rules (constructors) and the induction principle (recursor)
  directly.
- **Agda:** same as Lean. A `data` declaration has no body to unfold, only
  constructors and pattern matching.

**A side observation from checking this.** Inside `namespace LoVe`,
`#check @Even.eq_1` did *not* fail. It silently resolved to Mathlib's
`_root_.Even.eq_1 : Even a = ∃ r, a = r + r`. Mathlib's `Even` is a `def` (so it
has an equation lemma), whereas LoVe's `Even` is `inductive` (so it has none).
The two are different constants with the same short name. Name resolution fell
back to the root namespace because `LoVe.Even.eq_1` does not exist.

**Q:** So you mean, that sentence boils down to def vs. inductive?

**A:** Yes. The sentence is about *how a symbol is introduced*, not about what
it means mathematically.
- **A body** (`def`, `abbrev`, and recursive `def`s via their generated
  equations, e.g. `simp [reverse]`) can be unfolded: δ-reduction plus
  `f.eq_1`.
- **No body** (`inductive`, including `structure`, together with its
  constructors and recursor; also `opaque` and `axiom`) cannot be unfolded.
  You reason with the constructors and with `cases`/`induction`. The kernel's
  computation rule for inductives (ι-reduction: the recursor applied to a
  constructor) is what makes the elimination tactics work.

The same concept can be introduced either way. `evenNonrec` (a `def`) and
`Even` (an `inductive`) both mean "even". The choice determines your proof
tools, not the mathematics.

Mixed case, which you'll meet in Exercise Q1: `def Odd (n : ℕ) : Prop := ¬ Even n`.
`simp [Odd]` / `unfold Odd` works and gives `¬ Even n`, but unfolding stops
there. From then on it is `intro h; cases h`, i.e. elimination on the inductive
`Even`.

**Q:** What's the recursor Even.rec?

**A:** It is the **eliminator** that Lean generates automatically for every
`inductive`. It is the one primitive way to *use* a value (here, a proof) of
that type, and it is the type-theoretic form of the induction principle. When
you declare `inductive Even`, the kernel adds `Even` (the type former), the
constructors `Even.zero` and `Even.add_two`, and `Even.rec`. `#print` marks it as
a `recursor`: a kernel primitive, not a definition. All checked ✓:
```
recursor LoVe.Even.rec : ∀ {motive : (a : ℕ) → Even a → Prop},
  motive 0 Even.zero →
  (∀ (k : ℕ) (a : Even k), motive k a → motive (k + 2) (Even.add_two k a)) →
  ∀ {a : ℕ} (t : Even a), motive a t
```
Read it as: to prove `motive a t` for *every* proof `t : Even a`, give
- one case per constructor (`motive 0 Even.zero`), and
- for `add_two`, a step that may assume `motive k a` for the sub-proof (that
  assumption is the induction hypothesis).

(The `⋯` in Lean's output is the elided proof term `Even.add_two k a`.)

**Relation to HOL4's `Even_ind`.** Choose a motive that ignores the proof,
`motive := fun n _ => P n`, and you get exactly the HOL4 theorem, in its
*strong* form (`Even k` is available in the step):
```lean
theorem Even_ind (P : ℕ → Prop) (h0 : P 0)
    (h2 : ∀ k, Even k → P k → P (k + 2)) : ∀ n, Even n → P n :=
  fun n h => Even.rec (motive := fun n _ => P n) h0 h2 h     -- ✓
```
This is the "least predicate closed under the rules" property, from §6.3: any
`P` closed under the rules contains `Even`.
- **HOL4:** `Hol_reln` proves this *from* the impredicative definition.
- **Lean:** it is an axiom-like primitive of the kernel.

**What `induction h` actually does.** It infers the motive from your goal and
applies `Even.rec`, with one goal per constructor. `by?` shows the term ✓:
```
Even.rec (Eq.refl (0 % 2)) (fun k hk ih => …) h
```
The names in `| add_two k hk ih` are the binders of the second minor premise:
`k`, `hk : Even k`, and `ih : motive k hk`. `cases h` uses `Even.casesOn`, the
same eliminator without the IH. A structurally recursive pattern-matching proof
is compiled down to `Even.rec` too. So `rec` is the only real elimination
principle, and everything else is a front end to it.

**Compare with data types** ✓:
```
Nat.rec  : {motive : ℕ → Sort u} → motive Nat.zero → ((n : ℕ) → motive n → motive n.succ) → (t : ℕ) → motive t
List.rec : {motive : List α → Sort u} → motive [] → ((head : α) → (tail : List α) → motive tail → motive (head :: tail)) → (t : List α) → motive t
```
Two differences:
1. **Indices.** `Even`'s motive takes the index `a : ℕ` as well as the proof.
   This is the dependent-family recursor, as for `Vec α n`. Because the motive
   is abstracted over the index, `induction h` needs the index to be a variable
   (the §6.7 pitfall): `Even (2*n+1)` can't be matched against a motive
   abstracted over a variable `a` unless you generalize first.
2. **Universe of the motive.** `Nat.rec` eliminates into any `Sort u`. That is
   how you define *functions* by recursion: `motive := fun _ => ℕ`.
   `Even.rec`'s motive only goes into `Prop`. ✓ Trying
   `Even.rec (motive := fun _ _ => ℕ) …` fails with "Type mismatch … `Type` …
   expected `Prop`". This is the same "no large elimination from `Prop`" rule
   that blocked extracting a witness from `∃`. Proofs are irrelevant, so you
   may not compute data by inspecting them.

**Computation (ι-reduction).** A recursor applied to a constructor reduces to
the matching case. ✓ These both hold by `rfl`:
```lean
Nat.rec z s 0       = z
Nat.rec z s (n + 1) = s n (Nat.rec z s n)
```
That is how `def`s by structural recursion compute (they compile to `rec`, or
`brecOn`, built on it, as in the `#print List.append` you ran in ch.5). For
`Even` the same rule exists, but since the result is a proof, proof irrelevance
makes it invisible.

**Agda analogy.** Agda never shows you the eliminator. You write dependent
pattern matching, and the coverage and termination checkers justify it. Lean
makes the eliminator a first-class constant, and pattern matching is elaborated
*into* it.
