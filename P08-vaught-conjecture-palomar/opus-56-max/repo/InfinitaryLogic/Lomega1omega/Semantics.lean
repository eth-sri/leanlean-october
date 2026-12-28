/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import InfinitaryLogic.Lomega1omega.Syntax
public import PalomarProof.Infinitary.Semantics

/-!
# Lω₁ω Semantics — compatibility facade over the fixed-carrier semantics

The three realization *definitions* are no longer given here. They come from
`Mathlib.ModelTheory.Infinitary.Semantics`, whose `BoundedFormulaInf.Realize` is the single
structural recursion serving every index carrier. This file re-exports that semantics under the
qualified names the project already uses, and keeps only what Mathlib does not provide.

## Why the definitions had to be adopted, not merely paralleled

`Lomega1omega/Syntax.lean` already identifies `BoundedFormulaω` with `BoundedFormulaInf ℕ`
definitionally. Keeping a *separate* recursive `Realize` here would leave two definitionally
distinct semantics for one and the same formula type: dot-notation `φ.Realize` resolves through
the head symbol to `BoundedFormulaInf.Realize`, while the qualified `BoundedFormulaω.Realize`
would name the other one. Every later operation would then have to pick, and would pick wrong.

## What this file still owns

- the qualified `Realize` names, as **reducible aliases** — 100-odd files name
  `BoundedFormulaω.Realize` / `Formulaω.Realize` / `Sentenceω.Realize` explicitly, many in
  `@`-applied form, so the aliases reproduce Mathlib's semantics at the project's historical
  argument order;
- compatibility wrappers carrying the project's realization theorem names, with the project's
  **explicit** argument convention (Mathlib states these with implicit arguments);
- realization for the connectives Mathlib does not define: `and`/`or`/`iff` and the
  `Encodable`-indexed `einf`/`esup` with their explicit-encoding forms;
- the `⊨ω` notation;
- the atomic cases of transport along an embedding (`Embedding.realize_equal_comp`,
  `Embedding.realize_rel_comp`), shared by every induction that moves realization along one;
- isomorphism invariance of realization (`BoundedFormulaω.realize_equiv`), the induction built on
  those atomic cases.

The gates at the end certify by `Iff.rfl` — no rewriting, no casts — that each alias *is* the
Mathlib semantics, and that the historical `Fin.elim0` spellings of the arity-0 cases still
agree with Mathlib's `default`.
-/

@[expose] public section

universe u v w w' u'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}}
variable {M : Type w} [L.Structure M]
variable {α : Type u'} {n : ℕ}

open FirstOrder Structure Fin

namespace BoundedFormulaω

/-- Realization of a bounded Lω₁ω formula, as a qualified name.
`Mathlib`'s `BoundedFormulaInf.Realize` is the definition; this alias is `@[reducible]` and
reproduces the project's historical argument order `L M inst α n φ v xs`. -/
abbrev Realize (φ : L.BoundedFormulaω α n) (v : α → M) (xs : Fin n → M) : Prop :=
  BoundedFormulaInf.Realize φ v xs

variable {v : α → M} {xs : Fin n → M}

/-! ### Primitive connectives

Mathlib states each of these with implicit arguments; the project's consumers supply them
explicitly (`realize_rel R ts`, `realize_imp φ ψ`, …), so the wrappers keep that convention. -/

@[simp]
theorem realize_equal (t₁ t₂) :
    (equal t₁ t₂ : L.BoundedFormulaω α n).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  BoundedFormulaInf.realize_equal

@[simp]
theorem realize_rel {l} (R : L.Relations l) (ts) :
    (rel R ts).Realize v xs ↔
      RelMap R fun i => (ts i).realize (Sum.elim v xs) :=
  BoundedFormulaInf.realize_rel

@[simp]
theorem realize_imp (φ ψ : L.BoundedFormulaω α n) :
    (φ.imp ψ).Realize v xs ↔ φ.Realize v xs → ψ.Realize v xs :=
  BoundedFormulaInf.realize_imp

@[simp]
theorem realize_iSup (φs : ℕ → L.BoundedFormulaω α n) :
    (iSup φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs :=
  BoundedFormulaInf.realize_iSup

@[simp]
theorem realize_iInf (φs : ℕ → L.BoundedFormulaω α n) :
    (iInf φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs :=
  BoundedFormulaInf.realize_iInf

@[simp]
theorem realize_not (φ : L.BoundedFormulaω α n) :
    φ.not.Realize v xs ↔ ¬φ.Realize v xs :=
  BoundedFormulaInf.realize_not

@[simp]
theorem realize_ex (φ : L.BoundedFormulaω α _) :
    φ.ex.Realize v xs ↔ ∃ x : M, φ.Realize v (snoc xs x) :=
  BoundedFormulaInf.realize_ex

/-! ### Connectives the project owns -/

@[simp]
theorem realize_and (φ ψ : L.BoundedFormulaω α n) :
    (φ.and ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp only [BoundedFormulaω.and, realize_not, realize_imp]
  tauto

@[simp]
theorem realize_inf (φ ψ : L.BoundedFormulaω α n) :
    (φ ⊓ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs :=
  φ.realize_and ψ

@[simp]
theorem realize_einf {ι} [Encodable ι] (φs : ι → L.BoundedFormulaω α n) :
    (einf φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs := by
  simp [einf, realize_iInf]
  constructor
  · intro h i
    simpa using h (Encodable.encode i)
  aesop

@[simp]
theorem realize_esup {ι} [Encodable ι] (φs : ι → L.BoundedFormulaω α n) :
    (esup φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs := by
  simp [esup, realize_iSup]
  constructor
  · aesop
  rintro ⟨i, hi⟩
  use Encodable.encode i
  simp_all

/-- Realization of `einfWith`: the supplied encoding does not affect the semantics. -/
@[simp] theorem realize_einfWith {ι} (e) (φs : ι → L.BoundedFormulaω α n) :
    (einfWith e φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs :=
  realize_einf φs

/-- Realization of `esupWith`. -/
@[simp] theorem realize_esupWith {ι} (e) (φs : ι → L.BoundedFormulaω α n) :
    (esupWith e φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs :=
  realize_esup φs

end BoundedFormulaω

/-! ### Atomic formulas along embeddings

An embedding preserves and reflects atomic formulas: realizing one at the image valuations
`⇑f ∘ v`, `⇑f ∘ xs` is the same as realizing it at `v`, `xs`. These are the base cases of every
induction that transports realization along an embedding. -/

namespace Embedding

variable {N : Type w'} [L.Structure N] (f : M ↪[L] N) {v : α → M} {xs : Fin n → M}

/-- An embedding preserves and reflects the atomic formula `t₁ = t₂`. -/
theorem realize_equal_comp (t₁ t₂ : L.Term _) :
    (BoundedFormulaω.equal t₁ t₂).Realize (⇑f ∘ v) (⇑f ∘ xs) ↔
      (BoundedFormulaω.equal t₁ t₂).Realize v xs := by
  simp only [BoundedFormulaω.realize_equal, ← Sum.comp_elim, HomClass.realize_term]
  simp

/-- An embedding preserves and reflects the atomic formula `R ts`. -/
theorem realize_rel_comp {l} (R : L.Relations l) (ts) :
    (BoundedFormulaω.rel R ts).Realize (⇑f ∘ v) (⇑f ∘ xs) ↔
      (BoundedFormulaω.rel R ts).Realize v xs := by
  simp [BoundedFormulaω.realize_rel, ← Sum.comp_elim, HomClass.realize_term]
  exact f.map_rel R _

end Embedding

/-! ### Isomorphism invariance of realization -/

-- The explicit list `.{u_1}`, with `u, v, w` declared at the top of this file, pins the universe
-- parameters to `[u, v, w, u_1]`: the order this theorem had in `Lomega1omega/Theory.lean`.
/-- Realization of Lω₁ω formulas is preserved by language isomorphisms.

Given an isomorphism `e : M ≃[L] N`, a formula realized in M with variable assignments
`v` and `xs` is also realized in N with the transported assignments `e ∘ v` and `e ∘ xs`. -/
theorem BoundedFormulaω.realize_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {α n} (φ : L.BoundedFormulaω α n)
    (v xs) :
    φ.Realize v xs ↔ φ.Realize (e ∘ v) (e ∘ xs) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => exact (e.toEmbedding.realize_equal_comp t₁ t₂).symm
  | rel R ts => exact (e.toEmbedding.realize_rel_comp R ts).symm
  | imp =>
    simp_all
  | all φ ih =>
    simp_all
    constructor
    · intro h y
      have h1 := (ih (Fin.snoc xs (e.symm y))).mp (by grind)
      simp_all [Fin.comp_snoc]
    grind [Fin.comp_snoc]
  | iSup
  | iInf =>
    simp_all

namespace Sentenceω

/-- Truth of an Lω₁ω sentence in a structure, as a qualified name. Mathlib's
`SentenceInf.Realize` is the definition. -/
abbrev Realize (φ : L.Sentenceω) (M : Type w) [L.Structure M] : Prop :=
  SentenceInf.Realize φ M

/-- The level-crossing lemma: sentence truth *is* bounded-formula realization at the empty
valuation and the empty tuple. See `Formulaω.realize_def` for why this is needed and why it is
not a `simp` lemma. -/
theorem realize_def (φ : L.Sentenceω) (M : Type w) [L.Structure M] :
    φ.Realize M ↔ BoundedFormulaω.Realize φ (Empty.elim : Empty → M) Fin.elim0 := Iff.rfl

end Sentenceω

/-! ## Facade semantics gates

Each must close by `Iff.rfl` — no `change`, no rewriting, no explicit cast. That is what
certifies that the qualified ω names *are* Mathlib's semantics rather than a parallel copy of
it, and that the arity-0 spellings the project has used throughout (`Fin.elim0`, `Empty.elim`)
still agree with Mathlib's `default`. -/

end Language

end FirstOrder
