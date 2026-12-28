/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RootedExtension
public import VaughtConjecture.Knight.TerminalBase
public import VaughtConjecture.AmalgamationPlan.Plan
public import VaughtConjecture.Knight.PairedTrace

/-! # Literal one-point rooted transfer: interface, terminal dichotomy, iteration

## The request-local dichotomy (Lemma 5.5.1 + Prop. 7.3.3 reorganized)

The paper's two global cases — hollow/finite characteristic ⇒ requests transfer (Prop. 7.3.3);
non-hollow/infinite characteristic ⇒ the model prolongs (Lemma 5.5.1) — reorganized as one
request-local disjunction: every selected rooted one-point request is realized, or the source
prolongs to the next block.  At a terminal source the second disjunct is impossible, so every
request transfers.  The substantive direction (from a failed request, build the next-block
prolongation) is
the provisional `M⁺` construction, parked: it needs the faithful transitivity of `⇒`
(Lemma 2.3.14, blocked math).

## Iteration

`rootedExtensionOver_of_onePoint`: literal one-point rooted transfer iterates to the
finite-extension `RootedExtensionOver` (trivial admissibility): walk the plan of the target
from the face `image f` to the full face one coordinate at a time
(`IsPlan.exists_visible_card_succ_superface`), extending the enumeration by `snoc`; at the full
face the enumeration is a bijection and exact consistency reindexes the realization to `f`.
Admissibility is trivial: the paper's cutoff clauses are automatic on tail-core charts
(`FiniteCoreEnvelope`).  Hence KVC need only supply literal one-point transfer over the
selected root.

Construction-private (not root-exported). -/

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower KnightRealization

universe w

variable {α : LimitStage} {M : Type w}

/-- **Literal one-point rooted transfer** (Prop. 7.3.3's shape): over every evaluated tuple
containing the root, every admissible one-point extension of the realized label is realized
(the new point is the last coordinate). -/
def OnePointRootedExtensionOver (W : KnightRealization α M) {c} (core : Fin c ↪ M)
    (Adm : RootedAdmissibility α) : Prop :=
  ∀ {n } (t ) (p : S α.1 n), (∃ e : Fin c ↪ Fin n, e.trans t = core) →
    W.eval t = some p →
    ∀ (P ), typeMap Fin.castSuccEmb P = some p → Adm Fin.castSuccEmb p P →
      ∃ u : Fin _ ↪ M, Fin.castSuccEmb.trans u = t ∧ W.eval u = some P

/-! ### Iteration -/

open AmalgamationPlan

/-- The trivial admissibility predicate. -/
def AdmTop (α) : RootedAdmissibility α := fun _ _ _ => True

theorem image_snoc_univ {n N} (e : Fin n ↪ Fin N) (x hx) :
    Finset.univ.image (snoc e x hx) =
      insert x (Finset.univ.image e) := by
  ext
  simp_all
  constructor
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i (Fin.last n) with rfl | h
    · simp
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
    simp
  rintro (hy | ⟨j, rfl⟩)
  · grind [snoc_apply_last]
  exact ⟨j.castSucc, by simp⟩

/-- The chain invariant at a visible face `B` of `P`: an enumeration `e` of `B` extending `f`
through `c`, and a realization of `P ↾ e` extending `t` through `c`. -/
structure FaceRealization (W : KnightRealization α M) {n N} (t f) (P : S α.1 N) (B) : Type w where
  k : ℕ
  e : Fin k ↪ Fin N
  image_e : Finset.univ.image e = B
  c : Fin n ↪ Fin k
  c_e : c.trans e = f
  u : Fin k ↪ M
  c_u : c.trans u = t
  hvis : Finset.univ.image e ∈ P.scheme.scheme.plan
  eval_u : W.eval u = some (P.restrictFace e hvis)

/-- The chain step: a visible superface with one more coordinate. -/
theorem FaceRealization.step {W : KnightRealization α M} {c₀ core}
    (hone : OnePointRootedExtensionOver W core (AdmTop α)) {n N t}
    (hroot : ∃ e₀ : Fin c₀ ↪ Fin n, e₀.trans t = core) {f} {P : S α.1 N}
    {B C} (R : FaceRealization W t f P B) (hC : C ∈ P.scheme.scheme.plan)
    (hBC : B ⊂ C) (hcard : C.card = B.card + 1) : Nonempty (FaceRealization W t f P C) := by
  classical
  obtain ⟨x, hxC, hxB⟩ := Finset.exists_of_ssubset hBC
  have hCeq : C = insert x B := by
    symm
    apply Finset.eq_of_subset_of_card_le
    all_goals grind
  let e' := snoc R.e x (by
    rintro ⟨i, hi⟩
    apply hxB
    rw [← R.image_e]
    grind)
  have himg : Finset.univ.image e' = C := by
    rw [image_snoc_univ, R.image_e, hCeq]
  have hvis' : Finset.univ.image e' ∈ P.scheme.scheme.plan := by grind
  have hP' := typeMap_eq_some e' P hvis'
  obtain ⟨u', hu'u, hu'P⟩ := hone R.u _ (by
    obtain ⟨e₀, he₀⟩ := hroot
    exact ⟨e₀.trans R.c, by rw [Function.Embedding.trans_assoc, R.c_u, he₀]⟩) R.eval_u _ (by
    rw [typeMap_trans Fin.castSuccEmb e' P _ hP', castSuccEmb_trans_snoc]
    exact typeMap_eq_some R.e P R.hvis) trivial
  refine ⟨⟨R.k + 1, e', himg, R.c.trans Fin.castSuccEmb, ?_, u', ?_, hvis', hu'P⟩⟩
  · rw [Function.Embedding.trans_assoc, castSuccEmb_trans_snoc, R.c_e]
  · rw [Function.Embedding.trans_assoc, hu'u, R.c_u]

/-- A maximal realized face is full: every proper face admits a strict extension. -/
theorem FaceRealization.exists_full {α M}
    {W : KnightRealization α M} {c₀ core}
    (hone : OnePointRootedExtensionOver W core (AdmTop α)) {n N t}
    (hroot : ∃ e₀ : Fin c₀ ↪ Fin n, e₀.trans t = core) {f} {P : S α.1 N}
    {B} (hB : B ∈ P.scheme.scheme.plan)
    (R : FaceRealization W t f P B) : Nonempty (FaceRealization W t f P Finset.univ) := by
  classical
  let faces := Finset.univ.filter fun C : Finset _ =>
    C ∈ P.scheme.scheme.plan ∧ Nonempty (FaceRealization W t f P C)
  have hinit : B ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, ⟨R⟩⟩
  obtain ⟨C, hC, hmax⟩ := faces.exists_max_image Finset.card (by grind)
  obtain ⟨hCvis, ⟨RC⟩⟩ := (Finset.mem_filter.mp hC).2
  by_cases hfull : C = Finset.univ
  · grind
  obtain ⟨D, hD, hCD, hcard⟩ :=
    P.scheme.scheme.isPlan.exists_visible_card_succ_superface hCvis hfull
  have hDmem : D ∈ faces := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hD, RC.step hone hroot hD hCD hcard⟩
  grind

/-- **One-point rooted transfer iterates to finite-extension rooted transfer** (trivial
admissibility). -/
theorem rootedExtensionOver_of_onePoint {W}
    (hcons : W.IsExactParentConsistent) {c₀} {core : Fin c₀ ↪ M}
    (hone : OnePointRootedExtensionOver W core (AdmTop α)) :
    RootedExtensionOver W core (AdmTop α) := by
  intro n t p hroot ht N f P hfP _
  -- the base face
  have hvis : Finset.univ.image f ∈ P.scheme.scheme.plan :=
    by grind [typeMap_isSome_iff]
  have hp : P.restrictFace f hvis = p := by
    grind [typeMap_eq_some]
  let R₀ : FaceRealization W t f P _ :=
    ⟨n, f, rfl, Function.Embedding.refl _, Function.Embedding.refl_trans _, t,
      Function.Embedding.refl_trans _, hvis, by grind⟩
  obtain ⟨R⟩ :=
    R₀.exists_full hone hroot hvis
  -- the full face: `e` is a bijection
  let eq := R.e.equivOfSurjective (by
    intro y
    have hy : y ∈ Finset.univ.image R.e := by rw [R.image_e]; simp
    grind)
  let g := eq.symm.toEmbedding
  exact ⟨g.trans R.u, by
    rw [(show f.trans (g.trans R.u) = (R.c.trans R.e).trans (g.trans R.u) by simp [R.c_e.symm]), Function.Embedding.trans_assoc, ← Function.Embedding.trans_assoc R.e g R.u, (Function.Embedding.ext eq.symm_apply_apply : R.e.trans g = Function.Embedding.refl _),
      Function.Embedding.refl_trans, R.c_u], by
    rw [exactParent_typeMap hcons R.u _ g R.eval_u,
      typeMap_trans g R.e P _ (typeMap_eq_some R.e P R.hvis), (Function.Embedding.ext eq.apply_symm_apply : g.trans R.e = Function.Embedding.refl _), typeMap_refl]⟩

end VaughtConjecture.Knight
