/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.NormalForm

/-! # The one-point type with a prescribed successor label (Lemma 4.2.2, second clause)

Knight's Lemma 4.2.2 asserts, besides `S^α_1 ≠ ∅` and the mute domain, that for any non-zero
non-limit `γ < α` there is a one-point type with a cell labelled `γ`.  V-C had compiled only
the mute clause (`SemScheme.mute`, `StageType.mute`, `Knight/Domain.lean`).  This module builds
the successor-labelled one-point type faithfully, for every `γ` with `γ + 1 < α`:

* the domain `successorOneSemScheme`: the complete arity-one cell scheme of the mute chain,
  with every row the constant `1` (`successorOneSemantics`).  The rows are coded
  (`1 = ω·0 + 1`, `1 ≤ grade + 1`), orderly (`1` is self-visible at grade `1`), consistent
  (locality by the reflexive transform, availability at the cell itself), and bountiful
  vacuously — an arity-one plan has the single graded pair `(univ, 1)`, so no strict pair
  `⟨C,i⟩ ≺ ⟨B,j⟩` exists (`gradedPair_unique_fin_one`);
* the labelling: the constant `γ + 1`, self-visible at grade `1` for every `γ`
  (`successor_selfVisible`: its finite part is `finitePart γ + 1 ≥ 1`), strictly bounded at
  `α`, and respecting the semantics: locality is the transform `1 ↦ γ + 1` through the
  step shifter `constNonbot (γ + 1)` (`⊥ ↦ ⊥`, everything else to `γ + 1`), whose Def. 2.3.9
  legality — clause 5 included — is the compiled `IsStepShifter.transformsTo` of
  `Knight/NormalForm.lean`; availability is at the cell itself.

`exists_successorOneType_of_lt` is the clause as consumed by the coatom-amalgamation
candidates (`Knight/CoatomAmalgamation.lean`): at a limit stage, for every `γ < α`, a one-point
type with a cell labelled `γ + 1`.  Construction-private, not root-exported. -/

@[expose] public section

namespace VaughtConjecture.Knight

open VaughtConjecture.AmalgamationPlan
open Transform Value ExtOrd

/-! ### The constant-off-bottom shifter -/

/-- The shifter sending `⊥` to `⊥` and every other label to the constant `c`. -/
noncomputable def constNonbot (c x : ExtOrd) : ExtOrd :=
  if x = ⊥ then ⊥ else c

@[simp] theorem constNonbot_bot (c) : constNonbot c ⊥ = ⊥ := by
  rfl

@[simp] theorem constNonbot_ofOrd (c x) :
    constNonbot c (ofOrd x) = c := by
  rfl

theorem monotone_constNonbot (c) : Monotone (constNonbot c) := by
  intro x y hxy
  grind [bot_le, constNonbot]

/-- `constNonbot c` is a `K`-step shifter whenever `c ≠ ⊥` is self-visible at `K`: it is
constant on every block, and its `⊥`-fiber is `{⊥}`. -/
theorem isStepShifter_constNonbot {K c}
    (hc0 : c ≠ ⊥) (hc : extVisibilityReplace c K K = c) :
    IsStepShifter K (constNonbot c) where
  map_bot := constNonbot_bot c
  mono := monotone_constNonbot c
  selfVis x k hk _ := by
    grind [constNonbot, extVisReplace_self_of_le]
  blockwise _ := Or.inr (by aesop)
  bot_blocks _ _ _ hbot := by
    assumption

/-! ### Arity one: every cell has grade `1`, and there is one graded pair -/

/-- On a scheme over `Fin 1` every cell has grade `1`. -/
theorem grade_eq_one_of_fin_one (D : CellScheme (ι := Fin 1) Finset.univ) (d) :
    D.grade d = 1 := by
  have hpos := D.grade_pos d
  have hscope := D.grade_le_card_scope d
  have hcard : (D.scope d).card ≤ 1 := (Finset.card_le_univ _).trans (by simp)
  omega

/-- The graded plan of a plan on `Fin 1` has a single member, `(univ, 1)`. -/
theorem gradedPair_unique_fin_one
    (D : CellScheme (ι := Fin 1) Finset.univ)
    {X Y}
    (hX : X ∈ Plan.gradedPlan D.plan) (hY : Y ∈ Plan.gradedPlan D.plan) : X = Y := by
  rcases X with ⟨BX, jX⟩
  rcases Y with ⟨BY, jY⟩
  obtain ⟨_, hjX0, hjXB⟩ := Plan.mem_gradedPlan.mp hX
  obtain ⟨_, hjY0, hjYB⟩ := Plan.mem_gradedPlan.mp hY
  change jX ≤ BX.card at hjXB
  have hcX : BX.card ≤ 1 := BX.card_le_univ
  have hBXcard : BX.card = 1 := by omega
  have hBXeq : BX = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp_all)
  have hBYeq : BY = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by grind)
  grind

/-! ### The domain: constant row `1` on the arity-one mute scheme -/

/-- The label `1` is self-visible at grade `1`. -/
theorem one_selfVisible :
    extVisibilityReplace (ofOrd (1 : ℕ)) 1 1 = ofOrd (1 : ℕ) := by
  rw [extVisibilityReplace_self_iff]
  refine Or.inr (Or.inr ⟨(1 : ), rfl, ?_⟩)
  have h := finitePart_limitPart_add_nat 0 1
  simp_all [limitPart]

/-- The semantics on the arity-one mute scheme whose every row is the constant `1`. -/
noncomputable def successorOneSemantics :
    Semantics (SemScheme.muteChain 1).scheme where
  E := fun _ _ => ofOrd (1 : )
  orderly _ d := by
    grind [grade_eq_one_of_fin_one, one_selfVisible.symm]

/-- The constant-`1` rows are consistent: each row respects the restricted semantics by the
reflexive transform, with availability at the cell itself. -/
theorem successorOneSemantics_consistent : successorOneSemantics.IsConsistent := by
  intro Sig
  refine
    { orderly := successorOneSemantics.orderly Sig
      locality := fun d => by
        change TransformsTo _ (fun _ => ofOrd _)
          fun _ => min (ofOrd _) (ofOrd _)
        simp [TransformsTo.refl]
      availability := fun _ e _ _ => ⟨e, rfl, le_rfl⟩ }

/-- The arity-one domain with constant row `1`: coded, consistent, bountiful (vacuously —
there is no strict pair of graded indices), complete. -/
noncomputable def successorOneSemScheme : SemScheme 1 where
  scheme := (SemScheme.muteChain 1).scheme
  rows := successorOneSemantics
  rows_coded _ _ := by
    change ExtOrd.IsCodedLabel _ (ofOrd _)
    exact Or.inr ⟨0, 1, by omega, by simp⟩
  consistent := successorOneSemantics_consistent
  bountiful _ _ hCI hBJ _ hne _ _ _ _ _ _ _ :=
    absurd (gradedPair_unique_fin_one _ hCI hBJ) hne
  complete := (SemScheme.muteChain 1).complete

/-! ### The labelling `γ + 1` -/

/-- Every successor label is self-visible at grade `1`: its finite part is at least `1`. -/
theorem successor_selfVisible (γ) :
    extVisibilityReplace (ofOrd (γ + 1)) 1 1 = ofOrd (γ + 1) := by
  rw [extVisibilityReplace_self_iff]
  refine Or.inr (Or.inr ⟨γ + 1, rfl, ?_⟩)
  have hfp : finitePart (γ + 1) = finitePart γ + 1 := by
    have hnormal : γ + 1 = limitPart γ + (finitePart γ + 1 : ) := by
      rw [show γ + 1 = limitPart γ + finitePart γ + 1 by grind [decomposition], add_assoc, show finitePart γ + 1 = ((finitePart γ + 1 : ) : Ordinal) by simp]
    grind [finitePart_limitPart_add_nat]
  omega

/-- The constant labelling `γ + 1` respects the constant-`1` semantics: orderliness by
self-visibility, locality by the step shifter `constNonbot (γ + 1)` at threshold `1`,
availability at the cell itself. -/
theorem successorOneLabel_respects (γ) :
    RespectsSemantics successorOneSemantics fun _ => ofOrd (γ + 1) where
  orderly _ := by
    grind [grade_eq_one_of_fin_one, successor_selfVisible]
  locality Sig := by
    simpa [successorOneSemantics] using
      (isStepShifter_constNonbot (ofOrd_ne_bot _) (successor_selfVisible γ)).transformsTo
          (by simp [grade_eq_one_of_fin_one]) fun _ => ofOrd 1
  availability _ Xi _ _ := by grind

/-- **The successor-labelled one-point type** (Lemma 4.2.2, second clause): for `γ + 1 < α`,
the stage type on `successorOneSemScheme` with every cell labelled `γ + 1`. -/
noncomputable def successorOneType (α γ) (hγ : γ + 1 < α) : S α 1 where
  scheme := successorOneSemScheme
  label := fun _ => ofOrd _
  label_bound _ := Or.inl (ofOrd_lt_ofOrd.mpr hγ)
  respects := successorOneLabel_respects γ

/-- For `γ + 1 < α` there is a one-point type with a cell labelled `γ + 1` (the cell exists by
completeness at the graded pair `(univ, 1)`). -/
theorem exists_successorOneType {α γ} (hγ : γ + 1 < α) :
    ∃ (r : S α 1) (Sig : Cell r.scheme.scheme), r.label Sig = ofOrd (γ + 1) := by
  let r := successorOneType α γ hγ
  obtain ⟨Sig, -⟩ := r.scheme.complete (Finset.univ, 1)
    (Plan.mem_gradedPlan.mpr ⟨r.scheme.scheme.isPlan.domain_mem, by omega, by simp⟩)
  exact ⟨r, Sig, rfl⟩

/-- At a limit stage, every `γ < α` has a one-point type with a cell labelled `γ + 1`. -/
theorem exists_successorOneType_of_lt {α γ} (hα : Order.IsSuccLimit α)
    (hγ : γ < α) :
    ∃ (r : S α 1) (Sig : Cell r.scheme.scheme), r.label Sig = ofOrd (γ + 1) :=
  exists_successorOneType (hα.add_one_lt hγ)

end VaughtConjecture.Knight
