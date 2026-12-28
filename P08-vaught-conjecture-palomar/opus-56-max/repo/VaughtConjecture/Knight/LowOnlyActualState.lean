/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowSeparatorPaired
public import VaughtConjecture.Knight.FiniteCoverReceivingCore
public import VaughtConjecture.Knight.CappedDonorLowHighNormalization

/-! # An active LOW state below a limit stage

Two lawful, literally shared original sections, with the donor equal to the
family's designated labelling, have a stage-bounded active state. The cutoff
is constructed above the rounded non-top donor maximum and below the stage.
Admission is proved at every grade, not transported upward from a catalogue.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.LowOnlyActualState
open Transform Value ExtOrd CappedDonor LowOnly LowSeparator
noncomputable section

/-- A proper visible value strictly above any value below a limit stage. -/
theorem exists_visible_above {α : LimitStage} (K) {x}
    (hx : x < ofOrd α.1) :
    ∃ b : ExtOrd, SelfVis K b ∧ x < b ∧ b < ofOrd α.1 := by
  rcases x.cases with rfl | rfl | ⟨ν, rfl⟩
  · exact ⟨ofOrd _, (FiniteCoverReceiving.selfVis_ofOrd_add_nat 0 _).mono K.le_succ, bot_lt_ofOrd _, ofOrd_lt_ofOrd.mpr (FiniteCoverReceiving.add_nat_lt_limitStage α.2.pos _)⟩
  · simp_all
  exact ⟨ofOrd _,
    (FiniteCoverReceiving.selfVis_ofOrd_add_nat ν _).mono K.le_succ, by simp, ofOrd_lt_ofOrd.mpr (FiniteCoverReceiving.add_nat_lt_limitStage (ofOrd_lt_ofOrd.mp hx) _)⟩

variable {n K : ℕ} {P C : SemScheme n} (F : LowOnly.Family P C K)

/-- The cutoff does not contribute to the designated non-top donor maximum. -/
theorem cutoffCut_actual (v b) :
    cutoffCut K (donorField F) (State.profile ⟨F.p, v, b⟩) =
      cutoffCut K (donorField F) (State.profile ⟨F.p, v, ⊥⟩) := by
  unfold cutoffCut
  congr 1
  apply donorMax_congr
  intro d hd
  rcases d with d | d | d
  · rfl
  · rfl
  exact hd.elim

/-- Construct the active state, with all original proper fields and the cutoff
below the stage. This uses only the two original lawful labellings. -/
theorem exists_active {α : LimitStage} (v)
    (hv : RespectsSemantics C.rows v) (hshared : F.root.Shared F.p v)
    (hpbound : ∀ d, F.p d ≠ ⊤ → F.p d < ofOrd α.1) :
    ∃ b : ExtOrd,
      b < ofOrd α.1 ∧
      (∀ j, F.Admissible j ⟨F.p, v, b⟩) ∧
      cutoffCut K (donorField F) (State.profile ⟨F.p, v, b⟩) < b := by
  classical
  let S₀ : State P C := ⟨F.p, v, ⊥⟩
  have hcut : cutoffCut K (donorField F) S₀.profile < ofOrd α.1 :=
    evr_lt_of_lt_limit (limitPart_of_succLimit α.2) (by
    apply (Finset.sup_lt_iff (bot_lt_ofOrd _)).mpr
    intro f hf
    have hd := (Finset.mem_filter.mp hf).2
    rcases f with d | d | d
    · exact hpbound d hd
    · exact hd.elim
    exact hd.elim) K K
  obtain ⟨b, hbvis, hactive, hb⟩ := exists_visible_above K hcut
  exact ⟨b, hb, fun j =>
    { lawfulP := F.p_lawful.toBelow _
      lawfulC := hv.toBelow _
      shared := hshared
      futureP := fun d _ => SelfVis.mono ((F.p_lawful.orderly d).symm) (P.scheme.grade_pos d)
      futureC := fun d _ => SelfVis.mono ((hv.orderly d).symm) (C.scheme.grade_pos d)
      cutoff := hbvis.mono (by omega)
      low := by simp_all }, by grind [cutoffCut_actual]⟩

end
end VaughtConjecture.Knight.LowOnlyActualState
