/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedSource
public import VaughtConjecture.Knight.GrowthScalarLedger
public import VaughtConjecture.Knight.GrowthFiniteReflection

/-! # Growth families as admissible profile sources -/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthSource
open Transform Value ExtOrd AmalgamationPlan Growth
noncomputable section

private theorem faceMap_eq {m n} (D F)
    (f : Fin m ↪ Fin n) (hv hf d) :
    SemSchemeBoundaryInput.faceMap D F f hv hf d =
      CellScheme.restrictFace.toCell D.scheme f hv (SemScheme.castCell hf.symm d) := by
  aesop

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft
    I.commonRight I.visibleRight I.faceRight X)

include T in
theorem shared {j S} (hs : Admitted X j S)
    (d : Cell I.common.scheme) :
    S.donorValues (I.shared.f d) = S.privateValues (I.shared.g d) := by
  let d' : I.common.scheme.below (Finset.univ, m) :=
    ⟨d, Finset.subset_univ _, (I.common.scheme.grade_le_card_scope d).trans
      (by simpa using Finset.card_le_univ (I.common.scheme.scope d))⟩
  let a :=
    CappedDonor.bP I.commonLeft I.visibleLeft m
      (CappedDonor.castBelow I.faceLeft.symm _ d')
  have he := hs.shared (T.full a)
  change S.donorValues a.1 = S.privateValues _ at he
  rwa [← T.at_occurrence, show a.1 = I.shared.f d by
    change CellScheme.restrictFace.toCell _ _ _
      _ = _
    erw [CappedDonor.castBelow_val]
    exact (faceMap_eq _ _ _ _ _ d).symm, show (rootMap I.common I.commonLeft I.visibleLeft I.faceLeft
      I.commonRight I.visibleRight I.faceRight m a).1 = I.shared.g d by
    erw [CappedDonor.commonFace_apply]
    rw [show (CappedDonor.bP I.commonLeft I.visibleLeft m).symm a =
      CappedDonor.castBelow I.faceLeft.symm _ d' from by grind,
      CappedDonor.castBelow_castBelow_symm]
    change CellScheme.restrictFace.toCell _ _ _
      _ = _
    erw [CappedDonor.castBelow_val]
    exact (faceMap_eq _ _ _ _ _ d).symm] at he

/-- The growth family as an admissible profile source. -/
@[reducible] def source : Padded.Source I where
  Field := Field I.right.scheme I.left.scheme
  field := Padded.pairField I Sum.inr Sum.inl
  Adm j a := ∃ S, Admitted X j S ∧ S.profile = a
  zero j := ⟨_, zero_admitted X j, by aesop⟩
  visible _ := by rintro ⟨S, hS, rfl⟩; exact hS.visible
  down _ hij := by rintro ⟨S, hS, rfl⟩; exact ⟨S, hS.down X hij, rfl⟩
  map hj h hσ hb := by
    obtain ⟨S, hS, rfl⟩ := h
    exact ⟨_, hS.map_on_profile X hσ hj hb, funext (S.profile_map _)⟩
  lawful := by
    rintro j _ ⟨S, hS, rfl⟩
    exact Padded.pairField_lawful I Sum.inr Sum.inl (shared I X T hS)
      (by omega) (by omega) hS.donor_lawful hS.private_lawful

/-- The private side of a growth source. -/
@[reducible] def privateSide (hC : C ⊂ A) : (source I X T).Side where
  toFace := .right I hC
  cut := id
  cut_le _ := le_rfl
  le_cut _ := id
  cut_mono := monotone_id
  lawful := by
    rintro j _ ⟨S, hS, rfl⟩
    exact Padded.respects_congr hS.private_lawful fun d =>
      Padded.pairField_right I Sum.inr Sum.inl (shared I X T hS) d.1
  repair := by
    rintro j _ - ⟨S, hS, rfl⟩ p hp γ hγ hag
    obtain ⟨S', hS', hr, hc, -⟩ := T.private_all hS hp hγ fun d => (hag d).trans (congrArg (min · γ)
      (Padded.pairField_right I Sum.inr Sum.inl (shared I X T hS) d.1))
    exact ⟨_, ⟨S', hS', rfl⟩, fun d => (Padded.pairField_right I Sum.inr Sum.inl
      (shared I X T hS') d.1).trans (hr d), hc⟩

/-- The donor side of a growth source whose arity is below the activation grade. -/
@[reducible] def donorSide (hB : B ⊂ A) (hsmall : n + 1 < X.req.N) : (source I X T).Side where
  toFace := .left I hB
  cut := id
  cut_le _ := le_rfl
  le_cut _ := id
  cut_mono := monotone_id
  lawful := by
    rintro j _ ⟨S, hS, rfl⟩
    exact Padded.respects_congr hS.donor_lawful fun d =>
      Padded.pairField_left I Sum.inr Sum.inl S.profile d.1
  repair := by
    rintro j _ hj ⟨S, hS, rfl⟩ p hp γ hγ hag
    obtain ⟨S', hS', hr, hc, -⟩ := T.donor_before (hj.trans_lt hsmall) hS hp hγ
      fun d => (hag d).trans (congrArg (min · γ) (Padded.pairField_left I Sum.inr Sum.inl S.profile d.1))
    exact ⟨_, ⟨S', hS', rfl⟩, fun d => (Padded.pairField_left I Sum.inr Sum.inl S'.profile d.1).trans
      (hr d), hc⟩

theorem covered (hB : B ⊂ A) (hC : C ⊂ A) (hsmall : n + 1 < X.req.N) : (source I X T).Covered := by
  rintro S (h | h)
  exacts [⟨donorSide I X T hB hsmall, h, .inl le_rfl⟩, ⟨privateSide I X T hC, h, .inr le_rfl⟩]

end
end VaughtConjecture.Knight.GrowthSource
