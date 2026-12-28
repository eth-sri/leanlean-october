/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Model

/-! # Literal common faces

The face identification of the capped-donor reference data (`CappedDonor.Ref.face`, with its
lawfulness transport `face_respects`) derived from **literal face restrictions**: when the
request scheme `P` restricted along `fP` and the private scheme `C` restricted along `fC` are the
same domain `F` (as `SemScheme`s), the lower sets `(fP[univ], KA)` of `P` and `(fC[univ], KA)`
of `C` are identified through `F` (`commonFace`), and restricted lawfulness transports along the
identification in both directions (`commonFace_respects`), by the existing transport of respect
along a face restriction (`RespectsSemanticsBelow.restrictFace` / `.of_restrictFace`) and the
transport along an equality of domains (`castBelow_respects`).  The underlying cell of the
identification is computed by `commonFace_val`; the identification preserves grades
(`commonFace_grade`) and the identifications at two grades agree on a common cell
(`commonFace_val_congr`), which is what makes it a graded identification of the whole literal
root; labels transport along an equality of stage types by `StageType.label_castCell`. -/

@[expose] public section

namespace VaughtConjecture.Knight

open CellScheme.restrictFace

namespace CappedDonor

/-- Transport of a lower set along an equality of domains. -/
def castBelow {n} {X Y : SemScheme n} (h : X = Y) (BJ) :
    X.scheme.below BJ ≃ Y.scheme.below BJ :=
  Equiv.cast (by grind)

theorem castBelow_val {n} {X Y : SemScheme n} (h : X = Y) (BJ d) : (castBelow h BJ d).1 = SemScheme.castCell h d.1 := by
  aesop

theorem castBelow_castBelow_symm {n} {X Y : SemScheme n} (h : X = Y)
    (BJ d) :
    castBelow h BJ (castBelow h.symm BJ d) = d := by
  aesop

/-- Restricted lawfulness transports along an equality of domains. -/
theorem castBelow_respects {n} {X Y : SemScheme n} (h BJ r) :
    RespectsSemanticsBelow Y.rows BJ r ↔
      RespectsSemanticsBelow X.rows BJ fun d => r (castBelow h BJ d) := by
  aesop

/-- Transport of a cell along an equality of domains keeps its grade. -/
theorem castCell_grade {n} {X Y : SemScheme n} (h c) :
    Y.scheme.grade (SemScheme.castCell h c) = X.scheme.grade c := by
  aesop

section CommonFace

variable {n nP J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J} {F : SemScheme n}
  (fP : Fin n ↪ Fin (nP + 1)) (hvP : Finset.univ.image fP ∈ P.scheme.plan)
  (hP : P.restrictFace fP hvP = F)
  (fC : Fin n ↪ Fin J) (hvC : Finset.univ.image fC ∈ C.scheme.plan)
  (hC : C.restrictFace fC hvC = F) (KA : ℕ)

/-- The face bijection on the request side. -/
noncomputable abbrev bP :
    (P.restrictFace fP hvP).scheme.below (Finset.univ, KA) ≃
      P.scheme.below (Finset.univ.image fP, KA) :=
  belowEquiv P.scheme fP hvP rfl

/-- The face bijection on the private side. -/
noncomputable abbrev bC :
    (C.restrictFace fC hvC).scheme.below (Finset.univ, KA) ≃
      C.scheme.below (Finset.univ.image fC, KA) :=
  belowEquiv C.scheme fC hvC rfl

/-- **The identification of the two copies of a literally common face**: through the common
restriction `F`, along the bijections `belowEquiv` of the face restrictions. -/
noncomputable def commonFace :
    P.scheme.below (Finset.univ.image fP, KA) ≃ C.scheme.below (Finset.univ.image fC, KA) :=
  (bP fP hvP KA).symm.trans
    ((castBelow hP _).trans
      ((castBelow hC.symm _).trans (bC fC hvC KA)))

theorem commonFace_apply (a) :
    commonFace fP hvP hP fC hvC hC KA a =
      bC fC hvC KA (castBelow hC.symm _
        (castBelow hP _ ((bP fP hvP KA).symm a))) := rfl

theorem commonFace_symm_apply (e) :
    (commonFace fP hvP hP fC hvC hC KA).symm e =
      bP fP hvP KA (castBelow hP.symm _
        (castBelow hC _ ((bC fC hvC KA).symm e))) := by
  rfl

/-- The underlying cell of the identification. -/
theorem commonFace_val (a) :
    (commonFace fP hvP hP fC hvC hC KA a).1 =
      toCell C.scheme fC hvC (SemScheme.castCell hC.symm (SemScheme.castCell hP
        ((bP fP hvP KA).symm a).1)) := by
  change toCell C.scheme fC hvC _ = _
  simp [castBelow_val]

/-- The identification preserves grades. -/
theorem commonFace_grade (a) :
    C.scheme.grade (commonFace fP hvP hP fC hvC hC KA a).1 = P.scheme.grade a.1 := by
  rw [commonFace_val]
  change (C.restrictFace fC hvC).scheme.grade _ = _
  rw [castCell_grade, castCell_grade]
  exact congrArg P.scheme.grade (toCell_belowEquiv_symm_val P.scheme fP hvP
    (BJ' := (Finset.univ, KA)) rfl a)

/-- The identifications at two grades agree on a common cell. -/
theorem commonFace_val_congr {KA'} (a a') (h : a.1 = a'.1) :
    (commonFace fP hvP hP fC hvC hC KA a).1 = (commonFace fP hvP hP fC hvC hC KA' a').1 := by
  have e1 : toCell P.scheme fP hvP ((bP fP hvP KA).symm a).1 = a.1 :=
    toCell_belowEquiv_symm_val P.scheme fP hvP (BJ' := (Finset.univ, KA)) rfl a
  have e2 : toCell P.scheme fP hvP ((bP fP hvP KA').symm a').1 = a'.1 :=
    toCell_belowEquiv_symm_val P.scheme fP hvP (BJ' := (Finset.univ, KA')) rfl a'
  grind [toCell_injective, commonFace_val]

/-- **Restricted lawfulness transports along the identification**, in both directions. -/
theorem commonFace_respects (r) :
    RespectsSemanticsBelow C.rows _ r ↔
      RespectsSemanticsBelow P.rows _
        fun a => r (commonFace fP hvP hP fC hvC hC KA a) := by
  constructor
  · intro hr
    have h2 := (castBelow_respects hC.symm _ _).mp (hr.restrictFace (hr := hvC) (BJ' := (Finset.univ, KA)) rfl)
    have h3 := (castBelow_respects hP _ _).mp h2
    have h4 := h3.of_restrictFace rfl
    assumption
  · intro hr
    have h1 :=
      hr.restrictFace (hr := hvP) (BJ' := (Finset.univ, KA)) rfl
    have h2 : RespectsSemanticsBelow F.rows _
        fun d => r (commonFace fP hvP hP fC hvC hC KA
          (bP fP hvP KA (castBelow hP.symm _ d))) := by
      aesop
    have e2 : (fun d => r (commonFace fP hvP hP fC hvC hC KA (bP fP hvP KA
        (castBelow hP.symm _ (castBelow hC _
          (castBelow hC.symm _ d)))))) =
        fun d => r (commonFace fP hvP hP fC hvC hC KA
          (bP fP hvP KA (castBelow hP.symm _ d))) :=
      by simp_all [castBelow_castBelow_symm]
    have h3 : RespectsSemanticsBelow (C.restrictFace fC hvC).rows _
        fun d => r (commonFace fP hvP hP fC hvC hC KA (bP fP hvP KA
          (castBelow hP.symm _ (castBelow hC _ d)))) := by
      refine (castBelow_respects hC.symm ..).mpr ?_
      grind
    have h4 : RespectsSemanticsBelow C.rows _
        fun e => r (commonFace fP hvP hP fC hvC hC KA (bP fP hvP KA
          (castBelow hP.symm _ (castBelow hC _
            ((bC fC hvC KA).symm e))))) :=
      h3.of_restrictFace rfl
    have he : (fun e => r (commonFace fP hvP hP fC hvC hC KA (bP fP hvP KA
        (castBelow hP.symm _ (castBelow hC _
          ((bC fC hvC KA).symm e)))))) = r := by
      funext e
      rw [← commonFace_symm_apply fP hvP hP fC hvC hC KA e, Equiv.apply_symm_apply]
    grind

end CommonFace

end CappedDonor

end VaughtConjecture.Knight
