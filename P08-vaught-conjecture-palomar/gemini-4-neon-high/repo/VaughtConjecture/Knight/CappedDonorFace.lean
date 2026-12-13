/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Model

@[expose] public section

namespace VaughtConjecture.Knight

open CellScheme.restrictFace

theorem StageType.label_castCell {α : Ordinal.{0}} {n : ℕ} {X Y : S α n} (h : X = Y)
    (c : Cell X.scheme.scheme) :
    Y.label (SemScheme.castCell (congrArg StageType.scheme h) c) = X.label c := by subst h; rfl

namespace CappedDonor

def castBelow {n : ℕ} {X Y : SemScheme n} (h : X = Y) (BJ : Finset (Fin n) × ℕ) :
    X.scheme.below BJ ≃ Y.scheme.below BJ :=
  Equiv.cast (congrArg (fun Z : SemScheme n => Z.scheme.below BJ) h)

theorem castBelow_val {n : ℕ} {X Y : SemScheme n} (h : X = Y) (BJ : Finset (Fin n) × ℕ)
    (d : X.scheme.below BJ) : (castBelow h BJ d).1 = SemScheme.castCell h d.1 := by subst h; rfl

theorem castBelow_castBelow_symm {n : ℕ} {X Y : SemScheme n} (h : X = Y)
    (BJ : Finset (Fin n) × ℕ) (d : Y.scheme.below BJ) :
    castBelow h BJ (castBelow h.symm BJ d) = d := by subst h; rfl

theorem castBelow_symm {n : ℕ} {X Y : SemScheme n} (h : X = Y) (BJ : Finset (Fin n) × ℕ) :
    (castBelow h BJ).symm = castBelow h.symm BJ := by subst h; rfl

theorem castBelow_respects {n : ℕ} {X Y : SemScheme n} (h : X = Y) (BJ : Finset (Fin n) × ℕ)
    (r : Y.scheme.below BJ → ExtOrd) :
    RespectsSemanticsBelow Y.rows BJ r ↔
      RespectsSemanticsBelow X.rows BJ (fun d => r (castBelow h BJ d)) := by subst h; exact Iff.rfl

theorem castCell_grade {n : ℕ} {X Y : SemScheme n} (h : X = Y) (c : Cell X.scheme) :
    Y.scheme.grade (SemScheme.castCell h c) = X.scheme.grade c := by subst h; rfl

section CommonFace

variable {n nP J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J} {F : SemScheme n}
  (fP : Fin n ↪ Fin (nP + 1)) (hvP : Finset.univ.image fP ∈ P.scheme.plan)
  (hP : P.restrictFace fP hvP = F)
  (fC : Fin n ↪ Fin J) (hvC : Finset.univ.image fC ∈ C.scheme.plan)
  (hC : C.restrictFace fC hvC = F) (KA : ℕ)

noncomputable abbrev bP :
    (P.restrictFace fP hvP).scheme.below (Finset.univ, KA) ≃ P.scheme.below (Finset.univ.image fP, KA) :=
  belowEquiv P.scheme fP hvP (BJ' := (Finset.univ, KA)) (BJ := (Finset.univ.image fP, KA)) rfl

noncomputable abbrev bC :
    (C.restrictFace fC hvC).scheme.below (Finset.univ, KA) ≃ C.scheme.below (Finset.univ.image fC, KA) :=
  belowEquiv C.scheme fC hvC (BJ' := (Finset.univ, KA)) (BJ := (Finset.univ.image fC, KA)) rfl

noncomputable def commonFace :
    P.scheme.below (Finset.univ.image fP, KA) ≃ C.scheme.below (Finset.univ.image fC, KA) :=
  (bP fP hvP KA).symm.trans
    ((castBelow hP (Finset.univ, KA)).trans ((castBelow hC.symm (Finset.univ, KA)).trans (bC fC hvC KA)))

theorem commonFace_apply (a : P.scheme.below (Finset.univ.image fP, KA)) :
    commonFace fP hvP hP fC hvC hC KA a =
      bC fC hvC KA (castBelow hC.symm (Finset.univ, KA) (castBelow hP (Finset.univ, KA) ((bP fP hvP KA).symm a))) := rfl

theorem commonFace_symm_apply (e : C.scheme.below (Finset.univ.image fC, KA)) :
    (commonFace fP hvP hP fC hvC hC KA).symm e =
      bP fP hvP KA (castBelow hP.symm (Finset.univ, KA) (castBelow hC (Finset.univ, KA) ((bC fC hvC KA).symm e))) := by
  simp only [commonFace, Equiv.symm_trans_apply, Equiv.symm_symm, castBelow_symm]

theorem commonFace_val (a : P.scheme.below (Finset.univ.image fP, KA)) :
    (commonFace fP hvP hP fC hvC hC KA a).1 =
      toCell C.scheme fC hvC (SemScheme.castCell hC.symm (SemScheme.castCell hP ((bP fP hvP KA).symm a).1)) := by
  change toCell C.scheme fC hvC (castBelow hC.symm (Finset.univ, KA) (castBelow hP (Finset.univ, KA) ((bP fP hvP KA).symm a))).1 = _
  rw [castBelow_val, castBelow_val]

theorem commonFace_grade (a : P.scheme.below (Finset.univ.image fP, KA)) :
    C.scheme.grade (commonFace fP hvP hP fC hvC hC KA a).1 = P.scheme.grade a.1 := by
  rw [commonFace_val]
  change (C.restrictFace fC hvC).scheme.grade (SemScheme.castCell hC.symm (SemScheme.castCell hP ((bP fP hvP KA).symm a).1)) = _
  rw [castCell_grade, castCell_grade]
  exact congrArg P.scheme.grade (toCell_belowEquiv_symm_val P.scheme fP hvP (BJ' := (Finset.univ, KA)) (BJ := (Finset.univ.image fP, KA)) rfl a)

theorem commonFace_val_congr {KA' : ℕ} (a : P.scheme.below (Finset.univ.image fP, KA))
    (a' : P.scheme.below (Finset.univ.image fP, KA')) (h : a.1 = a'.1) :
    (commonFace fP hvP hP fC hvC hC KA a).1 = (commonFace fP hvP hP fC hvC hC KA' a').1 := by
  have e : ((bP fP hvP KA).symm a).1 = ((bP fP hvP KA').symm a').1 := toCell_injective P.scheme fP hvP
    ((toCell_belowEquiv_symm_val P.scheme fP hvP (BJ' := (Finset.univ, KA)) rfl a).trans
      (h.trans (toCell_belowEquiv_symm_val P.scheme fP hvP (BJ' := (Finset.univ, KA')) rfl a').symm))
  rw [commonFace_val, commonFace_val, e]

private theorem commonFace_respects_mp {m₁ m₂ : ℕ} {X₁ : SemScheme m₁} {X₂ : SemScheme m₂}
    (f₁ : Fin n ↪ Fin m₁) (hv₁ : Finset.univ.image f₁ ∈ X₁.scheme.plan) (h₁ : X₁.restrictFace f₁ hv₁ = F)
    (f₂ : Fin n ↪ Fin m₂) (hv₂ : Finset.univ.image f₂ ∈ X₂.scheme.plan) (h₂ : X₂.restrictFace f₂ hv₂ = F)
    (K : ℕ) (r : X₂.scheme.below (Finset.univ.image f₂, K) → ExtOrd)
    (hr : RespectsSemanticsBelow X₂.rows (Finset.univ.image f₂, K) r) :
    RespectsSemanticsBelow X₁.rows (Finset.univ.image f₁, K)
      (fun a => r (belowEquiv X₂.scheme f₂ hv₂ (BJ' := (Finset.univ, K)) rfl
        (castBelow h₂.symm (Finset.univ, K) (castBelow h₁ (Finset.univ, K)
          ((belowEquiv X₁.scheme f₁ hv₁ (BJ' := (Finset.univ, K)) rfl).symm a))))) :=
  (((castBelow_respects h₁ (Finset.univ, K) _).mp
    ((castBelow_respects h₂.symm (Finset.univ, K) _).mp
      (hr.restrictFace (f := f₂) (hr := hv₂) (BJ' := (Finset.univ, K)) rfl))).of_restrictFace
    (f := f₁) (hr := hv₁) (BJ' := (Finset.univ, K)) rfl)

theorem commonFace_respects (r : C.scheme.below (Finset.univ.image fC, KA) → ExtOrd) :
    RespectsSemanticsBelow C.rows (Finset.univ.image fC, KA) r ↔
      RespectsSemanticsBelow P.rows (Finset.univ.image fP, KA)
        (fun a => r (commonFace fP hvP hP fC hvC hC KA a)) :=
  ⟨commonFace_respects_mp fP hvP hP fC hvC hC KA r, fun hr => by
    have h := commonFace_respects_mp fC hvC hC fP hvP hP KA _ hr
    convert h using 1; funext e
    exact congrArg r ((Equiv.apply_symm_apply (commonFace fP hvP hP fC hvC hC KA) e).symm.trans
      (congrArg (commonFace fP hvP hP fC hvC hC KA) (commonFace_symm_apply fP hvP hP fC hvC hC KA e)))⟩

end CommonFace

end CappedDonor

end VaughtConjecture.Knight
