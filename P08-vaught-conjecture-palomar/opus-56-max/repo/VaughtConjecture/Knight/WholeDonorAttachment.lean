/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.RequestAttachment

/-! # Literal attachment of a whole donor to a private context

The plan is attached along the literal common root; occurrences and rows use
the ordered union in `WholeDonorBoundary`, not `requestInventory`. No labels,
catalogue, model, or receiving predicate are needed for this input adapter.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.WholeDonorAttachment
open AmalgamationPlan Transform Value ExtOrd
noncomputable section
variable {n N : ℕ} (e : Fin n ↪ Fin N)

abbrev privateScope : Finset (Fin (N + 1)) := Finset.univ.image Fin.castSuccEmb
abbrev donorScope : Finset (Fin (N + 1)) := Finset.univ.image (onePointProj e)
abbrev rootScope : Finset (Fin (N + 1)) := Finset.univ.image (e.trans Fin.castSuccEmb)

theorem fresh_private : Fin.last N ∉ privateScope := by
  simp

theorem root_private : rootScope e ⊆ privateScope := by
  intro x hx
  aesop

theorem root_left_image : (Finset.univ.image e).image Fin.castSuccEmb = rootScope e := by
  aesop

theorem root_right_image :
    (Finset.univ.image Fin.castSuccEmb).image (onePointProj e) =
      rootScope e := by
  rw [Finset.image_image]
  aesop

theorem commute : e.trans Fin.castSuccEmb = Fin.castSuccEmb.trans (onePointProj e) := by
  aesop

theorem intersection : privateScope ∩ donorScope e = rootScope e := by
  grind [univ_image_onePointProj, fresh_private, root_private]

theorem private_proper : privateScope (N := N) ≠ Finset.univ := by
  grind [fresh_private]

theorem donor_proper (h : n < N) : donorScope e ≠ Finset.univ := by
  grind [Finset.card_fin]

section Plans
variable {a b c : ℕ} (D : SemScheme b) (Q : SemScheme a)
variable (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c)
variable (hf : Finset.univ.image f ∈ D.scheme.plan) (he : D.restrictFace f hf = Q)

include he in
/-- Plan equality is derived from literal semantic restriction. -/
theorem pushed_root_plan :
    Plan.restrictPlan (D.scheme.plan.image (Finset.image g)) (Finset.univ.image (f.trans g)) =
      Q.scheme.plan.image (Finset.image (f.trans g)) := by
  rw [← show (Finset.univ.image f).image g = Finset.univ.image _ by
    aesop, restrictPlan_image, ← image_restrictFace_plan D.scheme f hf]
  aesop
end Plans

variable (P : SemScheme N) (D : SemScheme (n + 1)) (Q : SemScheme n)
variable (hp : Finset.univ.image e ∈ P.scheme.plan)
variable (hd : Finset.univ.image Fin.castSuccEmb ∈ D.scheme.plan)
variable (hpr : P.restrictFace e hp = Q) (hdr : D.restrictFace Fin.castSuccEmb hd = Q)

include hpr hdr in
theorem exists_plan : ∃ R : Finset _,
    Plan.IsPlan Finset.univ R ∧ privateScope ∈ R ∧
    Plan.restrictPlan R privateScope = P.scheme.plan.image (Finset.image Fin.castSuccEmb) ∧
    donorScope e ∈ R ∧
    Plan.restrictPlan R (donorScope e) = D.scheme.plan.image (Finset.image (onePointProj e)) := by
  have hP := Plan.isPlan_image Fin.castSuccEmb P.scheme.isPlan
  have hroot : rootScope e ∈ P.scheme.plan.image (Finset.image Fin.castSuccEmb) :=
    by grind [root_left_image]
  have hrootD : rootScope e ∈ D.scheme.plan.image (Finset.image (onePointProj e)) :=
    by grind [root_right_image]
  obtain :=
    hP.attach_one_over_face hroot fresh_private (by grind [univ_image_onePointProj, Plan.isPlan_image, D.scheme.isPlan]) hrootD (by
    rw [pushed_root_plan P Q e Fin.castSuccEmb hp hpr, commute e]
    grind [commute, pushed_root_plan])
  grind [image_castSuccEmb_union_last, univ_image_onePointProj]

def plan : Finset (Finset (Fin (N + 1))) := Classical.choose (exists_plan e P D Q hp hd hpr hdr)

theorem plan_spec : Plan.IsPlan Finset.univ (plan e P D Q hp hd hpr hdr) ∧
    privateScope ∈ plan e P D Q hp hd hpr hdr ∧
    Plan.restrictPlan (plan e P D Q hp hd hpr hdr) privateScope =
      P.scheme.plan.image (Finset.image Fin.castSuccEmb) ∧
    donorScope e ∈ plan e P D Q hp hd hpr hdr ∧
    Plan.restrictPlan (plan e P D Q hp hd hpr hdr) (donorScope e) =
      D.scheme.plan.image (Finset.image (onePointProj e)) :=
  Classical.choose_spec (exists_plan e P D Q hp hd hpr hdr)

end
end VaughtConjecture.Knight.WholeDonorAttachment
