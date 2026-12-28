/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.AmalgamationPlan.Plan
public import VaughtConjecture.Order.FiniteSupportClosure
public import VaughtConjecture.Knight.Directedness

/-!
# Canonical finite hulls of actual chart supports

Adapted from the newsimple14 canonical-hulls draft, using the verified finite-plan geometry.
Assumptions throughout are exact consistency and
covering only.  The DecidableEq instance is only Finset bookkeeping and can
always be supplied classically.  This module must initially sit ABOVE
Directedness: using its common-cover theorem to build hulls, and then importing
hulls back into Directedness, would create a cycle.
-/

@[expose] public section

namespace VaughtConjecture.Knight.KnightRealization.FiniteHull

open TypeTower StageType

variable {α : LimitStage} {M : Type*} [DecidableEq M]
variable {R : KnightRealization α M}

noncomputable section

/-- Finite support, without choosing an order on the carrier. -/
def support {n} (t : Fin n ↪ M) : Finset M := Finset.univ.image t

@[simp] theorem mem_support {n} (t : Fin n ↪ M) (x) :
    x ∈ support t ↔ ∃ i, t i = x := by
  simp [support]

@[simp] theorem support_trans {n m} (f : Fin n ↪ Fin m) (t : Fin m ↪ M) :
    support (f.trans t) = (support f).image t := by
  change Finset.univ.image (t ∘ f) = (Finset.univ.image f).image t
  grind

/-- An enumeration adapter. The support, not this enumeration, is canonical. -/
def enumerate (S : Finset M) : Fin S.card ↪ M :=
  ⟨fun i => S.equivFin.symm i,
    fun _ _ h => S.equivFin.symm.injective (Subtype.coe_injective h)⟩

@[simp] theorem support_enumerate (S : Finset M) : support (enumerate S) = S := by
  ext x
  rw [mem_support]
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  intro hx
  exact ⟨S.equivFin ⟨x, hx⟩, congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩

theorem factor_of_support_subset {n m} (t) (u : Fin m ↪ M)
    (h : support t ⊆ support u) :
    ∃ f : Fin n ↪ Fin m, f.trans u = t := by
  classical
  choose f hf using fun i =>
    (mem_support u (t i)).mp (by grind [mem_support])
  exact ⟨⟨f, by
    intro i j hij
    grind⟩, by aesop⟩

/-- A finite closed set is the support of an actual chart. -/
def IsActualSupport (R : KnightRealization α M) (S : Finset M) : Prop :=
  ∃ x : R.LabelledExt, support x.tuple = S

/-- Every visible coordinate face of an actual chart is an actual support. -/
theorem actual_of_face (hcons : R.IsExactParentConsistent)
    (x : R.LabelledExt) {F}
    (hF : F ∈ x.type.scheme.scheme.plan) :
    IsActualSupport R (F.image x.tuple) := by
  let f := enumerate F
  let p := x.type.restrictFace f (by
    change support f ∈ x.type.scheme.scheme.plan
    aesop)
  refine ⟨⟨_, f.trans x.tuple, p, by
    have h := hcons x.tuple x.type f x.eval_eq
    change R.eval _ = typeMap f x.type at h
    grind [typeMap_eq_some]⟩, ?_⟩
  aesop

/-- Structural covering is cofinality of the actual finite supports. -/
theorem exists_actual_superset (hcov : R.IsInitialSegmentCovering) (S) :
    ∃ A, IsActualSupport R A ∧ S ⊆ A := by
  obtain ⟨k, u, hu, hsome⟩ := hcov _
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨support u, ⟨⟨_, u, p, hp⟩, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := (mem_support (enumerate S) z).mp (by simp_all)
  exact (mem_support u z).mpr ⟨i.castAddEmb k, (congrArg (fun t => t i) hu).trans hi⟩

/-- Intersection is performed inside one actual common chart. -/
theorem actual_inter (hcons : R.IsExactParentConsistent)
    (hcov : R.IsInitialSegmentCovering) (A B)
    (hA : IsActualSupport R A) (hB : IsActualSupport R B) :
    IsActualSupport R (A ∩ B) := by
  rcases hA with ⟨x, rfl⟩
  rcases hB with ⟨y, rfl⟩
  obtain ⟨z, hxz, hyz⟩ := directed_labelledExt hcons hcov x y
  obtain ⟨f, hft, hfp⟩ := hxz
  obtain ⟨g, hgt, hgp⟩ := hyz
  have hF : support f ∈ z.type.scheme.scheme.plan :=
    (typeMap_isSome_iff f z.type).mp (by grind)
  have hG : support g ∈ z.type.scheme.scheme.plan :=
    (typeMap_isSome_iff g z.type).mp (by grind)
  have hactual := actual_of_face hcons z (z.type.scheme.scheme.isPlan.inter_mem hF hG)
  grind [Finset.image_inter, support_trans]

/-- The canonical least actual finite support. Not a chosen enumeration. -/
def hull (hcons : R.IsExactParentConsistent) (hcov : R.IsInitialSegmentCovering) :
    ClosureOperator (Finset M) :=
  FiniteSupportClosure.ofCofinalInterClosed _
    (actual_inter hcons hcov) (exists_actual_superset hcov)

theorem hull_actual (hcons)
    (hcov : R.IsInitialSegmentCovering) (S) :
    IsActualSupport R (hull hcons hcov S) :=
  (hull hcons hcov).isClosed_closure S

theorem subset_hull (hcons)
    (hcov : R.IsInitialSegmentCovering) (S) :
    S ⊆ hull hcons hcov S := (hull hcons hcov).le_closure S

/-- The old tuple-facing interface is recovered with literal occurrence maps. -/
theorem exists_hull_chart (hcons)
    (hcov : R.IsInitialSegmentCovering) {n} (t) :
    ∃ (x : R.LabelledExt) (f : Fin n ↪ Fin x.arity),
      f.trans x.tuple = t ∧ support x.tuple = hull hcons hcov (support t) := by
  obtain ⟨x, hx⟩ := hull_actual hcons hcov (support t)
  obtain := factor_of_support_subset t x.tuple (by
    grind [subset_hull])
  grind

end
end VaughtConjecture.Knight.KnightRealization.FiniteHull
