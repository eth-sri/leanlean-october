/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PointImageBountiful
public import VaughtConjecture.Knight.OrderedFaceBoundary

@[expose] public section

namespace VaughtConjecture.Knight.WholeDonorBoundary
open AmalgamationPlan Transform Value ExtOrd OrderedFaceBoundary
noncomputable section

section Face
variable {m n : ℕ} (D : SemScheme n) (F : SemScheme m) (f : Fin m ↪ Fin n)
  (hv : Finset.univ.image f ∈ D.scheme.plan) (hf : D.restrictFace f hv = F)

def faceMap : Cell F.scheme ↪o Cell D.scheme := by
  subst F; exact CellScheme.restrictFace.toCell D.scheme f hv

theorem faceMap_index (d : Cell F.scheme) :
    D.scheme.cell (faceMap D F f hv hf d) = ((F.scheme.scope d).image f, F.scheme.grade d) := by
  subst F; exact (CellScheme.restrictFace.pushGraded_cell D.scheme f hv d).symm

theorem faceMap_exhaustive (d : Cell D.scheme) (hd : D.scheme.scope d ⊆ Finset.univ.image f) :
    ∃ i, faceMap D F f hv hf i = d := by
  subst F; exact CellScheme.restrictFace.exists_toCell_eq D.scheme f hv hd

theorem faceMap_total (c d : Cell F.scheme) :
    total D.rows (faceMap D F f hv hf c) (faceMap D F f hv hf d) = total F.rows c d := by
  subst F; classical
  change total D.rows (CellScheme.restrictFace.toCell D.scheme f hv c)
    (CellScheme.restrictFace.toCell D.scheme f hv d) = _
  by_cases h : GradedLe ((D.restrictFace f hv).scheme.cell d) ((D.restrictFace f hv).scheme.cell c)
  · rw [total_below _ _ ⟨_, CellScheme.restrictFace.gradedLe_of_restrictFace D.scheme f hv h⟩,
      total_below _ _ ⟨_, h⟩]; rfl
  · rw [total_outside _ _ _ h, total_outside _ _ _
      (fun h' => h ((CellScheme.restrictFace.gradedLe_restrictFace_iff D.scheme f hv).mpr h'))]
end Face

variable {ι : Type*} [DecidableEq ι] (A B C : Finset ι) (R : Finset (Finset ι))

structure Input (m nL nR : ℕ) where
  isPlan : Plan.IsPlan A R
  left : SemScheme nL
  right : SemScheme nR
  common : SemScheme m
  placeLeft : Fin nL ↪ ι
  placeRight : Fin nR ↪ ι
  imageLeft : Finset.univ.image placeLeft = B
  imageRight : Finset.univ.image placeRight = C
  commonLeft : Fin m ↪ Fin nL
  commonRight : Fin m ↪ Fin nR
  visibleLeft : Finset.univ.image commonLeft ∈ left.scheme.plan
  visibleRight : Finset.univ.image commonRight ∈ right.scheme.plan
  faceLeft : left.restrictFace commonLeft visibleLeft = common
  faceRight : right.restrictFace commonRight visibleRight = common
  commute : commonLeft.trans placeLeft = commonRight.trans placeRight
  intersection : (Finset.univ.image commonLeft).image placeLeft = B ∩ C
  planLeft : Plan.restrictPlan R B = left.scheme.plan.image (Finset.image placeLeft)
  planRight : Plan.restrictPlan R C = right.scheme.plan.image (Finset.image placeRight)

namespace Input
variable {A B C R} {m nL nR : ℕ} (I : Input A B C R m nL nR)

abbrev leftScheme := pointImage I.left.scheme I.placeLeft I.imageLeft
abbrev rightScheme := pointImage I.right.scheme I.placeRight I.imageRight
abbrev leftRows := PointImageSemantics.rows I.left.scheme I.placeLeft I.imageLeft I.left.rows
abbrev rightRows := PointImageSemantics.rows I.right.scheme I.placeRight I.imageRight I.right.rows

private theorem common_image_right : (Finset.univ.image I.commonRight).image I.placeRight = B ∩ C := by
  rw [Finset.image_image, ← I.intersection, Finset.image_image]
  exact congrArg (fun e : Fin m ↪ ι => Finset.univ.image e) I.commute.symm

def shared : Overlap I.leftScheme I.rightScheme I.common.scheme.card where
  f := (faceMap I.left I.common I.commonLeft I.visibleLeft I.faceLeft).toEmbedding
  g := (faceMap I.right I.common I.commonRight I.visibleRight I.faceRight).toEmbedding
  f_mono := (faceMap I.left I.common I.commonLeft I.visibleLeft I.faceLeft).strictMono
  g_mono := (faceMap I.right I.common I.commonRight I.visibleRight I.faceRight).strictMono
  shared d := by
    change ((I.left.scheme.cell (faceMap _ _ _ _ _ d)).1.image I.placeLeft,
      (I.left.scheme.cell (faceMap _ _ _ _ _ d)).2) =
      ((I.right.scheme.cell (faceMap _ _ _ _ _ d)).1.image I.placeRight,
      (I.right.scheme.cell (faceMap _ _ _ _ _ d)).2)
    rw [faceMap_index, faceMap_index, Finset.image_image, Finset.image_image]
    exact Prod.ext (congrArg (fun e : Fin m ↪ ι => (I.common.scheme.scope d).image e) I.commute) rfl
  left_exhaustive d hd := faceMap_exhaustive _ _ _ _ _ _ <|
    (Finset.image_subset_image_iff I.placeLeft.injective).mp <| by
      rw [I.intersection]
      exact Finset.subset_inter ((Finset.image_subset_image (Finset.subset_univ _)).trans
        (Finset.subset_of_eq I.imageLeft)) hd
  right_exhaustive d hd := faceMap_exhaustive _ _ _ _ _ _ <|
    (Finset.image_subset_image_iff I.placeRight.injective).mp <| by
      rw [common_image_right I]
      exact Finset.subset_inter hd ((Finset.image_subset_image (Finset.subset_univ _)).trans
        (Finset.subset_of_eq I.imageRight))

theorem compatible : Compatible I.leftScheme I.rightScheme I.shared I.leftRows I.rightRows := fun c d =>
  (PointImageSemantics.total_eq _ _ _ _ _ _).trans
    (((faceMap_total I.left I.common I.commonLeft I.visibleLeft I.faceLeft c d).trans
      (faceMap_total I.right I.common I.commonRight I.visibleRight I.faceRight c d).symm).trans
      (PointImageSemantics.total_eq _ _ _ _ _ _).symm)

theorem leftPlan_le : I.leftScheme.plan ⊆ R := fun _ hS =>
  (Finset.mem_inter.mp (by change _ ∈ I.left.scheme.plan.image _ at hS; rwa [← I.planLeft] at hS)).1

theorem rightPlan_le : I.rightScheme.plan ⊆ R := fun _ hS =>
  (Finset.mem_inter.mp (by change _ ∈ I.right.scheme.plan.image _ at hS; rwa [← I.planRight] at hS)).1

abbrev boundary := OrderedFaceBoundary.scheme I.leftScheme I.rightScheme I.shared
  R I.isPlan I.leftPlan_le I.rightPlan_le
abbrev rows := OrderedFaceBoundary.rows I.leftScheme I.rightScheme I.shared
  R I.isPlan I.leftPlan_le I.rightPlan_le I.leftRows I.rightRows I.compatible

def leftFace : ExactSemanticFace I.leftRows I.rows :=
  OrderedFaceBoundary.leftFace I.leftScheme I.rightScheme I.shared
    R I.isPlan I.leftPlan_le I.rightPlan_le I.leftRows I.rightRows I.compatible

def rightFace : ExactSemanticFace I.rightRows I.rows :=
  OrderedFaceBoundary.rightFace I.leftScheme I.rightScheme I.shared
    R I.isPlan I.leftPlan_le I.rightPlan_le I.leftRows I.rightRows I.compatible

theorem consistent : I.rows.IsConsistent :=
  OrderedFaceBoundary.consistent _ _ _ _ _ _ _ _ _ _
    (PointImageSemantics.consistent _ _ _ _ I.left.consistent)
    (PointImageSemantics.consistent _ _ _ _ I.right.consistent)

theorem coded : I.rows.IsCoded :=
  OrderedFaceBoundary.coded _ _ _ _ _ _ _ _ _ _
    (PointImageSemantics.coded _ _ _ _ I.left.rows_coded)
    (PointImageSemantics.coded _ _ _ _ I.right.rows_coded)

theorem left_order : StrictMono I.leftFace.map :=
  OrderedFaceBoundary.left_order I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le

theorem right_order : StrictMono I.rightFace.map :=
  OrderedFaceBoundary.right_order I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le

theorem respects_iff (p : Cell I.boundary → ExtOrd) :
    RespectsSemantics I.rows p ↔
      RespectsSemantics I.left.rows (p ∘ I.leftFace.map) ∧
      RespectsSemantics I.right.rows (p ∘ I.rightFace.map) := by
  rw [OrderedFaceBoundary.respects_iff]
  exact and_congr (PointImageSemantics.respects_iff _ _ _ _ _) (PointImageSemantics.respects_iff _ _ _ _ _)

def paste (p : Cell I.left.scheme → ExtOrd) (q : Cell I.right.scheme → ExtOrd) : Cell I.boundary → ExtOrd :=
  OrderedFaceBoundary.paste I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le p q

theorem paste_left (p : Cell I.left.scheme → ExtOrd) (q : Cell I.right.scheme → ExtOrd) (d : Cell I.left.scheme) :
    I.paste p q (I.leftFace.map d) = p d :=
  OrderedFaceBoundary.paste_left I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le p q d

theorem paste_right (p : Cell I.left.scheme → ExtOrd) (q : Cell I.right.scheme → ExtOrd)
    (h : ∀ i, p (I.shared.f i) = q (I.shared.g i)) (d : Cell I.right.scheme) :
    I.paste p q (I.rightFace.map d) = q d :=
  OrderedFaceBoundary.paste_right I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le p q h d

theorem paste_respects {p : Cell I.left.scheme → ExtOrd} {q : Cell I.right.scheme → ExtOrd}
    (hp : RespectsSemantics I.left.rows p) (hq : RespectsSemantics I.right.rows q)
    (h : ∀ i, p (I.shared.f i) = q (I.shared.g i)) : RespectsSemantics I.rows (I.paste p q) :=
  (I.respects_iff _).mpr ⟨(show I.paste p q ∘ I.leftFace.map = p from funext (I.paste_left p q)).symm ▸ hp,
    (show I.paste p q ∘ I.rightFace.map = q from funext (I.paste_right p q h)).symm ▸ hq⟩

theorem left_mem {J : Finset ι × ℕ} (hJ : J ∈ Plan.gradedPlan R) (hB : J.1 ⊆ B) :
    J ∈ Plan.gradedPlan I.leftScheme.plan := by
  obtain ⟨hm, hp, hc⟩ := Plan.mem_gradedPlan.mp hJ
  exact Plan.mem_gradedPlan.mpr ⟨by change J.1 ∈ I.left.scheme.plan.image (Finset.image I.placeLeft); rw [← I.planLeft]; exact Finset.mem_inter.mpr ⟨hm, Finset.mem_powerset.mpr hB⟩, hp, hc⟩

theorem right_mem {J : Finset ι × ℕ} (hJ : J ∈ Plan.gradedPlan R) (hC : J.1 ⊆ C) :
    J ∈ Plan.gradedPlan I.rightScheme.plan := by
  obtain ⟨hm, hp, hc⟩ := Plan.mem_gradedPlan.mp hJ
  exact Plan.mem_gradedPlan.mpr ⟨by change J.1 ∈ I.right.scheme.plan.image (Finset.image I.placeRight); rw [← I.planRight]; exact Finset.mem_inter.mpr ⟨hm, Finset.mem_powerset.mpr hC⟩, hp, hc⟩

theorem occupied_iff {J : Finset ι × ℕ} (hJ : J ∈ Plan.gradedPlan R) :
    (∃ d, I.boundary.cell d = J) ↔ J.1 ⊆ B ∨ J.1 ⊆ C := by
  refine ⟨fun ⟨d, hd⟩ => ?_, fun h => OrderedFaceBoundary.complete_on_input _ _ _ _ _ _ _
    (pointImage_complete _ _ _ I.left.complete) (pointImage_complete _ _ _ I.right.complete)
    (h.imp (I.left_mem hJ) (I.right_mem hJ))⟩
  subst hd
  rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared R I.isPlan I.leftPlan_le I.rightPlan_le d with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact Or.inl (by rw [OrderedFaceBoundary.left_index]; exact I.leftScheme.isPlan.subset_of_mem (I.leftScheme.scope_mem_plan d))
  · exact Or.inr (by rw [OrderedFaceBoundary.right_index]; exact I.rightScheme.isPlan.subset_of_mem (I.rightScheme.scope_mem_plan d))

theorem inherited_lift {CI BJ : Finset ι × ℕ}
    (hCI : CI ∈ Plan.gradedPlan R) (hBJ : BJ ∈ Plan.gradedPlan R)
    (h : GradedLe CI BJ) (hne : CI ≠ BJ) (hscope : BJ.1 ⊆ B ∨ BJ.1 ⊆ C)
    (p : I.boundary.below CI → ExtOrd) (q : I.boundary.below BJ → ExtOrd) (γ : ExtOrd)
    (hp : RespectsSemanticsBelow I.rows CI p) (hq : RespectsSemanticsBelow I.rows BJ q)
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ)
    (ha : ∀ d, min (q (CellScheme.below.mono h d)) γ = min (p d) γ) :
    ∃ q', RespectsSemanticsBelow I.rows BJ q' ∧ (∀ d, min (q' d) γ = min (q d) γ) ∧
      ∀ d, q' (CellScheme.below.mono h d) = p d := by
  rcases hscope with hl | hr
  · exact I.leftFace.lift hl (I.left_mem hCI (h.1.trans hl)) (I.left_mem hBJ hl) h hne
      (PointImageSemantics.bountiful _ _ _ _ I.left.complete I.left.bountiful) p q γ hp hq hγ ha
  · exact I.rightFace.lift hr (I.right_mem hCI (h.1.trans hr)) (I.right_mem hBJ hr) h hne
      (PointImageSemantics.bountiful _ _ _ _ I.right.complete I.right.bountiful) p q γ hp hq hγ ha

end Input
end
end VaughtConjecture.Knight.WholeDonorBoundary
