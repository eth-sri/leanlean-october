module

public import RequestProject.Bundle20
public import RequestProject.Bundle23
public import RequestProject.Bundle13
public import RequestProject.Bundle15
public import RequestProject.Bundle07
public import RequestProject.Bundle12
public import RequestProject.Bundle08
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import RequestProject.Bundle22
public import RequestProject.Bundle06
public import RequestProject.Bundle11
public import RequestProject.Bundle14
public import RequestProject.Bundle00

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u

namespace FiniteChains.PresModel
section
open Comb RelativeAttachment ClassicalGraphModel Topology
open scoped unitInterval
variable (α : Type)
    (L : Path (orderRoseBase PUnit) (orderRoseBase PUnit))
    (hsur : Function.Surjective L)
    (hfiber : ∀ s t : I, L s = L t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
def roseDiskLoopMap : C(DiskFamily α (Fin 1 → ℝ),
    orderNerveRealization (Rose α)) where
  toFun d := roseCopyRealization d.1 (L (graphDiskHomeomorph.symm d.2))
  continuous_toFun := continuous_sigma (fun a =>
    (roseCopyRealization a).continuous.comp (L.continuous.comp graphDiskHomeomorph.symm.continuous))

def diskRoseToOrderRose : C(ClassicalGraphModel.Rose α, orderNerveRealization (Rose α)) :=
  desc (roseAttaching α) (boundaryFamilyInclusion α (Fin 1 → ℝ))
    (ContinuousMap.const _ (orderRoseBase α)) (roseDiskLoopMap α L) (by
      rintro ⟨a, b⟩
      rcases graphBoundary_cases b with rfl | rfl
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg)))
        rw [graphDiskHomeomorph_symm_neg, L.source, roseCopyRealization_base]
      · change orderRoseBase α = roseCopyRealization a
          (L (graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos)))
        rw [graphDiskHomeomorph_symm_pos, L.target, roseCopyRealization_base])

@[simp] theorem diskRoseToOrderRose_vertex :
    diskRoseToOrderRose α L (roseVertex α) = orderRoseBase α := rfl

@[simp] theorem diskRoseToOrderRose_cell a d :
    diskRoseToOrderRose α L (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, d⟩) =
      roseCopyRealization a (L (graphDiskHomeomorph.symm d)) := desc_cell ..

theorem diskRoseToOrderRose_interval a t :
    diskRoseToOrderRose α L
      (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := by simp

theorem freshParameter_ne_endpoints
    (d : {d : DiskFamily α (Fin 1 → ℝ) // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    graphDiskHomeomorph.symm d.val.2 ≠ 0 ∧ graphDiskHomeomorph.symm d.val.2 ≠ 1 := by
  constructor
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryNeg⟩, ?_⟩
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        apply congrArg (Sigma.mk a)
        rw [← graphDiskHomeomorph_zero, ← ht, Homeomorph.apply_symm_apply]
  · intro ht
    apply d.property
    refine ⟨⟨d.val.1, graphBoundaryPos⟩, ?_⟩
    cases d with
    | mk d hd =>
      cases d with
      | mk a x =>
        apply congrArg (Sigma.mk a)
        rw [← graphDiskHomeomorph_one, ← ht, Homeomorph.apply_symm_apply]

include hfiber in
theorem traversal_eq_base {t} (h : L t = orderRoseBase PUnit) : t = 0 ∨ t = 1 := by
  rcases hfiber t 0 (h.trans L.source.symm) with ht | ht | ht
  all_goals simp_all

include hfiber in
theorem freshImage_ne_base
    (d : {d : DiskFamily α (Fin 1 → ℝ) // d ∉ Set.range (boundaryFamilyInclusion α _)}) :
    roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) ≠ orderRoseBase α := by grind [roseCopyRealization_injective, roseCopyRealization_base, traversal_eq_base, freshParameter_ne_endpoints]

theorem diskRoseToOrderRose_fresh
    d :
    diskRoseToOrderRose α L (Sum.inr d) =
      roseCopyRealization d.val.1 (L (graphDiskHomeomorph.symm d.val.2)) := rfl

include hsur hfiber in
theorem diskRoseToOrderRose_bijective : Function.Bijective (diskRoseToOrderRose α L) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => rfl
      | inr y =>
        have hy : diskRoseToOrderRose α L (Sum.inl x) = orderRoseBase α := rfl
        rw [hy, diskRoseToOrderRose_fresh] at h
        exact (freshImage_ne_base α L hfiber y h.symm).elim
    | inr x =>
      cases y with
      | inl y =>
        have hy : diskRoseToOrderRose α L (Sum.inl y) = orderRoseBase α := rfl
        rw [hy, diskRoseToOrderRose_fresh] at h
        exact (freshImage_ne_base α L hfiber x h).elim
      | inr y =>
        rw [diskRoseToOrderRose_fresh, diskRoseToOrderRose_fresh] at h
        by_cases ha : x.val.1 = y.val.1
        · rw [← ha] at h
          have ht := roseCopyRealization_injective x.val.1 h
          rcases hfiber _ _ ht with ht | ht | ht
          · aesop
          · simp_all [freshParameter_ne_endpoints]
          · exact ((freshParameter_ne_endpoints α x).2 ht.1).elim
        · have hx := (roseCopyRealization_intersection ha _ _ h).1
          exact ((traversal_eq_base L hfiber hx).elim
            (freshParameter_ne_endpoints α x).1 (freshParameter_ne_endpoints α x).2).elim
  · intro x
    rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
    · exact ⟨roseVertex α, diskRoseToOrderRose_vertex α L⟩
    · obtain ⟨t, rfl⟩ := hsur u
      exact ⟨cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩,
        diskRoseToOrderRose_interval α L a t⟩

def diskRoseOrderHomeomorphOfTraversal :
    ClassicalGraphModel.Rose α ≃ₜ orderNerveRealization (Rose α) := by
  let e := Equiv.ofBijective (diskRoseToOrderRose α L)
    (diskRoseToOrderRose_bijective α L hsur hfiber)
  refine { toEquiv := e
           continuous_toFun := (diskRoseToOrderRose α L).continuous
           continuous_invFun := ?_ }
  apply (orderRoseRealization_continuous_iff e.symm).mpr
  intro a
  have hq : IsQuotientMap L := L.continuous.isClosedMap.isQuotientMap L.continuous hsur
  apply hq.continuous_iff.mpr
  have he : (e.symm ∘ roseCopyRealization a) ∘ L =
      fun t => cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
    funext t
    apply e.injective
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply]
    exact (diskRoseToOrderRose_interval α L a t).symm
  rw [he]
  exact (cell_continuous (roseAttaching α) _).comp
    ((continuous_sigmaMk («σ» := fun _ => ClosedUnitBall (Fin 1 → ℝ)) (i := a)).comp
      graphDiskHomeomorph.continuous)

theorem diskRoseOrderHomeomorphOfTraversal_interval a t :
    diskRoseOrderHomeomorphOfTraversal α L hsur hfiber
      (cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩) =
      roseCopyRealization a (L t) := diskRoseToOrderRose_interval α L a t
end

section
open Comb RelativeAttachment ClassicalGraphModel
open scoped unitInterval
def roseRank : Rose PUnit → ℕ
  | .base => 0
  | .mid _ => 0
  | .edg _ _ => 1


def roseFourCycle : FinitePosetCycle (Rose PUnit) 2 where
  positive := by decide
  vertex := roseFourVertexEquiv
  consecutive i := by
    change Rose.le (roseFourVertex i.castSucc) (roseFourVertex i.succ) ∨
      Rose.le (roseFourVertex i.succ) (roseFourVertex i.castSucc)
    fin_cases i <;> simp [roseFourVertex, Rose.le]
  closing := by tauto
  edges a b hne hab := by
    obtain ⟨i, rfl⟩ := roseFourVertex_surjective a
    obtain ⟨j, rfl⟩ := roseFourVertex_surjective b
    change Rose.le (roseFourVertex i) (roseFourVertex j) ∨
      Rose.le (roseFourVertex j) (roseFourVertex i) at hab
    fin_cases i <;> fin_cases j <;>
      simp_all [roseFourVertexEquiv, roseFourVertex, Rose.le, Fin.exists_fin_succ]
  height := roseRank
  height_strict := (by
      intro p q hpq
      have hl := hpq.le
      change Rose.le p q at hl
      cases p <;> cases q <;> simp_all [Rose.le, roseRank])
  height_le p := by cases p <;> simp [roseRank]

def orderRoseTraversal : Path (orderRoseBase PUnit) (orderRoseBase PUnit) :=
  roseFourCycle.traversal

theorem orderRoseTraversal_surjective : Function.Surjective orderRoseTraversal :=
  roseFourCycle.traversal_surjective

theorem orderRoseTraversal_fiber s t (h : orderRoseTraversal s = orderRoseTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  roseFourCycle.traversal_fiber s t h

/-- No extra traversal, injectivity, or topology premise remains in this map. -/
def orderRoseRealizationHomeomorph (α : Type) :
    orderNerveRealization (Rose α) ≃ₜ ClassicalGraphModel.Rose α :=
  (diskRoseOrderHomeomorphOfTraversal α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber).symm

@[simp] theorem orderRoseRealizationHomeomorph_base (α : Type) :
    orderRoseRealizationHomeomorph α (orderRoseBase α) = roseVertex α := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem orderRoseRealizationHomeomorph_interval {α : Type} a t :
    orderRoseRealizationHomeomorph α (roseCopyRealization a (orderRoseTraversal t)) =
      cell (roseAttaching α) (boundaryFamilyInclusion α _) ⟨a, graphDiskHomeomorph t⟩ := by
  apply (orderRoseRealizationHomeomorph α).symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact (diskRoseOrderHomeomorphOfTraversal_interval α orderRoseTraversal
    orderRoseTraversal_surjective orderRoseTraversal_fiber a t).symm
end

section
open Comb RelativeAttachment
open scoped Topology
variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])
local instance relatorCircleFintype (j : J) : Fintype (RelatorCircle w j) := Fintype.ofFinite _

def presOldCylinderHomeomorph :
    orderNerveRealization (ConeAdjBase (circSet w)) ≃ₜ orderNerveRealization (CylBase w) :=
  orderNerveRealizationOrderIso (coneAdjBaseOrderIso (S := circSet w))

def presOldRoseHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (ConeAdjBase (circSet w)))
      (orderNerveRealization (Rose A)) :=
  (presOldCylinderHomeomorph w).toHomotopyEquiv.trans (presCylinderRealizationHomotopyEquiv w)

def presCircleWordMap (j : J) :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (Rose A)) :=
  ⟨orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h),
    (orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h)).hom.continuous⟩

theorem presOldRoseHomotopyEquiv_link j
    x :
    presOldRoseHomotopyEquiv w
      (coneAdjRealizationAttaching (circSet w)
        ⟨j, coneAdjLinkRealizationHomeomorph (circSet w)
          (RelatorCircle w) (relatorCircleOrderIso w) j x⟩) =
      presCircleWordMap w j x := by
  have hp (c : RelatorCircle w j) :
      coneAdjBaseOrderIso (coneAdjBoundaryToBase (circSet w) j
        (coneAdjLinkOrderIso (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) j c)) =
      cylOuter (aHom w) c.val := by
    apply ConeAdj.inc_injective (S := circSet w)
    exact Classical.choose_spec
      (coneAdjBoundaryToBase (circSet w) j
        (coneAdjLinkOrderIso (circSet w) (RelatorCircle w)
          (relatorCircleOrderIso w) j c)).property
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp,
    orderNerveRealizationMap_comp]
  have hf : (cylRetr (aHom w) ∘ coneAdjBaseOrderIso ∘ coneAdjBoundaryToBase (circSet w) j ∘
      coneAdjLinkOrderIso (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) j) =
        (fun c => aFun w c.val) := by
    funext c
    simp [Function.comp_apply, hp]
    rfl
  exact orderNerveRealizationMap_congr _ _ hf x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (b : ∀ j, orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary E)

def presCylinderDiskAttaching :
    C(BoundaryFamily J E, orderNerveRealization (ConeAdjBase (circSet w))) :=
  coneAdjDiskAttaching (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) b

def presRoseDiskAttaching : C(BoundaryFamily J E, orderNerveRealization (Rose A)) :=
  (presOldRoseHomotopyEquiv w).toFun.comp (presCylinderDiskAttaching w b)

theorem presRoseDiskAttaching_link j x :
    presRoseDiskAttaching w b ⟨j, b j x⟩ = presCircleWordMap w j x := by
  change presOldRoseHomotopyEquiv w
    (coneAdjDiskAttaching (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) b ⟨j, b j x⟩) = _
  rw [coneAdjDiskAttaching_link]
  exact presOldRoseHomotopyEquiv_link w j x

theorem presRoseDiskAttaching_apply z :
    presRoseDiskAttaching w b z = presCircleWordMap w z.1 ((b z.1).symm z.2) := by grind [Homeomorph.apply_symm_apply, presRoseDiskAttaching_link]

/-- Both the cone attachment and the mapping-cylinder collapse are actual
maps; this equivalence has no unproved CW-model comparison as an input. -/
def presRealizationRoseDiskHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w))
      (DiskAttachment (presRoseDiskAttaching w b)) := by
  letI : ∀ j, Nonempty (RelatorCircle w j) := fun j => relatorCircle_nonempty w j (hw j)
  exact (coneAdjRealizationDiskHomeomorph (circSet w) (RelatorCircle w)
    (relatorCircleOrderIso w) b).toHomotopyEquiv.trans
      (diskAttachmentBaseChangeHomotopyEquiv (presCylinderDiskAttaching w b)
        (presOldRoseHomotopyEquiv w))

@[simp] theorem presRealizationRoseDiskHomotopyEquiv_old
    x :
    presRealizationRoseDiskHomotopyEquiv w hw b (coneAdjRealizationOld (circSet w) x) =
      old (presRoseDiskAttaching w b) (boundaryFamilyInclusion J E)
        (presOldRoseHomotopyEquiv w x) := by
  letI : ∀ j, Nonempty (RelatorCircle w j) := fun j => relatorCircle_nonempty w j (hw j)
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (coneAdjRealizationDiskHomeomorph _ _ _ _ (coneAdjRealizationOld _ x)) = _
  rw [coneAdjRealizationDiskHomeomorph_old, diskAttachmentBaseChangeHomotopyEquiv_old]
  rfl
end

section
open Comb RelativeAttachment
open scoped Topology
variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])
def presCircleBoundaryHomeomorph j :
    orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  relatorCircleBoundaryHomeomorph w j (List.length_pos_of_ne_nil (hw j))

def actualPresWordAttaching :
    C(BoundaryFamily J (Fin 2 → ℝ), orderNerveRealization (Rose A)) :=
  presRoseDiskAttaching w (presCircleBoundaryHomeomorph w hw)

abbrev ActualPresWordDisks := DiskAttachment (actualPresWordAttaching w hw)

def actualPresWordDiskComparison :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w)) (ActualPresWordDisks w hw) :=
  presRealizationRoseDiskHomotopyEquiv w hw (presCircleBoundaryHomeomorph w hw)

theorem actualPresWordAttaching_apply z :
    actualPresWordAttaching w hw z =
      presCircleWordMap w z.1 ((presCircleBoundaryHomeomorph w hw z.1).symm z.2) :=
  presRoseDiskAttaching_apply w (presCircleBoundaryHomeomorph w hw) z

theorem actualPresWordAttaching_link j x :
    actualPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      presCircleWordMap w j x :=
  presRoseDiskAttaching_link w (presCircleBoundaryHomeomorph w hw) j x

@[simp] theorem actualPresWordDiskComparison_old
    x :
    actualPresWordDiskComparison w hw (coneAdjRealizationOld (circSet w) x) =
      old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        (presOldRoseHomotopyEquiv w x) :=
  presRealizationRoseDiskHomotopyEquiv_old w hw (presCircleBoundaryHomeomorph w hw) x
def classicalPresWordAttaching :
    C(BoundaryFamily J (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (orderRoseRealizationHomeomorph A).toContinuousMap.comp (actualPresWordAttaching w hw)

abbrev ClassicalPresWordDisks := DiskAttachment (classicalPresWordAttaching w hw)

def presClassicalDiskComparison :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w)) (ClassicalPresWordDisks w hw) :=
  (actualPresWordDiskComparison w hw).trans
    (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
      (orderRoseRealizationHomeomorph A).toHomotopyEquiv)

theorem classicalPresWordAttaching_link j x :
    classicalPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      orderRoseRealizationHomeomorph A (presCircleWordMap w j x) := by
  change orderRoseRealizationHomeomorph A
    (actualPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩) = _
  rw [actualPresWordAttaching_link]

end

end FiniteChains.PresModel

/-! Literal generator maps of disk roses, and exact naturality of the
order-rose homeomorphism for generator embeddings. -/

namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped unitInterval

variable {A B : Type} (f : A → B)

def diskRoseMap : C(Rose A, Rose B) :=
  desc (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ))
    (ContinuousMap.const _ (roseVertex B))
    ⟨fun d => cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩,
      continuous_sigma (fun a => (cell_continuous _ _).comp
        (continuous_sigmaMk («σ» := fun _ => ClosedUnitBall (Fin 1 → ℝ)) (i := f a)))⟩
    (fun a => (cell_boundary (roseAttaching B) _
      (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨f a.1, a.2⟩).symm)

@[simp] theorem diskRoseMap_vertex : diskRoseMap f (roseVertex A) = roseVertex B := rfl

@[simp] theorem diskRoseMap_cell d :
    diskRoseMap f (cell (roseAttaching A) (boundaryFamilyInclusion A _) d) =
      cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f d.1, d.2⟩ := desc_cell ..

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.PresModel
open Comb ClassicalGraphModel
open scoped unitInterval

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
    (h : PresWordEmbedding w v)

theorem roseMapRealization_copy a x :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (roseCopyRealization a x) =
      roseCopyRealization (h.gen a) x := by
  erw [orderNerveRealizationMap_comp]
  have he : h.roseMap ∘ roseCopy a = (roseCopy (h.gen a) : Rose PUnit → Rose B) := by
    funext p
    cases p <;> rfl
  aesop

theorem orderRoseRealizationHomeomorph_natural x :
    orderRoseRealizationHomeomorph B (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) =
      diskRoseMap h.gen (orderRoseRealizationHomeomorph A x) := by
  rcases orderRoseRealization_cases x with rfl | ⟨a, u, rfl⟩
  · change orderRoseRealizationHomeomorph B
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone
          (orderNerveRealizationVertex Rose.base)) = _
    rw [realizedMap_vertex]
    erw [orderRoseRealizationHomeomorph_base, orderRoseRealizationHomeomorph_base,
      diskRoseMap_vertex]
  · obtain ⟨t, rfl⟩ := orderRoseTraversal_surjective u
    rw [roseMapRealization_copy, orderRoseRealizationHomeomorph_interval,
      orderRoseRealizationHomeomorph_interval, diskRoseMap_cell]

end FiniteChains.PresModel

section
/-! The literal four-edge rose word and its actual continuous reading.
The positive generator is the specified once-around interval loop.
Pending Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.PresModel
open Comb RelativeAttachment ContinuousEdgeWords ClassicalGraphModel

variable {A J : Type}

def roseGeneratorWord (a : A) : List ((orderCx (Rose A)).E × Bool) :=
  [ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
    ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]

theorem roseGeneratorWord_valid a :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseGeneratorWord a) .base .base :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def roseLetterWord (p : A × Bool) : List ((orderCx (Rose A)).E × Bool) :=
  if p.2 then roseGeneratorWord p.1 else revPath (X := orderCx (Rose A)) (roseGeneratorWord p.1)

def roseWord (l : List (A × Bool)) : List ((orderCx (Rose A)).E × Bool) := l.flatMap roseLetterWord

theorem roseLetterWord_valid p :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseLetterWord p) .base .base := by
  rcases p with ⟨a, b⟩
  cases b
  · exact isPath_revPath (roseGeneratorWord_valid a)
  · exact roseGeneratorWord_valid a

theorem roseWord_valid l :
    IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt (roseWord l) .base .base := by
  induction l with
  | nil => rfl
  | cons p l ih => exact (roseLetterWord_valid p).append ih

def roseGeneratorPath (a : A) : Path (orderRoseBase A) (orderRoseBase A) :=
  roseFourCycle.mappedLoop (roseCopy a) (roseCopy a).monotone

theorem roseGeneratorPath_apply (a : A) (t : I) :
    roseGeneratorPath a t = roseCopyRealization a (orderRoseTraversal t) :=
  roseFourCycle.mappedLoop_apply (roseCopy a) (roseCopy a).monotone t

theorem roseGeneratorPath_homotopic_word (a : A) :
    (roseGeneratorPath a).Homotopic (affineOrderWordPath (roseGeneratorWord a) (roseGeneratorWord_valid a)) := by
  let g :=
    ![ordPos (Rose.base_le_edg a false), ordNeg (Rose.mid_le_edg a false),
      ordPos (Rose.mid_le_edg a true), ordNeg (Rose.base_le_edg a true)]
  have hs : ∀ i, roseCopy a (roseFourCycle.vertex i) =
      germSrc (orderCx (Rose A)).src (orderCx (Rose A)).tgt (g i) := by
    intro i
    fin_cases i <;> rfl
  have ht : ∀ i : Fin 3, germTgt (orderCx (Rose A)).src (orderCx (Rose A)).tgt (g i.castSucc) =
      roseCopy a (roseFourCycle.vertex i.succ) := by
    intro i
    fin_cases i <;> rfl
  have H := roseFourCycle.mappedLoop_homotopic_word (roseCopy a) (roseCopy a).monotone g hs ht rfl
  have hg : List.ofFn g = roseGeneratorWord a := by simp [g, roseGeneratorWord, List.ofFn_succ]
  tauto

def orderRoseRead : List (A × Bool) → Path (orderRoseBase A) (orderRoseBase A)
  | [] => Path.refl _
  | (a, b) :: l => (if b then roseGeneratorPath a else (roseGeneratorPath a).symm).trans (orderRoseRead l)

theorem roseLetterWord_homotopic_read (p : A × Bool) :
    (affineOrderWordPath (roseLetterWord p) (roseLetterWord_valid p)).Homotopic
      (if p.2 then roseGeneratorPath p.1 else (roseGeneratorPath p.1).symm) := by
  rcases p with ⟨a, b⟩
  cases b
  · exact (realize_revPath (K := orderCx (Rose A)) (orderNerveRealizationVertex (P := Rose A))
      (fun e => orderNerveAffineEdgePath (P := Rose A) e.property) (roseGeneratorWord a)
      (roseGeneratorWord_valid a)).symm.trans (roseGeneratorPath_homotopic_word a).symm.symm₂
  · exact (roseGeneratorPath_homotopic_word a).symm

theorem roseWord_homotopic_read (l : List (A × Bool)) :
    (affineOrderWordPath (roseWord l) (roseWord_valid l)).Homotopic (orderRoseRead l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    exact (realize_append (orderCx (Rose A)).src (orderCx (Rose A)).tgt
      (orderNerveRealizationVertex (P := Rose A))
      (fun e => orderNerveAffineEdgePath (P := Rose A) e.property)
      (roseLetterWord p) (roseWord l) (roseLetterWord_valid p) (roseWord_valid l)).symm.trans
      ((roseLetterWord_homotopic_read p).hcomp ih)

def classicalRoseRead : List (A × Bool) → Path (roseVertex A) (roseVertex A)
  | [] => Path.refl _
  | (a, b) :: l =>
      (if b then graphEdgePath (roseAttaching A) a else (graphEdgePath (roseAttaching A) a).symm).trans
        (classicalRoseRead l)

theorem orderRoseRead_classical (l : List (A × Bool)) (t : I) :
    orderRoseRealizationHomeomorph A (orderRoseRead l t) = classicalRoseRead l t := by
  induction l generalizing t with
  | nil => exact orderRoseRealizationHomeomorph_base A
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_pos ht]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Path.symm_apply,
        Function.comp_apply, roseGeneratorPath_apply, orderRoseRealizationHomeomorph_interval]
      all_goals rfl
    · simp only [orderRoseRead, classicalRoseRead, Path.trans_apply, dif_neg ht]
      exact ih _

theorem classicalRoseRead_eq_realize l
    hl :
    classicalRoseRead l = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp [classicalRoseRead, Bool.false_eq_true, ↓reduceIte,
      realize, germPath, Path.cast_rfl_rfl]
    all_goals congr 1; exact ih _

variable (w : J → List (A × Bool))

theorem mapPath_aFun_segAt j {k} (hk : k < (w j).length) :
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (segAt w j k) = roseLetterWord (w j)[k] := by
  have hp := List.getElem?_eq_getElem hk
  have hmid : aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid (w j)[k].1 := by
    rw [aFun_pt_cmid_of_get w hp]
  have hL : aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg (w j)[k].1 (!(w j)[k].2) := by
    rw [aFun_pt_cedgL_of_get w hp]
  have hR : aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg (w j)[k].1 (w j)[k].2 := by
    rw [aFun_pt_cedgR_of_get w hp]
  rw [segAt, dif_pos hk]
  change [ordPos ((aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
    ordPos ((aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
    ordNeg ((aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))] = _
  rcases he : (w j)[k] with ⟨a, b⟩
  rw [he] at hmid hL hR
  cases b <;> aesop

theorem mapPath_aFun_circPath j : ∀ {m}, m ≤ (w j).length →
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (circPath w j m) = roseWord ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hlt : m < (w j).length := by omega
    have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by simp
    erw [mapPath_append, ih (Nat.le_of_lt hlt), mapPath_aFun_segAt w j hlt, hsplit]
    simp only [roseWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mapPath_aFun_circLoop j :
    mapPath (orderCxMap (aFun w) (aFun_monotone w)) (circLoop w j) = roseWord (w j) := by simp [List.take_length, circLoop, mapPath_aFun_circPath]

end FiniteChains.PresModel
end

section
/-! Free reduction and insertion of a cancelling pair give actual based
path homotopies in the literal disk rose, and hence actual homotopies of
disk attaching maps. Pending Lean verification. -/


namespace FiniteChains.PresModel
open ClassicalGraphModel RelativeAttachment

variable {A : Type}

theorem classicalRoseRead_append (l m : List (A × Bool)) :
    ((classicalRoseRead l).trans (classicalRoseRead m)).Homotopic (classicalRoseRead (l ++ m)) := by
  induction l with
  | nil => exact Path.Homotopic.refl_trans _
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    exact (Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp ih)

theorem classicalRoseRead_cancelHead (a : A) (b : Bool) (l : List (A × Bool)) :
    (classicalRoseRead ((a, b) :: (a, !b) :: l)).Homotopic (classicalRoseRead l) := by
  cases b
  · change (((graphEdgePath (roseAttaching A) a).symm).trans
      ((graphEdgePath (roseAttaching A) a).trans (classicalRoseRead l))).Homotopic _
    exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.refl_trans _))
  · change ((graphEdgePath (roseAttaching A) a).trans
      (((graphEdgePath (roseAttaching A) a).symm).trans (classicalRoseRead l))).Homotopic _
    exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.trans_symm _).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.refl_trans _))


theorem classicalRoseRead_homotopic_of_step {l m : List (A × Bool)} (h : FreeGroup.Red.Step l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  cases h with
  | not => exact (fun l r a b => (classicalRoseRead_append l _).symm.trans
        (((Path.Homotopic.refl _).hcomp (classicalRoseRead_cancelHead a b r)).trans
          (classicalRoseRead_append l r))) _ _ _ _

theorem classicalRoseRead_homotopic_of_red {l m : List (A × Bool)} (h : FreeGroup.Red l m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (classicalRoseRead_homotopic_of_step hstep)

/-- Equality in the free group is realized by an actual fixed-endpoint
homotopy of the continuous word paths. -/
theorem classicalRoseRead_homotopic_of_mk_eq {l m : List (A × Bool)}
    (h : FreeGroup.mk l = FreeGroup.mk m) :
    (classicalRoseRead l).Homotopic (classicalRoseRead m) := by
  obtain ⟨r, hl, hm⟩ := FreeGroup.Red.exact.mp h
  exact (classicalRoseRead_homotopic_of_red hl).trans (classicalRoseRead_homotopic_of_red hm).symm

def classicalRoseWordBoundary (l : List (A × Bool)) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (squareLoopDesc (classicalRoseRead l)).comp unitBoundarySquareHomeomorph.toContinuousMap


theorem classicalRoseWordBoundary_homotopic_of_mk_eq {l m : List (A × Bool)}
    (h : FreeGroup.mk l = FreeGroup.mk m) :
    (classicalRoseWordBoundary l).Homotopic (classicalRoseWordBoundary m) :=
  (fun h => (squareLoopDesc_homotopic h).comp
        (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)) (classicalRoseRead_homotopic_of_mk_eq h)

end FiniteChains.PresModel
end

section
/-! Match the canonical relator-circle parametrization with the actual
finite edge-word attaching loop. Both sides are maps of the genuine disk
boundary and the comparison is an actual homotopy. Pending verification. -/

open scoped unitInterval Topology

namespace FiniteChains.PresModel
open Comb RelativeAttachment ContinuousEdgeWords ClassicalGraphModel

variable {A J : Type} (w : J → List (A × Bool)) (j : J) (hn : 0 < (w j).length)

def presReadTraversal : Path (orderRoseBase A) (orderRoseBase A) where
  toFun t := presCircleWordMap w j (relatorCircleTraversal w j hn t)
  continuous_toFun := (presCircleWordMap w j).continuous.comp
    (relatorCircleTraversal w j hn).continuous
  source' := by
    rw [(relatorCircleTraversal w j hn).source]
    exact realizedMap_vertex (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h) (relatorCircleEnumeration w j hn 0)
  target' := by
    rw [(relatorCircleTraversal w j hn).target]
    exact realizedMap_vertex (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h) (relatorCircleEnumeration w j hn 0)

theorem presReadTraversal_homotopic_word :
    (presReadTraversal w j hn).Homotopic (orderRoseRead (w j)) := by
  let f :=
    (orderNerveRealizationMap (aFun w) (aFun_monotone w)).hom
  have hb :=
    (realizedMap_vertex (aFun w) (aFun_monotone w) (circleWordVertex w j hn 0)).symm
  have H := ((circleFullLoop_homotopic_word w j hn).map f).pathCast hb hb
  have hleft : ((circleFullLoop w j hn).map f.continuous).cast hb hb =
      presReadTraversal w j hn := by
    apply Path.ext
    funext t
    change orderNerveRealizationMap (aFun w) (aFun_monotone w) (circleFullLoop w j hn t) = _
    rw [← circleTraversal_to_full, orderNerveRealizationMap_comp]
    rfl
  have hright : ((affineOrderWordPath (circLoop w j) (circleWordValid w j hn)).map f.continuous).cast hb hb =
      affineOrderWordPath (roseWord (w j)) (roseWord_valid (w j)) := by
    apply Path.ext
    funext t
    erw [affineOrderWordPath_map]
    have wordEq {l m : List ((orderCx (Rose A)).E × Bool)} {a b : Rose A}
        (hl : IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt l a b)
        (hm : IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt m a b) (he : l = m) :
        affineOrderWordPath l hl t = affineOrderWordPath m hm t := by
      subst m
      rfl
    exact wordEq _ _ (mapPath_aFun_circLoop w j)
  erw [hleft, hright] at H
  exact H.trans (roseWord_homotopic_read (w j))

def classicalPresReadTraversal : Path (roseVertex A) (roseVertex A) :=
  ((presReadTraversal w j hn).map (orderRoseRealizationHomeomorph A).continuous).cast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm

theorem classicalPresReadTraversal_homotopic_word :
    (classicalPresReadTraversal w j hn).Homotopic (classicalRoseRead (w j)) := by
  have H := ((presReadTraversal_homotopic_word w j hn).map
    (orderRoseRealizationHomeomorph A).toContinuousMap).pathCast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm
  have he : ((orderRoseRead (w j)).map (orderRoseRealizationHomeomorph A).continuous).cast
      (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm =
        classicalRoseRead (w j) := by
    apply Path.ext
    funext t
    exact orderRoseRead_classical (w j) t
  rwa [he] at H

variable (hw : ∀ j, w j ≠ [])

def classicalPresCellBoundary : C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose A) :=
  (classicalPresWordAttaching w hw).comp
    (⟨fun z : UnitBoundary (Fin 2 → ℝ) => ⟨j, z⟩, by
      exact continuous_sigmaMk («σ» := fun _ : J => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩ :
        C(UnitBoundary (Fin 2 → ℝ), BoundaryFamily J (Fin 2 → ℝ)))

theorem squareLoopDesc_classicalPresReadTraversal :
    squareLoopDesc (classicalPresReadTraversal w j (List.length_pos_of_ne_nil (hw j))) =
      (classicalPresCellBoundary w j hw).comp unitBoundarySquareHomeomorph.symm.toContinuousMap := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z
  rw [squareLoopDesc_traversal]
  have hb := (relatorCircleCycle w j (List.length_pos_of_ne_nil (hw j))).boundaryHomeomorph_traversal t
  change orderRoseRealizationHomeomorph A
    (presCircleWordMap w j (relatorCircleTraversal w j (List.length_pos_of_ne_nil (hw j)) t)) =
      classicalPresWordAttaching w hw
        ⟨j, unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)⟩
  rw [← hb]
  exact (classicalPresWordAttaching_link w hw j _).symm

/-- The actual canonical disk attaching map reads exactly its word,
up to endpoint-preserving reparametrization of the traversal. -/
theorem classicalPresWordAttaching_homotopic_read :
    (classicalPresCellBoundary w j hw).Homotopic
      ((squareLoopDesc (classicalRoseRead (w j))).comp unitBoundarySquareHomeomorph.toContinuousMap) := by
  have H := squareLoopDesc_homotopic
    (classicalPresReadTraversal_homotopic_word w j (List.length_pos_of_ne_nil (hw j)))
  rw [squareLoopDesc_classicalPresReadTraversal w j hw] at H
  have H' := H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  simp_all

end FiniteChains.PresModel
end

namespace FiniteChains.ClassicalGraphModel
section
open RelativeAttachment
open scoped Topology
def dummyCircleBoundaryHomeomorph : UnitBoundary (Fin 2 → ℝ) ≃ₜ Rose PUnit :=
  PresModel.roseFourCycle.boundaryHomeomorph.symm.trans
    (PresModel.orderRoseRealizationHomeomorph PUnit)

variable {X : Type} [TopologicalSpace X] (x : X)

def dummyOneAttaching : C(BoundaryFamily PUnit (Fin 1 → ℝ), X) :=
  ContinuousMap.const _ x

def dummyLoopMap : C(Rose PUnit, DiskAttachment (dummyOneAttaching x)) :=
  singletonAttachmentInto x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective

def dummyFillingBoundary : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (dummyOneAttaching x)) :=
  (dummyLoopMap x).comp dummyCircleBoundaryHomeomorph.toContinuousMap

def dummyTwoAttaching :
    C(BoundaryFamily PUnit (Fin 2 → ℝ), DiskAttachment (dummyOneAttaching x)) :=
  singletonDiskAttaching (dummyFillingBoundary x)

abbrev DummyLoopFilled := DiskAttachment (dummyTwoAttaching x)

def dummyLoopPointHomeomorph :
    PointAttachment x (roseVertex PUnit) ≃ₜ DiskAttachment (dummyOneAttaching x) :=
  pointAttachmentBaseChangeHomeomorph x (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective


@[simp] theorem dummyLoopPointHomeomorph_cell y :
    dummyLoopPointHomeomorph x (pointCell x (roseVertex PUnit) y) = dummyLoopMap x y :=
  pointAttachmentBaseChangeHomeomorph_cell ..

def dummyPointFillingHomeomorph :
    FilledPointAttachment x (roseVertex PUnit) dummyCircleBoundaryHomeomorph
        (unitBoundaryInclusion (Fin 2 → ℝ)) ≃ₜ
      Space (dummyFillingBoundary x) (unitBoundaryInclusion (Fin 2 → ℝ)) :=
  attachmentDiagramHomeomorph
    (pointFillAttaching x (roseVertex PUnit) dummyCircleBoundaryHomeomorph)
    (unitBoundaryInclusion (Fin 2 → ℝ))
    (dummyFillingBoundary x) (unitBoundaryInclusion (Fin 2 → ℝ))
    (Equiv.refl _) (dummyLoopPointHomeomorph x) (Homeomorph.refl _)
    (fun a => dummyLoopPointHomeomorph_cell x (dummyCircleBoundaryHomeomorph a))
    (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z => z.val) h))
    (fun _ _ h => Subtype.ext (congrArg (fun z => z.val) h))

def dummyLoopFillingHomotopyEquiv : ContinuousMap.HomotopyEquiv X (DummyLoopFilled x) :=
  ((pointBoundaryFillingHomotopyEquiv x (roseVertex PUnit) dummyCircleBoundaryHomeomorph).trans
    (dummyPointFillingHomeomorph x).toHomotopyEquiv).trans
      (singletonDiskAttachmentHomeomorph (dummyFillingBoundary x)).symm.toHomotopyEquiv


end

end FiniteChains.ClassicalGraphModel

section
/-! Actual word-reading naturality and the boundary of the added filled
circle. All statements concern the continuous attaching maps themselves.
Pending Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.PresModel
open Comb RelativeAttachment ClassicalGraphModel ContinuousEdgeWords

variable {A B : Type}

theorem classicalRoseRead_map (f : A → B) l t :
    diskRoseMap f (classicalRoseRead l t) =
      classicalRoseRead (l.map (fun p => (f p.1, p.2))) t := by
  induction l generalizing t with
  | nil => exact diskRoseMap_vertex f
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_pos ht]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Path.symm_apply]
      all_goals exact diskRoseMap_cell f _
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_neg ht]
      exact ih _

theorem classicalRoseWordBoundary_map (f : A → B) l :
    (diskRoseMap f).comp (classicalRoseWordBoundary l) =
      classicalRoseWordBoundary (l.map (fun p => (f p.1, p.2))) := by
  apply ContinuousMap.ext
  intro z
  exact classicalRoseRead_map f l _

theorem classicalRoseRead_eq_realize_apply (l : List (A × Bool))
    {a b : PUnit}
    (hl : IsPath (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A)) l a b) (t : I) :
    classicalRoseRead l t = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl t := by simp_all [classicalRoseRead_eq_realize]

theorem boundaryWords_homotopic_classicalWord (W : BoundaryWords (roseAttaching A)) :
    W.boundaryMap.Homotopic (classicalRoseWordBoundary W.loopWord) := by
  have H := W.boundaryMap_homotopic_word
  have he : ((squareLoopDesc (realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) W.loopWord W.loopWord_isPath)).comp
        unitBoundarySquareHomeomorph.toContinuousMap) = classicalRoseWordBoundary W.loopWord := by
    apply ContinuousMap.ext
    intro z
    exact (classicalRoseRead_eq_realize_apply W.loopWord W.loopWord_isPath _).symm
  rwa [he] at H

theorem roseCopyRealization_unit x :
    roseCopyRealization PUnit.unit x = x := by
  have hf : (roseCopy PUnit.unit : Rose PUnit → Rose PUnit) = id := by
    funext p
    cases p with
    | base => rfl
    | mid u => cases u; rfl
    | edg u b => cases u; rfl
  have mapEq (g : Rose PUnit → Rose PUnit) (hg : Monotone g) (he : g = id) :
      orderNerveRealizationMap g hg x = x := by
    subst g
    exact orderNerveRealizationMap_id _ _
  tauto


theorem dummyCircleBoundaryHomeomorph_eq :
    dummyCircleBoundaryHomeomorph.toContinuousMap =
      (squareLoopDesc (graphEdgePath (roseAttaching PUnit) PUnit.unit)).comp
        unitBoundarySquareHomeomorph.toContinuousMap := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, ht⟩ := squareBoundaryTraversal_surjective (unitBoundarySquareHomeomorph z)
  have hz : unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) = z := by simp_all
  rw [← hz]
  change dummyCircleBoundaryHomeomorph
    (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)) =
      squareLoopDesc (graphEdgePath (roseAttaching PUnit) PUnit.unit)
    (unitBoundarySquareHomeomorph (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)))
  rw [Homeomorph.apply_symm_apply, squareLoopDesc_traversal]
  change orderRoseRealizationHomeomorph PUnit
    (roseFourCycle.boundaryHomeomorph.symm
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t))) = _
  rw [← roseFourCycle.boundaryHomeomorph_traversal, Homeomorph.symm_apply_apply]
  change orderRoseRealizationHomeomorph PUnit (orderRoseTraversal t) = _
  rw [← roseCopyRealization_unit (orderRoseTraversal t), orderRoseRealizationHomeomorph_interval]
  rfl

theorem dummyCircleBoundaryHomeomorph_homotopic_word :
    dummyCircleBoundaryHomeomorph.toContinuousMap.Homotopic
      (classicalRoseWordBoundary [(PUnit.unit, true)]) := by
  have H := (squareLoopDesc_homotopic
    (Path.Homotopic.trans_refl (graphEdgePath (roseAttaching PUnit) PUnit.unit)).symm).comp
      (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  rw [← dummyCircleBoundaryHomeomorph_eq] at H
  exact H

end FiniteChains.PresModel
end

section
/-! The canonical presentation of a strict order complex is an actual
homotopy model of its realization. The prescribed spanning tree is
transported to the literal interval graph without changing edge labels.
Pending the final Lean verification. -/

open scoped unitInterval Topology ContinuousMap

namespace FiniteChains.Comb.OrderTriangleWords
open RelativeAttachment ClassicalGraphModel PresModel SpanningTree
open OrderTriangleAttachment OrderEdgeAttachment CategoryTheory

variable (P : Type) [PartialOrder P]

local instance : DiscreteTopology (Vertices P) :=
  ClassicalCW.zeroSkeleton_discrete (X := orderNerveRealization P)

theorem graph_germSrc g :
    germSrc (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germSrc (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp [germSrc, graphAttaching_source, graphAttaching_target] <;> rfl

theorem graph_germTgt g :
    germTgt (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germTgt (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp [germTgt, graphAttaching_source, graphAttaching_target] <;> rfl

variable (T : SpanningTree (strictOrderCx P))

/-- Only the vertex names change. In particular the non-tree edge type
is definitionally the prescribed type `NonTree T`. -/
def graphTree : SpanningTree (graphCx (graphAttaching P)) where
  root := vertexEquiv P T.root
  ht v := T.ht ((vertexEquiv P).symm v)
  isTree := T.isTree
  up v hv := T.up ((vertexEquiv P).symm v) (by
    intro h
    apply hv
    simpa using congrArg (vertexEquiv P) h)
  ht_root := by simpa using T.ht_root
  ht_eq_zero := by
    intro v hv
    simpa using
      congrArg (vertexEquiv P) (T.ht_eq_zero _ hv)
  up_src := by
    intro v hv
    erw [graph_germSrc, T.up_src, Equiv.apply_symm_apply]
  up_ht := by
    intro v hv
    erw [graph_germTgt, Equiv.symm_apply_apply]
    exact T.up_ht _ _
  isTree_iff := by
    intro e
    constructor
    · intro he
      obtain ⟨v, hv, he⟩ := (T.isTree_iff e).mp he
      refine ⟨vertexEquiv P v, (fun h => hv ((vertexEquiv P).injective h)), ?_⟩
      simpa using he
    · rintro ⟨v, hv, he⟩
      refine (T.isTree_iff e).mpr ⟨(vertexEquiv P).symm v, ?_, he⟩
      intro h
      apply hv
      simpa using congrArg (vertexEquiv P) h

theorem graphTree_pathWord l :
    pathWord (graphTree P T) l = pathWord T l := rfl

def collapsedWords (t : StrictOrdTri P) : BoundaryWords (roseAttaching (NonTree T)) :=
  (words P t).eraseTree (graphAttaching P) (graphTree P T)

theorem collapsedWords_mk t :
    FreeGroup.mk (collapsedWords P T t).loopWord = treeRel T t := by
  erw [BoundaryWords.eraseTree_mk, graphTree_pathWord, words_loopWord]
  rfl

def oneSkeletonRoseEquiv : OneSkeleton P ≃ₕ ClassicalGraphModel.Rose (NonTree T) :=
  (graphHomeomorph P).symm.toHomotopyEquiv.trans
    (graphRoseHomotopyEquiv (graphAttaching P) (graphAttaching P).continuous (graphTree P T))

def collapsedAttaching :
    C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), ClassicalGraphModel.Rose (NonTree T)) :=
  (oneSkeletonRoseEquiv P T).toFun.comp (triangleAttaching P)

def collapsedCellBoundary (t : StrictOrdTri P) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose (NonTree T)) :=
  (collapsedAttaching P T).comp
    ⟨Sigma.mk (β := fun _ => UnitBoundary (Fin 2 → ℝ)) t,
      by exact continuous_sigmaMk⟩

theorem collapsedCellBoundary_homotopic_words t :
    (collapsedCellBoundary P T t).Homotopic (collapsedWords P T t).boundaryMap := by
  have H := (ContinuousMap.Homotopic.refl
    (graphRoseHomotopyEquiv (graphAttaching P) (graphAttaching P).continuous
      (graphTree P T)).toFun).comp (graphBoundary_homotopic_words P t)
  exact H.trans ((words P t).collapse_homotopic_eraseTree
    (graphAttaching P) (graphAttaching P).continuous (graphTree P T))

variable (a : NonTree T)

theorem collapsedCellBoundary_homotopic_canonical t :
    (collapsedCellBoundary P T t).Homotopic
      (classicalPresCellBoundary (presCanonicalWords (treeRel T) a) t
        (presCanonicalWords_ne_nil (treeRel T) a)) := by
  have he :=
    (collapsedWords_mk P T t).trans (mk_presCanonicalWords (treeRel T) a t).symm
  exact (collapsedCellBoundary_homotopic_words P T t).trans
    ((boundaryWords_homotopic_classicalWord (collapsedWords P T t)).trans
      ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (presCanonicalWords (treeRel T) a) t
          (presCanonicalWords_ne_nil (treeRel T) a)).symm))

def collapsedAttachingCanonicalHomotopy :
    (collapsedAttaching P T).Homotopy
      (classicalPresWordAttaching (presCanonicalWords (treeRel T) a)
        (presCanonicalWords_ne_nil (treeRel T) a)) :=
  sigmaHomotopyOf (collapsedCellBoundary_homotopic_canonical P T a)

/-- The comparison uses the actual CW attaching maps of every triangle,
not a homology or fundamental-group surrogate for a homotopy equivalence. -/
def canonicalTreeDiskRealizationEquiv [Nonempty P] [(nerve P).HasDimensionLE 2]
    (hP : IsConnected (orderCx P)) :
    ClassicalPresWordDisks (presCanonicalWords (treeRel T) a)
      (presCanonicalWords_ne_nil (treeRel T) a) ≃ₕ orderNerveRealization P :=
  (((triangleAttachmentRealizationHomeomorph P hP).symm.toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (triangleAttaching P)
      (oneSkeletonRoseEquiv P T))).trans
    (diskAttachingHomotopyEquiv (collapsedAttaching P T)
      (classicalPresWordAttaching (presCanonicalWords (treeRel T) a)
        (presCanonicalWords_ne_nil (treeRel T) a))
      (collapsedAttachingCanonicalHomotopy P T a))).symm

end FiniteChains.Comb.OrderTriangleWords
end

namespace FiniteChains.PresModel.PresWordEmbedding
section
open Comb
open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)
def relatorCircleMap (j : J) : RelatorCircle w j ↪o RelatorCircle v (h.cell j) where
  toFun x := ⟨h.circleFun x.val, by
    constructor
    · exact congrArg h.cell x.property.1
    · change x.val.2.1 < (v (h.cell j)).length
      rw [h.word_length]
      exact x.property.2⟩
  inj' := fun _ _ he => Subtype.ext (h.circleFun_injective (congrArg Subtype.val he))
  map_rel_iff' := h.circleFun_le_iff _ _




theorem relatorCircleMap_surjective j : Function.Surjective (h.relatorCircleMap j) := by
  intro y
  let k : Fin (w j).length := ⟨y.val.2.1, by
    rw [← h.word_length j]
    exact y.property.2⟩
  refine ⟨relatorCirclePoint w j k y.val.2.2, ?_⟩
  apply Subtype.ext
  exact Prod.ext y.property.1.symm rfl

def relatorCircleOrderIso j : RelatorCircle w j ≃o RelatorCircle v (h.cell j) where
  toEquiv := Equiv.ofBijective (h.relatorCircleMap j)
    ⟨(h.relatorCircleMap j).injective, h.relatorCircleMap_surjective j⟩
  map_rel_iff' := (h.relatorCircleMap j).le_iff_le

def relatorCircleRealizationMap (j : J) :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (RelatorCircle v (h.cell j))) :=
  ⟨orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone,
    (orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone).hom.continuous⟩

theorem presCircleWordMap_natural j x :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (presCircleWordMap w j x) =
      presCircleWordMap v (h.cell j) (h.relatorCircleRealizationMap j x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf : (h.roseMap ∘ (fun c => aFun w c.val)) =
      ((fun c => aFun v c.val) ∘ h.relatorCircleMap j) := by
    funext c
    exact (h.attaching_map c.val).symm
  simp_all
end

section
open Comb
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)
theorem relatorCircleSize_eq j :
    relatorCircleSize w j = relatorCircleSize v (h.cell j) := by
  simp [relatorCircleSize, h.word_length]

theorem relatorCircleEnumeration_natural j
    hw hv
    i :
    h.relatorCircleMap j (relatorCircleEnumeration w j hw i) =
      relatorCircleEnumeration v (h.cell j) hv
        (Fin.cast (congrArg (fun n => n + 2) (h.relatorCircleSize_eq j)) i) := rfl

/-- The actual boundary coordinates of every retained cell commute with
the literal presentation inclusion. -/
theorem relatorCircleBoundaryHomeomorph_natural j
    hw hv
    x :
    relatorCircleBoundaryHomeomorph v (h.cell j) hv
      (h.relatorCircleRealizationMap j x) =
        relatorCircleBoundaryHomeomorph w j hw x :=
  (relatorCircleCycle w j hw).boundaryHomeomorph_natural_cast
    (relatorCircleCycle v (h.cell j) hv) (h.relatorCircleSize_eq j)
    (h.relatorCircleMap j) (h.relatorCircleMap j).monotone
    (h.relatorCircleEnumeration_natural j hw hv) x

theorem relatorCircleBoundaryHomeomorph_symm_natural j
    hw hv
    z :
    h.relatorCircleRealizationMap j ((relatorCircleBoundaryHomeomorph w j hw).symm z) =
      (relatorCircleBoundaryHomeomorph v (h.cell j) hv).symm z := by
  apply (relatorCircleBoundaryHomeomorph v (h.cell j) hv).injective
  rw [h.relatorCircleBoundaryHomeomorph_natural j hw hv, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]
end

section
open Comb
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (j : J)
def coneLowerMap : Set.Iic (apexOf w j) ↪o Set.Iic (apexOf v (h.cell j)) where
  toFun x := ⟨h.posMap x.val, h.posMap.monotone x.property⟩
  inj' := fun _ _ he => Subtype.ext (h.posMap.injective (congrArg Subtype.val he))
  map_rel_iff' := h.posMap.le_iff_le

theorem coneLowerMap_withTop p :
    h.coneLowerMap j (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j) p) =
      lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j))
        ((h.relatorCircleOrderIso j).withTopCongr p) := by
  induction p using WithTop.recTopCoe with
  | top => rfl
  | coe p => rfl

theorem coneLowerMap_realization_withTop x :
    orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone
      (orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j)) x) =
      orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))
        (orderNerveRealizationOrderIso (h.relatorCircleOrderIso j).withTopCongr x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf :=
    funext (h.coneLowerMap_withTop j)
  exact orderNerveRealizationMap_congr _ _ hf x

variable (hn : 0 < (w j).length) (hn' : 0 < (v (h.cell j)).length)

local instance sourceCircleFintype : Fintype (RelatorCircle w j) := Fintype.ofFinite _
local instance targetCircleFintype : Fintype (RelatorCircle v (h.cell j)) := Fintype.ofFinite _

theorem presConeBallHomeomorph_natural_of_boundary
    (hb : ∀ x, relatorCircleBoundaryHomeomorph v (h.cell j) hn'
      (h.relatorCircleRealizationMap j x) = relatorCircleBoundaryHomeomorph w j hn x)
    x :
    presConeBallHomeomorph v (h.cell j) hn'
      (orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x) =
      presConeBallHomeomorph w j hn x := by
  letI : Nonempty (RelatorCircle w j) := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  letI : Nonempty (RelatorCircle v (h.cell j)) :=
    relatorCircle_nonempty v (h.cell j) (List.ne_nil_of_length_pos hn')
  let e₀ := orderNerveRealizationOrderIso
    (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j))
  obtain ⟨y, rfl⟩ := e₀.surjective x
  rw [coneLowerMap_realization_withTop]
  change orderNerveWithTopBallHomeomorph (relatorCircleBoundaryHomeomorph v (h.cell j) hn')
      ((orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))).symm
        (orderNerveRealizationOrderIso
          (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))
          (orderNerveRealizationOrderIso (h.relatorCircleOrderIso j).withTopCongr y))) =
    orderNerveWithTopBallHomeomorph (relatorCircleBoundaryHomeomorph w j hn) (e₀.symm (e₀ y))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact orderNerveWithTopBallHomeomorph_natural (h.relatorCircleOrderIso j)
    (relatorCircleBoundaryHomeomorph w j hn) (relatorCircleBoundaryHomeomorph v (h.cell j) hn') hb y

theorem presConeBallHomeomorph_natural
    x :
    presConeBallHomeomorph v (h.cell j) hn'
      (orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x) =
      presConeBallHomeomorph w j hn x :=
  h.presConeBallHomeomorph_natural_of_boundary j hn hn'
    (h.relatorCircleBoundaryHomeomorph_natural j hn hn') x
end

section
open Comb RelativeAttachment ClassicalGraphModel
open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])
theorem actualPresWordAttaching_natural z :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (actualPresWordAttaching w hw z) =
      actualPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  rcases z with ⟨j, a⟩
  rw [actualPresWordAttaching_apply, actualPresWordAttaching_apply]
  have hs := h.relatorCircleBoundaryHomeomorph_symm_natural j
    (List.length_pos_of_ne_nil (hw j)) (List.length_pos_of_ne_nil (hv (h.cell j))) a
  erw [← hs]
  exact h.presCircleWordMap_natural j _

theorem classicalPresWordAttaching_natural z :
    diskRoseMap h.gen (classicalPresWordAttaching w hw z) =
      classicalPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  change diskRoseMap h.gen (orderRoseRealizationHomeomorph A (actualPresWordAttaching w hw z)) =
    orderRoseRealizationHomeomorph B (actualPresWordAttaching v hv ⟨h.cell z.1, z.2⟩)
  rw [← orderRoseRealizationHomeomorph_natural h, h.actualPresWordAttaching_natural hw hv z]

def orderRoseMapContinuous : C(orderNerveRealization (PresModel.Rose A),
    orderNerveRealization (PresModel.Rose B)) :=
  (orderNerveRealizationMap h.roseMap h.roseMap.monotone).hom

def wordDiskCellMap : C(DiskFamily J (Fin 2 → ℝ), ActualPresWordDisks v hv) :=
  (⟨RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
    cell_continuous _ _⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
      ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma (fun j => continuous_sigmaMk
          (σ := fun _ => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j))⟩

def wordDiskMap : C(ActualPresWordDisks w hw, ActualPresWordDisks v hv) :=
  desc (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous _ _⟩ : C(orderNerveRealization (PresModel.Rose B), _)).comp
        h.orderRoseMapContinuous)
    (h.wordDiskCellMap hv)
    (fun a => by
      change old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone
        (actualPresWordAttaching w hw a)) =
          RelativeAttachment.cell _ _ (boundaryFamilyInclusion K (Fin 2 → ℝ) ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K (Fin 2 → ℝ)).injective,
        h.actualPresWordAttaching_natural hw hv])

@[simp] theorem wordDiskMap_old x :
    h.wordDiskMap hw hv (old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) := rfl

@[simp] theorem wordDiskMap_cell d :
    h.wordDiskMap hw hv (RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..

def classicalWordDiskMap : C(ClassicalPresWordDisks w hw, ClassicalPresWordDisks v hv) :=
  desc (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous _ _⟩ : C(ClassicalGraphModel.Rose B, _)).comp (diskRoseMap h.gen))
    ((⟨RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      cell_continuous _ _⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
        ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma (fun j => continuous_sigmaMk
          (σ := fun _ => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j))⟩)
    (fun a => by
      change old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (diskRoseMap h.gen (classicalPresWordAttaching w hw a)) =
        RelativeAttachment.cell _ _ (boundaryFamilyInclusion K (Fin 2 → ℝ) ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K (Fin 2 → ℝ)).injective,
        h.classicalPresWordAttaching_natural hw hv])

@[simp] theorem classicalWordDiskMap_old x :
    h.classicalWordDiskMap hw hv
      (old (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (diskRoseMap h.gen x) := rfl

@[simp] theorem classicalWordDiskMap_cell d :
    h.classicalWordDiskMap hw hv
      (RelativeAttachment.cell (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..
end

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.PresModel
section
open Comb RelativeAttachment
open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
theorem actualPresWordDiskComparison_cone hw j
    x :
    actualPresWordDiskComparison w hw (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        ⟨j, presConeBallHomeomorph w j (List.length_pos_of_ne_nil (hw j)) x⟩ := by
  letI : ∀ j, Nonempty (RelatorCircle w j) := fun j => relatorCircle_nonempty w j (hw j)
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (coneAdjRealizationDiskHomeomorph _ _ _ _ (coneAdjRealizationCell _ ⟨j, x⟩)) = _
  rw [coneAdjRealizationDiskHomeomorph_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
  rfl

namespace PresWordEmbedding
variable (h : PresWordEmbedding w v)

def cylinderMap : CylBase w →o CylBase v where
  toFun
    | .inl r => .inl (h.roseMap r)
    | .inr c => .inr (h.circleMap c)
  monotone' := by
    intro p q hpq
    have H := h.posMap.monotone (show (ConeAdj.inc p : PresPos w) ≤ ConeAdj.inc q from hpq)
    cases p <;> cases q <;> exact H

theorem cylinderMap_inc p :
    ConeAdj.inc (h.cylinderMap p) = h.posMap (ConeAdj.inc p) := by
  cases p <;> rfl

theorem cylinderRetr_natural p :
    cylRetr (aHom v) (h.cylinderMap p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl r => rfl
  | inr c => exact h.attaching_map c

def oldPartMap : ConeAdjBase (circSet w) →o ConeAdjBase (circSet v) where
  toFun x := ⟨h.posMap x.val, by
    obtain ⟨p, hp⟩ := x.property
    rw [← hp]
    exact ⟨h.cylinderMap p, h.cylinderMap_inc p⟩⟩
  monotone' := fun _ _ hxy => h.posMap.monotone hxy

theorem oldPartMap_baseOrderIso x :
    coneAdjBaseOrderIso (h.oldPartMap x) = h.cylinderMap (coneAdjBaseOrderIso x) := by
  apply ConeAdj.inc_injective (S := circSet v)
  rw [h.cylinderMap_inc]
  exact (Classical.choose_spec (h.oldPartMap x).property).trans
    (congrArg h.posMap (Classical.choose_spec x.property)).symm

theorem realization_old_natural x :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationOld (circSet w) x) =
      coneAdjRealizationOld (circSet v)
        (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem oldRoseCollapse_natural x :
    presOldRoseHomotopyEquiv v (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) =
      orderNerveRealizationMap h.roseMap h.roseMap.monotone (presOldRoseHomotopyEquiv w x) := by
  change orderNerveRealizationMap (cylRetr (aHom v)) (cylRetr_monotone (aHom v))
      (orderNerveRealizationMap (coneAdjBaseOrderIso (S := circSet v))
        (coneAdjBaseOrderIso (S := circSet v)).monotone
        (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x)) =
    orderNerveRealizationMap h.roseMap h.roseMap.monotone
      (orderNerveRealizationMap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))
        (orderNerveRealizationMap (coneAdjBaseOrderIso (S := circSet w))
          (coneAdjBaseOrderIso (S := circSet w)).monotone x))
  simp [orderNerveRealizationMap_comp]
  have hf : (cylRetr (aHom v) ∘ coneAdjBaseOrderIso ∘ h.oldPartMap) =
      (h.roseMap ∘ cylRetr (aHom w) ∘ coneAdjBaseOrderIso) := by
    funext p
    change cylRetr (aHom v) (coneAdjBaseOrderIso (h.oldPartMap p)) = _
    rw [h.oldPartMap_baseOrderIso, h.cylinderRetr_natural]
    rfl
  simp_all

theorem realization_cone_natural j x :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      coneAdjRealizationCell (circSet v)
        ⟨h.cell j, orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x⟩ := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

variable (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

theorem actualPresWordDiskComparison_natural x :
    actualPresWordDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.wordDiskMap hw hv (actualPresWordDiskComparison w hw x) := by
  obtain ⟨z, rfl⟩ := (coneAdjRealization_piece_isQuotientMap (circSet w)).surjective x
  cases z with
  | inl x =>
      erw [h.realization_old_natural, actualPresWordDiskComparison_old,
        actualPresWordDiskComparison_old, h.wordDiskMap_old, h.oldRoseCollapse_natural]
  | inr z =>
      rcases z with ⟨j, x⟩
      erw [h.realization_cone_natural, actualPresWordDiskComparison_cone,
        actualPresWordDiskComparison_cone, h.wordDiskMap_cell, h.presConeBallHomeomorph_natural]

theorem diskRoseBaseChange_natural x :
    diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching v hv)
        (orderRoseRealizationHomeomorph B).toHomotopyEquiv (h.wordDiskMap hw hv x) =
      h.classicalWordDiskMap hw hv
        (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
          (orderRoseRealizationHomeomorph A).toHomotopyEquiv x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (actualPresWordAttaching w hw)
    (boundaryFamilyInclusion J (Fin 2 → ℝ)) x
  cases z with
  | inl x =>
      erw [h.wordDiskMap_old, diskAttachmentBaseChangeHomotopyEquiv_old,
        diskAttachmentBaseChangeHomotopyEquiv_old]
      exact (congrArg
        (old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)))
        (orderRoseRealizationHomeomorph_natural h x)).trans
          (h.classicalWordDiskMap_old hw hv (orderRoseRealizationHomeomorph A x)).symm
  | inr d =>
      erw [h.wordDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell,
        diskAttachmentBaseChangeHomotopyEquiv_cell]
      exact (h.classicalWordDiskMap_cell hw hv d).symm

theorem presClassicalDiskComparison_natural x :
    presClassicalDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.classicalWordDiskMap hw hv (presClassicalDiskComparison w hw x) := by
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (actualPresWordDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x)) = _
  rw [h.actualPresWordDiskComparison_natural hw hv, h.diskRoseBaseChange_natural hw hv]
  rfl

theorem classicalWordDiskMap_killsPi2_iff :
    Whitehead.KillsPi2 (h.classicalWordDiskMap hw hv) ↔
      Whitehead.KillsPi2 (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (presClassicalDiskComparison w hw) (presClassicalDiskComparison v hv)
  have hs : (h.classicalWordDiskMap hw hv).comp (presClassicalDiskComparison w hw).toFun =
      (presClassicalDiskComparison v hv).toFun.comp
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
    apply ContinuousMap.ext
    exact fun x => (h.presClassicalDiskComparison_natural hw hv x).symm
  rw [hs]

end PresWordEmbedding
end

end FiniteChains.PresModel

namespace FiniteChains.RelativeAttachment
section
open scoped Topology unitInterval
variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y]
theorem ballHomotopyExtension_natural
    (f : C(X, Y)) (d : C(ClosedUnitBall E, X)) (d' : C(ClosedUnitBall E, Y))
    (H : C(I × UnitBoundary E, X)) (H' : C(I × UnitBoundary E, Y))
    (h₀ : ∀ a, H (0, a) = d (unitBoundaryInclusion E a))
    (h₀' : ∀ a, H' (0, a) = d' (unitBoundaryInclusion E a))
    (hd : ∀ x, f (d x) = d' x) (hH : ∀ t a, f (H (t, a)) = H' (t, a))
    (t : I) (x : ClosedUnitBall E) :
    f (ballHomotopyExtension d H h₀ (t, x)) =
      ballHomotopyExtension d' H' h₀' (t, x) := by
  let z := ballCylinderRetraction (t, x)
  change f (if hz : z.val.1 = 0 then d z.val.2 else
      H (z.val.1, ⟨z.val.2.val, z.property.resolve_left hz⟩)) =
    if hz : z.val.1 = 0 then d' z.val.2 else
      H' (z.val.1, ⟨z.val.2.val, z.property.resolve_left hz⟩)
  grind

variable (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁)

theorem naturalDiskBoundaryStart j a :
    old r₀ (boundaryFamilyInclusion J E) (H (0, ⟨j, a⟩)) =
      cell r₀ (boundaryFamilyInclusion J E) ⟨j, unitBoundaryInclusion E a⟩ := by
  rw [H.apply_zero]
  exact (cell_boundary r₀ _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    ⟨j, a⟩).symm

def naturalDiskExtensionAt (j : J) : C(I × ClosedUnitBall E, DiskAttachment r₀) :=
  ballHomotopyExtension
    ⟨fun x => cell r₀ (boundaryFamilyInclusion J E) ⟨j, x⟩,
      (cell_continuous _ _).comp
        (continuous_sigmaMk («σ» := fun _ => ClosedUnitBall E) (i := j))⟩
    ⟨fun ta => old r₀ (boundaryFamilyInclusion J E) (H (ta.1, ⟨j, ta.2⟩)),
      (old_continuous _ _).comp (H.continuous.comp
        (continuous_fst.prodMk
          ((continuous_sigmaMk («σ» := fun _ => UnitBoundary E) (i := j)).comp
            continuous_snd)))⟩
    (naturalDiskBoundaryStart r₀ r₁ H j)

def naturalDiskExtension : C(I × DiskFamily J E, DiskAttachment r₀) :=
  (⟨fun z : Σ _ : J, I × ClosedUnitBall E => naturalDiskExtensionAt r₀ r₁ H z.1 z.2,
    continuous_sigma (fun j => (naturalDiskExtensionAt r₀ r₁ H j).continuous)⟩ :
      C((Σ _ : J, I × ClosedUnitBall E), DiskAttachment r₀)).comp
    (sigmaCylinderHomeomorph (D := fun _ : J => ClosedUnitBall E)).symm.toContinuousMap

theorem naturalDiskExtension_zero d :
    naturalDiskExtension r₀ r₁ H (0, d) = cell r₀ (boundaryFamilyInclusion J E) d := by
  change naturalDiskExtensionAt r₀ r₁ H d.1 (0, d.2) = _
  unfold naturalDiskExtensionAt
  simp_all

theorem naturalDiskExtension_boundary t a :
    naturalDiskExtension r₀ r₁ H (t, boundaryFamilyInclusion J E a) =
      old r₀ (boundaryFamilyInclusion J E) (H (t, a)) := by
  change naturalDiskExtensionAt r₀ r₁ H a.1 (t, unitBoundaryInclusion E a.2) = _
  unfold naturalDiskExtensionAt
  simp_all

def naturalDiskBackward : C(DiskAttachment r₁, DiskAttachment r₀) :=
  desc r₁ (boundaryFamilyInclusion J E)
    ⟨old r₀ (boundaryFamilyInclusion J E), old_continuous _ _⟩
    ((naturalDiskExtension r₀ r₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      change old r₀ (boundaryFamilyInclusion J E) (r₁ a) =
        naturalDiskExtension r₀ r₁ H (1, boundaryFamilyInclusion J E a)
      rw [naturalDiskExtension_boundary, H.apply_one])


@[simp] theorem naturalDiskBackward_cell d :
    naturalDiskBackward r₀ r₁ H (cell r₁ (boundaryFamilyInclusion J E) d) =
      naturalDiskExtension r₀ r₁ H (1, d) := by
  unfold naturalDiskBackward
  rw [desc_cell]
  rfl

variable (s₀ s₁ : C(BoundaryFamily K E, Y)) (G : s₀.Homotopy s₁)
  (f : C(X, Y)) (i : J → K)
  (h₀ : ∀ j a, f (r₀ ⟨j, a⟩) = s₀ ⟨i j, a⟩)
  (h₁ : ∀ j a, f (r₁ ⟨j, a⟩) = s₁ ⟨i j, a⟩)
  (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩))

include hH in
theorem naturalDiskExtension_natural (t : I) (j : J) (x : ClosedUnitBall E) :
    diskFamilyMap r₀ s₀ f i h₀ (naturalDiskExtension r₀ r₁ H (t, ⟨j, x⟩)) =
      naturalDiskExtension s₀ s₁ G (t, ⟨i j, x⟩) := by
  apply ballHomotopyExtension_natural (diskFamilyMap r₀ s₀ f i h₀) _ _ _ _
    (naturalDiskBoundaryStart r₀ r₁ H j) (naturalDiskBoundaryStart s₀ s₁ G (i j))
  · aesop
  · intro τ a
    change diskFamilyMap r₀ s₀ f i h₀
      (old r₀ (boundaryFamilyInclusion J E) (H (τ, ⟨j, a⟩))) =
        old s₀ (boundaryFamilyInclusion K E) (G (τ, ⟨i j, a⟩))
    rw [diskFamilyMap_old, hH]

include hH in
theorem naturalDiskBackward_natural :
    (diskFamilyMap r₀ s₀ f i h₀).comp (naturalDiskBackward r₀ r₁ H) =
      (naturalDiskBackward s₀ s₁ G).comp (diskFamilyMap r₁ s₁ f i h₁) := by
  apply hom_ext r₁ (boundaryFamilyInclusion J E)
  · aesop
  · grind [ContinuousMap.comp_apply, naturalDiskBackward_cell, naturalDiskExtension_natural, diskFamilyMap_cell]
end

section
open scoped Topology unitInterval ContinuousMap
variable {J E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
def naturalDiskReparam (r : C(BoundaryFamily J E, X)) :=
  attachmentBoundaryReparam r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) (fun _ => rfl)

def naturalSubspaceExtension (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁) :
    C(I × DiskFamily J E,
      Space (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val) :=
  (naturalDiskReparam r₀).toContinuousMap.comp (naturalDiskExtension r₀ r₁ H)

theorem naturalSubspaceExtension_zero (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) (d : DiskFamily J E) :
    naturalSubspaceExtension r₀ r₁ H (0, d) =
      cell (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val d := by
  change naturalDiskReparam r₀ (naturalDiskExtension r₀ r₁ H (0, d)) = _
  rw [naturalDiskExtension_zero]
  exact attachmentBoundaryReparam_cell ..

theorem naturalSubspaceExtension_side (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) (t : I) (a : diskFamilyBoundarySet J E) :
    naturalSubspaceExtension r₀ r₁ H (t, a.val) =
      old (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val
        ((H.compContinuousMap (diskFamilyBoundaryHomeomorph J E).symm.toContinuousMap) (t, a)) := by
  let b := diskFamilyBoundaryHomeomorph J E
  have ha : boundaryFamilyInclusion J E (b.symm a) = a.val :=
    congrArg Subtype.val (b.apply_symm_apply a)
  change naturalDiskReparam r₀ (naturalDiskExtension r₀ r₁ H (t, a.val)) = _
  rw [← ha, naturalDiskExtension_boundary]
  rfl

def naturalDiskAttachingEquiv (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) : DiskAttachment r₀ ≃ₕ DiskAttachment r₁ :=
  let b := diskFamilyBoundaryHomeomorph J E
  let e := attachingHomotopyEquivOfExtensions (diskFamilyBoundarySet J E)
    (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
    (H.compContinuousMap b.symm.toContinuousMap)
    (naturalSubspaceExtension r₀ r₁ H) (naturalSubspaceExtension r₁ r₀ H.symm)
    (naturalSubspaceExtension_zero r₀ r₁ H) (naturalSubspaceExtension_zero r₁ r₀ H.symm)
    (naturalSubspaceExtension_side r₀ r₁ H) (naturalSubspaceExtension_side r₁ r₀ H.symm)
    (diskFamilyBoundarySet_isClosed J E) (diskFamilyFullCylinder_hasHomotopyExtension E J)
  ((naturalDiskReparam r₀).toHomotopyEquiv.trans e).trans
    (naturalDiskReparam r₁).symm.toHomotopyEquiv

theorem naturalDiskAttachingEquiv_toFun (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) :
    (naturalDiskAttachingEquiv r₀ r₁ H).toFun = naturalDiskBackward r₁ r₀ H.symm := by
  apply hom_ext r₀ (boundaryFamilyInclusion J E)
  · aesop
  · intro d
    let b := diskFamilyBoundaryHomeomorph J E
    change (naturalDiskReparam r₁).symm
      (chosenAttachingForward (diskFamilyBoundarySet J E)
        (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
        (H.compContinuousMap b.symm.toContinuousMap)
        (naturalSubspaceExtension r₁ r₀ H.symm)
        (naturalSubspaceExtension_side r₁ r₀ H.symm)
        (naturalDiskReparam r₀ (cell r₀ (boundaryFamilyInclusion J E) d))) = _
    rw [show naturalDiskReparam r₀ (cell r₀ (boundaryFamilyInclusion J E) d) =
      cell (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val d
        from attachmentBoundaryReparam_cell ..]
    change (naturalDiskReparam r₁).symm (desc _ _ _ _ _ (cell _ _ d)) = _
    rw [desc_cell]
    change (naturalDiskReparam r₁).symm
      (naturalDiskReparam r₁ (naturalDiskExtension r₁ r₀ H.symm (1, d))) = _
    rw [Homeomorph.symm_apply_apply, naturalDiskBackward_cell]


theorem naturalDiskAttachingEquiv_natural
    {K Y : Type} [TopologicalSpace Y]
    (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁)
    (s₀ s₁ : C(BoundaryFamily K E, Y)) (G : s₀.Homotopy s₁)
    (f : C(X, Y)) (i : J → K)
    (h₀ : ∀ j a, f (r₀ ⟨j, a⟩) = s₀ ⟨i j, a⟩)
    (h₁ : ∀ j a, f (r₁ ⟨j, a⟩) = s₁ ⟨i j, a⟩)
    (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩)) :
    (diskFamilyMap r₁ s₁ f i h₁).comp (naturalDiskAttachingEquiv r₀ r₁ H).toFun =
      (naturalDiskAttachingEquiv s₀ s₁ G).toFun.comp (diskFamilyMap r₀ s₀ f i h₀) := by
  rw [naturalDiskAttachingEquiv_toFun, naturalDiskAttachingEquiv_toFun]
  exact naturalDiskBackward_natural r₁ r₀ H.symm s₁ s₀ G.symm f i h₁ h₀
    (fun t j a => hH (unitInterval.symm t) j a)
end

end FiniteChains.RelativeAttachment

namespace FiniteChains.ClassicalCW.ChainWords
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped unitInterval ContinuousMap
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X))
  (hC : Monotone C)
  [Choices C]
def birthHomotopy j :
    (subcomplexCellBoundary (C (birth C j)) (birthCell C j)).Homotopy
      (birthWord C j).boundaryMap := Classical.choice (birthWord_spec C j)

def wordHomotopy i j :
    (subcomplexCellBoundary (C i) j).Homotopy (word C hC i j).boundaryMap where
  toContinuousMap := (subcomplexGraphDiskMap
    (hC (birth_le C (topCell C hC i j) i j.property))).comp
      (birthHomotopy C (topCell C hC i j)).toContinuousMap
  map_zero_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (0, a)) = _
    rw [(birthHomotopy C _).apply_zero]
    exact congrArg (fun f => f a) (subcomplexCellBoundary_natural
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthCell C (topCell C hC i j)))
  map_one_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (1, a)) = _
    rw [(birthHomotopy C _).apply_one]
    exact congrArg (fun f => f a) (subcomplexBoundaryWord_map
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthWord C (topCell C hC i j)))

theorem wordHomotopy_natural {i k} hik
    j t a :
    wordHomotopy C hC k (subcomplexCellInclusion (hC hik) 2 j) (t, a) =
      subcomplexGraphDiskMap (hC hik) (wordHomotopy C hC i j (t, a)) :=
  (congrArg (fun f => f (birthHomotopy C (topCell C hC i j) (t, a)))
    (subcomplexGraphDiskMap_comp
      (hC (birth_le C (topCell C hC i j) i j.property)) (hC hik))).symm

def rawAttaching (i : Fin (n + 1)) :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => subcomplexCellBoundary (C i) a.1 a.2,
    continuous_sigma (fun j => (subcomplexCellBoundary (C i) j).continuous)⟩

def wordAttaching (i : Fin (n + 1)) :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => (word C hC i a.1).boundaryMap a.2,
    continuous_sigma (fun j => (word C hC i j).boundaryMap.continuous)⟩

def attachingHomotopy (i : Fin (n + 1)) : (rawAttaching C i).Homotopy (wordAttaching C hC i) :=
  sigmaHomotopy (wordHomotopy C hC i)

theorem attachingHomotopy_natural {i k} hik
    j t a :
    attachingHomotopy C hC k (t, ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩) =
      subcomplexGraphDiskMap (hC hik) (attachingHomotopy C hC i (t, ⟨j, a⟩)) :=
  wordHomotopy_natural C hC hik j t a

def wordDiskChange (i : Fin (n + 1)) :
    DiskAttachment (rawAttaching C i) ≃ₕ DiskAttachment (wordAttaching C hC i) :=
  naturalDiskAttachingEquiv (rawAttaching C i) (wordAttaching C hC i)
    (attachingHomotopy C hC i)
end

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped ContinuousMap
variable (K : Whitehead.TwoComplex)
theorem subcomplex_mem_skeleton_three (C : CWComplex.Subcomplex (Set.univ : Set K))
    (x : (C : Set K)) : x.val ∈ CWComplex.skeletonLT (C : Set K) (3 : ℕ∞) := by
  have hx := x.property
  have hx' := (CWComplex.iUnion_openCell_eq_complex (C := (C : Set K))).symm
  have hmem := congrArg (fun S => x.val ∈ S) hx'
  have hx := Eq.mp hmem hx
  obtain ⟨n, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
  have hn : n < 3 := by
    by_contra h
    have hn2 : 2 < n := by omega
    letI := K.dimension n hn2
    exact isEmptyElim j.val
  change x.val ∈ (CWComplex.skeletonLT (C : Set K) (3 : ℕ∞) : Set K)
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨by exact_mod_cast hn,
    Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩

def subcomplexTopSkeletonHomeomorph (C : CWComplex.Subcomplex (Set.univ : Set K)) :
    (C : Set K) ≃ₜ SkeletonCarrier (C : Set K) 3 where
  toFun x := ⟨x.val, subcomplex_mem_skeleton_three K C x⟩
  invFun x := ⟨x.val, (CWComplex.skeletonLT (C : Set K) (3 : ℕ∞)).subset_complex x.property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def subcomplexAsDiskAttachment (C : CWComplex.Subcomplex (Set.univ : Set K)) :
    (C : Set K) ≃ₜ DiskAttachment (skeletonAttachingMap (C : Set K) 2) :=
  (subcomplexTopSkeletonHomeomorph K C).trans (skeletonAsDiskAttachment (C : Set K) 2)

namespace ChainWords
variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)
  [Choices C]

def rawDiskEquiv (i : Fin (n + 1)) : (C i : Set K) ≃ₕ DiskAttachment (rawAttaching C i) :=
  (subcomplexAsDiskAttachment K (C i)).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
      (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv)

def wordDiskEquiv i :
    (C i : Set K) ≃ₕ DiskAttachment (wordAttaching C hC i) :=
  (rawDiskEquiv K C i).trans (wordDiskChange C hC i)

end ChainWords
end

section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable (K : Whitehead.TwoComplex)
theorem subcomplexAsDiskAttachment_natural
    {C D} h
    x :
    subcomplexAsDiskAttachment K D (Set.inclusion h x) =
      subcomplexDiskMap h 2 (subcomplexAsDiskAttachment K C x) := by
  apply (skeletonAttachmentHomeomorph (D : Set K) 2).injective
  rw [subcomplexDiskMap_skeleton]
  erw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

namespace ChainWords
variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)
  [Choices C]

theorem rawAttaching_natural {i k} hik
    j a :
    subcomplexGraphDiskMap (hC hik) (rawAttaching C i ⟨j, a⟩) =
      rawAttaching C k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ :=
  congrArg (fun f => f a) (subcomplexCellBoundary_natural (hC hik) j)

theorem wordAttaching_natural {i k} hik
    j a :
    subcomplexGraphDiskMap (hC hik) (wordAttaching C hC i ⟨j, a⟩) =
      wordAttaching C hC k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  change subcomplexGraphDiskMap _ ((word C hC i j).boundaryMap a) =
    (word C hC k _).boundaryMap a
  rw [word_natural C hC hik]
  exact congrArg (fun f => f a) (subcomplexBoundaryWord_map (hC hik) (word C hC i j))

def rawDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    C(DiskAttachment (rawAttaching C i), DiskAttachment (rawAttaching C k)) :=
  diskFamilyMap (rawAttaching C i) (rawAttaching C k) (subcomplexGraphDiskMap (hC hik))
    (subcomplexCellInclusion (hC hik) 2) (rawAttaching_natural K C hC hik)

def wordDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    C(DiskAttachment (wordAttaching C hC i), DiskAttachment (wordAttaching C hC k)) :=
  diskFamilyMap (wordAttaching C hC i) (wordAttaching C hC k)
    (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
    (wordAttaching_natural K C hC hik)

theorem wordDiskChange_natural {i k} (hik : i ≤ k) :
    (wordDiskInclusion K C hC hik).comp (wordDiskChange C hC i).toFun =
      (wordDiskChange C hC k).toFun.comp (rawDiskInclusion K C hC hik) :=
  naturalDiskAttachingEquiv_natural _ _ (attachingHomotopy C hC i)
    _ _ (attachingHomotopy C hC k) (subcomplexGraphDiskMap (hC hik))
    (subcomplexCellInclusion (hC hik) 2) (rawAttaching_natural K C hC hik)
    (wordAttaching_natural K C hC hik)
    (fun t j a => (attachingHomotopy_natural C hC hik j t a).symm)

def rawBaseChange (i : Fin (n + 1)) :=
  diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
    (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv

theorem rawBaseChange_natural {i k} hik :
    (rawDiskInclusion K C hC hik).comp (rawBaseChange K C i).toFun =
      (rawBaseChange K C k).toFun.comp (subcomplexDiskMap (hC hik) 2) := by
  apply hom_ext (skeletonAttachingMap (C i : Set K) 2)
    (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ))
  · intro x
    change rawDiskInclusion K C hC hik
      (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
        (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv
        (old (skeletonAttachingMap (C i : Set K) 2)
          (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ)) x)) = _
    rw [diskAttachmentBaseChangeHomotopyEquiv_old]
    change diskFamilyMap _ _ _ _ _ (old _ _ _) =
      diskAttachmentBaseChangeHomotopyEquiv _ _ (subcomplexDiskMap _ 2 (old _ _ x))
    rw [diskFamilyMap_old, subcomplexDiskMap_old, diskAttachmentBaseChangeHomotopyEquiv_old]
    congr 1
    change (skeletonAttachmentHomeomorph (C k : Set K) 1).symm
      (subcomplexSkeletonInclusion (hC hik) 2
        ((skeletonAttachmentHomeomorph (C i : Set K) 1)
          ((skeletonAttachmentHomeomorph (C i : Set K) 1).symm x))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · rintro ⟨j, x⟩
    change rawDiskInclusion K C hC hik (diskAttachmentBaseChangeHomotopyEquiv _ _ (cell _ _ ⟨j, x⟩)) = _
    rw [diskAttachmentBaseChangeHomotopyEquiv_cell]
    change diskFamilyMap _ _ _ _ _ (cell _ _ _) =
      diskAttachmentBaseChangeHomotopyEquiv _ _ (subcomplexDiskMap _ 2 (cell _ _ ⟨j, x⟩))
    rw [diskFamilyMap_cell, subcomplexDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
    rfl

theorem rawDiskEquiv_natural {i k} hik x :
    rawDiskInclusion K C hC hik (rawDiskEquiv K C i x) =
      rawDiskEquiv K C k (Set.inclusion (hC hik) x) := by
  change rawDiskInclusion K C hC hik
      (rawBaseChange K C i (subcomplexAsDiskAttachment K (C i) x)) =
    rawBaseChange K C k (subcomplexAsDiskAttachment K (C k) (Set.inclusion (hC hik) x))
  rw [subcomplexAsDiskAttachment_natural K (hC hik) x]
  exact congrArg (fun f => f (subcomplexAsDiskAttachment K (C i) x))
    (rawBaseChange_natural K C hC hik)

theorem wordDiskEquiv_natural {i k} hik :
    (wordDiskInclusion K C hC hik).comp (wordDiskEquiv K C hC i).toFun =
      (wordDiskEquiv K C hC k).toFun.comp
        ⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ := by
  ext x
  change wordDiskInclusion K C hC hik (wordDiskChange C hC i (rawDiskEquiv K C i x)) = _
  have h := congrArg (fun f => f (rawDiskEquiv K C i x)) (wordDiskChange_natural K C hC hik)
  change wordDiskInclusion K C hC hik (wordDiskChange C hC i (rawDiskEquiv K C i x)) =
    wordDiskChange C hC k (rawDiskInclusion K C hC hik (rawDiskEquiv K C i x)) at h
  rw [h, rawDiskEquiv_natural]
  rfl

theorem wordDiskInclusion_killsPi2_iff {i k} hik :
    Whitehead.KillsPi2 (wordDiskInclusion K C hC hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (wordDiskEquiv K C hC i) (wordDiskEquiv K C hC k)
  rw [wordDiskEquiv_natural]

end ChainWords
end

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalCW.ChainWords
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
class TreeChoice where
  initial : Option (Comb.SpanningTree (subcomplexGraph (C 0)))


variable [TreeChoice K C]

omit [TreeChoice K C] in
include hconn in
theorem wordDisk_connected i :
    ConnectedSpace (DiskAttachment (wordAttaching C hC i)) := by
  letI := hconn i
  exact Whitehead.connectedSpace_of_homotopyEquiv (wordDiskEquiv K C hC i).symm

omit [TreeChoice K C] in
include hC hconn in
theorem graph_connected i : Comb.IsConnected (subcomplexGraph (C i)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI : ConnectedSpace (DiskAttachment
      (boundaryWordsAttaching (skeletonAttachingMap (C i : Set K) 1) (word C hC i))) :=
    wordDisk_connected K C hC hconn i
  exact graphCx_isConnected_of_wordDisks (skeletonAttachingMap (C i : Set K) 1) (word C hC i)

include hC hconn in
theorem graph_nonempty i : Nonempty (subcomplexGraph (C i)).V := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI : ConnectedSpace (DiskAttachment
      (boundaryWordsAttaching (skeletonAttachingMap (C i : Set K) 1) (word C hC i))) :=
    wordDisk_connected K C hC hconn i
  dsimp [subcomplexGraph, graphCx]
  exact graph_vertices_nonempty_of_wordDisks (skeletonAttachingMap (C i : Set K) 1) (word C hC i)

def boundedStage (n r : ℕ) : Fin (n + 1) :=
  ⟨min r n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem boundedStage_monotone n : Monotone (boundedStage n) :=
  fun _ _ h => min_le_min h le_rfl

def boundedGraph (r : ℕ) := subcomplexGraph (C (boundedStage n r))

def boundedGraphInclusion r :
    Comb.Hom (boundedGraph K C r) (boundedGraph K C (r + 1)) :=
  subcomplexGraphInclusion (hC (boundedStage_monotone n (Nat.le_succ r)))

include hconn in
theorem boundedGraphs_have_compatible_trees :
    ∃ T : ∀ r, Comb.SpanningTree (boundedGraph K C r),
      (∀ S, TreeChoice.initial (K := K) (C := C) = some S → T 0 = S) ∧
      ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔ (T r).isTree e := by
  letI : Nonempty (boundedGraph K C 0).V := graph_nonempty K C hC hconn (boundedStage n 0)
  let v : (boundedGraph K C 0).V := Classical.choice inferInstance
  obtain ⟨R₀, hroot⟩ := Comb.SpanningTree.exists_of_isConnected
    (graph_connected K C hC hconn (boundedStage n 0)) v
  let T₀ : Comb.SpanningTree (boundedGraph K C 0) :=
    (TreeChoice.initial (K := K) (C := C)).getD R₀
  obtain ⟨T, hT₀, hT⟩ := Comb.SpanningTree.exists_compatible_trees
    (boundedGraph K C) (boundedGraphInclusion K C hC)
    (fun r => graph_connected K C hC hconn (boundedStage n r))
    (fun r => subcomplexGraphInclusion_injective_V _)
    (fun r => subcomplexGraphInclusion_injective_E _) T₀
  aesop
end

section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped ContinuousMap
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]
theorem boundedTrees_compatible
    (T : ∀ r, Comb.SpanningTree (boundedGraph K C r))
    (hT : ∀ r e, (T (r + 1)).isTree ((boundedGraphInclusion K C hC r).onE e) ↔
      (T r).isTree e) {r s} (hrs : r ≤ s)
    e :
    (T s).isTree ((subcomplexGraphInclusion (hC (boundedStage_monotone n hrs))).onE e) ↔
      (T r).isTree e := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
      exact (hT s ((subcomplexGraphInclusion
        (hC (boundedStage_monotone n hrs))).onE e)).trans ih

include hconn in
theorem finiteGraphs_have_compatible_trees :
    ∃ T : ∀ i, Comb.SpanningTree (subcomplexGraph (C i)),
      (∀ S, TreeChoice.initial (K := K) (C := C) = some S → T 0 = S) ∧
      ∀ {i k : Fin (n + 1)} (hik : i ≤ k) e,
        (T k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔ (T i).isTree e := by
  obtain ⟨T, hT₀, hT⟩ := boundedGraphs_have_compatible_trees K C hC hconn
  have hs (i : Fin (n + 1)) : boundedStage n i.val = i := by
    apply Fin.ext
    exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)
  let U (i : Fin (n + 1)) : Comb.SpanningTree (subcomplexGraph (C i)) := (hs i) ▸ T i.val
  have transport (a b : ℕ) (hab : a ≤ b) (i k : Fin (n + 1))
      (ha : boundedStage n a = i) (hb : boundedStage n b = k) (hik : i ≤ k) :
      ∀ e,
        (show Comb.SpanningTree (subcomplexGraph (C k)) from hb ▸ T b).isTree
            ((subcomplexGraphInclusion (hC hik)).onE e) ↔
          (show Comb.SpanningTree (subcomplexGraph (C i)) from ha ▸ T a).isTree e := by
    subst i
    subst k
    exact boundedTrees_compatible K C hC T hT hab
  refine ⟨U, ?_, ?_⟩
  · tauto
  · grind

def chainTree i : Comb.SpanningTree (subcomplexGraph (C i)) :=
  Classical.choose (finiteGraphs_have_compatible_trees K C hC hconn) i

theorem chainTree_zero S
    (hS : TreeChoice.initial (K := K) (C := C) = some S) :
    chainTree K C hC hconn 0 = S :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).1 S hS

theorem chainTree_compatible {i k} hik
    e :
    (chainTree K C hC hconn k).isTree ((subcomplexGraphInclusion (hC hik)).onE e) ↔
      (chainTree K C hC hconn i).isTree e :=
  (Classical.choose_spec (finiteGraphs_have_compatible_trees K C hC hconn)).2 hik e

abbrev RoseGen (i : Fin (n + 1)) :=
  {e : (subcomplexGraph (C i)).E // ¬(chainTree K C hC hconn i).isTree e}

def roseGenInclusion {i k} (hik : i ≤ k) :
    RoseGen K C hC hconn i ↪ RoseGen K C hC hconn k where
  toFun e := ⟨(subcomplexGraphInclusion (hC hik)).onE e.val,
    fun ht => e.property ((chainTree_compatible K C hC hconn hik e.val).mp ht)⟩
  inj' := by
    intro e f hef
    apply Subtype.ext
    exact subcomplexGraphInclusion_injective_E (hC hik) (congrArg Subtype.val hef)

def graphCollapse i :
    DiskAttachment (skeletonAttachingMap (C i : Set K) 1) ≃ₕ
      ClassicalGraphModel.Rose (RoseGen K C hC hconn i) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  exact graphRoseHomotopyEquiv (skeletonAttachingMap (C i : Set K) 1)
    (skeletonAttachingMap (C i : Set K) 1).continuous (chainTree K C hC hconn i)

theorem graphCollapse_natural {i k} hik :
    (diskRoseMap (roseGenInclusion K C hC hconn hik)).comp
        (graphCollapse K C hC hconn i).toFun =
      (graphCollapse K C hC hconn k).toFun.comp (subcomplexGraphDiskMap (hC hik)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI := subcomplexZeroSkeleton_discrete (C k)
  have H := graphRoseHomotopyEquiv_natural
    (skeletonAttachingMap (C i : Set K) 1) (skeletonAttachingMap (C i : Set K) 1).continuous
    (skeletonAttachingMap (C k : Set K) 1) (skeletonAttachingMap (C k : Set K) 1).continuous
    (chainTree K C hC hconn i) (chainTree K C hC hconn k)
    (subcomplexGraphInclusion (hC hik)) (chainTree_compatible K C hC hconn hik)
    (subcomplexGraphDiskMap (hC hik)) (subcomplexGraphDiskMap_old (hC hik))
    (fun j x => subcomplexDiskMap_cell (hC hik) 1 j x)
  tauto

def collapsedAttaching i :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ),
      ClassicalGraphModel.Rose (RoseGen K C hC hconn i)) :=
  (graphCollapse K C hC hconn i).toFun.comp (wordAttaching C hC i)

theorem collapsedAttaching_natural {i k} hik
    j a :
    diskRoseMap (roseGenInclusion K C hC hconn hik) (collapsedAttaching K C hC hconn i ⟨j, a⟩) =
      collapsedAttaching K C hC hconn k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  have H := congrArg (fun f => f (wordAttaching C hC i ⟨j, a⟩))
    (graphCollapse_natural K C hC hconn hik)
  change _ = graphCollapse K C hC hconn k
    (subcomplexGraphDiskMap (hC hik) (wordAttaching C hC i ⟨j, a⟩)) at H
  rw [wordAttaching_natural] at H
  exact H

def collapsedDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :=
  diskFamilyMap (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (diskRoseMap (roseGenInclusion K C hC hconn hik))
    (subcomplexCellInclusion (hC hik) 2) (collapsedAttaching_natural K C hC hconn hik)

def collapsedDiskChange (i : Fin (n + 1)) :=
  diskAttachmentBaseChangeHomotopyEquiv (wordAttaching C hC i) (graphCollapse K C hC hconn i)

theorem collapsedDiskChange_natural {i k} hik :
    (collapsedDiskInclusion K C hC hconn hik).comp (collapsedDiskChange K C hC hconn i).toFun =
      (collapsedDiskChange K C hC hconn k).toFun.comp (wordDiskInclusion K C hC hik) := by
  apply hom_ext (wordAttaching C hC i)
    (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ))
  · intro x
    have hleft := (congrArg (collapsedDiskInclusion K C hC hconn hik)
      (diskAttachmentBaseChangeHomotopyEquiv_old (wordAttaching C hC i)
        (graphCollapse K C hC hconn i) x)).trans
      (diskFamilyMap_old (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
        (diskRoseMap (roseGenInclusion K C hC hconn hik)) (subcomplexCellInclusion (hC hik) 2)
        (collapsedAttaching_natural K C hC hconn hik) (graphCollapse K C hC hconn i x))
    have hright := (congrArg (collapsedDiskChange K C hC hconn k)
      (diskFamilyMap_old (wordAttaching C hC i) (wordAttaching C hC k)
        (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
        (wordAttaching_natural K C hC hik) x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_old (wordAttaching C hC k)
        (graphCollapse K C hC hconn k) (subcomplexGraphDiskMap (hC hik) x))
    have hmid := congrArg (old (collapsedAttaching K C hC hconn k)
      (boundaryFamilyInclusion (RelCWComplex.cell (C k : Set K) 2) (Fin 2 → ℝ)))
      (congrArg (fun f => f x) (graphCollapse_natural K C hC hconn hik))
    exact hleft.trans (hmid.trans hright.symm)
  · rintro ⟨j, x⟩
    have hleft := (congrArg (collapsedDiskInclusion K C hC hconn hik)
      (diskAttachmentBaseChangeHomotopyEquiv_cell (wordAttaching C hC i)
        (graphCollapse K C hC hconn i) ⟨j, x⟩)).trans
      (diskFamilyMap_cell (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
        (diskRoseMap (roseGenInclusion K C hC hconn hik)) (subcomplexCellInclusion (hC hik) 2)
        (collapsedAttaching_natural K C hC hconn hik) j x)
    have hright := (congrArg (collapsedDiskChange K C hC hconn k)
      (diskFamilyMap_cell (wordAttaching C hC i) (wordAttaching C hC k)
        (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
        (wordAttaching_natural K C hC hik) j x)).trans
      (diskAttachmentBaseChangeHomotopyEquiv_cell (wordAttaching C hC k)
        (graphCollapse K C hC hconn k) ⟨subcomplexCellInclusion (hC hik) 2 j, x⟩)
    exact hleft.trans hright.symm

theorem collapsedDiskInclusion_killsPi2_iff {i k} hik :
    Whitehead.KillsPi2 (collapsedDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  rw [← wordDiskInclusion_killsPi2_iff K C hC hik]
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (collapsedDiskChange K C hC hconn i) (collapsedDiskChange K C hC hconn k)
  rw [collapsedDiskChange_natural]
end

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.TopologicalSingular
section
open AlgebraicTopology
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def pi2CycleClass x : HomotopyGroup (Fin 2) X x → (complex X).homology 2 :=
  Quotient.lift (fun p => singularCycleClass 1 (squareCycle p) (squareCycle_boundary p))
    (fun _ _ h => (singularCycleClass_eq_iff 1 _ _ _ _).mpr
      (squareCycle_homotopic_difference_bounds h.symm))

theorem pi2CycleClass_mk (x : X) (p : GenLoop (Fin 2) X x) :
    pi2CycleClass x (Quotient.mk _ p) = singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) := rfl

theorem pi2CycleClass_one (x : X) : pi2CycleClass x 1 = 0 := by
  change singularCycleClass 1 (squareCycle (GenLoop.const (x := x))) (squareCycle_boundary _) = 0
  simp [squareCycle_const, singularCycleClass_zero]

theorem pi2CycleClass_natural (f : C(X, Y)) (x : X) (z : HomotopyGroup (Fin 2) X x) :
    (HomologicalComplex.homologyMap (chainMap f) 2) (pi2CycleClass x z) =
      pi2CycleClass (f x) (Whitehead.pi2Map f x z) := by
  induction z using Quotient.inductionOn with
  | h p =>
    change (HomologicalComplex.homologyMap (chainMap f) 2)
      (singularCycleClass 1 (squareCycle p) (squareCycle_boundary p)) = singularCycleClass 1
        (squareCycle (Whitehead.mapSquare f p)) (squareCycle_boundary _)
    simpa [squareCycle_map] using
      (singularCycleClass_natural f 1 (squareCycle p) (squareCycle_boundary p))

/-- The canonical degree-two Hurewicz function lands in the exact integral
singular homology functor used by Whitehead's statement. Additivity and the
simply-connected isomorphism theorem are separate obligations. -/
def singularHurewicz2 x : HomotopyGroup (Fin 2) X x →
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  fun z => (homologyMathlibIso (TopCat.of X) 2).hom (pi2CycleClass x z)

theorem singularHurewicz2_one (x : X) : singularHurewicz2 x 1 = 0 := by
  rw [singularHurewicz2, pi2CycleClass_one, map_zero]

theorem singularHurewicz2_natural (f : C(X, Y)) (x : X) (z : HomotopyGroup (Fin 2) X x) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) =
        singularHurewicz2 (f x) (Whitehead.pi2Map f x z) := by
  have he := congrArg (fun g => g (pi2CycleClass x z))
    (homologyMathlibIso_natural (TopCat.ofHom f) 2)
  change (homologyMathlibIso (TopCat.of Y) 2).hom
    ((HomologicalComplex.homologyMap (chainMap f) 2) (pi2CycleClass x z)) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (singularHurewicz2 x z)) at he
  rw [pi2CycleClass_natural] at he
  exact he.symm

theorem singularHurewicz2_pushdown_zero_of_killsPi2 (f : C(X, Y)) (hf : Whitehead.KillsPi2 f)
    (x : X) (z : HomotopyGroup (Fin 2) X x) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (singularHurewicz2 x z)) = 0 := by simp_all [singularHurewicz2_natural, singularHurewicz2_one, Whitehead.killsPi2_iff]
end

section
open scoped unitInterval Topology
def squareHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩

def leftRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![a * z 0, z 1]
  continuous_toFun := by fun_prop

def rightRectangle (a : I) : C((Fin 2 → I), Fin 2 → I) where
  toFun z := ![unitInterval.symm (unitInterval.symm a * unitInterval.symm (z 0)), z 1]
  continuous_toFun := by fun_prop

def leftRectangleSweep : ContinuousMap.Homotopy (leftRectangle 0) (leftRectangle squareHalf) where
  toFun w := leftRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_fst.subtype_val.mul continuous_const).mul
        (((continuous_apply 0).comp continuous_snd).subtype_val)).subtype_mk _
    · change Continuous (fun w : I × (Fin 2 → I) => w.2 1)
      exact (continuous_apply 1).comp continuous_snd
  map_zero_left z := by simp
  map_one_left z := by simp

def rightRectangleSweep : ContinuousMap.Homotopy (rightRectangle 0) (rightRectangle squareHalf) where
  toFun w := rightRectangle (w.1 * squareHalf) w.2
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact unitInterval.continuous_symm.comp
        (((unitInterval.continuous_symm.comp
          ((continuous_fst.subtype_val.mul continuous_const).subtype_mk _)).subtype_val.mul
            ((unitInterval.continuous_symm.comp
              ((continuous_apply 0).comp continuous_snd)).subtype_val)).subtype_mk _)
    · change Continuous (fun w : I × (Fin 2 → I) => w.2 1)
      exact (continuous_apply 1).comp continuous_snd
  map_zero_left z := by simp
  map_one_left z := by simp

theorem rightRectangle_zero : rightRectangle 0 = ContinuousMap.id (Fin 2 → I) := by
  apply ContinuousMap.ext
  intro z
  funext i
  fin_cases i <;> simp [rightRectangle]

theorem rectangle_common_edge a z :
    leftRectangle a (cubeEdge 0 1 z) = rightRectangle a (cubeEdge 0 0 z) := by simp [leftRectangle, rightRectangle, cubeEdge, Whitehead.squareEdge]

theorem leftRectangle_horizontal_boundary a v (hv : v = 0 ∨ v = 1) z :
    leftRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  simpa [leftRectangle, cubeEdge, Whitehead.squareEdge] using hv

theorem rightRectangle_horizontal_boundary a v (hv : v = 0 ∨ v = 1) z :
    rightRectangle a (cubeEdge 1 v z) ∈ Cube.boundary (Fin 2) := by
  refine ⟨1, ?_⟩
  simpa [rightRectangle, cubeEdge, Whitehead.squareEdge] using hv

theorem leftRectangle_outer_boundary a z :
    leftRectangle a (cubeEdge 0 0 z) ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inl (by simp [leftRectangle, cubeEdge, Whitehead.squareEdge])⟩

theorem rightRectangle_outer_boundary a z :
    rightRectangle a (cubeEdge 0 1 z) ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inr (by simp [rightRectangle, cubeEdge, Whitehead.squareEdge])⟩

theorem leftRectangle_zero_boundary z :
    leftRectangle 0 z ∈ Cube.boundary (Fin 2) :=
  ⟨0, Or.inl (by simp [leftRectangle])⟩
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}
theorem transAt_leftRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (leftRectangle squareHalf) = p.val := by
  apply ContinuousMap.ext
  intro z
  change (if ((leftRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2
    then p (Function.update (leftRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (leftRectangle squareHalf z) 0)))
    else q (Function.update (leftRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (leftRectangle squareHalf z) 0 - 1)))) = p z
  have hh : ((leftRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2 := by
    change (1 / 2 : ℝ) * (z 0 : ℝ) ≤ 1 / 2
    nlinarith [(z 0).property.2]
  rw [if_pos hh]
  apply congrArg p
  funext i
  fin_cases i
  · simp only [Function.update_apply]
    rw [if_pos (by rfl)]
    have he : 2 * ((leftRectangle squareHalf z) 0 : ℝ) = (z 0 : ℝ) := by
      change 2 * ((1 / 2 : ℝ) * (z 0 : ℝ)) = _
      ring
    rw [he, Set.projIcc_of_mem zero_le_one (z 0).property]
    exact Subtype.ext rfl
  · simp [leftRectangle]

theorem rightRectangle_half_coordinate z :
    ((rightRectangle squareHalf z) 0 : ℝ) = (1 + (z 0 : ℝ)) / 2 := by
  change 1 - ((1 - (1 / 2 : ℝ)) * (1 - (z 0 : ℝ))) = _
  ring

theorem transAt_rightRectangle (p q : GenLoop (Fin 2) X x) :
    (GenLoop.transAt 0 p q).val.comp (rightRectangle squareHalf) = q.val := by
  apply ContinuousMap.ext
  intro z
  change (if ((rightRectangle squareHalf z) 0 : ℝ) ≤ 1 / 2
    then p (Function.update (rightRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (rightRectangle squareHalf z) 0)))
    else q (Function.update (rightRectangle squareHalf z) 0
      (Set.projIcc 0 1 zero_le_one (2 * (rightRectangle squareHalf z) 0 - 1)))) = q z
  split_ifs with h
  · have hz : z 0 = 0 := by
      ext
      have hr := rightRectangle_half_coordinate z
      change (z 0 : ℝ) = 0
      nlinarith [(z 0).property.1]
    have he : 2 * ((rightRectangle squareHalf z) 0 : ℝ) = 1 := by simp_all [rightRectangle_half_coordinate]
    calc
      _ = x := GenLoop.boundary p _ ⟨0, Or.inr (by
        simp only [Function.update_self]
        rw [he]
        exact Set.projIcc_right _ )⟩
      _ = q z := (GenLoop.boundary q z ⟨0, Or.inl hz⟩).symm
  · apply congrArg q
    funext i
    fin_cases i
    · simp only [Function.update_apply]
      rw [if_pos (by rfl)]
      have he : 2 * ((rightRectangle squareHalf z) 0 : ℝ) - 1 = (z 0 : ℝ) := by
        rw [rightRectangle_half_coordinate]
        ring
      rw [he, Set.projIcc_of_mem zero_le_one (z 0).property]
      exact Subtype.ext rfl
    · simp [rightRectangle]
def leftSquareSweep (p : GenLoop (Fin 2) X x) :
    ContinuousMap.Homotopy (p.val.comp (leftRectangle 0)) (p.val.comp (leftRectangle squareHalf)) :=
  (ContinuousMap.Homotopy.refl p.val).comp leftRectangleSweep

def rightSquareSweep (p : GenLoop (Fin 2) X x) :
    ContinuousMap.Homotopy (p.val.comp (rightRectangle 0)) (p.val.comp (rightRectangle squareHalf)) :=
  (ContinuousMap.Homotopy.refl p.val).comp rightRectangleSweep

theorem squareSweep_common_prism (p : GenLoop (Fin 2) X x) :
    SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 0 1) 1) =
      SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 0 0) 1) := by
  rw [SingularPrism.prism_single, SingularPrism.prism_single, SingularPrism.altSum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply congrArg (fun tau => Finsupp.single tau (1 : ℤ))
  apply ContinuousMap.ext
  intro z
  change p (leftRectangle ((SingularPrism.prismMap i z).1 * squareHalf)
    (cubeEdge 0 1 (SingularPrism.prismMap i z).2)) =
      p (rightRectangle ((SingularPrism.prismMap i z).1 * squareHalf)
        (cubeEdge 0 0 (SingularPrism.prismMap i z).2))
  rw [rectangle_common_edge]

/-- All six outer-edge prisms vanish. The two copies of the moving internal
edge are equal and have opposite signs. -/
theorem squareSweep_boundary_prisms_cancel (p : GenLoop (Fin 2) X x) :
    SingularPrism.prism (leftSquareSweep p) 1 (boundary 1 squareFundamentalChain) +
      SingularPrism.prism (rightSquareSweep p) 1 (boundary 1 squareFundamentalChain) = 0 := by
  have hlh (v : I) (hv : v = 0 ∨ v = 1) :
      SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 1 v) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      (fun t z => GenLoop.boundary p _ (leftRectangle_horizontal_boundary (t * squareHalf) v hv z))
  have hrh (v : I) (hv : v = 0 ∨ v = 1) :
      SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 1 v) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      (fun t z => GenLoop.boundary p _ (rightRectangle_horizontal_boundary (t * squareHalf) v hv z))
  have hlo : SingularPrism.prism (leftSquareSweep p) 1 (Finsupp.single (cubeEdge 0 0) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      (fun t z => GenLoop.boundary p _ (leftRectangle_outer_boundary (t * squareHalf) z))
  have hro : SingularPrism.prism (rightSquareSweep p) 1 (Finsupp.single (cubeEdge 0 1) 1) = 0 :=
    SingularPrism.prism_one_single_eq_zero_of_constant _ _ 1 x
      (fun t z => GenLoop.boundary p _ (rightRectangle_outer_boundary (t * squareHalf) z))
  simp [squareFundamentalChain_boundary, map_sub, map_add,
    hlh 0 (Or.inl rfl), hlh 1 (Or.inr rfl), hrh 0 (Or.inl rfl), hrh 1 (Or.inr rfl), hlo, hro]
  rw [squareSweep_common_prism]
  abel

theorem squareSweep_left_start (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle 0)) 2 squareFundamentalChain = 0 := by
  have he : p.val.comp (leftRectangle 0) = ContinuousMap.const _ x := by
    apply ContinuousMap.ext
    intro z
    exact GenLoop.boundary p _ (leftRectangle_zero_boundary z)
  rw [he, squareFundamentalChain, map_sub, map_single, map_single]
  exact sub_self _

/-- Splitting the parameter square into two rectangles changes its pushed
fundamental chain by an explicit singular boundary. -/
theorem squareCycle_rectangle_sum_difference_bounds (p : GenLoop (Fin 2) X x) :
    map (p.val.comp (leftRectangle squareHalf)) 2 squareFundamentalChain +
      map (p.val.comp (rightRectangle squareHalf)) 2 squareFundamentalChain - squareCycle p ∈
        LinearMap.range (boundary 2) := by
  refine ⟨SingularPrism.prism (leftSquareSweep p) 2 squareFundamentalChain +
    SingularPrism.prism (rightSquareSweep p) 2 squareFundamentalChain, ?_⟩
  have hl := SingularPrism.prism_identity_succ (leftSquareSweep p) 1 squareFundamentalChain
  have hr := SingularPrism.prism_identity_succ (rightSquareSweep p) 1 squareFundamentalChain
  rw [squareSweep_left_start, sub_zero] at hl
  conv_rhs at hr => rw [rightRectangle_zero, ContinuousMap.comp_id]
  have hz := squareSweep_boundary_prisms_cancel p
  rw [map_add]
  change _ = _ - map p.val 2 squareFundamentalChain
  linear_combination (norm := abel) hl + hr - hz

end

section
open CategoryTheory
open scoped Topology
variable {X : Type} [TopologicalSpace X] {x : X}
theorem squareCycle_transAt_difference_bounds (p q : GenLoop (Fin 2) X x) :
    squareCycle p + squareCycle q - squareCycle (GenLoop.transAt 0 p q) ∈
      LinearMap.range (boundary 2) := by
  have he := squareCycle_rectangle_sum_difference_bounds (GenLoop.transAt 0 p q)
  rwa [transAt_leftRectangle, transAt_rightRectangle] at he

theorem squareCycleClass_transAt (p q : GenLoop (Fin 2) X x) :
    singularCycleClass 1 (squareCycle (GenLoop.transAt 0 p q)) (squareCycle_boundary _) =
      singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) +
        singularCycleClass 1 (squareCycle q) (squareCycle_boundary q) := by
  rw [← singularCycleClass_add]
  apply Eq.symm
  exact (singularCycleClass_eq_iff 1 _ _ _ _).mpr (squareCycle_transAt_difference_bounds p q)

theorem pi2CycleClass_mul (x : X) (a b : HomotopyGroup (Fin 2) X x) :
    pi2CycleClass x (a * b) = pi2CycleClass x a + pi2CycleClass x b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      calc
        _ = pi2CycleClass x (Quotient.mk _ (GenLoop.transAt 0 q p)) :=
          congrArg (pi2CycleClass x) (HomotopyGroup.mul_spec (i := (0 : Fin 2)) (p := p) (q := q))
        _ = _ := by
          rw [pi2CycleClass_mk, pi2CycleClass_mk, pi2CycleClass_mk, squareCycleClass_transAt, add_comm]



/-- Vanishing of the genuine Hurewicz image is exactly the existence of an
integral singular filling of the square's fundamental cycle. -/
theorem singularHurewicz2_mk_eq_zero_iff p :
    singularHurewicz2 x (Quotient.mk _ p) = 0 ↔
      ∃ b, boundary 2 b = squareCycle p := by
  have hi := (ModuleCat.mono_iff_injective (homologyMathlibIso (TopCat.of X) 2).hom).mp
    (inferInstance : Mono (homologyMathlibIso (TopCat.of X) 2).hom)
  have he : singularHurewicz2 x (Quotient.mk _ p) = 0 ↔
      singularCycleClass 1 (squareCycle p) (squareCycle_boundary p) = 0 := by
    constructor
    · intro h
      apply hi
      rw [map_zero]
      exact h
    · intro h
      change (homologyMathlibIso (TopCat.of X) 2).hom
        (singularCycleClass 1 (squareCycle p) (squareCycle_boundary p)) = 0
      rw [h, map_zero]
  rw [he]
  constructor
  · intro h
    have hc := (singularCycleClass_eq_iff 1 (squareCycle p) 0 (squareCycle_boundary p) (map_zero _)).mp
      (h.trans (singularCycleClass_zero 1).symm)
    simpa using hc
  · intro h
    have hc := (singularCycleClass_eq_iff 1 (squareCycle p) 0 (squareCycle_boundary p) (map_zero _)).mpr
      (by simpa using h)
    exact hc.trans (singularCycleClass_zero 1)
end

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem basedTriangle_eq_of_zero_coordinate tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x)
    z i (hi : z.val i = 0) : tau z = x := by
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  have he := congrArg (fun f => f w) (h i)
  change tau (stdSimplex.map (SimplexCategory.δ i) w) = x at he
  rwa [hw] at he

/-- A triangle with all three faces at the basepoint is an actual based
square, by collapsing the upper triangle of the square onto an edge. -/
def basedTriangleSquare tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) : GenLoop (Fin 2) X x :=
  ⟨tau.comp squareToTriangle, by
    intro z hz
    obtain ⟨i, hi⟩ := squareToTriangle_boundary z hz
    exact basedTriangle_eq_of_zero_coordinate tau h _ i hi⟩

def basedTriangleCycle (tau : Simplex X 2) (x : X) : Chain X 2 :=
  Finsupp.single tau 1 - Finsupp.single (ContinuousMap.const (Domain 2) x) 1

theorem basedTriangleCycle_boundary tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) :
    boundary 1 (basedTriangleCycle tau x) = 0 := by
  rw [basedTriangleCycle, map_sub, boundary_two_single, boundary_constant_two, h 0, h 1, h 2]
  abel

/-- Exact chain identity; no subdivision or comparison hypothesis is used. -/
theorem squareCycle_basedTriangleSquare tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) :
    squareCycle (basedTriangleSquare tau h) = basedTriangleCycle tau x := by
  have he1 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle1 = tau := by
    apply ContinuousMap.ext
    intro z
    change tau (squareToTriangle (cubeTriangle1 z)) = tau z
    rw [squareToTriangle_triangle1]
  have he0 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle0 =
      ContinuousMap.const (Domain 2) x := by
    apply ContinuousMap.ext
    intro z
    exact basedTriangle_eq_of_zero_coordinate tau h _ 1 (squareToTriangle_triangle0_zero z)
  rw [squareCycle, squareFundamentalChain, map_sub, map_single, map_single, he1, he0]
  rfl

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular
variable {X : Type} [TopologicalSpace X] {x : X}

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular

section
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
def normalizedTriangleChain (x : X) : Chain X 2 →ₗ[ℤ] Chain X 2 :=
  simplexFamilyMap 2 (normalizedTriangle x)

theorem normalizedTriangleChain_single (x : X) (tau : Simplex X 2) (r : ℤ) :
    normalizedTriangleChain x (Finsupp.single tau r) = Finsupp.single (normalizedTriangle x tau) r :=
  simplexFamilyMap_single 2 (normalizedTriangle x) tau r

theorem normalizedTriangleChain_difference_bounds (x : X) (c : Chain X 2) (hc : boundary 1 c = 0) :
    normalizedTriangleChain x c - c ∈ LinearMap.range (boundary 2) :=
  coherentPrism_cycle_difference_bounds 1 (fun _ => ContinuousMap.const (Domain 1) x)
    (normalizedTriangle x) (normalizedEdgeHomotopy x) (normalizedTriangleHomotopy x)
    (normalizedTriangleHomotopy_face x) c hc

theorem normalizedTriangleChain_cycle (x : X) (c : Chain X 2) (hc : boundary 1 c = 0) :
    boundary 1 (normalizedTriangleChain x c) = 0 :=
  coherentPrism_preserves_cycles 1 (fun _ => ContinuousMap.const (Domain 1) x)
    (normalizedTriangle x) (normalizedEdgeHomotopy x) (normalizedTriangleHomotopy x)
    (normalizedTriangleHomotopy_face x) c hc

def normalizedCycleMap (x : X) : Chain X 2 →ₗ[ℤ] LinearMap.ker (boundary (X := X) 1) :=
  Finsupp.linearCombination ℤ (fun tau =>
    ⟨basedTriangleCycle (normalizedTriangle x tau) x,
      basedTriangleCycle_boundary _ (normalizedTriangle_face x tau)⟩)

theorem normalizedCycleMap_single (x : X) (tau : Simplex X 2) (r : ℤ) :
    (normalizedCycleMap x (Finsupp.single tau r)).val =
      r • basedTriangleCycle (normalizedTriangle x tau) x := by
  rw [normalizedCycleMap, Finsupp.linearCombination_single]
  rfl

def constantTriangleFromEdge (x : X) : Chain X 1 →ₗ[ℤ] Chain X 2 :=
  Finsupp.linearCombination ℤ (fun _ => Finsupp.single (ContinuousMap.const (Domain 2) x) 1)

theorem constantTriangleFromEdge_single (x : X) (tau : Simplex X 1) (r : ℤ) :
    constantTriangleFromEdge x (Finsupp.single tau r) = Finsupp.single (ContinuousMap.const (Domain 2) x) r := by
  simp [constantTriangleFromEdge, Finsupp.smul_single]

theorem boundary_normalizedTriangle_single (x : X) (tau : Simplex X 2) (r : ℤ) :
    boundary 1 (Finsupp.single (normalizedTriangle x tau) r) =
      Finsupp.single (ContinuousMap.const (Domain 1) x) r := by simp [boundary_two_single, normalizedTriangle_face]

/-- For a cycle, the constant-triangle correction has zero total coefficient.
The resulting chain is a linear combination of based triangle cycles. -/
theorem normalizedCycleMap_val (x : X) (c : Chain X 2) (hc : boundary 1 c = 0) :
    (normalizedCycleMap x c).val = normalizedTriangleChain x c := by
  have he : (LinearMap.ker (boundary (X := X) 1)).subtype.comp (normalizedCycleMap x) =
      normalizedTriangleChain x - (constantTriangleFromEdge x).comp
        ((boundary 1).comp (normalizedTriangleChain x)) := by
    apply Finsupp.lhom_ext
    intro tau r
    change (normalizedCycleMap x (Finsupp.single tau r)).val =
      normalizedTriangleChain x (Finsupp.single tau r) -
        constantTriangleFromEdge x (boundary 1 (normalizedTriangleChain x (Finsupp.single tau r)))
    rw [normalizedCycleMap_single, normalizedTriangleChain_single, boundary_normalizedTriangle_single,
      constantTriangleFromEdge_single]
    simp [basedTriangleCycle, smul_sub, Finsupp.smul_single]
  have hp := DFunLike.congr_fun he c
  change (normalizedCycleMap x c).val = normalizedTriangleChain x c -
    constantTriangleFromEdge x (boundary 1 (normalizedTriangleChain x c)) at hp
  rwa [normalizedTriangleChain_cycle x c hc, map_zero, sub_zero] at hp

theorem normalizedCycleMap_class {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (c : Chain X 2) (hc : boundary 1 c = 0) :
    singularCycleClass 1 (normalizedCycleMap x c).val (normalizedCycleMap x c).property =
      singularCycleClass 1 c hc := by grind [normalizedCycleMap_val, singularCycleClass_eq_iff, normalizedTriangleChain_difference_bounds]
end

section
variable {X : Type} [TopologicalSpace X]
def pi2CycleClassAddHom x :
    Additive (HomotopyGroup (Fin 2) X x) →+ (complex X).homology 2 := {
    toFun := fun a => pi2CycleClass x a.toMul
    map_zero' := pi2CycleClass_one x
    map_add' := fun a b => pi2CycleClass_mul x a.toMul b.toMul }

def pi2CycleClassLinear x :
    Additive (HomotopyGroup (Fin 2) X x) →ₗ[ℤ] (complex X).homology 2 where
  toFun := pi2CycleClassAddHom x
  map_add' := (pi2CycleClassAddHom x).map_add
  map_smul' r a := by
    exact (map_zsmul (pi2CycleClassAddHom x) r a).trans
      (int_smul_eq_zsmul (inferInstance : Module ℤ ((complex X).homology 2)) r _).symm

variable [SimplyConnectedSpace X]

/-- A finite integral chain is sent to the sum of actual based squares
representing its normalized triangles. -/
def normalizedPi2Chain x :
    Chain X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  Finsupp.linearCombination ℤ (fun tau => Additive.ofMul
    (Quotient.mk _ (basedTriangleSquare (normalizedTriangle x tau) (normalizedTriangle_face x tau))))

theorem normalizedPi2Chain_class_linear (x : X) :
    (pi2CycleClassLinear x).comp (normalizedPi2Chain x) =
      (singularCycleClassLinear 1).comp (normalizedCycleMap x) := by
  apply Finsupp.lhom_ext
  intro tau r
  simp only [LinearMap.comp_apply, normalizedPi2Chain, normalizedCycleMap,
    Finsupp.linearCombination_single]
  rw [(pi2CycleClassLinear x).map_smul, (singularCycleClassLinear 1).map_smul]
  apply congrArg (fun b =>
    (inferInstance : Module ℤ ((complex X).homology 2)).smul r b)
  change pi2CycleClass x
    (Quotient.mk _ (basedTriangleSquare (normalizedTriangle x tau) (normalizedTriangle_face x tau))) =
      singularCycleClass 1 (basedTriangleCycle (normalizedTriangle x tau) x)
        (basedTriangleCycle_boundary _ (normalizedTriangle_face x tau))
  simp only [pi2CycleClass_mk, squareCycle_basedTriangleSquare]

theorem normalizedPi2Chain_class (x : X) (c : Chain X 2) (hc : boundary 1 c = 0) :
    pi2CycleClass x (normalizedPi2Chain x c).toMul = singularCycleClass 1 c hc := by
  have he := DFunLike.congr_fun (normalizedPi2Chain_class_linear x) c
  exact he.trans (normalizedCycleMap_class x c hc)

theorem pi2CycleClass_surjective (x : X) : Function.Surjective (pi2CycleClass x) := by
  intro q
  obtain ⟨c, hc, hq⟩ := singularCycleClass_representative 1 q
  exact ⟨(normalizedPi2Chain x c).toMul, (normalizedPi2Chain_class x c hc).trans hq⟩

/-- Surjectivity of the genuine degree-two Hurewicz homomorphism, with the
actual Mathlib integral singular homology as codomain. -/
theorem singularHurewicz2_surjective (x : X) : Function.Surjective (singularHurewicz2 x) := by
  intro q
  obtain ⟨h, hh⟩ := (ModuleCat.epi_iff_surjective (homologyMathlibIso (TopCat.of X) 2).hom).mp
    inferInstance q
  obtain ⟨a, ha⟩ := pi2CycleClass_surjective x h
  aesop
end

section
open AlgebraicTopology
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]

theorem singularH2_map_eq_zero_of_killsPi2 (x : X) (f : C(X, Y)) (hf : Whitehead.KillsPi2 f) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := singularHurewicz2_surjective x q
  exact singularHurewicz2_pushdown_zero_of_killsPi2 f hf x a
end

section
variable {X : Type u} [TopologicalSpace X] {x : X}
theorem simplex_face_eq_faceMap {n : ℕ} (i : Fin (n + 2)) (z : Domain n) :
    stdSimplex.map (SimplexCategory.δ i) z = faceMap i z := by
  apply Subtype.ext
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [simplex_face_coordinate_zero, faceMap_coe_same]
  · simp [simplex_face_coordinate_succAbove, faceMap_coe_succAbove]

theorem stickSimplex_two_coordinates z :
    (stickSimplex 2 z).val =
      ![1 - (z 0 : ℝ), (z 0 : ℝ) * (1 - (z 1 : ℝ)), (z 0 : ℝ) * (z 1 : ℝ)] := by
  funext i
  fin_cases i
  · exact stickSimplex_succ_zero 1 z
  · rfl
  · change (z 0 : ℝ) * ((z 1 : ℝ) * (stdSimplex.vertex (0 : Fin 1) : Domain 0).val 0) = _
    simp

/-- The triangulation and stick-coordinate parametrizations have exactly the
same boundary, so their comparison requires no orientation convention. -/
theorem squareToTriangle_eq_stickSimplex_on_boundary z
    (hz : z ∈ Cube.boundary (Fin 2)) : squareToTriangle z = stickSimplex 2 z := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i <;> rcases hi with hi | hi
  all_goals
    dsimp at hi
    apply Subtype.ext
    rw [stickSimplex_two_coordinates]
    funext j
    fin_cases j
    all_goals
      simp [squareToTriangle, hi, (z 0).property.1, (z 0).property.2,
        (z 1).property.1, (z 1).property.2,
        sub_nonneg.mpr (z 1).property.2, sub_nonpos.mpr (z 0).property.2]

def basedTriangleStickSquare tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) :
    GenLoop (Fin 2) X x :=
  ⟨tau.comp (stickSimplex 2), by
    intro z hz
    obtain ⟨i, hi⟩ := stickSimplex_mem_bdry 2 z hz
    exact basedTriangle_eq_of_zero_coordinate tau h _ i hi⟩

theorem basedTriangleSquare_homotopic_stick tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) :
    GenLoop.Homotopic (basedTriangleSquare tau h) (basedTriangleStickSquare tau h) :=
  ⟨(simplexLinearHomotopyRel squareToTriangle (stickSimplex 2) (Cube.boundary (Fin 2))
    squareToTriangle_eq_stickSimplex_on_boundary).compContinuousMap tau⟩

theorem basedTriangleStickSquare_pi2_eq tau
    (h : ∀ i, face i tau = ContinuousMap.const (Domain 1) x) :
    (Quotient.mk _ (basedTriangleStickSquare tau h) : HomotopyGroup (Fin 2) X x) =
      Quotient.mk _ (basedTriangleSquare tau h) :=
  (Quotient.sound (basedTriangleSquare_homotopic_stick tau h)).symm
end

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}
theorem singular_horn_filler_exists (i : Fin (n + 2))
    (g : ∀ j, j ≠ i → Simplex X n)
    (hg : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i)
      (z w : Domain n),
      stdSimplex.map (SimplexCategory.δ j) z = stdSimplex.map (SimplexCategory.δ k) w →
      g j hj z = g k hk w) :
    ∃ tau, ∀ (j : Fin (n + 2)) (hj : j ≠ i), face j tau = g j hj := by
  let faces :=
    fun k => g (i.succAbove k) (Fin.succAbove_ne i k)
  have hfaces : SimplexHornFaceCompatible i faces := by
    intro j k z w h
    apply hg (i.succAbove j) (i.succAbove k)
    simpa [simplex_face_eq_faceMap] using h
  let tau := simplexHornFiller i faces hfaces
  refine ⟨tau, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  apply ContinuousMap.ext
  intro z
  change tau (stdSimplex.map (SimplexCategory.δ (i.succAbove k)) z) = faces k z
  rw [simplex_face_eq_faceMap]
  exact simplexHornFiller_face i faces hfaces k z
end

section
variable {X : Type u} [TopologicalSpace X] {n : ℕ}
def singularDegeneracy (i : Fin (n + 1)) (tau : Simplex X n) :
    Simplex X (n + 1) := (simplices X).σ i tau


@[simp] theorem singular_degeneracy_const (i : Fin (n + 1)) (x : X) :
    singularDegeneracy i (ContinuousMap.const (Domain n) x) =
      ContinuousMap.const (Domain (n + 1)) x := rfl

@[simp] theorem singular_face_degeneracy_self (i : Fin (n + 1)) (tau : Simplex X n) :
    face i.castSucc (singularDegeneracy i tau) = tau :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_self (i := i)) tau

@[simp] theorem singular_face_degeneracy_succ (i : Fin (n + 1)) (tau : Simplex X n) :
    face i.succ (singularDegeneracy i tau) = tau :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_succ (i := i)) tau

theorem singular_face_degeneracy_le (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i ≤ j.castSucc) (tau : Simplex X (n + 1)) :
    face i.castSucc (singularDegeneracy j.succ tau) =
      singularDegeneracy j (face i tau) :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_of_le h) tau

theorem singular_face_degeneracy_gt (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : j.castSucc < i) (tau : Simplex X (n + 1)) :
    face i.succ (singularDegeneracy j.castSucc tau) =
      singularDegeneracy j (face i tau) :=
  CategoryTheory.ConcreteCategory.congr_hom ((simplices X).δ_comp_σ_of_gt h) tau

/-- Algebraic face compatibility suffices for a genuine topological horn filler. -/
theorem singular_horn_filler_of_face_compatible {Y : Type} [TopologicalSpace Y]
    i (g : ∀ j, j ≠ i → Simplex Y (n + 1))
    (hg : ∀ (j : Fin (n + 3)) (k : Fin (n + 2))
      (hj : j ≠ i) (hk : j.succAbove k ≠ i),
      face k (g j hj) = face (k.predAbove j) (g (j.succAbove k) hk)) :
    ∃ tau, ∀ (j : Fin (n + 3)) (hj : j ≠ i),
      face j tau = g j hj := by
  apply singular_horn_filler_exists i g
  intro j k hj hk z w h
  by_cases hjk : j = k
  · subst k
    have hzw := simplex_face_injective j h
    subst w
    rfl
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
  have hz : z.val a = 0 := by
    rw [← simplex_face_coordinate_succAbove j z a, ha, h]
    exact simplex_face_coordinate_zero k w
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face z a hz
  have hw : w = stdSimplex.map (SimplexCategory.δ (a.predAbove j)) q := by
    apply simplex_face_injective k
    rw [← h, ← hq]
    simpa only [ha] using simplex_double_face_swap j a q
  have hka : j.succAbove a ≠ i := by simpa only [ha] using hk
  have he := congrArg (fun t => t q) (hg j a hj hka)
  simpa only [face_apply, ha, hq, hw] using he
end

section
variable {X : Type} [TopologicalSpace X]
theorem singular_four_horn_missing_one T0 T2 T3 T4
    (h02 : face 1 T0 = face 0 T2)
    (h03 : face 2 T0 = face 0 T3)
    (h04 : face 3 T0 = face 0 T4)
    (h23 : face 2 T2 = face 2 T3)
    (h24 : face 3 T2 = face 2 T4)
    (h34 : face 3 T3 = face 3 T4) :
    ∃ W : Simplex X 3,
      face 0 W = face 0 T0 ∧ face 1 W = face 1 T2 ∧
      face 2 W = face 1 T3 ∧ face 3 W = face 1 T4 := by
  let g := ![T0, T0, T2, T3, T4]
  have hg : ∀ (j : Fin 5) (k : Fin 4) (hj : j ≠ 1) (hk : j.succAbove k ≠ 1),
      face k (g j) = face (k.predAbove j) (g (j.succAbove k)) := by
    intro j k hj hk
    fin_cases j <;> fin_cases k <;>
      simp_all [g, Fin.succAbove, Fin.predAbove] <;> rfl
  obtain ⟨S, hS⟩ := singular_horn_filler_of_face_compatible 1
    (fun j _ => g j) hg
  refine ⟨face 1 S, ?_, ?_, ?_, ?_⟩
  · have h := singular_double_face_swap S 1 0
    simpa [g, show (1 : Fin 5).succAbove 0 = 0 from rfl,
      show (0 : Fin 4).predAbove 1 = 0 from rfl, hS 0 (by decide)] using h
  · have h := singular_double_face_swap S 1 1
    simpa [g, show (1 : Fin 5).succAbove 1 = 2 from rfl,
      show (1 : Fin 4).predAbove 1 = 1 from rfl, hS 2 (by decide)] using h
  · have h := singular_double_face_swap S 1 2
    simpa [g, show (1 : Fin 5).succAbove 2 = 3 from rfl,
      show (2 : Fin 4).predAbove 1 = 1 from rfl, hS 3 (by decide)] using h
  · have h := singular_double_face_swap S 1 3
    simpa [g, show (1 : Fin 5).succAbove 3 = 4 from rfl,
      show (3 : Fin 4).predAbove 1 = 1 from rfl, hS 4 (by decide)] using h
end

section
variable {X : Type u} [TopologicalSpace X] {x : X}
theorem stickSimplex_mem_codimTwo_of_mem_cubeCodimTwo {d} t
    (ht : t ∈ cubeCodimTwo d) : stickSimplex d t ∈ simplexCodimTwo d := by
  obtain ⟨i, j, hij, hi, hj⟩ := ht
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      let v := Fin.removeNth i t
      have hv : v ∈ Cube.boundary (Fin m) := by
        refine ⟨k, ?_⟩
        change t (i.succAbove k) = 0 ∨ t (i.succAbove k) = 1
        rw [hk]
        exact hj
      have hrep :=
        (Fin.insertNth_self_removeNth i t).symm
      rw [hrep]
      exact stickSimplex_cubeFace_mem_codimTwo i (t i) hi v hv

def tetrahedronStickShell tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) : CubicalShell 2 X x where
  map := tau.comp (stickSimplex 3)
  codimTwo z hz := by
    obtain ⟨i, j, hij, hi, hj⟩ := stickSimplex_mem_codimTwo_of_mem_cubeCodimTwo z hz
    exact basedTetrahedron_eq_of_two_zero_coordinates tau hedge _ i j hij hi hj

theorem tetrahedronStickShell_upperFaceLoop (tau : Simplex X 3)
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) (i : Fin 3) :
    (tetrahedronStickShell tau hedge).upperFaceLoop i =
      basedTriangleStickSquare (face i.castSucc tau) (hedge i.castSucc) := by
  apply GenLoop.ext
  intro z
  change tau (stickSimplex 3 (cubeFace i 1 z)) =
    tau (stdSimplex.map (SimplexCategory.δ i.castSucc) (stickSimplex 2 z))
  rw [stickSimplex_cubeFace_one, simplex_face_eq_faceMap]

theorem tetrahedronStickShell_lowerLastFaceLoop (tau : Simplex X 3)
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    (tetrahedronStickShell tau hedge).lowerFaceLoop 2 =
      basedTriangleStickSquare (face 3 tau) (hedge 3) := by
  apply GenLoop.ext
  intro z
  change tau (stickSimplex 3 (cubeFace (Fin.last 2) 0 z)) =
    tau (stdSimplex.map (SimplexCategory.δ 3) (stickSimplex 2 z))
  rw [stickSimplex_cubeFace_last_zero, simplex_face_eq_faceMap]
  rfl

theorem tetrahedronStickShell_lower_constant tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    i (hi : i ≠ Fin.last 2) :
    (tetrahedronStickShell tau hedge).IsConstantFace i 0 := by
  intro t ht
  have hrep : t = cubeFace i 0 (Fin.removeNth i t) := by
    rw [← ht]
    exact (Fin.insertNth_self_removeNth i t).symm
  rw [hrep]
  obtain ⟨j, k, hjk, hj, hk⟩ :=
    stickSimplex_cubeFace_zero_mem_codimTwo i hi (Fin.removeNth i t)
  exact basedTetrahedron_eq_of_two_zero_coordinates tau hedge _ j k hjk hj hk

theorem tetrahedronStickShell_upper_constant (tau : Simplex X 3)
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (i : Fin 3) (hi : face i.castSucc tau = ContinuousMap.const (Domain 2) x) :
    (tetrahedronStickShell tau hedge).IsConstantFace i 1 := by
  intro t ht
  have hrep : t = cubeFace i 1 (Fin.removeNth i t) := by
    rw [← ht]
    exact (Fin.insertNth_self_removeNth i t).symm
  rw [hrep]
  change tau (stickSimplex 3 (cubeFace i 1 (Fin.removeNth i t))) = x
  rw [stickSimplex_cubeFace_one, ← simplex_face_eq_faceMap]
  exact congrArg (fun f => f (stickSimplex 2 (Fin.removeNth i t))) hi

def tetrahedronFacePi2Class tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (i : Fin 4) : Additive (HomotopyGroup (Fin 2) X x) :=
  Additive.ofMul (Quotient.mk _ (basedTriangleSquare (face i tau) (hedge i)))

theorem tetrahedronStickShell_upperFaceClass tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) i :
    (tetrahedronStickShell tau hedge).upperFaceClass i =
      tetrahedronFacePi2Class tau hedge i.castSucc := by
  unfold CubicalShell.upperFaceClass tetrahedronFacePi2Class
  rw [tetrahedronStickShell_upperFaceLoop, basedTriangleStickSquare_pi2_eq]

theorem tetrahedronStickShell_lowerLastFaceClass tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    (tetrahedronStickShell tau hedge).lowerFaceClass 2 =
      tetrahedronFacePi2Class tau hedge 3 := by
  unfold CubicalShell.lowerFaceClass tetrahedronFacePi2Class
  rw [tetrahedronStickShell_lowerLastFaceLoop, basedTriangleStickSquare_pi2_eq]

/-- The genuine pi2 multiplication relation for a tetrahedron whose first
face is constant. This is the final-index simplicial multiplication case. -/
theorem tetrahedronStickShell_face_relation tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (hzero : face 0 tau = ContinuousMap.const (Domain 2) x) :
    tetrahedronFacePi2Class tau hedge 1 + tetrahedronFacePi2Class tau hedge 3 =
      tetrahedronFacePi2Class tau hedge 2 := by
  let S := tetrahedronStickShell tau hedge
  have hleading : S.LeadingFacesConstant := by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact ⟨tetrahedronStickShell_lower_constant tau hedge 0 (by decide),
      tetrahedronStickShell_upper_constant tau hedge 0 hzero⟩
  have h := S.lastTwoFaceClass_relation hleading
  change S.upperFaceClass 1 + S.lowerFaceClass 2 = S.upperFaceClass 2 + S.lowerFaceClass 1 at h
  have hlower :=
    S.lowerFaceClass_eq_zero 1 (tetrahedronStickShell_lower_constant tau hedge 1 (by decide))
  rw [hlower, add_zero] at h
  simpa only [S, tetrahedronStickShell_upperFaceClass,
    tetrahedronStickShell_lowerLastFaceClass,
    show (1 : Fin 3).castSucc = (1 : Fin 4) by decide,
    show (2 : Fin 3).castSucc = (2 : Fin 4) by decide] using h
end

section
variable {X : Type} [TopologicalSpace X] {x : X}
structure PointedSingularTriangle (X : Type) [TopologicalSpace X] (x : X) where
  map : Simplex X 2
  based : ∀ i : Fin 3, face i map = ContinuousMap.const (Domain 1) x

namespace PointedSingularTriangle

def pi2 (a : PointedSingularTriangle X x) :
    Additive (HomotopyGroup (Fin 2) X x) :=
  Additive.ofMul (Quotient.mk _ (basedTriangleSquare a.map a.based))

def constant x : PointedSingularTriangle X x :=
  ⟨ContinuousMap.const (Domain 2) x, fun _ => rfl⟩


theorem pi2_congr (a b : PointedSingularTriangle X x) (h : a.map = b.map) :
    a.pi2 = b.pi2 := by
  cases a
  simp_all

theorem degeneracy_zero_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 0 a.map) =
      ![a.map, a.map, (constant x).map, (constant x).map] i := by
  fin_cases i
  · exact singular_face_degeneracy_self 0 a.map
  · exact singular_face_degeneracy_succ 0 a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 1 0 (by decide) a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 2 0 (by decide) a.map

theorem degeneracy_one_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 1 a.map) =
      ![(constant x).map, a.map, a.map, (constant x).map] i := by
  fin_cases i
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 0 0 (by decide) a.map
  · exact singular_face_degeneracy_self 1 a.map
  · exact singular_face_degeneracy_succ 1 a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_gt 2 1 (by decide) a.map

theorem degeneracy_two_faces (a : PointedSingularTriangle X x) i :
    face i (singularDegeneracy 2 a.map) =
      ![(constant x).map, (constant x).map, a.map, a.map] i := by
  fin_cases i
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 0 1 (by decide) a.map
  · simpa [a.based, singular_degeneracy_const, constant, Fin.succ, Fin.castSucc, Fin.castAdd] using
      singular_face_degeneracy_le 1 1 (by decide) a.map
  · exact singular_face_degeneracy_self 2 a.map
  · exact singular_face_degeneracy_succ 2 a.map

theorem tetrahedron_face_pi2 tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    i (a : PointedSingularTriangle X x) (ha : face i tau = a.map) :
    tetrahedronFacePi2Class tau hedge i = a.pi2 := by
  change (PointedSingularTriangle.mk (face i tau) (hedge i)).pi2 = a.pi2
  simp_all

/-- Multiplication obtained from the cubical shell when the first face is constant. -/
theorem first_face_constant_relation (a b c : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i,
      face i tau = ![(constant x).map, a.map, b.map, c.map] i) :
    a.pi2 + c.pi2 = b.pi2 := by
  have hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x := by
    intro i j
    rw [hfaces]
    fin_cases i <;> first | exact a.based j | exact b.based j | exact c.based j | rfl
  have h := tetrahedronStickShell_face_relation tau hedge (hfaces 0)
  rw [tetrahedron_face_pi2 tau hedge 1 a (hfaces 1),
    tetrahedron_face_pi2 tau hedge 3 c (hfaces 3),
    tetrahedron_face_pi2 tau hedge 2 b (hfaces 2)] at h
  exact h

end PointedSingularTriangle
theorem pointed_triangle_horn_exists i
    (a : Fin 4 → PointedSingularTriangle X x) :
    ∃ tau,
      (∀ (j : Fin 4) (_hj : j ≠ i), face j tau = (a j).map) ∧
      (∀ (j : Fin 4) (k : Fin 3),
        face k (face j tau) = ContinuousMap.const (Domain 1) x) := by
  obtain ⟨tau, htau⟩ := singular_horn_filler_of_face_compatible i
    (fun j _ => (a j).map) (by
      intro j k hj hk
      rw [(a j).based, (a (j.succAbove k)).based])
  refine ⟨tau, htau, ?_⟩
  intro j k
  by_cases hj : j = i
  · subst j
    rw [singular_double_face_swap tau i k,
      htau (i.succAbove k) (Fin.succAbove_ne i k), (a (i.succAbove k)).based]
  · rw [htau j hj, (a j).based]

end

section
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] {x : X}

/-- The only identifications made by stick coordinates occur on the boundary,
where a based cubical map is constant. -/
theorem genLoop_constant_on_stick_fiber (d : ℕ) (p : GenLoop (Fin d) X x)
    (t u : Fin d → I) (h : stickSimplex d t = stickSimplex d u) : p t = p u := by
  have hbd : t ∈ Cube.boundary (Fin d) ↔ u ∈ Cube.boundary (Fin d) := by
    rw [← stickSimplex_mem_bdry_iff, ← stickSimplex_mem_bdry_iff, h]
  by_cases ht : t ∈ Cube.boundary (Fin d)
  · simp_all [GenLoop.boundary, hbd.mp]
  · grind [stickSimplex_injective_of_not_mem_boundary, hbd.mpr]

/-- Every actual based square factors continuously through the stick-coordinate
triangle, exactly rather than merely up to free homotopy. -/
theorem pointed_triangle_stick_represents_square p :
    ∃ a : PointedSingularTriangle X x, basedTriangleStickSquare a.map a.based = p := by
  let f := fun z => p (stickSimplex_surjective 2 z).choose
  have hf (t : Fin 2 → I) : f (stickSimplex 2 t) = p t :=
    genLoop_constant_on_stick_fiber 2 p _ t
      (stickSimplex_surjective 2 (stickSimplex 2 t)).choose_spec
  have hc := ((fun d => Topology.IsQuotientMap.of_surjective_continuous (stickSimplex_surjective d)
                (stickSimplex d).continuous) 2).continuous_iff.mpr (by
    have he : f ∘ stickSimplex 2 = p := funext hf
    rw [he]
    exact p.val.continuous)
  let tau : Simplex X 2 := ⟨f, hc⟩
  have hbased : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x := by
    intro i
    apply ContinuousMap.ext
    intro z
    apply GenLoop.boundary p
    apply (stickSimplex_mem_bdry_iff 2 _).mp
    rw [(stickSimplex_surjective 2 (stdSimplex.map (SimplexCategory.δ i) z)).choose_spec]
    exact ⟨i, simplex_face_coordinate_zero i z⟩
  refine ⟨⟨tau, hbased⟩, ?_⟩
  apply GenLoop.ext
  exact hf

theorem pointed_triangle_represents_pi2 p :
    ∃ a : PointedSingularTriangle X x,
      a.pi2 = Additive.ofMul (Quotient.mk _ p) := by
  obtain ⟨a, ha⟩ := pointed_triangle_stick_represents_square p
  refine ⟨a, ?_⟩
  have h := basedTriangleStickSquare_pi2_eq a.map a.based
  aesop

theorem pointed_triangle_pi2_surjective :
    Function.Surjective (PointedSingularTriangle.pi2 (X := X) (x := x)) := by
  intro q
  obtain ⟨p, hp⟩ := Quotient.exists_rep q.toMul
  obtain ⟨a, ha⟩ := pointed_triangle_represents_pi2 p
  aesop
end

end FiniteChains.TopologicalSingular

