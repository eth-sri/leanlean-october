module

public import RequestProject.Bundle20
public import RequestProject.Bundle16
public import RequestProject.Bundle08
public import RequestProject.Bundle11
public import RequestProject.Bundle05
public import RequestProject.Bundle09
public import RequestProject.Bundle12
public import Mathlib.Topology.Path
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Tactic
public import RequestProject.Bundle07
public import RequestProject.Bundle06
public import Mathlib.Topology.Homotopy.Contractible
public import RequestProject.Statement
public import RequestProject.Bundle00
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Equiv
public import RequestProject.Bundle03
public import RequestProject.Bundle13

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u t s v

namespace FiniteChains.PresModel.IdentityChains
section
open Comb Comb.StrictNormalized
variable {α J : Type u} (w : J → List (α × Bool))
def cover : IsPosetCover (id : PresPos w → PresPos w) :=
  ⟨monotone_id, Function.surjective_id,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩⟩

/-- In the identity cover the actual lifted-apex labels are exactly the original labels. -/
def relatorEquiv : J ≃ PresCoverRelator w id where
  toFun j := ⟨(apexOf w j, j), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.2.symm rfl)

abbrev Base := {p : PresPos w // p ∈ coneAdjBaseSet (S := circSet w)}

def baseIso : Base w ≃o CylBase w := coneAdjBaseOrderIso

def baseProjection :
    (StrictOrdEdge (Base w) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (CylBase w) →₀ ℤ) :=
  chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)

theorem baseProjection_injective : Function.Injective (baseProjection w) :=
  Finsupp.mapDomain_injective
    (strictOrderCxMap_onE_injective (baseIso w) (baseIso w).strictMono (baseIso w).injective)


theorem baseProjection_collapse c :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      normalizedStrictChain1 (cylCollapse (aHom w)) (cylCollapse_monotone (aHom w))
        (baseProjection w c) :=
  mapOne_semiconj (baseIso w) (baseIso w).strictMono _ _ _ _ ((fun w p => cylinderCoverCollapse_projection w (coneAdjCoverBaseEnd_isPosetCover id (cover w)) p) w) c

def circleIntoCylinder j : RelatorCircle w j → CylBase w :=
  fun x => cylOuter (aHom w) x.val

theorem circleIntoCylinder_strictMono j : StrictMono (circleIntoCylinder w j) := by tauto

def cylinderBoundary (j : J) : StrictOrdEdge (CylBase w) →₀ ℤ :=
  mapOne (circleIntoCylinder w j) (circleIntoCylinder_strictMono w j).monotone
    (relatorCircleFundamentalChain w j)


theorem baseProjection_relatorBoundary p :
    baseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      cylinderBoundary w p.1.2 := by
  change chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)
    (chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w id (cover w) p)
      (presCoverCircleCylinderInclusion_strictMono w id (cover w) p)) _) = _
  rw [← mapOne_strict (baseIso w) (baseIso w).strictMono,
    ← mapOne_strict _ (presCoverCircleCylinderInclusion_strictMono w id (cover w) p)]
  erw [mapOne_comp (presCoverCircleCylinderInclusion w id (cover w) p)
    (presCoverCircleCylinderInclusion_strictMono w id (cover w) p).monotone
    (baseIso w) (baseIso w).monotone (relatorCircleFundamentalChain w p.1.2)]
  have he : baseIso w ∘ presCoverCircleCylinderInclusion w id (cover w) p =
      circleIntoCylinder w p.1.2 := funext ((fun w p x => by
          apply (Sum.inl_injective : Function.Injective (Sum.inl : CylBase w → PresPos w))
          exact (coneAdjCoverBaseEnd_spec id
            (presCoverCircleCylinderInclusion w id (cover w) p x)).trans
              (presCoverConeCircleOrderIso_symm_projection w id (cover w) p.1.1 p.1.2 p.2 x)) w p)
  simp [he]
  rfl

/-- The actual cylinder retraction, in literal rose-edge coordinates. -/
def roseProjection :
    (StrictOrdEdge (Base w) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Rose α) →₀ ℤ) :=
  (mapOne (cylRetr (aHom w)) (cylRetr_monotone (aHom w))).comp (baseProjection w)

theorem baseProjection_collapse_eq c :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      mapOne (cylIn (aHom w)) (cylIn_monotone (aHom w)) (roseProjection w c) := by
  rw [baseProjection_collapse]
  change mapOne (cylCollapse (aHom w)) _ (baseProjection w c) =
    mapOne (cylIn (aHom w)) _ (mapOne (cylRetr (aHom w)) _ (baseProjection w c))
  rw [mapOne_comp]; rfl

theorem collapsed_eq_zero_of_roseProjection_eq_zero
    c (hc : roseProjection w c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c = 0 := by
  apply baseProjection_injective w
  erw [baseProjection_collapse_eq, hc, map_zero]

theorem roseProjection_collapse c :
    roseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) = roseProjection w c := by
  change mapOne (cylRetr (aHom w)) _ (baseProjection w _) = _
  rw [baseProjection_collapse_eq, mapOne_comp]
  exact mapOne_id _

def roseIntoBase (x : Rose α) : Base w :=
  ⟨ConeAdj.inc (cylIn (aHom w) x), ⟨cylIn (aHom w) x, rfl⟩⟩

theorem roseIntoBase_strictMono : StrictMono (roseIntoBase w) := by tauto


def roseInclusion :
    (StrictOrdEdge (Rose α) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Base w) →₀ ℤ) :=
  chain1 (strictOrderCxMap (roseIntoBase w) (roseIntoBase_strictMono w))

theorem roseProjection_inclusion c :
    roseProjection w (roseInclusion w c) = c := by
  change mapOne (cylRetr (aHom w)) _
    (chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)
      (chain1 (strictOrderCxMap (roseIntoBase w) (roseIntoBase_strictMono w)) c)) = c
  rw [← mapOne_strict (baseIso w) (baseIso w).strictMono,
    ← mapOne_strict (roseIntoBase w) (roseIntoBase_strictMono w), mapOne_comp, mapOne_comp]
  have he : (cylRetr (aHom w) ∘ baseIso w) ∘ roseIntoBase w = id := by
    funext x
    exact congrArg (cylRetr (aHom w)) ((fun w x => (baseIso w).apply_symm_apply (cylIn (aHom w) x)) w x)
  simp_all [mapOne_id]
end

end FiniteChains.PresModel.IdentityChains

namespace FiniteChains.PresModel.PresCocycleCover
section
open Comb
variable {α J G : Type u} [Group G] (w : J → List (α × Bool))
  (gen : α → G) (hrel : ∀ j, wordVal gen (w j) = 1)
abbrev Coc := presCoc w gen hrel
abbrev Space := (Coc w gen hrel).Cover
abbrev projection : Space w gen hrel → PresPos w := OrdCocycle.Cover.point
abbrev covering : IsPosetCover (projection w gen hrel) :=
  (Coc w gen hrel).coverProjection_isPosetCover
abbrev cylinderProjection := coneAdjCoverBaseEnd (projection w gen hrel)
abbrev cylinderCovering := coneAdjCoverBaseEnd_isPosetCover
  (projection w gen hrel) (covering w gen hrel)
abbrev RoseSpace := cylinderCoverRoseSet w (cylinderProjection w gen hrel)
abbrev roseProjection := cylinderCoverRoseEnd w (cylinderProjection w gen hrel)
abbrev roseCovering := cylinderCoverRoseEnd_isPosetCover w
  (cylinderProjection w gen hrel) (cylinderCovering w gen hrel)

/-- An actual lifted relator is exactly an apex sheet together with a relator label. -/
def relatorEquiv : PresCoverRelator w (projection w gen hrel) ≃ G × J where
  toFun p := (p.val.1.sheet, p.val.2)
  invFun p := ⟨(⟨apexOf w p.2, p.1⟩, p.2), rfl⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    cases p with
    | mk p hp => cases p with
      | mk v j => cases v with
        | mk x g => dsimp only at hp; cases hp; rfl
  right_inv _ := rfl

def roseFibreEquiv x :
    {p : RoseSpace w gen hrel // roseProjection w gen hrel p = x} ≃ G :=
  (presCoverRoseFibreEquiv w (projection w gen hrel) x).trans
    ((Coc w gen hrel).coverFibreEquiv (iRose w x))

/-- The sheet of an actual lifted midpoint is the initial sheet of its positive generator. -/
def midpointEquiv : roseCoverMidpoints (roseProjection w gen hrel) ≃ G × α where
  toFun p := (roseFibreEquiv w gen hrel (Rose.mid p.val.2) ⟨p.val.1, p.property⟩, p.val.2)
  invFun p := ⟨(((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).val, p.2),
    ((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).property⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact congrArg Subtype.val ((roseFibreEquiv w gen hrel (Rose.mid p.val.2)).symm_apply_apply
      ⟨p.val.1, p.property⟩)
  right_inv p := by
    refine Prod.ext ?_ rfl
    exact (roseFibreEquiv w gen hrel (Rose.mid p.2)).apply_symm_apply p.1

def generatorEquiv :
    roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel) ≃ G × α :=
  (roseCoverMidpointEdgeEquiv (roseProjection w gen hrel)
    (roseCovering w gen hrel)).symm.trans (midpointEquiv w gen hrel)

theorem generatorEquiv_midpoint p :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel) p) =
        (p.val.1.val.val.sheet, p.val.2) := by
  change midpointEquiv w gen hrel
    ((roseCoverMidpointEdgeEquiv _ _).symm ((roseCoverMidpointEdgeEquiv _ _) p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The genuine lifted cylinder collapse preserves the cocycle sheet. -/
theorem cylinderCollapse_sheet p :
    (cylinderCoverCollapse w (cylinderCovering w gen hrel) p).val.sheet = p.val.sheet := by
  let r := cylinderCoverCollapse w (cylinderCovering w gen hrel) p
  have hle := (cylinderCovering w gen hrel).le_upTransform
    (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)) p
  have he := hle.2
  have hp := coneAdjCoverBaseEnd_spec (projection w gen hrel) p
  have hr := coneAdjCoverBaseEnd_spec (projection w gen hrel) r
  change p.val.sheet * (Coc w gen hrel).val p.val.point r.val.point = r.val.sheet at he
  change ConeAdj.inc (cylinderProjection w gen hrel p) = p.val.point at hp
  change ConeAdj.inc (cylinderProjection w gen hrel r) = r.val.point at hr
  have hr2 : cylinderProjection w gen hrel r =
      cylCollapse (aHom w) (cylinderProjection w gen hrel p) :=
    cylinderCoverCollapse_projection w (cylinderCovering w gen hrel) p
  rw [← hp, ← hr, hr2] at he
  change p.val.sheet * roseVal gen
    (cylRetr (aHom w) (cylinderProjection w gen hrel p))
    (cylRetr (aHom w) (cylCollapse (aHom w) (cylinderProjection w gen hrel p))) =
      r.val.sheet at he
  simpa [cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq, roseVal_self, mul_one] using he.symm

/-- The actual cone trivialisation determines every lifted circle sheet. -/
theorem circleInclusion_sheet p
    x :
    (presCoverCircleInclusion w (projection w gen hrel) (covering w gen hrel) p x).sheet =
      p.val.1.sheet * (trivFun w gen p.val.2 (cylOuter (aHom w) x.val))⁻¹ := by
  have hle := (presCoverCircleInclusion_lt_apex w (projection w gen hrel)
    (covering w gen hrel) p x).le
  have he := hle.2
  have hx := presCoverConeCircleOrderIso_symm_projection w (projection w gen hrel)
    (covering w gen hrel) p.val.1 p.val.2 p.property x
  change (presCoverCircleInclusion w (projection w gen hrel) (covering w gen hrel) p x).point =
    iCirc w x.val at hx
  have hp : p.val.1.point = apexOf w p.val.2 := p.property
  rw [hx, hp] at he
  change _ * trivFun w gen p.val.2 (cylOuter (aHom w) x.val) = p.val.1.sheet at he
  rw [← he]
  simp

/-- Actual midpoint sheet equals the signed-letter Fox prefix, including inverse letters. -/
theorem relatorLetterMidpoint_sheet p
    k :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel)
        (presCoverRelatorLetterMidpoint w (projection w gen hrel) (covering w gen hrel) p k)) =
      (p.val.1.sheet * prefixVal w gen p.val.2 k.val *
        (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹),
        ((w p.val.2)[k.val]).1) := by
  rw [generatorEquiv_midpoint]
  refine Prod.ext ?_ rfl
  erw [cylinderCollapse_sheet]
  erw [circleInclusion_sheet]
  have ha := aFun_pt_cedgL_of_get w (List.getElem?_eq_getElem k.isLt)
  change p.val.1.sheet *
    ((roseVal gen Rose.base (aFun w (TCirc.pt w p.val.2 k.val CPos.cedgL)))⁻¹ *
      (prefixVal w gen p.val.2 k.val)⁻¹)⁻¹ = _
  rw [ha]
  cases hb : ((w p.val.2)[k.val]).2 <;>
    simp [roseVal, mul_inv_rev, mul_assoc]

/-- All coordinate changes are linear equivalences of finitely supported chains. -/
def relatorCoordinates :
    (PresCoverRelator w (projection w gen hrel) →₀ ℤ) ≃ₗ[ℤ] ((G × J) →₀ ℤ) :=
  Finsupp.domLCongr (relatorEquiv w gen hrel)

def generatorCoordinates :
    (roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel) →₀ ℤ)
      ≃ₗ[ℤ] ((G × α) →₀ ℤ) := Finsupp.domLCongr (generatorEquiv w gen hrel)

theorem relatorCoordinates_single p n :
    relatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (p.val.1.sheet, p.val.2) n :=
  Finsupp.domLCongr_single _ _ _

theorem generatorCoordinates_single
    p n :
    generatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (generatorEquiv w gen hrel p) n :=
  Finsupp.domLCongr_single _ _ _
end

section
open Comb
variable {α J : Type u} [DecidableEq α] (w : J → List (α × Bool))
  (N : Subgroup (FreeGroup α)) [N.Normal]
theorem quotient_wordVal l :
    wordVal (qof N) l = (QuotientGroup.mk (FreeGroup.mk l) : FreeGroup α ⧸ N) := by
  have h : FreeGroup.lift (qof N) = QuotientGroup.mk' N := by aesop
  exact DFunLike.congr_fun h (FreeGroup.mk l)

variable (hword : ∀ j, FreeGroup.mk (w j) ∈ N)

include hword in
theorem quotient_relators_close j : wordVal (qof N) (w j) = 1 := by simp_all [quotient_wordVal, QuotientGroup.eq_one_iff]

abbrev QuotientCover := Space w (qof N) (quotient_relators_close w N hword)
abbrev quotientProjection := projection w (qof N) (quotient_relators_close w N hword)
abbrev quotientCovering := covering w (qof N) (quotient_relators_close w N hword)

/-- The actual geometric attaching boundary is exactly the finitely supported Fox boundary. -/
theorem quotient_relator_boundary_coordinates
    c :
    fsCoords N α
      (generatorCoordinates w (qof N) (quotient_relators_close w N hword)
        (presCoverRelatorGeneratorBoundary w (quotientProjection w N hword)
          (quotientCovering w N hword) c)) =
      coverSecondBoundary N (fun j => FreeGroup.mk (w j))
        (fsCoords N J (relatorCoordinates w (qof N)
          (quotient_relators_close w N hword) c)) := by
  induction c using Finsupp.induction_linear with
  | single p n =>
    have hone : fsCoords N α
        (generatorCoordinates w (qof N) (quotient_relators_close w N hword)
          (presCoverRelatorGeneratorBoundary w (quotientProjection w N hword)
            (quotientCovering w N hword) (Finsupp.single p 1))) =
        coverSecondBoundary N (fun j => FreeGroup.mk (w j))
          (fsCoords N J (relatorCoordinates w (qof N)
            (quotient_relators_close w N hword) (Finsupp.single p 1))) := by
      rw [presCoverRelatorGeneratorBoundary_single]
      simp only [map_sum, map_smul, generatorCoordinates_single, relatorCoordinates_single,
        relatorLetterMidpoint_sheet, fsCoords_single]
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply,
        coe_coverFoxGradient, foxVec, smul_eq_mul]
      rw [coverFox_mk_prefix_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hp : prefixVal w (qof N) p.val.2 k.val =
          (QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val)) : FreeGroup α ⧸ N) :=
        quotient_wordVal N _
      rw [hp]
      by_cases hi : i = ((w p.val.2)[k.val]).1
      · cases hb : ((w p.val.2)[k.val]).2 <;>
          simp [hi, qof, MonoidAlgebra.single_mul_single, ← mul_assoc]
      · simp [hi]
    have hs : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by simp
    rw [hs]
    simpa only [map_smul, map_zsmul] using congrArg (fun z => n • z) hone

  | _ => simp_all
/-- Injectivity of the actual Fox boundary annihilates actual strict cover two-cycles. -/
theorem quotient_two_cycle_zero (hpos : ∀ j, 0 < (w j).length)
    (hinj : Function.Injective (coverSecondBoundary N (fun j => FreeGroup.mk (w j))))
    c
    (hc : Comb.bdry2 (strictOrderCx (QuotientCover w N hword)) c = 0) : c = 0 := by
  let r := presCoverRelatorChain w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c
  have hr :=
    (presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w
      (quotientProjection w N hword) (quotientCovering w N hword) r).mp
      (presCover_cycle_collapsed_relator_boundary_zero w (quotientProjection w N hword)
        (quotientCovering w N hword) hpos c hc)
  have hz : fsCoords N J (relatorCoordinates w (qof N)
      (quotient_relators_close w N hword) r) = 0 := by
    apply hinj
    rw [← quotient_relator_boundary_coordinates, hr, map_zero, map_zero, map_zero]
  have hr0 : r = 0 := by simp_all
  exact presCoverRelatorChain_cycle_injective w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c 0 hc (map_zero _) (by
      rw [map_zero]
      exact hr0)
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
  (N : Subgroup (FreeGroup α)) [N.Normal] (hword : ∀ j, FreeGroup.mk (w j) ∈ N)
theorem quotient_monodromy_alphaFree :
    ((Coc w (qof N) (quotient_relators_close w N hword)).monodromy (ptBase w)).comp
      (alphaFree w) = QuotientGroup.mk' N := by aesop


theorem quotient_isConnected (hpos : ∀ j, 0 < (w j).length) :
    IsConnected (orderCx (QuotientCover w N hword)) :=
  (Coc w (qof N) (quotient_relators_close w N hword)).cover_isConnected (ptBase w)
    (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))
    ((by
       intro g
       obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N g
       exact ⟨alphaFree w x, (DFunLike.congr_fun
         (quotient_monodromy_alphaFree w N hword) x).trans hx⟩))

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
  (hpos : ∀ j, 0 < (w j).length) (H : Subgroup (PresGroup ρ)) [H.Normal]

abbrev subgroupPreimage : Subgroup (FreeGroup α) := H.comap (QuotientGroup.mk' (relSub ρ))

include hw in
theorem subgroupPreimage_contains_relators j :
    FreeGroup.mk (w j) ∈ subgroupPreimage ρ H := by
  change (QuotientGroup.mk (FreeGroup.mk (w j)) : PresGroup ρ) ∈ H
  rw [hw j, (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self j))]
  exact H.one_mem

abbrev SubgroupCover := QuotientCover w (subgroupPreimage ρ H)
  (subgroupPreimage_contains_relators w ρ hw H)
abbrev subgroupCoc := Coc w (qof (subgroupPreimage ρ H))
  (quotient_relators_close w (subgroupPreimage ρ H)
    (subgroupPreimage_contains_relators w ρ hw H))

include hpos in
/-- Reading identifies the actual monodromy kernel with the specified original subgroup. -/
theorem subgroup_monodromy_kernel_iff z :
    (subgroupCoc w ρ hw H).monodromy (ptBase w) z = 1 ↔ readingPresW ρ w hw z ∈ H := by
  obtain ⟨g, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
  induction g using QuotientGroup.induction_on with
  | _ x =>
    rw [readingPresW_alphaHomW]
    erw [show (subgroupCoc w ρ hw H).monodromy (ptBase w) (alphaFree w x) =
        QuotientGroup.mk x from DFunLike.congr_fun (quotient_monodromy_alphaFree w
          (subgroupPreimage ρ H) (subgroupPreimage_contains_relators w ρ hw H)) x]
    exact QuotientGroup.eq_one_iff x

def subgroupKernelHom : ((subgroupCoc w ρ hw H).monodromy (ptBase w)).ker →* H :=
  ((readingPresW ρ w hw).comp
    ((subgroupCoc w ρ hw H).monodromy (ptBase w)).ker.subtype).codRestrict H (by
      intro z
      exact (subgroup_monodromy_kernel_iff w ρ hw hpos H z.val).mp z.property)

theorem subgroupKernelHom_bijective : Function.Bijective (subgroupKernelHom w ρ hw hpos H) := by
  constructor
  · intro z t he
    ext
    exact readingPresW_injective w ρ hw hpos (congrArg Subtype.val he)
  · intro g
    let z := alphaHomW ρ w hw g.val
    have hz :=
      (subgroup_monodromy_kernel_iff w ρ hw hpos H z).mpr (by
        rw [show readingPresW ρ w hw z = g.val from readingPresW_alphaHomW ρ w hw g.val]
        exact g.property)
    refine ⟨⟨z, hz⟩, ?_⟩
    ext
    exact readingPresW_alphaHomW ρ w hw g.val

/-- Fundamental group of the genuine covering, with its original subgroup marking. -/
def subgroupCoverPi1Equiv :
    Pi1 (orderCx (SubgroupCover w ρ hw H)) ((subgroupCoc w ρ hw H).coverBase (ptBase w)) ≃* H :=
  ((subgroupCoc w ρ hw H).coverPi1KernelEquiv (ptBase w)).trans
    (MulEquiv.ofBijective (subgroupKernelHom w ρ hw hpos H)
      (subgroupKernelHom_bijective w ρ hw hpos H))

include hpos in
theorem subgroupCover_pi1_perfect (hperf : ⁅H, H⁆ = H) :
    commutator (Pi1 (orderCx (SubgroupCover w ρ hw H))
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))) = ⊤ := by
  have hH : commutator H = ⊤ := by
    apply top_unique
    intro g _
    have hg : g.val ∈ (commutator H).map H.subtype := by simp [H.map_subtype_commutator, hperf]
    obtain ⟨x, hx, he⟩ := hg
    exact (Subtype.ext he : x = g) ▸ hx
  let e := (subgroupCoverPi1Equiv w ρ hw hpos H).symm
  have hr : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  have he := map_commutator_eq H e.toMonoidHom
  rw [hH, Subgroup.map_top_of_surjective _ e.surjective, hr, ← commutator_def] at he
  exact he.symm

include hpos in
/-- Perfectness supplies genuine strict one-cycle fillings, with no finite-cell restriction. -/
theorem subgroupCover_one_cycle_filling (hperf : ⁅H, H⁆ = H)
    c
    (hc : Comb.bdry1 (strictOrderCx (SubgroupCover w ρ hw H)) c = 0) :
    ∃ d,
      Comb.bdry2 (strictOrderCx (SubgroupCover w ρ hw H)) d = c := by
  let C := SubgroupCover w ρ hw H
  have hweak : Comb.bdry1 (orderCx C) (chain1 (strictOrderIncl C) c) = 0 := by
    rw [bdry1_chain1, hc, map_zero]
  obtain ⟨d, hd⟩ := oneCycle_filling_of_perfect_pi1 (orderCx C)
    ((subgroupCoc w ρ hw H).coverBase (ptBase w))
    (quotient_isConnected w (subgroupPreimage ρ H)
      (subgroupPreimage_contains_relators w ρ hw H) hpos)
    (subgroupCover_pi1_perfect w ρ hw hpos H hperf) _ hweak
  exact ⟨normalizeOrdChain2 d, by
    rw [bdry2_normalizeOrdChain2, hd]
    exact normalizeOrdChain1_inclusion c⟩

variable [DecidableEq α]

include hpos in
/-- The specified perfect subgroup and finite-support Fox tests give a genuinely acyclic poset cover. -/
theorem subgroupCover_isAcyclic
    (hsat : ∀ v, FoxSat (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) : IsAcyclic (strictOrderCx (SubgroupCover w ρ hw H)) := by
  let N := subgroupPreimage ρ H
  have hR : relSub ρ ≤ N := by
    intro r hr
    change (QuotientGroup.mk r : PresGroup ρ) ∈ H
    rw [(QuotientGroup.eq_one_iff r).mpr hr]
    exact H.one_mem
  have hNeq : presSub ρ N = H :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H
  have hinj : Function.Injective (coverSecondBoundary N ρ) := by simp_all [fs_injective_boundary_of_foxSat]
  have hwfun := funext hw
  have hi : Function.Injective (coverSecondBoundary N (fun j => FreeGroup.mk (w j))) := by simp_all
  refine ⟨?_, subgroupCover_one_cycle_filling w ρ hw hpos H hperf, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    exact quotient_two_cycle_zero w N (subgroupPreimage_contains_relators w ρ hw H) hpos hi
  · exact strict_order_zeroCycle_filling_of_connected (P := SubgroupCover w ρ hw H)
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))
      (quotient_isConnected w N (subgroupPreimage_contains_relators w ρ hw H) hpos)
end

end FiniteChains.PresModel.PresCocycleCover

namespace FiniteChains.PresModel.PresWordEmbedding
section
open Comb
variable {α β J K : Type u} {G : Type t} {H : Type s} [Group G] [Group H]
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (a : α → G) (b : β → H) (φ : G →* H)
  (hb : ∀ i, b (h.gen i) = φ (a i))
include hb in
theorem wordVal_map l :
    wordVal b (l.map (fun p => (h.gen p.1, p.2))) = φ (wordVal a l) := by
  have he : (FreeGroup.lift b).comp (FreeGroup.map h.gen) = φ.comp (FreeGroup.lift a) := by aesop
  exact DFunLike.congr_fun he (FreeGroup.mk l)

include hb in
theorem prefixVal_map j k :
    prefixVal v b (h.cell j) k = φ (prefixVal w a j k) := by
  unfold prefixVal
  rw [h.word, ← List.map_take]
  exact h.wordVal_map a b φ hb _

include hb in
theorem roseVal_map p q :
    roseVal b (h.roseMap p) (h.roseMap q) = φ (roseVal a p q) := by
  cases p <;> cases q <;> simp [roseMap, Function.Embedding.coeFn_mk, roseVal, hb, apply_ite]
  simp_all

include hb in
theorem trivVal_map j k c :
    trivVal v b (h.cell j) k c = φ (trivVal w a j k c) := by
  have ha : aFun v (h.cell j, k, CPos.cedgL) = h.roseMap (aFun w (j, k, CPos.cedgL)) :=
    h.attaching_map (j, k, CPos.cedgL)
  have hr : roseVal b Rose.base (aFun v (h.cell j, k, CPos.cedgL)) =
      φ (roseVal a Rose.base (aFun w (j, k, CPos.cedgL))) := by
    rw [ha]
    exact h.roseVal_map a b φ hb Rose.base _
  cases c <;> simp [trivVal, h.prefixVal_map a b φ hb, hr, map_mul, map_inv]

def cylinderFun : CylBase w → CylBase v
  | .inl p => .inl (h.roseMap p)
  | .inr p => .inr (h.circleFun p)

theorem posMap_inl p : h.posMap (.inl p) = .inl (h.cylinderFun p) := by
  cases p <;> rfl

theorem cylinderFun_retraction p :
    cylRetr (aHom v) (h.cylinderFun p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl p => rfl
  | inr p => exact h.attaching_map p

variable (hw : ∀ j, wordVal a (w j) = 1) (hv : ∀ j, wordVal b (v j) = 1)

include hb in
/-- The complete presentation cocycle is natural under literal word embeddings. -/
theorem presCoc_map p q :
    (presCoc v b hv).val (h.posMap p) (h.posMap q) = φ ((presCoc w a hw).val p q) := by
  cases p with
  | inr j =>
    cases q with
    | inr k => exact (map_one φ).symm
    | inl q =>
      rw [h.posMap_inl]
      exact (map_one φ).symm
  | inl p =>
    cases q with
    | inl q =>
      rw [h.posMap_inl, h.posMap_inl]
      change roseVal b (cylRetr (aHom v) (h.cylinderFun p))
        (cylRetr (aHom v) (h.cylinderFun q)) =
          φ (roseVal a (cylRetr (aHom w) p) (cylRetr (aHom w) q))
      rw [h.cylinderFun_retraction, h.cylinderFun_retraction]
      exact h.roseVal_map a b φ hb _ _
    | inr j =>
      cases p with
      | inl r => exact (map_one φ).symm
      | inr c => exact h.trivVal_map a b φ hb c.1 c.2.1 c.2.2

include hb in
theorem readGerm_map e :
    (presCoc v b hv).readGerm ((orderCxMap h.posMap h.posMap.monotone).onE e.1, e.2) =
      φ ((presCoc w a hw).readGerm e) := by
  rcases e with ⟨e, s⟩
  cases s <;> simp only [OrdCocycle.readGerm, Bool.false_eq_true, if_false, if_true]
  · rw [map_inv]
    exact congrArg Inv.inv (h.presCoc_map a b φ hb hw hv _ _)
  · exact h.presCoc_map a b φ hb hw hv _ _

include hb in
theorem readPath_map p :
    (presCoc v b hv).readPath (mapPath (orderCxMap h.posMap h.posMap.monotone) p) =
      φ ((presCoc w a hw).readPath p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    erw [OrdCocycle.readPath_cons, OrdCocycle.readPath_cons,
      h.readGerm_map a b φ hb hw hv, ih, map_mul]

include hb in
/-- Naturality holds on the actual path-class universal cover, not just on loops. -/
theorem readVertex_map x p :
    (presCoc v b hv).readVertex (h.posMap x)
      (@univLiftV (orderCx (PresPos w)) (orderCx (PresPos v)) x
        (orderCxMap h.posMap h.posMap.monotone) p) =
        φ ((presCoc w a hw).readVertex x p) := by
  induction p using Quotient.inductionOn with
  | h p => exact h.readPath_map a b φ hb hw hv p.val
end

section
open Comb
variable {α β J K P Q : Type u} [PartialOrder P] [PartialOrder Q]
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length) (hv : ∀ j, 0 < (v j).length)
theorem firstTriangle_map j :
    (strictOrderCxMap h.posMap h.posMap.strictMono).onF (presRelatorFirstTriangle w hw j) =
      presRelatorFirstTriangle v hv (h.cell j) := by
  apply Subtype.ext
  rfl

/-- A triangle mapped to a distinguished relator triangle was already one,
with the corresponding original relator label. -/
theorem firstTriangle_preimage t j
    (ht : (strictOrderCxMap h.posMap h.posMap.strictMono).onF t = presRelatorFirstTriangle v hv j) :
    ∃ i, h.cell i = j ∧ t = presRelatorFirstTriangle w hw i := by
  have he : h.posFun t.val.2.2 = apexOf v j := congrArg (fun s => s.val.2.2) ht
  have hj : ∃ i, h.cell i = j := by
    cases hp : t.val.2.2 with
    | inr i => grind [posFun, apexOf, ConeAdj.apex]
    | inl p => cases p <;> simp [hp, posFun] at he <;> cases he
  obtain ⟨i, rfl⟩ := hj
  refine ⟨i, rfl, ?_⟩
  apply strictOrderCxMap_onF_injective h.posMap h.posMap.strictMono h.posMap.injective
  exact ht.trans (h.firstTriangle_map hw hv i).symm

variable (f : P → PresPos w) (hf : IsPosetCover f)
  (g : Q → PresPos v) (hg : IsPosetCover g)
  (k : P → Q) (hk : StrictMono k) (hc : ∀ p, g (k p) = h.posMap (f p))

/-- The actual map of lifted relator apices, with labels renamed by the inclusion. -/
def coverRelatorMap (p : PresCoverRelator w f) : PresCoverRelator v g :=
  ⟨(k p.val.1, h.cell p.val.2), (hc p.val.1).trans (congrArg h.posMap p.property)⟩

include hc in
theorem coverTriangle_projection t :
    (strictOrderCxMap g hg.strictMono).onF ((strictOrderCxMap k hk).onF t) =
      (strictOrderCxMap h.posMap h.posMap.strictMono).onF
        ((strictOrderCxMap f hf.strictMono).onF t) := by
  apply Subtype.ext
  exact Prod.ext (hc _) (Prod.ext (hc _) (hc _))

/-- The lift respects the distinguished triangles even when the induced group
map, and hence the map of universal-cover vertices, is not injective. -/
theorem coverRelatorTriangle_map p :
    (strictOrderCxMap k hk).onF (presCoverRelatorTriangle w f hf hw p) =
      presCoverRelatorTriangle v g hg hv (h.coverRelatorMap f g k hc p) := by
  apply presCoverRelatorTriangle_unique v g hg hv
  · rw [h.coverTriangle_projection f hf g hg k hk hc,
      presCoverRelatorTriangle_projection, h.firstTriangle_map]
    rfl
  · rfl

/-- Every finite relator-coordinate chain transforms by the actual lifted map.
No injectivity or surjectivity of the map between covers is assumed. -/
theorem coverRelatorChain_map c :
    presCoverRelatorChain v g hg hv (chain2 (strictOrderCxMap k hk) c) =
      Finsupp.mapDomain (h.coverRelatorMap f g k hc) (presCoverRelatorChain w f hf hw c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    change presCoverRelatorChain v g hg hv
      (Finsupp.mapDomain (strictOrderCxMap k hk).onF (Finsupp.single t n)) = _
    rw [Finsupp.mapDomain_single]
    by_cases ht : ∃ j, (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hw j
    · obtain ⟨j, hj⟩ := ht
      let p : PresCoverRelator w f :=
        ⟨(t.val.2.2, j), congrArg (fun s => s.val.2.2) hj⟩
      have he :=
        presCoverRelatorTriangle_unique w f hf hw p t hj rfl
      rw [he, h.coverRelatorTriangle_map hw hv f hf g hg k hk hc,
        presCoverRelatorChain_single_triangle, presCoverRelatorChain_single_triangle,
        Finsupp.mapDomain_single]
    · rw [presCoverRelatorChain_single_off_coordinates w f hf hw t n
        (fun j hj => ht ⟨j, hj⟩), Finsupp.mapDomain_zero]
      apply presCoverRelatorChain_single_off_coordinates
      intro j hj
      rw [h.coverTriangle_projection f hf g hg k hk hc] at hj
      obtain ⟨i, _, hi⟩ := h.firstTriangle_preimage hw hv _ j hj
      exact ht ⟨i, hi⟩
  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end

section
open Comb
variable {α β J K : Type}
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v)
def universalMap : UOrder (PresPos w) (ptBase w) →o UOrder (PresPos v) (ptBase v) :=
  uOrderMap h.posMap h.posMap.monotone (ptBase w)

theorem universalMap_end p :
    uOrderEnd (h.universalMap p) = h.posMap (uOrderEnd p) :=
  uOrderMap_end h.posMap h.posMap.monotone (ptBase w) p

/-- Comparable distinct vertices remain distinct, even when the lift identifies
different vertices over the same source base vertex. -/
theorem universalMap_strictMono : StrictMono h.universalMap := by
  intro p q hpq
  apply lt_of_le_of_ne (h.universalMap.monotone hpq.le)
  intro he
  have hh :=
    (h.universalMap_end p).symm.trans ((congrArg uOrderEnd he).trans (h.universalMap_end q))
  exact (ne_of_lt (uOrderEnd_strictMono hpq)) (h.posMap.injective hh)

def universalRelatorMap :
    PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →
      PresCoverRelator v (uOrderEnd (P := PresPos v) (a := ptBase v)) :=
  h.coverRelatorMap uOrderEnd uOrderEnd h.universalMap h.universalMap_end

theorem universalRelatorChain_map hw hv
    c :
    presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hv) hv
      (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c) =
        Finsupp.mapDomain h.universalRelatorMap
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c) :=
  h.coverRelatorChain_map hw hv uOrderEnd (presUniversalEnd_isPosetCover w hw)
    uOrderEnd (presUniversalEnd_isPosetCover v hv) h.universalMap
    h.universalMap_strictMono h.universalMap_end c

variable (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hv : ∀ j, FreeGroup.mk (v j) = σ j)

include hw hv in
theorem relator_compat j : σ (h.cell j) = FreeGroup.map h.gen (ρ j) := by
  rw [← hv (h.cell j), h.word]
  change FreeGroup.map h.gen (FreeGroup.mk (w j)) = FreeGroup.map h.gen (ρ j)
  rw [hw]

/-- The actual induced homomorphism of presented groups. -/
def groupHom : PresGroup ρ →* PresGroup σ :=
  presInclGroupHom h.gen ρ σ h.cell (h.relator_compat ρ σ hw hv)


/-- The lifted path class has the actual induced group coordinate. -/
theorem universal_reading_map p :
    (presGroupCocycle σ v hv).readVertex (ptBase v) (h.universalMap p) =
      h.groupHom ρ σ hw hv ((presGroupCocycle ρ w hw).readVertex (ptBase w) p) :=
  h.readVertex_map (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ))
    (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup σ)) (h.groupHom ρ σ hw hv)
    (fun _ => rfl) (presGroup_wordVal_eq_one ρ w hw) (presGroup_wordVal_eq_one σ v hv)
    (ptBase w) p

theorem universalRelatorGroupEquiv_map hwp
    hvp
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w))) :
    presUniversalRelatorGroupEquiv σ v hv hvp (h.universalRelatorMap p) =
      Prod.map (h.groupHom ρ σ hw hv) h.cell (presUniversalRelatorGroupEquiv ρ w hw hwp p) := by
  apply Prod.ext
  · exact h.universal_reading_map ρ σ hw hv p.val.1
  · rfl

/-- The full finite relator-coordinate chains commute with the actual lift,
including summation over group elements identified by the induced homomorphism. -/
theorem universalRelatorGroupChainEquiv_map hwp
    hvp
    (c : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) :
    presUniversalRelatorGroupChainEquiv σ v hv hvp (Finsupp.mapDomain h.universalRelatorMap c) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp c) := by
  induction c using Finsupp.induction_linear with
  | single p n =>
    rw [Finsupp.mapDomain_single]
    simp [presUniversalRelatorGroupChainEquiv, Finsupp.mapDomain_single, h.universalRelatorGroupEquiv_map ρ σ hw hv hwp hvp]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
theorem universalRelatorChain_group_map hwp
    hvp
    c :
    presUniversalRelatorGroupChainEquiv σ v hv hvp
      (presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hvp) hvp
        (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c)) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hwp) hwp c)) := by
  rw [h.universalRelatorChain_map, h.universalRelatorGroupChainEquiv_map]
end

end FiniteChains.PresModel.PresWordEmbedding

namespace Path
section
open scoped unitInterval Topology
variable {X : Type*} [TopologicalSpace X] {a b z : X}
def tailContraction (p : Path a b) (q : Path a z) : C(I × I, X) where
  toFun ts := (p.symm.trans q).extend
    ((1 - (ts.2 : ℝ) + (1 + (ts.2 : ℝ)) * (ts.1 : ℝ)) / 2)
  continuous_toFun := (p.symm.trans q).continuous_extend.comp (by fun_prop)

@[simp] theorem tailContraction_zero (p : Path a b) (q : Path a z) (s : I) :
    tailContraction p q (0, s) = p s := by
  change (p.symm.trans q).extend ((1 - (s : ℝ) + (1 + (s : ℝ)) * 0) / 2) = p s
  rw [Path.extend_trans_of_le_half _ _ (by linarith [s.property.1]),
    Path.extend_symm_apply]
  have hs : 1 - 2 * ((1 - (s : ℝ) + (1 + (s : ℝ)) * 0) / 2) = s := by ring
  simp_all

@[simp] theorem tailContraction_one (p : Path a b) (q : Path a z) (s : I) :
    tailContraction p q (1, s) = z := by
  change (p.symm.trans q).extend ((1 - (s : ℝ) + (1 + (s : ℝ)) * 1) / 2) = z
  have hs : (1 - (s : ℝ) + (1 + (s : ℝ)) * 1) / 2 = 1 := by ring
  rw [hs, Path.extend_one]

@[simp] theorem tailContraction_left (p : Path a b) (q : Path a z) (t : I) :
    tailContraction p q (t, 0) = q t := by
  change (p.symm.trans q).extend ((1 - 0 + (1 + 0) * (t : ℝ)) / 2) = q t
  rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1])]
  have ht : 2 * ((1 - 0 + (1 + 0) * (t : ℝ)) / 2) - 1 = t := by ring
  simp_all

@[simp] theorem tailContraction_right (p : Path a b) (q : Path a z) (t : I) :
    tailContraction p q (t, 1) = (p.symm.trans q) t := by
  change (p.symm.trans q).extend ((1 - 1 + (1 + 1) * (t : ℝ)) / 2) = _
  have ht : (1 - 1 + (1 + 1) * (t : ℝ)) / 2 = t := by ring
  simp_all
end

end Path

namespace FiniteChains.ClassicalGraphModel
section
open RelativeAttachment
open scoped unitInterval Topology
variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (root : V)
variable (Q : ∀ a : V, Path ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) a) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root))
  (hQ : ∀ j : J,
    Q (graphSrc r j) = (graphEdgePath r j).trans (Q (graphTgt r j)) ∨
    Q (graphTgt r j) = (graphEdgePath r j).symm.trans (Q (graphSrc r j)))
include hQ in
theorem graphEdgeContraction_exists (j : J) : ∃ H : C(I × I, (DiskAttachment r)),
    (∀ s, H (0, s) = graphEdgePath r j s) ∧
    (∀ s, H (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, H (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, H (t, 1) = Q (graphTgt r j) t) := by
  rcases hQ j with hj | hj
  · let H := (Path.tailContraction (graphEdgePath r j).symm (Q (graphTgt r j))).comp
      ⟨fun ts : I × I => (ts.1, unitInterval.symm ts.2),
        continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · aesop
    · aesop
    · aesop
    · aesop
  · refine ⟨Path.tailContraction (graphEdgePath r j) (Q (graphSrc r j)),
      Path.tailContraction_zero _ _, Path.tailContraction_one _ _,
      Path.tailContraction_left _ _, ?_⟩
    intro t
    rw [Path.tailContraction_right, ← hj]

def graphEdgeContraction (j : J) : C(I × I, (DiskAttachment r)) :=
  Classical.choose (graphEdgeContraction_exists r root Q hQ j)

theorem graphEdgeContraction_spec j :
    (∀ s, graphEdgeContraction r root Q hQ j (0, s) = graphEdgePath r j s) ∧
    (∀ s, graphEdgeContraction r root Q hQ j (1, s) = (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 0) = Q (graphSrc r j) t) ∧
    (∀ t, graphEdgeContraction r root Q hQ j (t, 1) = Q (graphTgt r j) t) :=
  Classical.choose_spec (graphEdgeContraction_exists r root Q hQ j)

variable [DiscreteTopology V]

def graphVertexContraction : C(I × V, (DiskAttachment r)) :=
  (⟨fun a => (Q a).toContinuousMap, continuous_of_discreteTopology⟩ : C(V, C(I, (DiskAttachment r)))).uncurry.comp
    ⟨Prod.swap, continuous_swap⟩

def graphDiskContraction (j : J) : C(I × ClosedUnitBall (Fin 1 → ℝ), (DiskAttachment r)) :=
  (graphEdgeContraction r root Q hQ j).comp
    ⟨fun td => (td.1, graphDiskHomeomorph.symm td.2),
      continuous_fst.prodMk (graphDiskHomeomorph.symm.continuous.comp continuous_snd)⟩

def graphDiskFamilyContraction : C(I × DiskFamily J (Fin 1 → ℝ), (DiskAttachment r)) :=
  let F : C(DiskFamily J (Fin 1 → ℝ), C(I, (DiskAttachment r))) := {
    toFun := fun d => ((graphDiskContraction r root Q hQ d.1).comp
      ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((graphDiskContraction r root Q hQ j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  F.uncurry.comp ⟨Prod.swap, continuous_swap⟩

theorem graphContraction_compatible t a :
    graphVertexContraction r root Q (t, r a) =
      graphDiskFamilyContraction r root Q hQ (t, boundaryFamilyInclusion J _ a) := by
  rcases a with ⟨j, a⟩
  rcases graphBoundary_cases a with rfl | rfl
  · change Q (graphSrc r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryNeg))
    rw [graphDiskHomeomorph_symm_neg]
    exact ((graphEdgeContraction_spec r root Q hQ j).2.2.1 t).symm
  · change Q (graphTgt r j) t =
      graphEdgeContraction r root Q hQ j
        (t, graphDiskHomeomorph.symm (unitBoundaryInclusion _ graphBoundaryPos))
    rw [graphDiskHomeomorph_symm_pos]
    exact ((graphEdgeContraction_spec r root Q hQ j).2.2.2 t).symm

/-- Compatible vertex paths and edge recursions contract the actual quotient
topology of the graph. Neither the vertex set nor the edge set is finite. -/
def graphContraction : ContinuousMap.Homotopy (ContinuousMap.id (DiskAttachment r))
    (ContinuousMap.const (DiskAttachment r) ((old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) root)) where
  toContinuousMap := attachmentHomotopyPasting r (boundaryFamilyInclusion J _)
    (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
    (graphContraction_compatible r root Q hQ)
  map_zero_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) z
    cases w with
    | inl a => exact (Q a).source
    | inr d =>
        change attachmentHomotopyPasting r (boundaryFamilyInclusion J (Fin 1 → ℝ))
          (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
          (graphContraction_compatible r root Q hQ)
          (0, cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) d) = _
        rw [attachmentHomotopyPasting_cell]
        change graphEdgeContraction r root Q hQ d.1 (0, graphDiskHomeomorph.symm d.2) = _
        rw [(graphEdgeContraction_spec r root Q hQ d.1).1]
        exact congrArg (fun x =>
          cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨d.1, x⟩)
          (graphDiskHomeomorph.apply_symm_apply d.2)
  map_one_left z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) z
    cases w with
    | inl a => exact (Q a).target
    | inr d =>
        change attachmentHomotopyPasting r (boundaryFamilyInclusion J (Fin 1 → ℝ))
          (graphVertexContraction r root Q) (graphDiskFamilyContraction r root Q hQ)
          (graphContraction_compatible r root Q hQ)
          (1, cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) d) = _
        rw [attachmentHomotopyPasting_cell]
        exact (graphEdgeContraction_spec r root Q hQ d.1).2.1 _
end

section
open RelativeAttachment
open scoped unitInterval Topology
variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (T : Comb.SpanningTree (graphCx r))
def treeAttaching : BoundaryFamily {j : J // T.isTree j} (Fin 1 → ℝ) → V :=
  fun a => r ⟨a.1.val, a.2⟩

abbrev TreeSpace := DiskAttachment (treeAttaching r T)

def treeVertex (a : V) : TreeSpace r T :=
  old (treeAttaching r T) (boundaryFamilyInclusion {j : J // T.isTree j} _) a

def treeUpPath a ha :
    Path (treeVertex r T a) (treeVertex r T (T.parent a ha)) :=
  (graphGermPath (treeAttaching r T)
    (⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2)).cast
      (congrArg (treeVertex r T) (T.up_src a ha).symm) rfl

/-- Follow the finitely many chosen parent edges to the root. -/
def treeRootPath a : Path (treeVertex r T a) (treeVertex r T T.root) :=
  if ha : a = T.root then
    (Path.refl (treeVertex r T T.root)).cast (congrArg (treeVertex r T) ha) rfl
  else (treeUpPath r T a ha).trans (treeRootPath (T.parent a ha))
  termination_by T.ht a
  decreasing_by
    have h := T.ht_parent ha
    omega


theorem treeRootPath_of_ne {a} ha :
    treeRootPath r T a = (treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha)) := by
  rw [treeRootPath]
  simp [dif_neg ha]

/-- Every retained edge is a chosen parent edge, so the actual vertex paths
have precisely the compatibility used by the cellwise contraction. -/
theorem treeRootPath_edge j :
    treeRootPath r T (graphSrc (treeAttaching r T) j) =
      (graphEdgePath (treeAttaching r T) j).trans
        (treeRootPath r T (graphTgt (treeAttaching r T) j)) ∨
    treeRootPath r T (graphTgt (treeAttaching r T) j) =
      (graphEdgePath (treeAttaching r T) j).symm.trans
        (treeRootPath r T (graphSrc (treeAttaching r T) j)) := by
  obtain ⟨a, ha, he⟩ := (T.isTree_iff j.val).mp j.property
  have h1 := treeRootPath_of_ne r T ha
  cases hb : (T.up a ha).2 with
  | false =>
      have hg : T.up a ha = (j.val, false) := Prod.ext he hb
      have ha' : a = graphTgt (treeAttaching r T) j := by
        simpa [hg, Comb.germSrc_false, graphTgt, graphCx, treeAttaching] using (T.up_src a ha).symm
      have hp : T.parent a ha = graphSrc (treeAttaching r T) j := by
        simp [Comb.SpanningTree.parent, hg, Comb.germTgt_false]; rfl
      have hpair : ((⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) : {j : J // T.isTree j} × Bool) = (j, false) :=
        Prod.ext (Subtype.ext he) hb
      right; apply Path.ext; funext t
      calc treeRootPath r T (graphTgt (treeAttaching r T) j) t
          = ((treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha))) t := by rw [← ha', h1]
        _ = _ := by
          simp only [Path.trans_apply]; split_ifs
          · exact congrArg (fun g : {j : J // T.isTree j} × Bool => graphGermPath (treeAttaching r T) g _) hpair
          · rw [hp]
  | true =>
      have hg : T.up a ha = (j.val, true) := Prod.ext he hb
      have ha' : a = graphSrc (treeAttaching r T) j := by
        simpa [hg, Comb.germSrc_true, graphSrc, graphCx, treeAttaching] using (T.up_src a ha).symm
      have hp : T.parent a ha = graphTgt (treeAttaching r T) j := by
        simp [Comb.SpanningTree.parent, hg, Comb.germTgt_true]; rfl
      have hpair : ((⟨(T.up a ha).1, T.isTree_up ha⟩, (T.up a ha).2) : {j : J // T.isTree j} × Bool) = (j, true) :=
        Prod.ext (Subtype.ext he) hb
      left; apply Path.ext; funext t
      calc treeRootPath r T (graphSrc (treeAttaching r T) j) t
          = ((treeUpPath r T a ha).trans (treeRootPath r T (T.parent a ha))) t := by rw [← ha', h1]
        _ = _ := by
          simp only [Path.trans_apply]; split_ifs
          · exact congrArg (fun g : {j : J // T.isTree j} × Bool => graphGermPath (treeAttaching r T) g _) hpair
          · rw [hp]

variable [DiscreteTopology V]

/-- The actual spanning-tree disk attachment is contracted to its literal
old root vertex. The entire tree may have arbitrarily many edges. -/
def treeContraction : ContinuousMap.Homotopy (ContinuousMap.id (TreeSpace r T))
    (ContinuousMap.const (TreeSpace r T) (treeVertex r T T.root)) :=
  graphContraction (treeAttaching r T) T.root (treeRootPath r T) (treeRootPath_edge r T)



/-- The same specified collapse, with the universe-polymorphic singleton. -/
def treeHomotopyEquivPUnit : ContinuousMap.HomotopyEquiv (TreeSpace r T) PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (treeVertex r T T.root)
  left_inv := ⟨(treeContraction r T).symm⟩
  right_inv := by
    have he : (ContinuousMap.const PUnit PUnit.unit : C(PUnit, PUnit)) = ContinuousMap.id PUnit := by
      ext x
    change ContinuousMap.Homotopic (ContinuousMap.const PUnit PUnit.unit) (ContinuousMap.id PUnit)
    rw [he]
end

end FiniteChains.ClassicalGraphModel

namespace Whitehead
section
open scoped unitInterval Topology
theorem mapSquare_homotopic_iff_of_covering {E X : Type}
    [TopologicalSpace E] [TopologicalSpace X] (p : C(E, X))
    (hp : IsCoveringMap p) {e : E} (a b : GenLoop (Fin 2) E e) :
    GenLoop.Homotopic (mapSquare p a) (mapSquare p b) ↔ GenLoop.Homotopic a b :=
  (hp.homotopicRel_iff_comp (f₀ := a.1) (f₁ := b.1) (S := Cube.boundary (Fin 2))
    ⟨fun _ => 0, ⟨0, Or.inl rfl⟩,
      (GenLoop.boundary a _ ⟨0, Or.inl rfl⟩).trans (GenLoop.boundary b _ ⟨0, Or.inl rfl⟩).symm⟩).symm

theorem mapSquare_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {p q : GenLoop (Fin 2) X x}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (mapSquare f p) (mapSquare f q) :=
  h.comp_continuousMap f

@[simp] theorem mapSquare_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : mapSquare f (GenLoop.const (x := x)) = GenLoop.const := rfl

/-- The continuous map induced on Mathlib's topological second homotopy quotient. -/
def pi2Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : HomotopyGroup (Fin 2) X x → HomotopyGroup (Fin 2) Y (f x) :=
  Quotient.map (mapSquare f) (fun _ _ h => mapSquare_homotopic f h)

/-- Radial contraction of the square, used to construct covering lifts directly. -/
def radialSquare : C(I × (Fin 2 → I), Fin 2 → I) where
  toFun ta i := ta.1 * ta.2 i
  continuous_toFun := continuous_pi (fun i =>
    (continuous_fst.subtype_val.mul
      (((continuous_apply i).comp continuous_snd).subtype_val)).subtype_mk _)

/-- A based square lifts through a covering map, including its constant boundary. -/
theorem exists_mapSquare_lift {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : IsCoveringMap p) (e : E) (q : GenLoop (Fin 2) X (p e)) :
    ∃ a, mapSquare p a = q := by
  let z : Fin 2 → I := fun _ => 0
  have hz : z ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let H := q.1.comp radialSquare
  have H0 : ∀ t, H (0, t) = p e := by
    intro t
    change q (fun i => 0 * t i) = p e
    simpa [zero_mul] using GenLoop.boundary q z hz
  let F := hp.liftHomotopy H (ContinuousMap.const _ e) H0
  let G := F.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩
  have hG : ∀ t, p (G t) = q t := by
    intro t
    have he := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (1, t)
    change p (F (1, t)) = q (fun i => 1 * t i) at he
    simp [one_mul] at he
    exact he

  have hbase : G z = e := by
    have he := hp.const_of_comp (g := fun t => F (t, z))
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t s => by
        have ht := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (t, z)
        have hs := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) (s, z)
        change p (F (t, z)) = q (fun i => t * z i) at ht
        change p (F (s, z)) = q (fun i => s * z i) at hs
        simp [z, mul_zero] at ht hs
        exact ht.trans hs.symm) 1 0
    exact he.trans (hp.liftHomotopy_zero H (ContinuousMap.const _ e) H0 z)
  have hboundary : ∀ t ∈ Cube.boundary (Fin 2), G t = e := by
    intro t ht
    have he := hp.constOn_of_comp square_boundary_isPreconnected G.continuous.continuousOn
      (fun a ha b hb => (hG a).trans
        ((GenLoop.boundary q a ha).trans ((GenLoop.boundary q b hb).symm.trans (hG b).symm)))
      ht hz
    exact he.trans hbase
  refine ⟨⟨G, hboundary⟩, ?_⟩
  apply GenLoop.ext
  exact hG

theorem mapSquare_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) {x : X}
    (a : GenLoop (Fin 2) X x) :
    mapSquare (f.comp g) a = mapSquare f (mapSquare g a) := rfl

/-- The square-map formulation in the challenge is exactly the zero-map condition on
Mathlib's topological homotopy group, not an auxiliary algebraic substitute. -/
theorem killsPi2_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : KillsPi2 f ↔ ∀ x z, pi2Map f x z = 1 := by
  constructor
  · intro h x z
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound (h x p)
  · intro h x p
    exact Quotient.exact (h x (Quotient.mk _ p))

/-- Postcomposing with a covering reflects the zero-map condition on `π₂`. -/
theorem killsPi2_covering_postcomp_iff {Y E X : Type}
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
    (f : C(Y, E)) (p : C(E, X)) (hp : IsCoveringMap p) :
    KillsPi2 (p.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h y a
    apply (mapSquare_homotopic_iff_of_covering p hp (mapSquare f a) GenLoop.const).mp
    have := h y a
    simp only [ContinuousMap.comp_apply, mapSquare_comp] at this
    simpa using this
  · intro h y a
    have he := mapSquare_homotopic p (h y a)
    simp only [← mapSquare_comp, ← ContinuousMap.comp_apply] at he
    simpa using he

/-- Surjective coverings also reflect the zero-map condition when precomposed. -/
theorem killsPi2_covering_precomp_iff {E X Y : Type}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(E, X)) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (f : C(X, Y)) : KillsPi2 (f.comp p) ↔ KillsPi2 f := by
  constructor
  · intro h x q
    obtain ⟨e, rfl⟩ := hs x
    obtain ⟨a, ha⟩ := exists_mapSquare_lift p hp e q
    have he := h e a
    change GenLoop.Homotopic (mapSquare f (mapSquare p a)) GenLoop.const at he
    rwa [ha] at he
  · intro h e a
    exact h (p e) (mapSquare p a)
abbrev Square := Fin 2 → I

def squareOrigin : Square := fun _ => 0


/-- Distance from the nearest face of the square, in its standard coordinates. -/
def squareDepth (z : Square) : ℝ :=
  min (min (z 0 : ℝ) (1 - z 0)) (min (z 1 : ℝ) (1 - z 1))

theorem squareDepth_nonneg z : 0 ≤ squareDepth z :=
  le_min (le_min (z 0).2.1 (sub_nonneg.mpr (z 0).2.2))
    (le_min (z 1).2.1 (sub_nonneg.mpr (z 1).2.2))

theorem squareDepth_le_coordinate z i :
    squareDepth z ≤ (z i : ℝ) := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)

theorem squareDepth_le_complement z i :
    squareDepth z ≤ 1 - (z i : ℝ) := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem squareDepth_boundary z (hz : z ∈ Cube.boundary (Fin 2)) :
    squareDepth z = 0 := by
  apply le_antisymm _ (squareDepth_nonneg z)
  obtain ⟨i, hi | hi⟩ := hz
  · simpa [hi, Set.Icc.coe_zero] using squareDepth_le_coordinate z i
  · simpa [hi, Set.Icc.coe_one, sub_self] using squareDepth_le_complement z i

theorem squareDepth_coordinate z :
    ∃ i, squareDepth z = (z i : ℝ) ∨ squareDepth z = 1 - (z i : ℝ) := by
  have hmin (a b : ℝ) : min a b = a ∨ min a b = b := by grind
  rcases hmin (min (z 0 : ℝ) (1 - z 0)) (min (z 1 : ℝ) (1 - z 1)) with h | h
  · exact ⟨0, (hmin (z 0 : ℝ) (1 - z 0)).imp (h.trans ·) (h.trans ·)⟩
  · exact ⟨1, (hmin (z 1 : ℝ) (1 - z 1)).imp (h.trans ·) (h.trans ·)⟩

theorem squareDepth_continuous : Continuous squareDepth := by
  unfold squareDepth
  fun_prop

theorem squareCollarDenom_pos (s : I) : 0 < 1 - (s : ℝ) / 2 := by grind

/-- The inner square expands to the whole square; points in the collar hit its boundary. -/
def squareCollarExpand (s : I) (z : Square) : Square := fun i =>
  Set.projIcc 0 1 zero_le_one (((z i : ℝ) - (s : ℝ) / 4) / (1 - (s : ℝ) / 2))

theorem squareCollarExpand_continuous :
    Continuous (fun sz : I × Square => squareCollarExpand sz.1 sz.2) := by
  apply continuous_pi
  intro i
  apply continuous_projIcc.comp
  exact ((((continuous_apply i).comp continuous_snd).subtype_val.sub
    (continuous_fst.subtype_val.div_const 4)).div
    (continuous_const.sub (continuous_fst.subtype_val.div_const 2))
    (fun sz => ne_of_gt (squareCollarDenom_pos sz.1)))

theorem squareCollarExpand_zero z : squareCollarExpand 0 z = z := by
  funext i
  simpa [squareCollarExpand, Set.Icc.coe_zero, zero_div, sub_zero,
    div_one] using Set.projIcc_val zero_le_one (z i)

theorem squareCollarExpand_boundary (s : I) (z : Square)
    (hz : squareDepth z ≤ (s : ℝ) / 4) :
    squareCollarExpand s z ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi | hi⟩ := squareDepth_coordinate z
  · refine ⟨i, Or.inl ?_⟩
    apply projIcc_eq_zero.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · grind
  · refine ⟨i, Or.inr ?_⟩
    apply projIcc_eq_one.mpr
    apply (le_div_iff₀ (squareCollarDenom_pos s)).mpr
    linarith

/-- Time stops at the collar, whose boundary is always at time zero. -/
def squareCollarTime (s : I) (z : Square) : I :=
  ⟨min (s : ℝ) (4 * squareDepth z),
    le_min s.2.1 (mul_nonneg (by norm_num) (squareDepth_nonneg z)),
    (min_le_left _ _).trans s.2.2⟩

theorem squareCollarTime_continuous :
    Continuous (fun sz : I × Square => squareCollarTime sz.1 sz.2) :=
  (continuous_fst.subtype_val.min
    (continuous_const.mul (squareDepth_continuous.comp continuous_snd))).subtype_mk _

theorem squareCollarTime_zero z : squareCollarTime 0 z = 0 := by
  ext
  exact min_eq_left (mul_nonneg (by norm_num) (squareDepth_nonneg z))

theorem squareCollarTime_boundary s z
    (hz : z ∈ Cube.boundary (Fin 2)) : squareCollarTime s z = 0 := by grind [squareCollarTime, squareDepth_boundary, mul_zero]

/-- Constant boundary values are allowed to depend on homotopy time. -/
def SquareConstantBoundary {X : Type*} [TopologicalSpace X] (f : C((Fin 2 → I), X)) : Prop :=
  ∀ z ∈ Cube.boundary (Fin 2), f z = f (fun _ => 0)

/-- A null homotopy with moving but constant boundary gives a based null homotopy.
The first stage inserts a collar. The second contracts the resulting radial path. -/
theorem genLoop_null_of_movingBoundary {X : Type*} [TopologicalSpace X] {x y : X}
    (p : GenLoop (Fin 2) X x)
    (H : ContinuousMap.HomotopyWith p.val (ContinuousMap.const _ y) SquareConstantBoundary) :
    GenLoop.Homotopic p GenLoop.const := by
  let z₀ : Fin 2 → I := squareOrigin
  have hz₀ : z₀ ∈ Cube.boundary (Fin 2) := (⟨0, Or.inl rfl⟩)
  let h := H.toContinuousMap.comp
    ⟨fun t => (t, z₀), continuous_id.prodMk continuous_const⟩
  have hzero : h 0 = x := (H.apply_zero z₀).trans (GenLoop.boundary p z₀ hz₀)
  let r : C((Fin 2 → I), I) :=
    ⟨squareCollarTime 1, squareCollarTime_continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  let q : GenLoop (Fin 2) X x := ⟨h.comp r, fun z hz => by
    change h (squareCollarTime 1 z) = x
    rw [squareCollarTime_boundary 1 z hz]
    exact hzero⟩
  have hfirst : GenLoop.Homotopic p q := by
    refine ⟨{
      toFun := fun sz => H (squareCollarTime sz.1 sz.2,
        squareCollarExpand sz.1 sz.2)
      continuous_toFun := H.continuous.comp
        (squareCollarTime_continuous.prodMk squareCollarExpand_continuous)
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · simp [squareCollarTime_zero, squareCollarExpand_zero]
    · intro z
      change H (squareCollarTime 1 z, squareCollarExpand 1 z) =
        H (squareCollarTime 1 z, z₀)
      by_cases hd : 1 ≤ 4 * squareDepth z
      · have ht : squareCollarTime 1 z = 1 := Subtype.ext (min_eq_left hd)
        rw [ht, H.apply_one, H.apply_one]
        rfl
      · apply H.prop
        apply squareCollarExpand_boundary
        change squareDepth z ≤ (1 : ℝ) / 4
        linarith
    · intro s z hz
      change H (squareCollarTime s z, squareCollarExpand s z) = p z
      rw [squareCollarTime_boundary s z hz, H.apply_zero, GenLoop.boundary p z hz]
      exact GenLoop.boundary p _ (squareCollarExpand_boundary s z (by
        rw [squareDepth_boundary z hz]
        exact div_nonneg s.2.1 (by norm_num)))
  have hsecond : GenLoop.Homotopic q GenLoop.const := by
    refine ⟨{
      toFun := fun sz => h (unitInterval.symm sz.1 * r sz.2)
      continuous_toFun := h.continuous.comp (by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp
          (unitInterval.continuous_symm.comp continuous_fst)).mul
            (continuous_subtype_val.comp (r.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · aesop
    · simp_all
    · intro s z hz
      change h (unitInterval.symm s * squareCollarTime 1 z) = h (squareCollarTime 1 z)
      rw [squareCollarTime_boundary 1 z hz, mul_zero]
  exact hfirst.trans hsecond

end

section
variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
def CoverPullback (f : C(X, Y)) (p : C(D, Y)) :=
  {z : X × D // f z.1 = p z.2}

instance (f : C(X, Y)) (p : C(D, Y)) : TopologicalSpace (CoverPullback f p) :=
  inferInstanceAs (TopologicalSpace {z : X × D // f z.1 = p z.2})

def coverPullbackProjection (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def coverPullbackMap (f : C(X, Y)) (p : C(D, Y)) : C(CoverPullback f p, D) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem coveringChart_inverse_projection {F : Type} [TopologicalSpace F]
    (p : C(D, Y)) (U : Set Y) (e : p ⁻¹' U ≃ₜ U × F)
    (he : ∀ d, (e d).1.val = p d.val) (u : U) (i : F) :
    p (e.symm (u, i)).val = u.val :=
  (he (e.symm (u, i))).symm.trans
    (congrArg (fun w => w.1.val) (e.apply_symm_apply (u, i)))

def coverPullbackLocalChart {F : Type} [TopologicalSpace F]
    (f : C(X, Y)) (p : C(D, Y)) (U : Set Y) (e : p ⁻¹' U ≃ₜ U × F)
    (he : ∀ d, (e d).1.val = p d.val) :
    (coverPullbackProjection f p) ⁻¹' (f ⁻¹' U) ≃ₜ (f ⁻¹' U) × F where
  toFun z := (⟨z.val.val.1, z.property⟩,
    (e ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩).2)
  invFun w := ⟨⟨(w.1.val, (e.symm (⟨f w.1.val, w.1.property⟩, w.2)).val),
    (coveringChart_inverse_projection p U e he ⟨f w.1.val, w.1.property⟩ w.2).symm⟩,
    w.1.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let d : p ⁻¹' U := ⟨z.val.val.2, by
      change p z.val.val.2 ∈ U
      rw [← z.val.property]
      exact z.property⟩
    have hd : (⟨f z.val.val.1, z.property⟩, (e d).2) = e d := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      exact z.val.property.trans (he d).symm
    change (e.symm (⟨f z.val.val.1, z.property⟩, (e d).2)).val = d.val
    rw [hd, e.symm_apply_apply]
  right_inv w := by
    refine Prod.ext rfl ?_
    exact congrArg (fun v : U × F => v.2)
      (e.apply_symm_apply (⟨f w.1.val, w.1.property⟩, w.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_isCoveringMap (f : C(X, Y)) (p : C(D, Y))
    (hp : IsCoveringMap p) : IsCoveringMap (coverPullbackProjection f p) := by
  intro x
  obtain ⟨hdisc, U, hx, hU, _, e, he⟩ := hp (f x)
  have h : IsEvenlyCovered (coverPullbackProjection f p) x (p ⁻¹' {f x}) := by
    refine ⟨hdisc, f ⁻¹' U, hx, hU.preimage f.continuous,
      (hU.preimage f.continuous).preimage (coverPullbackProjection f p).continuous,
      coverPullbackLocalChart f p U e he, ?_⟩
    exact fun _ => rfl
  exact h.to_isEvenlyCovered_preimage

theorem coverPullbackProjection_surjective (f : C(X, Y)) (p : C(D, Y))
    (hp : Function.Surjective p) : Function.Surjective (coverPullbackProjection f p) := by
  intro x
  obtain ⟨d, hd⟩ := hp (f x)
  exact ⟨⟨(x, d), hd.symm⟩, rfl⟩

def coverPullbackDeck (f : C(X, Y)) (p : C(D, Y))
    (h : D ≃ₜ D) (hh : ∀ d, p (h d) = p d) : CoverPullback f p ≃ₜ CoverPullback f p where
  toFun z := ⟨(z.val.1, h z.val.2), z.property.trans (hh z.val.2).symm⟩
  invFun z := ⟨(z.val.1, h.symm z.val.2), z.property.trans (by
    have he := hh (h.symm z.val.2)
    rw [h.apply_symm_apply] at he
    exact he)⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (h.symm_apply_apply z.val.2)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (h.apply_symm_apply z.val.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coverPullbackProjection_regular (f : C(X, Y)) (p : C(D, Y))
    (hp : Regular p) : Regular (coverPullbackProjection f p) := by
  intro a b hab
  have hpab :=
    a.property.symm.trans ((congrArg f hab).trans b.property)
  obtain ⟨h, hh, he⟩ := hp a.val.2 b.val.2 hpab
  refine ⟨coverPullbackDeck f p h hh, fun _ => rfl, ?_⟩
  apply Subtype.ext
  exact Prod.ext hab he

def coverPullbackIdentity (p : C(D, Y)) : CoverPullback (ContinuousMap.id Y) p ≃ₜ D where
  toFun := coverPullbackMap (ContinuousMap.id Y) p
  invFun d := ⟨(p d, d), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := (coverPullbackMap (ContinuousMap.id Y) p).continuous
  continuous_invFun := (p.continuous.prodMk continuous_id).subtype_mk _

def coverPullbackComposition {Z : Type} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (p : C(D, Z)) :
    CoverPullback f (coverPullbackProjection g p) ≃ₜ CoverPullback (g.comp f) p where
  toFun z := ⟨(z.val.1, z.val.2.val.2),
    (congrArg g z.property).trans z.val.2.property⟩
  invFun z := ⟨(z.val.1, ⟨(f z.val.1, z.val.2), z.property⟩), rfl⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact Prod.ext z.property rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
end

section
open scoped unitInterval Topology
variable {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
def coverPullbackHomotopyLift {f₀ f₁ : C(X, Y)} (p : C(D, Y)) (hp : IsCoveringMap p)
    (H : f₀.Homotopy f₁) : C(I × CoverPullback f₀ p, D) :=
  hp.liftHomotopy
    (H.toContinuousMap.comp ⟨fun tz => (tz.1, tz.2.val.1),
      continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))⟩)
    (coverPullbackMap f₀ p) (fun z => (H.apply_zero z.val.1).trans z.property)

theorem coverPullbackHomotopyLift_lifts {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (t : I) (z : CoverPullback f₀ p) :
    p (coverPullbackHomotopyLift p hp H (t, z)) = H (t, z.val.1) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, z)

@[simp] theorem coverPullbackHomotopyLift_zero {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (z : CoverPullback f₀ p) :
    coverPullbackHomotopyLift p hp H (0, z) = z.val.2 :=
  hp.liftHomotopy_zero _ _ _ z

def coverPullbackTransport {f₀ f₁ : C(X, Y)} (p : C(D, Y)) (hp : IsCoveringMap p)
    (H : f₀.Homotopy f₁) : C(CoverPullback f₀ p, CoverPullback f₁ p) where
  toFun z := ⟨(z.val.1, coverPullbackHomotopyLift p hp H (1, z)),
    (H.apply_one z.val.1).symm.trans (coverPullbackHomotopyLift_lifts p hp H 1 z).symm⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((coverPullbackHomotopyLift p hp H).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _

theorem coverPullbackTransport_symm_apply {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) (z : CoverPullback f₀ p) :
    coverPullbackTransport p hp H.symm (coverPullbackTransport p hp H z) = z := by
  let z₁ := coverPullbackTransport p hp H z
  let R := fun t => coverPullbackHomotopyLift p hp H (unitInterval.symm t, z)
  let T := fun t => coverPullbackHomotopyLift p hp H.symm (t, z₁)
  have hR : Continuous R := (coverPullbackHomotopyLift p hp H).continuous.comp
    (unitInterval.continuous_symm.prodMk continuous_const)
  have hT : Continuous T := (coverPullbackHomotopyLift p hp H.symm).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hproj : p ∘ R = p ∘ T := by
    funext t
    change p (coverPullbackHomotopyLift p hp H (unitInterval.symm t, z)) =
      p (coverPullbackHomotopyLift p hp H.symm (t, z₁))
    rw [coverPullbackHomotopyLift_lifts, coverPullbackHomotopyLift_lifts]
    rfl
  have hzero : R 0 = T 0 := by aesop
  have he := congrFun (hp.eq_of_comp_eq hR hT hproj 0 hzero) 1
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change coverPullbackHomotopyLift p hp H.symm (1, z₁) = z.val.2
  change coverPullbackHomotopyLift p hp H (unitInterval.symm 1, z) =
    coverPullbackHomotopyLift p hp H.symm (1, z₁) at he
  simp_all

def coverPullbackHomotopyHomeomorph {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) : CoverPullback f₀ p ≃ₜ CoverPullback f₁ p where
  toFun := coverPullbackTransport p hp H
  invFun := coverPullbackTransport p hp H.symm
  left_inv := coverPullbackTransport_symm_apply p hp H
  right_inv z := by
    simpa using
      coverPullbackTransport_symm_apply p hp H.symm z
  continuous_toFun := (coverPullbackTransport p hp H).continuous
  continuous_invFun := (coverPullbackTransport p hp H.symm).continuous

def coverPullbackMapHomotopy {f₀ f₁ : C(X, Y)} (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f₀.Homotopy f₁) :
    ContinuousMap.Homotopy (coverPullbackMap f₀ p)
      ((coverPullbackMap f₁ p).comp (coverPullbackTransport p hp H)) where
  toContinuousMap := coverPullbackHomotopyLift p hp H
  map_zero_left := coverPullbackHomotopyLift_zero p hp H
  map_one_left _ := rfl

def coverPullbackMapEquivOfHomotopicId (f : C(Y, Y)) (p : C(D, Y))
    (hp : IsCoveringMap p) (H : f.Homotopy (ContinuousMap.id Y)) :
    ContinuousMap.HomotopyEquiv (CoverPullback f p) D := by
  let E := ((coverPullbackHomotopyHomeomorph p hp H).trans (coverPullbackIdentity p)).toHomotopyEquiv
  have h : (coverPullbackMap f p).Homotopic E.toFun := ⟨coverPullbackMapHomotopy p hp H⟩
  exact {
    toFun := coverPullbackMap f p
    invFun := E.invFun
    left_inv := ((ContinuousMap.Homotopic.refl E.invFun).comp h).trans E.left_inv
    right_inv := (h.comp (ContinuousMap.Homotopic.refl E.invFun)).trans E.right_inv }

/-- The projection from the pullback to the original total space is a
homotopy equivalence when the base map is. Two-of-six avoids imposing any
coherence or stationarity condition on the given base homotopies. -/
def coverPullbackMapHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (p : C(D, Y)) (hp : IsCoveringMap p) :
    ContinuousMap.HomotopyEquiv (CoverPullback e.toFun p) D := by
  let q := coverPullbackProjection e.toFun p
  have hq := coverPullbackProjection_isCoveringMap e.toFun p hp
  let r := coverPullbackProjection e.invFun q
  let f := coverPullbackMap e.toFun r
  let g := coverPullbackMap e.invFun q
  let h := coverPullbackMap e.toFun p
  let E := (coverPullbackComposition e.toFun e.invFun q).toHomotopyEquiv.trans
    (coverPullbackMapEquivOfHomotopicId (e.invFun.comp e.toFun) q hq
      (Classical.choice e.left_inv))
  let F := (coverPullbackComposition e.invFun e.toFun p).toHomotopyEquiv.trans
    (coverPullbackMapEquivOfHomotopicId (e.toFun.comp e.invFun) p hp
      (Classical.choice e.right_inv))
  have hE : E.toFun = g.comp f := rfl
  have hF : F.toFun = h.comp g := rfl
  exact ContinuousMap.HomotopyEquiv.twoOfSixRight f g h E hE F hF
end

section
theorem connectedSpace_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : ConnectedSpace X := by
  let y₀ : Y := Classical.choice inferInstance
  let H := Classical.choice e.left_inv
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨e.invFun y₀, Set.eq_univ_of_forall fun x => ?_⟩
  have hi :=
    (isConnected_range e.invFun.continuous).subset_connectedComponent
      ⟨y₀, rfl⟩ ⟨e.toFun x, rfl⟩
  have hc : Continuous (fun t => H (t, x)) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have hx :=
    (isConnected_range hc).subset_connectedComponent
      ⟨0, H.apply_zero x⟩ ⟨1, H.apply_one x⟩
  rw [connectedComponent_eq hi]
  exact hx

/-- Pull an actual connected acyclic regular covering back along a homotopy
equivalence of the bases. No local connectedness or CW structure is needed
on the total space of the given covering. -/
theorem hasAcyclicRegularCover_of_homotopyEquiv (K L : TwoComplex)
    (e : ContinuousMap.HomotopyEquiv K L) (h : HasAcyclicRegularCover L) :
    HasAcyclicRegularCover K := by
  obtain ⟨D, tD, p, hp, hsurj, hconn, hreg, hac⟩ := h
  letI : TopologicalSpace D := tD
  letI : ConnectedSpace D := hconn
  let P := CoverPullback e.toFun p
  let E := coverPullbackMapHomotopyEquiv e p hp
  refine ⟨P, inferInstance, coverPullbackProjection e.toFun p,
    coverPullbackProjection_isCoveringMap e.toFun p hp,
    coverPullbackProjection_surjective e.toFun p hsurj, ?_,
    coverPullbackProjection_regular e.toFun p hreg, ?_⟩
  · exact connectedSpace_of_homotopyEquiv E
  · exact (acyclic_iff_of_homotopyEquiv E).mpr hac
end

section
open scoped unitInterval Topology
variable {X Y Z : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
theorem killsPi2_precompose (f : C(X, Y)) (g : C(Y, Z)) (hg : KillsPi2 g) :
    KillsPi2 (g.comp f) := by
  intro x p
  exact hg (f x) (mapSquare f p)

theorem killsPi2_postcompose (f : C(X, Y)) (g : C(Y, Z)) (hf : KillsPi2 f) :
    KillsPi2 (g.comp f) := by
  intro x p
  have h := mapSquare_homotopic g (hf x p)
  tauto

/-- An ordinary homotopy preserves the vanishing of the induced second homotopy map. -/
theorem killsPi2_of_homotopic {f g : C(X, Y)} (hfg : f.Homotopic g)
    (hg : KillsPi2 g) : KillsPi2 f := by
  obtain ⟨H⟩ := hfg
  intro x p
  obtain ⟨G⟩ := hg x p
  have hz₀ : (fun _ => (0 : I)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  let F : ContinuousMap.HomotopyWith (mapSquare f p).val (mapSquare g p).val
      SquareConstantBoundary := {
    toHomotopy := H.compContinuousMap p.val
    prop' := by
      intro t z hz
      change H (t, p z) = H (t, p (fun _ => 0))
      rw [GenLoop.boundary p z hz, GenLoop.boundary p _ hz₀] }
  let G' : ContinuousMap.HomotopyWith (mapSquare g p).val
      (ContinuousMap.const _ (g x)) SquareConstantBoundary := {
    toHomotopy := G.toHomotopy
    prop' := by
      intro t z hz
      erw [G.eq_fst t hz, G.eq_fst t hz₀]
      exact (GenLoop.boundary (mapSquare g p) z hz).trans
        (GenLoop.boundary (mapSquare g p) _ hz₀).symm }
  exact genLoop_null_of_movingBoundary (mapSquare f p) (F.trans G')

theorem killsPi2_homotopic_iff {f g : C(X, Y)} (hfg : f.Homotopic g) :
    KillsPi2 f ↔ KillsPi2 g :=
  ⟨killsPi2_of_homotopic hfg.symm, killsPi2_of_homotopic hfg⟩

/-- A homotopy equivalence in the target reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_postcomp_iff (e : ContinuousMap.HomotopyEquiv Y Z)
    (f : C(X, Y)) : KillsPi2 (e.toFun.comp f) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_postcompose (e.toFun.comp f) e.invFun h
    have hh : ((e.invFun.comp e.toFun).comp f).Homotopic f := by
      simpa using e.left_inv.comp (ContinuousMap.Homotopic.refl f)
    exact (killsPi2_homotopic_iff hh).mp hk
  · exact killsPi2_postcompose f e.toFun

/-- A homotopy equivalence in the source reflects the based-square zero condition. -/
theorem killsPi2_homotopyEquiv_precomp_iff (e : ContinuousMap.HomotopyEquiv X Y)
    (f : C(Y, Z)) : KillsPi2 (f.comp e.toFun) ↔ KillsPi2 f := by
  constructor
  · intro h
    have hk := killsPi2_precompose e.invFun (f.comp e.toFun) h
    have hh : (f.comp (e.toFun.comp e.invFun)).Homotopic f := by
      simpa using (ContinuousMap.Homotopic.refl f).comp e.right_inv
    exact (killsPi2_homotopic_iff hh).mp hk
  · exact killsPi2_precompose e.toFun f

/-- The zero condition is transported across a homotopy-commutative square whose
vertical maps are genuine homotopy equivalences. -/
theorem killsPi2_homotopyEquiv_square_iff {X' Y' : Type}
    [TopologicalSpace X'] [TopologicalSpace Y']
    (e : ContinuousMap.HomotopyEquiv X X') (d : ContinuousMap.HomotopyEquiv Y Y')
    f g
    (h : (g.comp e.toFun).Homotopic (d.toFun.comp f)) :
    KillsPi2 g ↔ KillsPi2 f := by grind [killsPi2_homotopyEquiv_precomp_iff, killsPi2_homotopic_iff, killsPi2_homotopyEquiv_postcomp_iff]
end

section
open Topology
structure CWCellEmbedding (K L : TwoComplex) where
  map : C(K, L)
  closedEmbedding : IsClosedEmbedding map
  cellIndex : ∀ m, RelCWComplex.cell (Set.univ : Set K) m ↪
    RelCWComplex.cell (Set.univ : Set L) m
  openCell_image : ∀ m j,
    map '' CWComplex.openCell (C := (Set.univ : Set K)) m j =
      CWComplex.openCell (C := (Set.univ : Set L)) m (cellIndex m j)

namespace CWCellEmbedding

variable {K L M : TwoComplex}

def refl (K : TwoComplex) : CWCellEmbedding K K where
  map := ContinuousMap.id K
  closedEmbedding := IsClosedEmbedding.id
  cellIndex _ := Function.Embedding.refl _
  openCell_image _ _ := Set.image_id _

def comp (g : CWCellEmbedding L M) (f : CWCellEmbedding K L) : CWCellEmbedding K M where
  map := g.map.comp f.map
  closedEmbedding := g.closedEmbedding.comp f.closedEmbedding
  cellIndex m := (f.cellIndex m).trans (g.cellIndex m)
  openCell_image m j := by
    change (g.map ∘ f.map) '' _ = _
    rw [Set.image_comp, f.openCell_image, g.openCell_image]
    rfl

/-- The image has the CW subcomplex structure specified by the actual
cell images, not by a separately chosen CW decomposition of the range. -/
def imageSubcomplex (e : CWCellEmbedding K L) : CWComplex.Subcomplex (Set.univ : Set L) where
  carrier := Set.range e.map
  I m := Set.range (e.cellIndex m)
  closed' := e.closedEmbedding.isClosed_range
  union' := by
    rw [Set.empty_union]
    ext z
    constructor
    · intro hz
      obtain ⟨m, ⟨j, hj⟩, hz⟩ := by simpa only [Set.mem_iUnion] using hz
      obtain ⟨j, rfl⟩ := hj
      rw [← e.openCell_image] at hz
      exact Set.image_subset_range _ _ hz
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell (Set.univ : Set K) m,
          CWComplex.openCell (C := (Set.univ : Set K)) m j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        trivial
      obtain ⟨m, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨⟨e.cellIndex m j, ⟨j, rfl⟩⟩, ?_⟩⟩
      rw [← e.openCell_image]
      exact ⟨x, hj, rfl⟩

def imageHomeomorph (e : CWCellEmbedding K L) : K ≃ₜ (e.imageSubcomplex : Set L) :=
  e.closedEmbedding.isEmbedding.toHomeomorph


def imageCellEquiv (e : CWCellEmbedding K L) (m : ℕ) :
    RelCWComplex.cell (Set.univ : Set K) m ≃
      {j : RelCWComplex.cell (Set.univ : Set L) m // j ∈ e.imageSubcomplex.I m} :=
  Equiv.ofInjective (e.cellIndex m) (e.cellIndex m).injective

theorem initialIdentification (e : CWCellEmbedding K L) :
    InitialIdentification e.imageSubcomplex e.imageHomeomorph := by
  intro m
  exact ⟨e.imageCellEquiv m, e.openCell_image m⟩

theorem image_connectedSpace (e : CWCellEmbedding K L) :
    ConnectedSpace (e.imageSubcomplex : Set L) :=
  e.imageHomeomorph.surjective.connectedSpace e.imageHomeomorph.continuous

end CWCellEmbedding

/-- Each actual cellular disk extension supplies a closed embedding
retaining every original cell, for use in subsequent extensions. -/
def diskAttachmentCellEmbedding (K : TwoComplex) {J : Type}
    (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
    (r : C(FiniteChains.RelativeAttachment.BoundaryFamily J (Fin n → ℝ), K)) (x₀ : K)
    (hb : FiniteChains.RelativeAttachment.FiniteLowerBoundary n r) :
    CWCellEmbedding K (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) where
  map := ⟨FiniteChains.RelativeAttachment.old r
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion J (Fin n → ℝ)),
    FiniteChains.RelativeAttachment.old_continuous _ _⟩
  closedEmbedding := FiniteChains.RelativeAttachment.old_isClosedEmbedding r _ r.continuous
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))
  cellIndex _ := ⟨Sum.inl, Sum.inl_injective⟩
  openCell_image :=
    FiniteChains.RelativeAttachment.attachment_old_openCell n r r.continuous x₀ hb

/-- A finite compatible family of embeddings yields the original chain
statement in the chosen common ambient two-complex. -/
theorem hasChain_of_cellEmbeddings {n} (K : Fin (n + 1) → TwoComplex) L
    (e : ∀ i, CWCellEmbedding (K i) L)
    (f : ∀ i : Fin n, C(K i.castSucc, K i.succ))
    (he : ∀ i : Fin n, (e i.succ).map.comp (f i) = (e i.castSucc).map)
    (hp : ∀ i : Fin n, ∃ x : K i.succ, (e i.succ).map x ∉ Set.range (e i.castSucc).map)
    (hk : ∀ i : Fin n, KillsPi2 (f i))
    finite (hfin : finite = true → FiniteCells L) :
    HasChain (K 0) n finite := by
  refine ⟨L, fun i => (e i).imageSubcomplex, (e 0).imageHomeomorph,
    (e 0).initialIdentification, hfin, fun i => (e i).image_connectedSpace, ?_⟩
  intro i
  have hs : Set.range (e i.castSucc).map ⊆ Set.range (e i.succ).map := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f i x, congrArg (fun g : C(K i.castSucc, L) => g x) (he i)⟩
  refine ⟨hs, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hp i
    intro heq
    apply hx
    change Set.range (e i.castSucc).map = Set.range (e i.succ).map at heq
    rw [heq]
    exact ⟨x, rfl⟩
  · apply (killsPi2_homotopyEquiv_square_iff
      (e i.castSucc).imageHomeomorph.toHomotopyEquiv
      (e i.succ).imageHomeomorph.toHomotopyEquiv (f i)
      ⟨Set.inclusion hs, continuous_inclusion hs⟩ ?_).mpr (hk i)
    have hsq :
        (⟨Set.inclusion hs, continuous_inclusion hs⟩ :
          C(((e i.castSucc).imageSubcomplex : Set L),
            ((e i.succ).imageSubcomplex : Set L))).comp
            (e i.castSucc).imageHomeomorph.toContinuousMap =
        (e i.succ).imageHomeomorph.toContinuousMap.comp (f i) := by
      apply ContinuousMap.ext
      intro x
      ext
      exact (congrArg (fun g : C(K i.castSucc, L) => g x) (he i)).symm
    exact hsq ▸ ContinuousMap.Homotopic.refl _
end

section
namespace CWCellEmbedding

variable {K : ℕ → TwoComplex} (f : ∀ i, CWCellEmbedding (K i) (K (i + 1)))

def chain i j (hij : i ≤ j) : CWCellEmbedding (K i) (K j) :=
  Nat.leRecOn (C := fun k => CWCellEmbedding (K i) (K k)) hij
    (fun {k} e => (f k).comp e) (refl (K i))

theorem chain_map_self i : (chain f i i le_rfl).map = ContinuousMap.id (K i) := by
  have he :=
    Nat.leRecOn_self (next := fun {k} e => (f k).comp e) (refl (K i))
  exact congrArg (fun q => q.map) he

theorem chain_map_succ_right i j hij :
    (chain f i (j + 1) (Nat.le_trans hij (Nat.le_succ j))).map =
      (f j).map.comp (chain f i j hij).map := by
  have he : chain f i (j + 1) (Nat.le_trans hij (Nat.le_succ j)) =
      (f j).comp (chain f i j hij) :=
    Nat.leRecOn_succ (next := fun {k} e => (f k).comp e) hij (refl (K i))
  aesop

theorem chain_map_step i j hij :
    (chain f i j (Nat.le_trans (Nat.le_succ i) hij)).map =
      (chain f (i + 1) j hij).map.comp (f i).map := by
  induction hij with
  | refl => simp [chain_map_self, chain_map_succ_right]
  | @step j hij ih =>
      rw [chain_map_succ_right f i j (Nat.le_trans (Nat.le_succ i) hij),
        chain_map_succ_right f (i + 1) j hij, ih]
      rfl

end CWCellEmbedding

theorem hasChain_of_successive_cellEmbeddings {K : ℕ → TwoComplex}
    (f : ∀ i, CWCellEmbedding (K i) (K (i + 1))) n
    (hp : ∀ i, i < n → ∃ x, x ∉ Set.range (f i).map)
    (hk : ∀ i, i < n → KillsPi2 (f i).map)
    finite (hfin : finite = true → FiniteCells (K n)) :
    HasChain (K 0) n finite := by
  let e (i : Fin (n + 1)) :=
    CWCellEmbedding.chain f i.val n (Nat.le_of_lt_succ i.isLt)
  apply hasChain_of_cellEmbeddings (fun i => K i.val) (K n)
    e (fun i => (f i.val).map) ?_ ?_ (fun i => hk i.val i.isLt) finite hfin
  · grind [CWCellEmbedding.chain_map_step]
  · intro i
    obtain ⟨x, hx⟩ := hp i.val i.isLt
    refine ⟨x, ?_⟩
    rintro ⟨y, hy⟩
    apply hx
    refine ⟨y, (e i.succ).closedEmbedding.injective ?_⟩
    have hs := congrArg (fun g => g y)
      (CWCellEmbedding.chain_map_step f i.val n i.isLt)
    exact hs.symm.trans hy
end

end Whitehead

section
/-! Replace the characteristic maps on an embedded subcomplex by the
literal transported maps of its given CW structure. All ambient open and
closed cells, and hence all subcomplexes, remain the same. This removes
the chart-compatibility ambiguity in InitialIdentification. Unverified. -/

open Topology Metric
namespace Whitehead.CWCellEmbedding
open FiniteChains
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

def recharacterizationMap n (j : RelCWComplex.cell (Set.univ : Set L) n) :
    PartialEquiv (Fin n → ℝ) L :=
  if hj : j ∈ Set.range (e.cellIndex n) then
    ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n (Classical.choose hj)
  else RelCWComplex.map (C := (Set.univ : Set L)) n j

theorem recharacterizationMap_old n j :
    recharacterizationMap e n (e.cellIndex n j) =
      ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n j := by simp [recharacterizationMap, Set.range]

theorem recharacterizationMap_open n j :
    recharacterizationMap e n j '' ball 0 1 = CWComplex.openCell (C := (Set.univ : Set L)) n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos hj, ClosedEmbeddingCW.imageCharacteristic_image]
    erw [e.openCell_image, Classical.choose_spec hj]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

theorem image_closedCell n j :
    e.map '' CWComplex.closedCell (C := (Set.univ : Set K)) n j =
      CWComplex.closedCell (C := (Set.univ : Set L)) n (e.cellIndex n j) := by
  rw [← CWComplex.closure_openCell_eq_closedCell,
    ← CWComplex.closure_openCell_eq_closedCell, ← e.openCell_image,
    e.closedEmbedding.closure_image_eq]

theorem recharacterizationMap_closed n j :
    recharacterizationMap e n j '' closedBall 0 1 =
      CWComplex.closedCell (C := (Set.univ : Set L)) n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos hj, ClosedEmbeddingCW.imageCharacteristic_image]
    erw [image_closedCell, Classical.choose_spec hj]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

def recharacterizedCW : CWComplex (Set.univ : Set L) where
  cell n := RelCWComplex.cell (Set.univ : Set L) n
  map := recharacterizationMap e
  source_eq := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_source _ _ _ _
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.source_eq n j
  continuousOn := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_continuousOn _ _ _ _
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn n j
  continuousOn_symm := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm _ _ _ _
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn_symm n j
  pairwiseDisjoint' := by
    intro a _ b _ hab
    change Disjoint (recharacterizationMap e a.1 a.2 '' ball 0 1)
      (recharacterizationMap e b.1 b.2 '' ball 0 1)
    rw [recharacterizationMap_open, recharacterizationMap_open]
    exact RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set L)) hab
  mapsTo' := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · let k := Classical.choose hj
      obtain ⟨I, hI⟩ := CWComplex.mapsTo' (C := (Set.univ : Set K)) n k
      refine ⟨fun m => (I m).map (e.cellIndex m), ?_⟩
      intro x hx
      obtain ⟨m, hm, a, ha, hy⟩ := by simpa only [Set.mem_iUnion] using hI hx
      simp only [Set.mem_iUnion]
      refine ⟨m, hm, e.cellIndex m a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [recharacterizationMap_closed, ← image_closedCell]
      refine ⟨RelCWComplex.map (C := (Set.univ : Set K)) n k x, hy, ?_⟩
      rw [recharacterizationMap, dif_pos hj]
      rfl
    · obtain ⟨I, hI⟩ := CWComplex.mapsTo' (C := (Set.univ : Set L)) n j
      refine ⟨I, ?_⟩
      intro x hx
      simp only [recharacterizationMap_closed]
      rw [recharacterizationMap, dif_neg hj]
      exact hI hx
  closed' := by
    intro A hA hclosed
    apply (CWComplex.closed (Set.univ : Set L) A hA).mpr
    intro n j
    simpa only [recharacterizationMap_closed] using hclosed n j
  union' := by
    simp only [recharacterizationMap_closed]
    exact CWComplex.union

def recharacterizedComplex : TwoComplex where
  space := L
  topology := L.topology
  hausdorff := L.hausdorff
  cw := recharacterizedCW e
  connected := L.connected
  dimension := L.dimension


def recharacterizedSubcomplex (D : CWComplex.Subcomplex (Set.univ : Set L)) :
    CWComplex.Subcomplex (Set.univ : Set (recharacterizedComplex e)) where
  carrier := D.carrier
  I := D.I
  closed' := D.closed
  union' := by
    change ∅ ∪ (⋃ m, ⋃ j : {j // j ∈ D.I m},
      recharacterizationMap e m j.val '' ball 0 1) = D.carrier
    simp only [recharacterizationMap_open]
    exact D.union

def recharacterizedEmbedding : CWCellEmbedding K (recharacterizedComplex e) where
  map := e.map
  closedEmbedding := e.closedEmbedding
  cellIndex := e.cellIndex
  openCell_image n j := (e.openCell_image n j).trans ((fun e n j => recharacterizationMap_open e n j) e n _).symm

theorem recharacterizedEmbedding_characteristic n
    j x :
    @CWComplex.map L L.topology Set.univ (recharacterizedCW e) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x) := by
  change recharacterizationMap e n (e.cellIndex n j) x = _
  rw [recharacterizationMap_old]
  rfl

end Whitehead.CWCellEmbedding

namespace Whitehead
variable {K L : TwoComplex} (C : CWComplex.Subcomplex (Set.univ : Set L))
  (e : K ≃ₜ (C : Set L)) (he : InitialIdentification C e)

def initialCellEmbedding : CWCellEmbedding K L where
  map := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
  closedEmbedding := C.closed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  cellIndex n := {
    toFun := fun j => (Classical.choose (he n) j).val
    inj' := fun _ _ hjk => (Classical.choose (he n)).injective (Subtype.ext hjk) }
  openCell_image n j := Classical.choose_spec (he n) j

theorem initialCellEmbedding_range : Set.range (initialCellEmbedding C e he).map = C := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Whitehead
end

section
/-! An embedding preserving characteristic maps identifies the literal
old graph, its intervals, and every original two-cell boundary with the
corresponding subcomplex data. Recharacterization supplies precisely this
hypothesis from the original InitialIdentification. Unverified source. -/

open Set Topology

namespace Whitehead.CWCellEmbedding
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

theorem skeleton_image n :
    e.map '' (CWComplex.skeletonLT (Set.univ : Set K) (n : ℕ∞) : Set K) =
      (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨e.imageCellEquiv m j, ?_⟩⟩⟩
    erw [← e.openCell_image]
    exact ⟨x, hj, rfl⟩
  · intro hy
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hy
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hy
    obtain ⟨a, ha⟩ := j.property
    change y ∈ CWComplex.openCell (C := (Set.univ : Set L)) m j.val at hj
    rw [← ha, ← e.openCell_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    refine ⟨x, ?_, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨a, hx⟩⟩⟩

theorem skeletonMap_mem n (x : SkeletonCarrier (Set.univ : Set K) n) :
    e.map x.val ∈ (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) :=
  (skeleton_image e n).subset ⟨x.val, x.property, rfl⟩

def skeletonMap (n : ℕ) :
    C(SkeletonCarrier (Set.univ : Set K) n, SkeletonCarrier (e.imageSubcomplex : Set L) n) where
  toFun x := ⟨e.map x.val, skeletonMap_mem e n x⟩
  continuous_toFun := (e.map.continuous.comp continuous_subtype_val).subtype_mk _

theorem skeletonMap_isEmbedding n : IsEmbedding (skeletonMap e n) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact e.closedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal

theorem skeletonMap_surjective n : Function.Surjective (skeletonMap e n) := by
  intro y
  have hy : y.val ∈ (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) := y.property
  rw [← skeleton_image] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  aesop

def skeletonHomeomorph n :
    SkeletonCarrier (Set.univ : Set K) n ≃ₜ SkeletonCarrier (e.imageSubcomplex : Set L) n :=
  (skeletonMap_isEmbedding e n).toHomeomorphOfSurjective (skeletonMap_surjective e n)

variable (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
  RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
    e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

def graphHom : Comb.Hom (originalGraph K) (subcomplexGraph e.imageSubcomplex) where
  onV := skeletonMap e 1
  onE := e.imageCellEquiv 1
  onF := Empty.elim
  src_onE j := Subtype.ext (hchart 1 j _)
  tgt_onE j := Subtype.ext (hchart 1 j _)
  base_onF f := nomatch f
  att_onF f := nomatch f

theorem graphHom_injective_V : Function.Injective (graphHom e hchart).onV :=
  (skeletonMap_isEmbedding e 1).injective

theorem graphHom_injective_E : Function.Injective (graphHom e hchart).onE :=
  (e.imageCellEquiv 1).injective

def graphDiskHomeomorph : DiskAttachment (originalGraphAttaching K) ≃ₜ
    DiskAttachment (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) :=
  ((skeletonAttachmentHomeomorph (Set.univ : Set K) 1).trans (skeletonHomeomorph e 2)).trans
    (skeletonAsDiskAttachment (e.imageSubcomplex : Set L) 1)

theorem graphDiskHomeomorph_skeleton x :
    skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1 (graphDiskHomeomorph e x) =
      skeletonMap e 2 (skeletonAttachmentHomeomorph (Set.univ : Set K) 1 x) :=
  (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).apply_symm_apply _

theorem graphDiskHomeomorph_old v :
    graphDiskHomeomorph e (old (originalGraphAttaching K) _ v) =
      old (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ((graphHom e hchart).onV v) := by
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  rw [graphDiskHomeomorph_skeleton]
  ext
  rfl

theorem graphDiskHomeomorph_cell j x :
    graphDiskHomeomorph e (cell (originalGraphAttaching K) _ ⟨j, x⟩) =
      cell (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ⟨(graphHom e hchart).onE j, x⟩ := by
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  rw [graphDiskHomeomorph_skeleton]
  ext
  change e.map ((skeletonAttachmentHomeomorph (Set.univ : Set K) 1 (cell _ _ ⟨j, x⟩)).val) =
    (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1 (cell _ _ ⟨e.imageCellEquiv 1 j, x⟩)).val
  rw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  exact (hchart 1 j x.val).symm

theorem graphDiskHomeomorph_edge j t :
    graphDiskHomeomorph e (graphEdgePath (originalGraphAttaching K) j t) =
      graphEdgePath (skeletonAttachingMap (e.imageSubcomplex : Set L) 1)
        ((graphHom e hchart).onE j) t :=
  graphDiskHomeomorph_cell e hchart j (ClassicalGraphModel.graphDiskHomeomorph t)

end Whitehead.CWCellEmbedding

namespace FiniteChains.ClassicalCW
open ClassicalGraphModel ClassicalSkeletonAttachment RelativeAttachment

def originalGraphCellBoundary (K : Whitehead.TwoComplex)
    (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (originalGraphAttaching K)) :=
  (skeletonAsDiskAttachment (Set.univ : Set K) 1).toContinuousMap.comp
    ((skeletonAttachingMap (Set.univ : Set K) 2).comp ⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk (σ := fun _ : RelCWComplex.cell (Set.univ : Set K) 2 => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩)

theorem originalGraphCellBoundary_word_exists K
    j :
    ∃ W : BoundaryWords (originalGraphAttaching K),
      (originalGraphCellBoundary K j).Homotopic W.boundaryMap := by
  letI := zeroSkeleton_discrete (X := K)
  exact boundaryMap_homotopic_boundaryWords (originalGraphAttaching K)
    (originalGraphAttaching K).continuous (originalGraphCellBoundary K j)

def fixedGraphWord (K : Whitehead.TwoComplex) (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    BoundaryWords (originalGraphAttaching K) :=
  Classical.choose (originalGraphCellBoundary_word_exists K j)

theorem fixedGraphWord_spec K
    j :
    (originalGraphCellBoundary K j).Homotopic (fixedGraphWord K j).boundaryMap :=
  Classical.choose_spec (originalGraphCellBoundary_word_exists K j)

end FiniteChains.ClassicalCW

namespace Whitehead.CWCellEmbedding
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)
  (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
    RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

include hchart in
theorem originalGraphCellBoundary_natural j :
    (graphDiskHomeomorph e).toContinuousMap.comp (originalGraphCellBoundary K j) =
      subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1).injective
  erw [graphDiskHomeomorph_skeleton]
  erw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  ext
  exact (hchart 2 j a.val).symm

theorem fixedGraphWord_transport j :
    (subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j)).Homotopic
      ((fixedGraphWord K j).map (graphHom e hchart)).boundaryMap := by
  letI := zeroSkeleton_discrete (X := K)
  letI := subcomplexZeroSkeleton_discrete e.imageSubcomplex
  have H := (ContinuousMap.Homotopic.refl (graphDiskHomeomorph e).toContinuousMap).comp
    (fixedGraphWord_spec K j)
  rw [originalGraphCellBoundary_natural e hchart] at H
  have he := BoundaryWords.boundaryMap_map (graphHom e hchart)
    (graphDiskHomeomorph e).toContinuousMap (graphDiskHomeomorph_old e hchart)
    (graphDiskHomeomorph_edge e hchart) (fixedGraphWord K j)
  rwa [he] at H

end Whitehead.CWCellEmbedding
end

/-! Homotopy invariance for arbitrary families of actual disk attachments.
All extension inputs are discharged by the explicit ball/cylinder maps.
The forward map retains the disk labels and is the given map on old points. -/


namespace FiniteChains.RelativeAttachment

variable (J E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def diskFamilyBoundarySet : Set (DiskFamily J E) :=
  SigmaSubspace (fun _ => {d : ClosedUnitBall E | ‖d.val‖ = 1})

theorem diskFamilyBoundarySet_isClosed : IsClosed (diskFamilyBoundarySet J E) :=
  sigmaSubspace_isClosed _ (fun _ =>
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const)


def diskFamilyBoundaryHomeomorph : BoundaryFamily J E ≃ₜ diskFamilyBoundarySet J E :=
  (boundaryFamilyInclusion_isClosedEmbedding J E).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((by
                            ext d
                            exact boundaryFamilyInclusion_range J E d)))


variable {J E}
variable {P K : Type u} [TopologicalSpace P] [TopologicalSpace K]

/-- The actual homotopy equivalence after attaching an arbitrary family
of disks along a homotopy equivalence of the old spaces. -/
def diskAttachmentBaseChangeHomotopyEquiv (r : C(BoundaryFamily J E, P))
    (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r) (DiskAttachment (e.toFun ∘ r)) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam (e.toFun ∘ r) (boundaryFamilyInclusion J E) hi S b hb
  let a : C(S, P) := r.comp b.symm.toContinuousMap
  let H := attachmentBaseChangeHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J) a e
  exact (R₀.toHomotopyEquiv.trans H).trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_old
    (r : C(BoundaryFamily J E, P)) (e : ContinuousMap.HomotopyEquiv P K) (p : P) :
    diskAttachmentBaseChangeHomotopyEquiv r e (old r (boundaryFamilyInclusion J E) p) =
      old (e.toFun ∘ r) (boundaryFamilyInclusion J E) (e p) := rfl

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_cell
    (r : C(BoundaryFamily J E, P)) (e : ContinuousMap.HomotopyEquiv P K)
    (d : DiskFamily J E) :
    diskAttachmentBaseChangeHomotopyEquiv r e (cell r (boundaryFamilyInclusion J E) d) =
      cell (e.toFun ∘ r) (boundaryFamilyInclusion J E) d := by
  simp only [diskAttachmentBaseChangeHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans,
    ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.toHomotopyEquiv, attachmentBoundaryReparam_cell]
  let R := attachmentBoundaryReparam (e.toFun ∘ r) (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) (fun _ => rfl)
  exact (congrArg R.symm
    (attachmentBaseMap_cell (r.comp (diskFamilyBoundaryHomeomorph J E).symm.toContinuousMap)
      Subtype.val Subtype.val_injective e.toFun d)).trans
    (attachmentBoundaryReparam_symm_cell (e.toFun ∘ r) (boundaryFamilyInclusion J E)
      (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      (diskFamilyBoundarySet J E) (diskFamilyBoundaryHomeomorph J E) (fun _ => rfl) d)

/-- Moving all attaching maps through specified homotopies gives an actual
equivalence which is the identity on the old space. This permits cellular
representatives to be chosen after changing the base. -/
def diskAttachingHomotopyEquiv (r₀ r₁ : C(BoundaryFamily J E, P))
    (H : r₀.Homotopy r₁) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r₀) (DiskAttachment r₁) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r₀ (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam r₁ (boundaryFamilyInclusion J E) hi S b hb
  let E' := attachingHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J)
    (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
    (H.compContinuousMap b.symm.toContinuousMap)
  exact (R₀.toHomotopyEquiv.trans E').trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachingHomotopyEquiv_old (r₀ r₁ : C(BoundaryFamily J E, P))
    (H : r₀.Homotopy r₁) (p : P) :
    diskAttachingHomotopyEquiv r₀ r₁ H (old r₀ (boundaryFamilyInclusion J E) p) =
      old r₁ (boundaryFamilyInclusion J E) p := rfl

end FiniteChains.RelativeAttachment

namespace Whitehead

end Whitehead

namespace FiniteChains.SingularPrism
open TopologicalSingular
open scoped unitInterval
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)

theorem prism_one_single_eq_zero_of_constant tau r y
    (h : ∀ t, ∀ z, H (t, tau z) = y) : prism H 1 (Finsupp.single tau r) = 0 := by
  have hs (i : Fin 2) : simplex H tau i = ContinuousMap.const (Domain 2) y := by
    apply ContinuousMap.ext
    intro z
    exact h _ _
  rw [prism_single, altSum, Fin.sum_univ_two]
  simp_all

theorem prism_one_eq_zero_of_constant_on A y
    (hH : ∀ t, ∀ a ∈ A, H (t, a) = y) {c} (hc : c ∈ subChains A 1) :
    prism H 1 c = 0 := by
  obtain ⟨b, rfl⟩ := hc
  induction b using Finsupp.induction_linear with
  | single tau r =>
    rw [TopologicalSingular.map_single]
    exact prism_one_single_eq_zero_of_constant H _ r y (fun t z => hH t _ (tau z).property)

  | _ => simp_all
end FiniteChains.SingularPrism

namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

/-- An actual homotopy relative to the square boundary gives an explicit
singular three-chain between the associated two-cycles. -/
theorem squareCycle_homotopic_difference_bounds {p q : GenLoop (Fin 2) X x}
    (h : GenLoop.Homotopic p q) :
    squareCycle q - squareCycle p ∈ LinearMap.range (boundary 2) := by
  obtain ⟨H⟩ := h
  refine ⟨SingularPrism.prism H.toHomotopy 2 squareFundamentalChain, ?_⟩
  have he := SingularPrism.prism_identity_succ H.toHomotopy 1 squareFundamentalChain
  have hz := SingularPrism.prism_one_eq_zero_of_constant_on H.toHomotopy
    (Cube.boundary (Fin 2)) x
    (fun t a ha => (H.eq_fst t ha).trans (GenLoop.boundary p a ha))
    squareFundamentalChain_boundary_supported
  aesop

theorem squareCycle_map {Y : Type} [TopologicalSpace Y] {X : Type} [TopologicalSpace X]
    (f : C(X, Y)) {x : X} (p : GenLoop (Fin 2) X x) :
    squareCycle (Whitehead.mapSquare f p) = map f 2 (squareCycle p) := by
  change map (f.comp p.val) 2 squareFundamentalChain = _
  rw [map_comp, LinearMap.comp_apply]
  rfl

end FiniteChains.TopologicalSingular

namespace FiniteChains.ClassicalGraphModel
section
open RelativeAttachment
open scoped unitInterval Topology
def roseAttaching (A : Type) : C(BoundaryFamily A (Fin 1 → ℝ), PUnit) :=
  ContinuousMap.const _ PUnit.unit

abbrev Rose (A : Type) := DiskAttachment (roseAttaching A)

def roseVertex (A : Type) : Rose A :=
  old (roseAttaching A) (boundaryFamilyInclusion A _) PUnit.unit

variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))

def nonTreeAttaching : C(BoundaryFamily {j : J // ¬T.isTree j} (Fin 1 → ℝ), TreeSpace r T) :=
  ⟨partitionRestAttaching r T.isTree, partitionRestAttaching_continuous r T.isTree hr⟩

/-- The concrete graph-to-rose equivalence. Its only combinatorial input is
the genuine spanning tree, whose contraction is constructed above. -/
def graphRoseHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (DiskAttachment r) (Rose {j : J // ¬T.isTree j}) :=
  (diskAttachmentPartitionHomeomorph r T.isTree).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T) (treeHomotopyEquivPUnit r T))

@[simp] theorem graphRoseHomotopyEquiv_old v :
    graphRoseHomotopyEquiv r hr T (old r (boundaryFamilyInclusion J _) v) =
      roseVertex {j : J // ¬T.isTree j} := rfl

@[simp] theorem graphRoseHomotopyEquiv_treeCell
    (d : DiskFamily {j : J // T.isTree j} (Fin 1 → ℝ)) :
    graphRoseHomotopyEquiv r hr T
      (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩) =
      roseVertex {j : J // ¬T.isTree j} := by
  change diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T)
      (treeHomotopyEquivPUnit r T)
      (partitionRegroup r T.isTree (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩)) = _
  rw [partitionRegroup_firstCell r T.isTree d]
  exact diskAttachmentBaseChangeHomotopyEquiv_old (nonTreeAttaching r hr T)
    (treeHomotopyEquivPUnit r T)
    (cell (partitionFirstAttaching r T.isTree)
      (boundaryFamilyInclusion {j : J // T.isTree j} (Fin 1 → ℝ)) d)

@[simp] theorem graphRoseHomotopyEquiv_nonTreeCell
    (d : DiskFamily {j : J // ¬T.isTree j} (Fin 1 → ℝ)) :
    graphRoseHomotopyEquiv r hr T
      (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩) =
      cell (roseAttaching {j : J // ¬T.isTree j})
        (boundaryFamilyInclusion {j : J // ¬T.isTree j} _) d := by
  change diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T)
      (treeHomotopyEquivPUnit r T)
      (partitionRegroup r T.isTree (cell r (boundaryFamilyInclusion J _) ⟨d.1.val, d.2⟩)) = _
  rw [partitionRegroup_restCell r T.isTree d]
  exact diskAttachmentBaseChangeHomotopyEquiv_cell (nonTreeAttaching r hr T)
    (treeHomotopyEquivPUnit r T) d

theorem graphRoseHomotopyEquiv_treePath (j : {j : J // T.isTree j}) (t : I) :
    graphRoseHomotopyEquiv r hr T (graphEdgePath r j.val t) =
      roseVertex {j : J // ¬T.isTree j} :=
  graphRoseHomotopyEquiv_treeCell r hr T ⟨j, graphDiskHomeomorph t⟩
end

section
open RelativeAttachment
variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  [DiscreteTopology V] [DiscreteTopology W]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W) (hs : Continuous s)
  (T : Comb.SpanningTree (graphCx r)) (U : Comb.SpanningTree (graphCx s))
  (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)
def graphNonTreeMap : {j : J // ¬T.isTree j} → {k : K // ¬U.isTree k} :=
  fun j => ⟨h.onE j.val, fun hu => j.property ((ht j.val).mp hu)⟩

def graphRoseCombinatorialMap :
    Comb.Hom (graphCx (roseAttaching {j : J // ¬T.isTree j}))
      (graphCx (roseAttaching {k : K // ¬U.isTree k})) where
  onV := id
  onE := graphNonTreeMap r s T U h ht
  onF := Empty.elim
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

def graphRoseMap : C(Rose {j : J // ¬T.isTree j}, Rose {k : K // ¬U.isTree k}) :=
  diskFamilyMap (roseAttaching _) (roseAttaching _) (ContinuousMap.id PUnit)
    (graphNonTreeMap r s T U h ht) (fun _ _ => rfl)

theorem graphRoseHomotopyEquiv_natural f
    (hv : ∀ v, f (old r (boundaryFamilyInclusion J _) v) =
      old s (boundaryFamilyInclusion K _) (h.onV v))
    (he : ∀ j x, f (cell r (boundaryFamilyInclusion J _) ⟨j, x⟩) =
      cell s (boundaryFamilyInclusion K _) ⟨h.onE j, x⟩) :
    (graphRoseMap r s T U h ht).comp (graphRoseHomotopyEquiv r hr T).toFun =
      (graphRoseHomotopyEquiv s hs U).toFun.comp f := by
  apply hom_ext r (boundaryFamilyInclusion J (Fin 1 → ℝ))
  · aesop
  · rintro ⟨j, x⟩
    change graphRoseMap r s T U h ht (graphRoseHomotopyEquiv r hr T (cell _ _ ⟨j, x⟩)) =
      graphRoseHomotopyEquiv s hs U (f (cell _ _ ⟨j, x⟩))
    rw [he]
    by_cases hj : T.isTree j
    · have hk := (ht j).mpr hj
      rw [graphRoseHomotopyEquiv_treeCell r hr T ⟨⟨j, hj⟩, x⟩,
        graphRoseHomotopyEquiv_treeCell s hs U ⟨⟨h.onE j, hk⟩, x⟩]
      rfl
    · have hk := fun hk => hj ((ht j).mp hk)
      rw [graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨j, hj⟩, x⟩,
        graphRoseHomotopyEquiv_nonTreeCell s hs U ⟨⟨h.onE j, hk⟩, x⟩]
      exact diskFamilyMap_cell (roseAttaching _) (roseAttaching _) (ContinuousMap.id PUnit)
        (graphNonTreeMap r s T U h ht) (fun _ _ => rfl) ⟨j, hj⟩ x
end

section
open RelativeAttachment ContinuousEdgeWords
open scoped unitInterval
variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))
def treeLetters : List (J × Bool) → List ({j : J // ¬T.isTree j} × Bool)
  | [] => []
  | g :: l => if h : T.isTree g.1 then treeLetters l
      else (⟨g.1, h⟩, g.2) :: treeLetters l

theorem treeLetters_append l m :
    treeLetters r T (l ++ m) = treeLetters r T l ++ treeLetters r T m := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    by_cases h : T.isTree g.1 <;> simp [List.cons_append, treeLetters, h, ih, List.cons_append]

theorem treeLetters_revPath l :
    treeLetters r T (Comb.revPath (X := graphCx r) l) =
      Comb.revPath (X := graphCx (roseAttaching {j : J // ¬T.isTree j})) (treeLetters r T l) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [Comb.revPath_cons (X := graphCx r), treeLetters_append, ih]
    by_cases h : T.isTree g.1
    · simp_all [treeLetters, Comb.revGerm]
    · simp [treeLetters, Comb.revGerm, h, Comb.revPath, List.reverse_cons, List.map_cons]

theorem treeLetters_mk (l : List (J × Bool)) :
    FreeGroup.mk (treeLetters r T l) = Comb.SpanningTree.pathWord T l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    by_cases h : T.isTree g.1
    · rw [treeLetters, dif_pos h, Comb.SpanningTree.pathWord_cons T g l,
        Comb.SpanningTree.germWord_of_isTree T h, one_mul, ih]
    · rw [treeLetters, dif_neg h, Comb.SpanningTree.pathWord_cons]
      change FreeGroup.mk ([(⟨g.1, h⟩, g.2)] ++ treeLetters r T l) = _
      rw [← FreeGroup.mul_mk, ih]
      congr 1
      cases g with
      | mk j o => cases o <;> simp [Comb.SpanningTree.germWord, dif_neg h] <;> rfl

theorem rose_word_isPath {A : Type} l :
    Comb.IsPath (graphCx (roseAttaching A)).src (graphCx (roseAttaching A)).tgt l
      PUnit.unit PUnit.unit := by
  induction l with
  | nil => rfl
  | cons g l ih => tauto

def treeRoseWordPath (l : List (J × Bool)) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  realize _ _ (old (roseAttaching _) _) (graphEdgePath (roseAttaching _))
    (treeLetters r T l) (rose_word_isPath _)

def collapsedWordPath (l : List (J × Bool)) {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) l a b) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  ((realize _ _ (old r _) (graphEdgePath r) l hl).map
    (graphRoseHomotopyEquiv r hr T).continuous).cast
      (graphRoseHomotopyEquiv_old r hr T a).symm
      (graphRoseHomotopyEquiv_old r hr T b).symm

def collapsedGermPath (g : J × Bool) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  ((graphGermPath r g).map (graphRoseHomotopyEquiv r hr T).continuous).cast
    (graphRoseHomotopyEquiv_old r hr T _).symm
    (graphRoseHomotopyEquiv_old r hr T _).symm

theorem collapsedGermPath_tree (g : J × Bool) (h : T.isTree g.1) :
    collapsedGermPath r hr T g = Path.refl _ := by
  apply Path.ext
  funext t
  cases g with
  | mk j o =>
    cases o <;> exact graphRoseHomotopyEquiv_treePath r hr T ⟨j, h⟩ _

theorem collapsedGermPath_nonTree g h :
    collapsedGermPath r hr T g =
      germPath (graphSrc (roseAttaching _)) (graphTgt (roseAttaching _))
        (old (roseAttaching _) _) (graphEdgePath (roseAttaching _)) (⟨g.1, h⟩, g.2) := by
  apply Path.ext
  funext t
  cases g with
  | mk j o =>
    cases o <;> exact graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨j, h⟩, graphDiskHomeomorph _⟩

theorem collapsedWordPath_cons (g : J × Bool) (l : List (J × Bool)) {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) (g :: l) a b) :
    collapsedWordPath r hr T (g :: l) hl =
      (collapsedGermPath r hr T g).trans (collapsedWordPath r hr T l hl.2) := by
  apply Path.ext
  funext t
  simp [collapsedWordPath, collapsedGermPath, realize, Path.cast_coe,
    Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · cases g with | mk j o => cases o <;> rfl
  · rfl

theorem collapsedWordPath_homotopic_treeWord (l : List (J × Bool)) {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) l a b) :
    (collapsedWordPath r hr T l hl).Homotopic (treeRoseWordPath r T l) := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    rw [collapsedWordPath_cons]
    by_cases hg : T.isTree g.1
    · rw [collapsedGermPath_tree r hr T g hg]
      have ht : treeRoseWordPath r T (g :: l) = treeRoseWordPath r T l := by
        simp only [treeRoseWordPath, treeLetters, dif_pos hg]
      rw [ht]
      exact ((Path.Homotopic.refl _).hcomp (ih hl.2)).trans (Path.Homotopic.refl_trans _)
    · rw [collapsedGermPath_nonTree r hr T g hg]
      have ht : treeRoseWordPath r T (g :: l) =
          (germPath (graphSrc (roseAttaching _)) (graphTgt (roseAttaching _))
            (old (roseAttaching _) _) (graphEdgePath (roseAttaching _))
              (⟨g.1, hg⟩, g.2)).trans (treeRoseWordPath r T l) := by
        simp only [treeRoseWordPath, treeLetters, dif_neg hg, realize]
        rfl
      rw [ht]
      exact (Path.Homotopic.refl _).hcomp (ih hl.2)
end

section
open RelativeAttachment
open scoped unitInterval
variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))
def BoundaryWords.eraseTree (W : BoundaryWords r) :
    BoundaryWords (roseAttaching {j : J // ¬T.isTree j}) where
  vertex := fun _ => PUnit.unit
  word s := treeLetters r T (W.word s)
  isPath _ := rose_word_isPath _

theorem BoundaryWords.eraseTree_loopWord (W : BoundaryWords r) :
    (W.eraseTree r T).loopWord = treeLetters r T W.loopWord := by
  simp [BoundaryWords.loopWord, BoundaryWords.eraseTree,
    List.append_eq, treeLetters_append, treeLetters_revPath]

theorem BoundaryWords.eraseTree_mk (W : BoundaryWords r) :
    FreeGroup.mk (W.eraseTree r T).loopWord = Comb.SpanningTree.pathWord T W.loopWord := by
  rw [W.eraseTree_loopWord, treeLetters_mk]

theorem BoundaryWords.collapse_homotopic_eraseTree (W : BoundaryWords r) :
    ((graphRoseHomotopyEquiv r hr T).toFun.comp W.boundaryMap).Homotopic
      (W.eraseTree r T).boundaryMap := by
  let W' := W.eraseTree r T
  let H (s : SquareSide) := Classical.choice
    (collapsedWordPath_homotopic_treeWord r hr T (W.word s) (W.isPath s))
  have hend : ∀ s t u, u = 0 ∨ u = 1 →
      H s (t, u) = roseVertex {j : J // ¬T.isTree j} := by
    intro s t u hu
    rcases hu with rfl | rfl
    · simp
    · simp
  let G := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ _ => roseVertex {j : J // ¬T.isTree j}) hend
  let HG : ((graphRoseHomotopyEquiv r hr T).toFun.comp W.squareMap).Homotopy W'.squareMap := {
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (0, squareSideMap s u) = _
      rw [squareBoundaryHomotopyPasting_side]
      change H s (0, u) = graphRoseHomotopyEquiv r hr T (W.squareMap (squareSideMap s u))
      rw [(H s).apply_zero, W.squareMap_side]
      rfl
    map_one_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (1, squareSideMap s u) = _
      rw [squareBoundaryHomotopyPasting_side]
      change H s (1, u) = W'.squareMap (squareSideMap s u)
      rw [(H s).apply_one, W'.squareMap_side]
      rfl }
  exact ⟨HG.compContinuousMap unitBoundarySquareHomeomorph.toContinuousMap⟩
end

section
open RelativeAttachment
variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  [DiscreteTopology V] [DiscreteTopology W]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W)
  (T : Comb.SpanningTree (graphCx r)) (U : Comb.SpanningTree (graphCx s))
  (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)
omit [TopologicalSpace V] [TopologicalSpace W] [DiscreteTopology V] [DiscreteTopology W]

theorem treeLetters_map l :
    treeLetters s U (Comb.mapPath h l) =
      (treeLetters r T l).map (fun g => (graphNonTreeMap r s T U h ht g.1, g.2)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change treeLetters s U ((h.onE g.1, g.2) :: Comb.mapPath h l) = _
    by_cases hg : T.isTree g.1
    · have hu := (ht g.1).mpr hg
      simpa only [treeLetters, dif_pos hg, dif_pos hu] using ih
    · have hu := fun hu => hg ((ht g.1).mp hu)
      simp only [treeLetters, dif_neg hg, dif_neg hu, List.map_cons]
      rw [ih]
      rfl

theorem BoundaryWords.eraseTree_natural (b : BoundaryWords r) :
    (b.map h).eraseTree s U =
      (b.eraseTree r T).map (graphRoseCombinatorialMap r s T U h ht) := by
  have hw :=
    fun i => treeLetters_map r s T U h ht (b.word i)
  have extWords (x y : BoundaryWords (roseAttaching {k : K // ¬U.isTree k}))
      (hv : x.vertex = y.vertex) (hw : x.word = y.word) : x = y := by
    cases x
    cases y
    cases hv
    cases hw
    rfl
  apply extWords
  · rfl
  · exact funext hw

theorem BoundaryWords.eraseTree_loop_natural (b : BoundaryWords r) :
    ((b.map h).eraseTree s U).loopWord =
      ((b.eraseTree r T).loopWord).map
        (fun g => (graphNonTreeMap r s T U h ht g.1, g.2)) := by
  rw [BoundaryWords.eraseTree_natural r s T U h ht b]
  exact BoundaryWords.loopWord_map (graphRoseCombinatorialMap r s T U h ht) (b.eraseTree r T)
end

end FiniteChains.ClassicalGraphModel

section
/-! A genuine homotopy equivalence from the given original two-dimensional
CW complex to a rose with word disks. The disks retain the original two-cell
index type. Every change of attaching map is a constructed homotopy in the
actual graph; no presentation-realization or homeomorphic-model premise is
assumed. Pending Lean verification. -/

open scoped unitInterval ContinuousMap
open Set Topology

namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel

variable (K : Whitehead.TwoComplex)

def originalGraphRoot : SkeletonCarrier (Set.univ : Set K) 1 :=
  zeroCellPoint (pointVertex (Classical.choice (inferInstance : Nonempty K)))

def originalGraphTree : Comb.SpanningTree (originalGraph K) :=
  Classical.choose (originalGraph_exists_spanningTree K (originalGraphRoot K))

def originalTopSkeletonHomeomorph : K ≃ₜ SkeletonCarrier (Set.univ : Set K) 3 where
  toFun x := ⟨x, twoComplex_mem_skeleton_three K x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- Literal original characteristic disks, prior to any graph collapse. -/
def originalAsDiskAttachment :
    K ≃ₜ DiskAttachment (skeletonAttachingMap (Set.univ : Set K) 2) :=
  (originalTopSkeletonHomeomorph K).trans
    (skeletonAsDiskAttachment (Set.univ : Set K) 2)

end FiniteChains.ClassicalCW
end

section
/-! The actual second skeleton of an order realization is obtained by
attaching explicitly parametrized triangle disks to its actual first
skeleton. The proof replaces the original chosen characteristic charts
through disk quotient maps, so no orientation assumption is needed.
Awaiting final Lean verification. -/


namespace FiniteChains.Comb.OrderTriangleAttachment
open RelativeAttachment ClassicalSkeletonAttachment CategoryTheory

def metricBallNormBallHomeomorph n :
    (Metric.closedBall 0 1 : Set (Fin n → ℝ)) ≃ₜ ClosedUnitBall (Fin n → ℝ) where
  toFun x := ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
  invFun x := ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def simplexNormDiskHomeomorph n :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ ClosedUnitBall (Fin n → ℝ) :=
  (standardSimplexClosedBallHomeomorph n).trans (metricBallNormBallHomeomorph n)

theorem simplexNormDiskHomeomorph_positive_iff n
    z :
    (∀ i, 0 < z.val i) ↔ ‖(simplexNormDiskHomeomorph n z).val‖ < 1 := by
  change (∀ i, 0 < z.val i) ↔ ‖(standardSimplexClosedBallHomeomorph n z).val‖ < 1
  simpa using
    standardSimplexClosedBallHomeomorph_positive_iff n z

def diskReparametrization : C(ClosedUnitBall (Fin 2 → ℝ), ClosedUnitBall (Fin 2 → ℝ)) :=
  (simplexNormDiskHomeomorph 2).toContinuousMap.comp OrderTriangleDisk.disk

theorem diskReparametrization_interior x :
    ‖(diskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 2 (OrderTriangleDisk.disk x)).symm.trans
    (OrderTriangleDisk.disk_positive_iff x)


theorem diskReparametrization_injective_interior :
    Set.InjOn diskReparametrization {x | ‖x.val‖ < 1} := by
  intro x hx y hy h
  exact OrderTriangleDisk.disk_injOn_interior hx hy ((simplexNormDiskHomeomorph 2).injective h)

def boundaryReparametrization : C(UnitBoundary (Fin 2 → ℝ), UnitBoundary (Fin 2 → ℝ)) where
  toFun z := ⟨(diskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (diskReparametrization (unitBoundaryInclusion _ z)).property
    apply le_of_not_gt
    intro h
    have h' := (diskReparametrization_interior (unitBoundaryInclusion _ z)).mp h
    change ‖z.val‖ < 1 at h'
    rw [z.property] at h'
    exact (lt_irrefl _ h')⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp diskReparametrization.continuous).comp
      (unitBoundaryInclusion (Fin 2 → ℝ)).continuous


variable (P : Type) [PartialOrder P]

abbrev OneSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 2
abbrev TwoSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 3

def triangleDiskMap (t : StrictOrdTri P) :
    C(ClosedUnitBall (Fin 2 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 2).symm (OrderTriangleDisk.disk x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 2).symm.continuous.comp OrderTriangleDisk.disk.continuous))

theorem characteristicDisk_simplex n s
    z :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveRealizationSimplex P s.val (ULift.up ((TopologicalSingular.simplexCoordinates n).symm z)) := by
  rw [show Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveClosedBallChart s (standardSimplexClosedBallHomeomorph n z) from
    orderNerveCharacteristicFunction_closedBall s (standardSimplexClosedBallHomeomorph n z)]
  change orderNerveRealizationSimplex P s.val
    (ULift.up ((TopologicalSingular.simplexCoordinates n).symm
      ((standardSimplexClosedBallHomeomorph n).symm
      (standardSimplexClosedBallHomeomorph n z)))) = _
  simp_all


def triangleAttaching : C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), OneSkeleton P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2)
    (strictTriNerveEquiv P) (fun _ => boundaryReparametrization)
  continuous_toFun := by
    apply continuous_sigma
    intro t
    have hs : Continuous (Sigma.mk
        (β := fun _ => UnitBoundary (Fin 2 → ℝ))
        (strictTriNerveEquiv P t)) := continuous_sigmaMk
    exact (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2).continuous.comp
      (hs.comp boundaryReparametrization.continuous)

theorem triangleAttaching_val t z :
    (triangleAttaching P ⟨t, z⟩).val = triangleDiskMap P t (unitBoundaryInclusion _ z) :=
  (fun t x => characteristicDisk_simplex P 2 (strictTriNerveEquiv P t) (OrderTriangleDisk.disk x)) t (unitBoundaryInclusion _ z)

def triangleReparametrizationHomeomorph :
    DiskAttachment (triangleAttaching P) ≃ₜ
      DiskAttachment (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2) :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2)
    (strictTriNerveEquiv P) (fun _ => diskReparametrization)
    (fun _ => boundaryReparametrization) (fun _ => (fun z => rfl))
    (fun _ => ((simplexNormDiskHomeomorph 2).isQuotientMap.comp OrderTriangleDisk.disk_isQuotientMap))
    (fun _ => diskReparametrization_interior)
    (fun _ => diskReparametrization_injective_interior)

def triangleAttachmentHomeomorph : DiskAttachment (triangleAttaching P) ≃ₜ TwoSkeleton P :=
  (triangleReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph (Set.univ : Set (orderNerveRealization P)) 2)



/-- When the nerve is two-dimensional, these are all the cells of the
actual realization, not just an auxiliary finite or truncated space. -/
def triangleAttachmentRealizationHomeomorph [Nonempty P]
    [(nerve P).HasDimensionLE 2] (hP : IsConnected (orderCx P)) :
    DiskAttachment (triangleAttaching P) ≃ₜ orderNerveRealization P :=
  (triangleAttachmentHomeomorph P).trans
    (ClassicalCW.originalTopSkeletonHomeomorph (orderNerveTwoComplex P hP)).symm

end FiniteChains.Comb.OrderTriangleAttachment
end

section
/-! Explicitly oriented graph disks for the genuine first skeleton of
an order realization. Vertex labels are the actual zero-skeleton points;
edges are the strict order edges. The comparison fixes every vertex and
reads each edge in its prescribed order. Pending final Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.Comb.OrderEdgeAttachment
open RelativeAttachment ClassicalSkeletonAttachment ClassicalGraphModel
open OrderTriangleAttachment CategoryTheory Topology

def intervalSimplexHomeomorph : I ≃ₜ stdSimplex ℝ (Fin 2) where
  toFun t := ⟨![1 - (t : ℝ), (t : ℝ)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr t.property.2
      · exact t.property.1
    · simp [Fin.sum_univ_two]⟩
  invFun z := ⟨z.val 1, z.property.1 1, by
    have hs : z.val 0 + z.val 1 = 1 := (Fin.sum_univ_two z.val).symm.trans z.property.2
    linarith [z.property.1 0]⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    have hs : z.val 0 + z.val 1 = 1 := (Fin.sum_univ_two z.val).symm.trans z.property.2
    fin_cases i
    · change 1 - z.val 1 = z.val 0
      linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 1).comp continuous_subtype_val

def edgeDiskSimplexHomeomorph : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ stdSimplex ℝ (Fin 2) :=
  oneBallIntervalHomeomorph.trans intervalSimplexHomeomorph

theorem edgeDiskSimplexHomeomorph_positive_iff x :
    (∀ i, 0 < (edgeDiskSimplexHomeomorph x).val i) ↔ ‖x.val‖ < 1 := by
  rw [finOne_norm, abs_lt]
  constructor
  · intro h
    have h₀ : 0 < 1 - (x.val 0 + 1) / 2 := h 0
    have h₁ : 0 < (x.val 0 + 1) / 2 := h 1
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ i
    fin_cases i
    · change 0 < 1 - (x.val 0 + 1) / 2
      linarith
    · change 0 < (x.val 0 + 1) / 2
      linarith

def edgeDiskReparametrization : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ ClosedUnitBall (Fin 1 → ℝ) :=
  edgeDiskSimplexHomeomorph.trans (simplexNormDiskHomeomorph 1)

theorem edgeDiskReparametrization_interior x :
    ‖(edgeDiskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 1 (edgeDiskSimplexHomeomorph x)).symm.trans
    (edgeDiskSimplexHomeomorph_positive_iff x)

def edgeBoundaryReparametrization : C(UnitBoundary (Fin 1 → ℝ), UnitBoundary (Fin 1 → ℝ)) where
  toFun z := ⟨(edgeDiskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (edgeDiskReparametrization (unitBoundaryInclusion _ z)).property
    apply le_of_not_gt
    intro h
    have h' := (edgeDiskReparametrization_interior (unitBoundaryInclusion _ z)).mp h
    change ‖z.val‖ < 1 at h'
    rw [z.property] at h'
    exact (lt_irrefl _ h')⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp edgeDiskReparametrization.continuous).comp
      (unitBoundaryInclusion (Fin 1 → ℝ)).continuous

variable (P : Type) [PartialOrder P]

abbrev Vertices := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 1

def vertexEquiv : P ≃ Vertices P :=
  (vertexNerveEquiv P).trans (ClassicalCW.zeroCellEquiv (X := orderNerveRealization P))

theorem vertexEquiv_val p : (vertexEquiv P p).val = orderNerveRealizationVertex p := by
  change Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 0
    (vertexNerveEquiv P p) ![] = _
  have he : (simplexNormDiskHomeomorph 0 (default : stdSimplex ℝ (Fin 1))).val = ![] :=
    Subsingleton.elim _ _
  rw [← he, characteristicDisk_simplex]
  apply congrArg (orderNerveRealizationSimplex P (vertexNerveEquiv P p).val)
  exact Subsingleton.elim _ _

def edgeDiskMap (e : StrictOrdEdge P) :
    C(ClosedUnitBall (Fin 1 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 1).symm (edgeDiskSimplexHomeomorph x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 1).symm.continuous.comp edgeDiskSimplexHomeomorph.continuous))

theorem edgeDiskMap_characteristic e x :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 1
      (strictEdgeNerveEquiv P e) (edgeDiskReparametrization x).val = edgeDiskMap P e x :=
  characteristicDisk_simplex P 1 (strictEdgeNerveEquiv P e) (edgeDiskSimplexHomeomorph x)

theorem edgeDiskMap_coordinates e x p :
    orderNerveRealizationCoordinates P (edgeDiskMap P e x) p =
      (1 - (oneBallIntervalHomeomorph x : ℝ)) * (if e.val.1 = p then 1 else 0) +
      (oneBallIntervalHomeomorph x : ℝ) * (if e.val.2 = p then 1 else 0) := by
  erw [orderNerveRealizationCoordinates_simplex]
  simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk,
    TopologicalSingular.simplexCoordinates_symm_weights_apply]
  rw [Fin.sum_univ_two]
  rfl

theorem edgeDiskMap_edgePath e t :
    edgeDiskMap P e (graphDiskHomeomorph t) = orderNerveAffineEdgePath e.property.le t := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [edgeDiskMap_coordinates, orderNerveAffineEdgePath_coordinates]
  have he : oneBallIntervalHomeomorph (graphDiskHomeomorph t) = t := by
    apply Subtype.ext
    dsimp [oneBallIntervalHomeomorph, graphDiskHomeomorph]
    ring
  rw [he]

def graphAttaching : C(BoundaryFamily (StrictOrdEdge P) (Fin 1 → ℝ), Vertices P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1)
    (strictEdgeNerveEquiv P) (fun _ => edgeBoundaryReparametrization)
  continuous_toFun := by
    apply continuous_sigma
    intro e
    have hs : Continuous (Sigma.mk
        (β := fun _ => UnitBoundary (Fin 1 → ℝ))
        (strictEdgeNerveEquiv P e)) := continuous_sigmaMk
    exact (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1).continuous.comp
      (hs.comp edgeBoundaryReparametrization.continuous)

theorem graphAttaching_val e z :
    (graphAttaching P ⟨e, z⟩).val = edgeDiskMap P e (unitBoundaryInclusion _ z) :=
  edgeDiskMap_characteristic P e (unitBoundaryInclusion _ z)

theorem graphAttaching_source e :
    graphSrc (graphAttaching P) e = vertexEquiv P e.val.1 := by
  ext
  rw [graphSrc, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_zero,
    edgeDiskMap_edgePath]
  simp_all

theorem graphAttaching_target e :
    graphTgt (graphAttaching P) e = vertexEquiv P e.val.2 := by
  ext
  rw [graphTgt, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_one,
    edgeDiskMap_edgePath]
  simp_all

def edgeReparametrizationHomeomorph :
    DiskAttachment (graphAttaching P) ≃ₜ
      DiskAttachment (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1) :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1)
    (strictEdgeNerveEquiv P) (fun _ => edgeDiskReparametrization.toContinuousMap)
    (fun _ => edgeBoundaryReparametrization) (fun _ _ => rfl)
    (fun _ => edgeDiskReparametrization.isQuotientMap)
    (fun _ => edgeDiskReparametrization_interior)
    (fun _ _ _ _ _ h => edgeDiskReparametrization.injective h)

def graphHomeomorph : DiskAttachment (graphAttaching P) ≃ₜ OrderTriangleAttachment.OneSkeleton P :=
  (edgeReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph (Set.univ : Set (orderNerveRealization P)) 1)

@[simp] theorem graphHomeomorph_old v :
    (graphHomeomorph P (old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) v)).val =
      v.val := rfl

@[simp] theorem graphHomeomorph_cell e x :
    (graphHomeomorph P (cell (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) ⟨e, x⟩)).val =
      edgeDiskMap P e x := by
  change (skeletonAttachmentHomeomorph (Set.univ : Set (orderNerveRealization P)) 1
    (edgeReparametrizationHomeomorph P (cell _ _ ⟨e, x⟩))).val = _
  rw [edgeReparametrizationHomeomorph]
  erw [diskAttachmentQuotientReparametrization_cell]
  rw [skeletonAttachmentHomeomorph_cell]
  exact edgeDiskMap_characteristic P e x

theorem graphHomeomorph_edgePath e t :
    (graphHomeomorph P (graphEdgePath (graphAttaching P) e t)).val =
      orderNerveAffineEdgePath e.property.le t :=
  (graphHomeomorph_cell P e (graphDiskHomeomorph t)).trans (edgeDiskMap_edgePath P e t)

end FiniteChains.Comb.OrderEdgeAttachment
end

section
/-! The actual triangle attaching circle reads the literal strict
boundary 01,12,02^-1 in the graph model. The trailing constant segment in
the recursive word reader is handled by an endpoint-fixed homotopy on
all four sides.  -/

open scoped unitInterval Topology

namespace FiniteChains.Comb.OrderTriangleWords
open RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
open OrderTriangleAttachment OrderEdgeAttachment CategoryTheory

variable (P : Type) [PartialOrder P]

def edge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩
def edge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
def edge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩

def corner (t : StrictOrdTri P) (z : SquareBoundary) : Vertices P :=
  vertexEquiv P (if z.val 1 = 0 then t.val.1 else
    if z.val 0 = 0 then t.val.2.1 else t.val.2.2)

def sideWord (t : StrictOrdTri P) (s : SquareSide) : List (StrictOrdEdge P × Bool) :=
  if s.1 = 0 then
    if s.2 then [(edge02 P t, true)] else [(edge01 P t, true)]
  else if s.2 then [(edge12 P t, true)] else []

def words (t : StrictOrdTri P) : BoundaryWords (graphAttaching P) where
  vertex := corner P t
  word := sideWord P t
  isPath := by
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [sideWord, corner, squareSideMap, Whitehead.squareEdge, boolEndpoint,
        IsPath, germSrc, germTgt, graphAttaching_source, graphAttaching_target,
        edge01, edge12, edge02]

theorem words_loopWord t :
    (words P t).loopWord = (strictOrderCx P).att t := rfl

def graphAttachingTriangles :
    C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), DiskAttachment (graphAttaching P)) :=
  (graphHomeomorph P).symm.toContinuousMap.comp (triangleAttaching P)

def graphBoundary (t : StrictOrdTri P) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (graphAttaching P)) :=
  (graphAttachingTriangles P).comp
    ⟨Sigma.mk (β := fun _ => UnitBoundary (Fin 2 → ℝ)) t,
      by exact continuous_sigmaMk⟩

def graphSquare (t : StrictOrdTri P) : C(SquareBoundary, DiskAttachment (graphAttaching P)) :=
  (graphBoundary P t).comp unitBoundarySquareHomeomorph.symm.toContinuousMap

theorem graphSquare_coordinates t z p :
    orderNerveRealizationCoordinates P ((graphHomeomorph P (graphSquare P t z)).val) p =
      (1 - (z.val 1 : ℝ)) * (if t.val.1 = p then 1 else 0) +
      ((z.val 1 : ℝ) * (1 - (z.val 0 : ℝ))) * (if t.val.2.1 = p then 1 else 0) +
      ((z.val 1 : ℝ) * (z.val 0 : ℝ)) * (if t.val.2.2 = p then 1 else 0) := by
  have he : graphHomeomorph P (graphSquare P t z) =
      triangleAttaching P ⟨t, unitBoundarySquareHomeomorph.symm z⟩ :=
    (graphHomeomorph P).apply_symm_apply _
  rw [he, triangleAttaching_val]
  have hd : OrderTriangleDisk.disk
      (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z)) =
        OrderTriangleDisk.parametrization z.val := by
    change OrderTriangleDisk.parametrization
      (OrderTriangleDisk.squareBallHomeomorph
        (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z))) = _
    rw [OrderTriangleDisk.squareBallHomeomorph_boundary, Homeomorph.apply_symm_apply]
  change orderNerveRealizationCoordinates P
    (orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val
      (ULift.up ((TopologicalSingular.simplexCoordinates 2).symm (OrderTriangleDisk.disk
        (unitBoundaryInclusion _ (unitBoundarySquareHomeomorph.symm z)))))) p = _
  rw [hd, orderNerveRealizationCoordinates_simplex]
  simp [orderNerveAffineSimplex, ContinuousMap.coe_mk,
    TopologicalSingular.simplexCoordinates_symm_weights_apply]
  rw [Fin.sum_univ_three]
  rfl

theorem graphSquare_left t u :
    graphSquare P t (squareSideMap (0, false) u) = graphEdgePath (graphAttaching P) (edge01 P t) u := by
  apply (graphHomeomorph P).injective
  ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
  simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge01]

theorem graphSquare_top t u :
    graphSquare P t (squareSideMap (1, true) u) = graphEdgePath (graphAttaching P) (edge12 P t) u := by
  apply (graphHomeomorph P).injective
  ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
  simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge12]

theorem graphSquare_right t u :
    graphSquare P t (squareSideMap (0, true) u) = graphEdgePath (graphAttaching P) (edge02 P t) u := by
  apply (graphHomeomorph P).injective
  ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
  simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge02]

theorem graphSquare_bottom t u :
    graphSquare P t (squareSideMap (1, false) u) =
      old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) (vertexEquiv P t.val.1) := by
  apply (graphHomeomorph P).injective
  ext
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [graphSquare_coordinates, graphHomeomorph_old, vertexEquiv_val,
    orderNerveRealizationCoordinates_vertex]
  simp [squareSideMap, Whitehead.squareEdge, boolEndpoint]

def intervalPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

def pausedIntervalPath : Path (0 : I) 1 := intervalPath.trans (Path.refl 1)

theorem single_word_paused {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    (g : E × Bool) {a b : V} (h : IsPath src tgt [g] a b) (u : I) :
    realize src tgt v edge [g] h u = germPath src tgt v edge g (pausedIntervalPath u) := by
  by_cases hu : (u : ℝ) ≤ 2⁻¹
  · simp [realize, pausedIntervalPath, intervalPath, Path.trans_apply, hu]
  · simp [realize, pausedIntervalPath, intervalPath, Path.trans_apply, hu]

theorem words_side_paused (t : StrictOrdTri P) (s : SquareSide) (u : I) :
    (words P t).sidePath s u = graphSquare P t (squareSideMap s (pausedIntervalPath u)) := by
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b
  · erw [graphSquare_left P t (pausedIntervalPath u)]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (0, false)) u
  · erw [graphSquare_right P t (pausedIntervalPath u)]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (0, true)) u
  · erw [graphSquare_bottom P t (pausedIntervalPath u)]
    simp [BoundaryWords.sidePath, words, sideWord, realize, corner,
      squareSideMap, Whitehead.squareEdge, boolEndpoint]
  · erw [graphSquare_top P t (pausedIntervalPath u)]
    exact single_word_paused _ _ _ _ _ ((words P t).isPath (1, true)) u

/-- All side homotopies use the same fixed-endpoint interval homotopy,
so they agree at corners throughout the deformation. -/
theorem graphSquare_homotopic_words t :
    (graphSquare P t).Homotopic (words P t).squareMap := by
  let H := Classical.choice ((Path.Homotopic.trans_refl intervalPath).symm)
  let F (s : SquareSide) : C(I × I, DiskAttachment (graphAttaching P)) :=
    (graphSquare P t).comp ((squareSideMap s).comp H.toHomotopy.toContinuousMap)
  have hend : ∀ s τ u, u = 0 ∨ u = 1 → F s (τ, u) = graphSquare P t (squareSideMap s u) := by aesop
  let G := squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
  exact ⟨{
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
        (0, squareSideMap s u) = graphSquare P t (squareSideMap s u)
      rw [squareBoundaryHomotopyPasting_side]
      change graphSquare P t (squareSideMap s (H (0, u))) = _
      rw [H.apply_zero]
      rfl
    map_one_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting F (fun _ => graphSquare P t) hend
        (1, squareSideMap s u) = (words P t).squareMap (squareSideMap s u)
      rw [squareBoundaryHomotopyPasting_side, BoundaryWords.squareMap_side]
      change graphSquare P t (squareSideMap s (H (1, u))) = _
      rw [H.apply_one]
      exact (words_side_paused P t s u).symm }⟩

theorem graphBoundary_homotopic_words t :
    (graphBoundary P t).Homotopic (words P t).boundaryMap := by
  have H := (graphSquare_homotopic_words P t).comp
    (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  have he : (graphSquare P t).comp unitBoundarySquareHomeomorph.toContinuousMap =
      graphBoundary P t := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (graphBoundary P t) (unitBoundarySquareHomeomorph.symm_apply_apply z)
  rwa [he] at H

end FiniteChains.Comb.OrderTriangleWords
end

