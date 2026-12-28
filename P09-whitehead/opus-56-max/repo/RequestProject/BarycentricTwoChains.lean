module

public import RequestProject.OrderNervePositiveFillings
public import RequestProject.PresPosetDimension
public import RequestProject.StrictOrderNormalizationMaps
public import RequestProject.OrderNerveTwoComplex

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
section
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- The genuine universal-cover endpoint strictly raises comparable vertices. -/
theorem uOrderEnd_strictMono : StrictMono (uOrderEnd (P := P) (a := a)) := by
  intro v w h
  apply lt_of_le_of_ne (uOrderEnd_monotone h.le)
  intro he
  exact (ne_of_lt h) (uOrder_up_injective (le_refl v) h.le he)

end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J : Type u}

theorem presPos_cover_normalized_three_boundary_zero (w : J → List (α × Bool))
    (a : PresPos w) (y : OrdTet (UOrder (PresPos w) a) →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 y) = 0 := by
  haveI := (by
    refine ⟨fun t => ?_⟩
    have h01 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.1)
    have h12 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.1)
    have h23 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.2)
    have hb := presPosDimension_le_two w (uOrderEnd t.1.2.2.2)
    omega : IsEmpty (StrictOrdTet (UOrder (PresPos w) a)))
  rw [normalizeOrdChain2_ordBoundary3, (by
    ext t
    exact isEmptyElim t : normalizeOrdChain3 y = 0), map_zero]

end FiniteChains.PresModel

end
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → CylBase w) (hf : IsPosetCover f)

def cylinderCoverRoseSet : Set P := {p | ∃ x : Rose α, f p = cylIn (aHom w) x}

theorem cylinderCoverCollapse_mem_rose (p : P) :
    cylinderCoverCollapse w hf p ∈ cylinderCoverRoseSet w f :=
  ⟨_, cylinderCoverCollapse_projection w hf p⟩

/-- Every surviving genuine edge of a collapsed finite chain lies in the actual rose preimage. -/
theorem cylinderCoverCollapsedChain_support_rose (c : StrictOrdEdge P →₀ ℤ) :
    ∀ e ∈ (normalizedStrictChain1 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c).support,
      e.1.1 ∈ cylinderCoverRoseSet w f ∧ e.1.2 ∈ cylinderCoverRoseSet w f := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    intro e he
    rw [map_add] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact hc e h
    · exact hd e h
  | single t n =>
    intro e he
    rw [normalizedStrictChain1_single] at he
    by_cases h : cylinderCoverCollapse w hf t.1.1 = cylinderCoverCollapse w hf t.1.2
    · simp [normalizeOrdEdge, h] at he
    · simp only [normalizeOrdEdge, dif_neg h] at he
      let r : StrictOrdEdge P := ⟨(cylinderCoverCollapse w hf t.1.1,
        cylinderCoverCollapse w hf t.1.2),
        lt_of_le_of_ne (cylinderCoverCollapse_monotone w hf t.2.le) h⟩
      change e ∈ (n • Finsupp.single r (1 : ℤ)).support at he
      have hr : e = r := by
        by_contra hn
        have hz : (n • Finsupp.single r (1 : ℤ)) e = 0 := by simp [Ne.symm hn]
        exact (Finsupp.mem_support_iff.mp he) hz
      subst e
      exact ⟨cylinderCoverCollapse_mem_rose w f hf t.1.1,
        cylinderCoverCollapse_mem_rose w f hf t.1.2⟩

end FiniteChains.PresModel
namespace FiniteChains.Comb
open CategoryTheory
variable (P : Type) [PartialOrder P]

/-- The actual degree-three to degree-one segment of Mathlib's alternating-face complex. -/
def mathlibOrderNerveShortComplex : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2)
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1)
    (by
      apply ModuleCat.hom_ext
      ext c
      exact mathlibOrderNerve_d2_d3 P c)

/-- The genuine order-cell quotient is linearly equivalent to Mathlib's
categorical homology of its actual alternating-face differential segment. -/
def mathlibOrderNerveCategoricalH2Equiv :
    OrderNerveH2 P ≃ₗ[ℤ] (mathlibOrderNerveShortComplex P).homology :=
  (mathlibOrderNerveH2Equiv P).trans
    ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.symm.toLinearEquiv)

/-- The explicit differential segment is the actual degree-two short complex. -/
def mathlibOrderNerveShortComplexIso :
    mathlibOrderNerveShortComplex P ≅
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).sc 2 :=
  (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      rfl)
    (by
      rfl) :
      mathlibOrderNerveShortComplex P ≅
        (AlgebraicTopology.AlternatingFaceMapComplex.obj
          (mathlibOrderNerveModule P)).sc' 3 2 1) ≪≫
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj
      (mathlibOrderNerveModule P)).isoSc' 3 2 1
        ((ComplexShape.down ℕ).prev_eq' (by decide : (ComplexShape.down ℕ).Rel 3 2))
        ((ComplexShape.down ℕ).next_eq' (by decide : (ComplexShape.down ℕ).Rel 2 1))).symm

/-- The order-cell quotient is the actual degree-two categorical homology of
Mathlib's alternating-face chain complex. -/
def mathlibOrderNerveComplexH2Equiv :
    OrderNerveH2 P ≃ₗ[ℤ]
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 :=
  (mathlibOrderNerveCategoricalH2Equiv P).trans
    (((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (mathlibOrderNerveShortComplexIso P)).toLinearEquiv)

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The actual Mathlib chain map restricted to genuine two-cycles. -/
def mathlibOrderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom) →ₗ[ℤ]
    LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 1).hom) where
  toFun c := ⟨((mathlibOrderNerveChainMap f hf).f 2).hom c.val,
    (by
      let d := (mathlibOrderNerveCycleEquiv P).symm c
      have he := congrArg Subtype.val ((mathlibOrderNerveCycleEquiv P).apply_symm_apply c)
      change (Finsupp.domLCongr   (ordTriNerveEquiv P)) d.val = c.val at he
      simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_eq_mapDomain] at he
      have h := mathlibOrderNerveChainMap_two f hf d.val
      rw [he] at h
      rw [h, mathlibOrderNerve_d2, bdry2_chain2, d.property, map_zero,
        Finsupp.mapDomain_zero] : (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule Q) 1).hom
      (((mathlibOrderNerveChainMap f hf).f 2).hom c.val) = 0)⟩
  map_add' c d := Subtype.ext (map_add ((mathlibOrderNerveChainMap f hf).f 2).hom c.val d.val)
  map_smul' n c := Subtype.ext (map_smul ((mathlibOrderNerveChainMap f hf).f 2).hom n c.val)

/-- The actual cycle-kernel comparison is natural under monotone maps. -/
theorem mathlibOrderNerveCycleEquiv_natural (f : P → Q) (hf : Monotone f)
    (c : LinearMap.ker (FiniteChains.Comb.bdry2 (orderCx P))) :
    mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c) =
      mathlibOrderNerveCycleEquiv Q (orderNerveCycleMap f hf c) := by
  apply Subtype.ext
  change ((mathlibOrderNerveChainMap f hf).f 2).hom
      ((Finsupp.domLCongr   _) c.val) =
    (Finsupp.domLCongr   _)
      _
  simp  [Finsupp.equivMapDomain_eq_mapDomain]
  exact mathlibOrderNerveChainMap_two f hf c.val

/-- The map on genuine Mathlib differential homology quotients induced by the actual chain map. -/
def mathlibOrderNerveQuotientH2Map (f : P → Q) (hf : Monotone f) :
    (LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom) ⧸
        LinearMap.range (mathlibOrderNerveBoundary3Cycles P)) →ₗ[ℤ]
    (LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 1).hom) ⧸
        LinearMap.range (mathlibOrderNerveBoundary3Cycles Q)) :=
  (LinearMap.range (mathlibOrderNerveBoundary3Cycles P)).mapQ
    (LinearMap.range (mathlibOrderNerveBoundary3Cycles Q))
    (mathlibOrderNerveCycleMap f hf) (by
      rintro c ⟨y, rfl⟩
      obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
      refine ⟨((mathlibOrderNerveChainMap f hf).f 3).hom
        (Finsupp.mapDomain (ordTetNerveEquiv P) d), ?_⟩
      apply Subtype.ext
      change (AlgebraicTopology.AlternatingFaceMapComplex.objD
          (mathlibOrderNerveModule Q) 2).hom
          _ =
        ((mathlibOrderNerveChainMap f hf).f 2).hom
          ((AlgebraicTopology.AlternatingFaceMapComplex.objD
            (mathlibOrderNerveModule P) 2).hom
              _)
      rw [mathlibOrderNerveChainMap_three, mathlibOrderNerve_d3,
        mathlibOrderNerve_d3, mathlibOrderNerveChainMap_two, chain2_ordBoundary3])

/-- The actual homology-quotient comparison is natural under monotone maps. -/
theorem mathlibOrderNerveH2Equiv_natural (f : P → Q) (hf : Monotone f)
    (z : OrderNerveH2 P) :
    mathlibOrderNerveQuotientH2Map f hf (mathlibOrderNerveH2Equiv P z) =
      mathlibOrderNerveH2Equiv Q (orderNerveH2Map f hf z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk
      (mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c)) =
        Submodule.Quotient.mk
          (mathlibOrderNerveCycleEquiv Q _)
    rw [mathlibOrderNerveCycleEquiv_natural]

end FiniteChains.Comb
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- Actual lifted-order face coordinates commute with the actual path-class deck action. -/
theorem uOrderFace_deck (g : Pi1 (orderCx P) a) (t : OrdTri (UOrder P a)) :
    uOrderFace ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF t) =
      deckF g (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g t.1.1), endV (deckV g t.1.2.1), endV (deckV g t.1.2.2)) =
      (endV t.1.1, endV t.1.2.1, endV t.1.2.2)
    simp

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory CategoryTheory.Limits
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The actual monotone-map chain morphism on the degree-two differential segment. -/
def mathlibOrderNerveShortComplexMap (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveShortComplex P ⟶ mathlibOrderNerveShortComplex Q where
  τ₁ := (mathlibOrderNerveChainMap f hf).f 3
  τ₂ := (mathlibOrderNerveChainMap f hf).f 2
  τ₃ := (mathlibOrderNerveChainMap f hf).f 1
  comm₁₂ := by
    exact ((mathlibOrderNerveChainMap f hf).comm 3 2)
  comm₂₃ := by
    exact ((mathlibOrderNerveChainMap f hf).comm 2 1)

/-- Actual cycle and quotient maps form Mathlib's verified homology map data. -/
def mathlibOrderNerveLeftHomologyMapData (f : P → Q) (hf : Monotone f) :
    ShortComplex.LeftHomologyMapData (mathlibOrderNerveShortComplexMap f hf)
      (mathlibOrderNerveShortComplex P).moduleCatLeftHomologyData
      (mathlibOrderNerveShortComplex Q).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (mathlibOrderNerveCycleMap f hf)
  φH := ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf)
  commi := by
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    ext c
    apply Subtype.ext
    exact (congrArg (fun m  => m c)
      (mathlibOrderNerveShortComplexMap f hf).comm₁₂).symm
  commπ := by
    rfl

/-- The actual categorical homology map is conjugate to the genuine differential quotient map. -/
theorem mathlibOrderNerve_homologyMap_eq (f : P → Q) (hf : Monotone f) :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) =
      (mathlibOrderNerveShortComplex P).moduleCatHomologyIso.hom ≫
        ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf) ≫
          (mathlibOrderNerveShortComplex Q).moduleCatHomologyIso.inv :=
  (mathlibOrderNerveLeftHomologyMapData f hf).homologyMap_eq

/-- The categorical homology comparison commutes with the actual monotone-map homology map. -/
theorem mathlibOrderNerveCategoricalH2Equiv_natural (f : P → Q) (hf : Monotone f)
    (z : OrderNerveH2 P) :
    (ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf)).hom
      (mathlibOrderNerveCategoricalH2Equiv P z) =
        mathlibOrderNerveCategoricalH2Equiv Q (orderNerveH2Map f hf z) := by
  rw [mathlibOrderNerve_homologyMap_eq]
  change (mathlibOrderNerveShortComplex Q).moduleCatHomologyIso.symm.toLinearEquiv
    (mathlibOrderNerveQuotientH2Map f hf
      ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.toLinearEquiv
        ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.toLinearEquiv.symm
          (mathlibOrderNerveH2Equiv P z)))) = _
  rw [LinearEquiv.apply_symm_apply, mathlibOrderNerveH2Equiv_natural]
  rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The actual differential-segment identification commutes with chain maps. -/
theorem mathlibOrderNerveShortComplexIso_natural (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveShortComplexMap f hf ≫ (mathlibOrderNerveShortComplexIso Q).hom =
    (mathlibOrderNerveShortComplexIso P).hom ≫
      (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  unfold mathlibOrderNerveShortComplexIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  dsimp  
  rw [← ((HomologicalComplex.natIsoSc' _ _ 3 2 1
    _
    _).inv.naturality
      _)]
  rfl

/-- The segment and full-chain-complex homology maps agree under the proved identification. -/
theorem mathlibOrderNerveComplex_homologyMap_natural (f : P → Q) (hf : Monotone f) :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) ≫
      ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso Q)).hom =
    ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso P)).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  change (ShortComplex.homologyFunctor _).map _ ≫
      (ShortComplex.homologyFunctor _).map _ =
    (ShortComplex.homologyFunctor _).map _ ≫
      (ShortComplex.homologyFunctor _).map _
  grind [mathlibOrderNerveShortComplexIso_natural]

/-- The actual order-cell homology equivalence is natural on full chain-complex homology. -/
theorem mathlibOrderNerveComplexH2Equiv_natural (f : P → Q) (hf : Monotone f)
    (z : OrderNerveH2 P) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z) =
      mathlibOrderNerveComplexH2Equiv Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k : _ ⟶
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule Q)).homology 2 =>
        k (mathlibOrderNerveCategoricalH2Equiv P z))
    (mathlibOrderNerveComplex_homologyMap_natural f hf)
  change (((ShortComplex.homologyFunctor _).mapIso
      (mathlibOrderNerveShortComplexIso Q)).hom)
        ((ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf)).hom
          _) =
    _ at h
  rw [mathlibOrderNerveCategoricalH2Equiv_natural] at h
  exact h.symm

/-- The realization unit induces an actual map to Mathlib integral singular homology.
This definition makes no claim that the map is an isomorphism. -/
def orderNerveSingularH2Comparison (P : Type) [PartialOrder P] :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) :=
  orderNerveRealizationH2Comparison P ≫
    (FiniteChains.freeSingularHomologyIso (orderNerveRealization P) 2).hom

/-- The actual singular-homology comparison is natural for monotone maps. -/
theorem orderNerveSingularH2Comparison_natural {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) ≫ orderNerveSingularH2Comparison Q =
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) := by
  unfold orderNerveSingularH2Comparison
  rw [← Category.assoc, orderNerveRealizationH2Comparison_natural, Category.assoc]
  change _ ≫ ((HomologicalComplex.homologyFunctor _ _ 2).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        _) ≫ _) = _
  rw [FiniteChains.freeSingularHomologyIso_natural, Category.assoc]

/-- A zero order-homology pushdown annihilates all singular classes in the comparison image. -/
theorem orderNerveSingularH2Comparison_pushdown_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f)
    (hzero : orderNerveH2Map f hf = 0) :
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) = 0 := by
  rw [← orderNerveSingularH2Comparison_natural,
    (by
      apply (cancel_epi (((ShortComplex.homologyFunctor _).mapIso
        _).hom)).mp
      rw [← mathlibOrderNerveComplex_homologyMap_natural,
        (by
          rw [mathlibOrderNerve_homologyMap_eq,
            (by
              apply LinearMap.ext
              intro z
              obtain ⟨w, rfl⟩ := (mathlibOrderNerveH2Equiv P).surjective z
              rw [mathlibOrderNerveH2Equiv_natural, hzero, LinearMap.zero_apply, (mathlibOrderNerveH2Equiv Q).map_zero,
                LinearMap.zero_apply] : mathlibOrderNerveQuotientH2Map f hf = 0)]
          simp : ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) = 0)]
      simp : (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) = 0)]
  exact CategoryTheory.Limits.zero_comp

/-- The actual order-cell second-homology classes map to genuine singular classes. -/
def orderCellSingularH2Map (P : Type) [PartialOrder P] :
    OrderNerveH2 P →ₗ[ℤ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) :=
  (orderNerveSingularH2Comparison P).hom.comp
    (mathlibOrderNerveComplexH2Equiv P).toLinearMap

/-- Naturality of the comparison from actual order-cell classes to singular classes. -/
theorem orderCellSingularH2Map_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (z : OrderNerveH2 P) :
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)).hom
        (orderCellSingularH2Map P z)) = orderCellSingularH2Map Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k :
      _ ⟶
        (((AlgebraicTopology.singularHomologyFunctor _ 2).obj
          (ModuleCat.of ℤ ℤ)).obj _) =>
      k (mathlibOrderNerveComplexH2Equiv P z))
    (orderNerveSingularH2Comparison_natural f hf)
  change (orderNerveSingularH2Comparison Q).hom
      (((HomologicalComplex.homologyFunctor _ _ 2).map
        (mathlibOrderNerveChainMap f hf)).hom _) =
    _ at h
  rw [mathlibOrderNerveComplexH2Equiv_natural] at h
  exact h.symm

end FiniteChains.Comb
namespace FiniteChains.Davis
open RACG Mirror Comb
open scoped Classical
/-! Explicit finite barycentric subdivision in degrees one and two.
Proof terms only; not compiled under the current workflow. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Image of a finite nonempty chain under a monotone map. Repeated images
are removed from the simplex, without discarding their chain coefficients. -/
def barycentricMap (f : P → Q) (hf : Monotone f) (σ : NeSpx (cmpRel P)) :
    NeSpx (cmpRel Q) :=
  ⟨σ.1.image f, σ.2.1.image f, by
    apply isSimplex_cmpRel_iff.mpr
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact ((isSimplex_cmpRel_iff.mp σ.2.2) x hx y hy).imp (fun h => hf h) (fun h => hf h)⟩

theorem barycentricMap_monotone (f : P → Q) (hf : Monotone f) :
    Monotone (barycentricMap f hf) := fun _ _ h => Finset.image_mono f h

@[simp] theorem barycentricMap_spx1 (f : P → Q) (hf : Monotone f) (a : P) :
    barycentricMap f hf (spx1 a) = spx1 (f a) := by
  rfl

@[simp] theorem barycentricMap_spx2 (f : P → Q) (hf : Monotone f)
    {a b : P} (hab : a ≤ b) :
    barycentricMap f hf (spx2 hab) = spx2 (hf hab) := by
  simp [barycentricMap, spx2]

@[simp] theorem chainMax_barycentricMap (f : P → Q) (hf : Monotone f)
    (σ : NeSpx (cmpRel P)) :
    chainMax (barycentricMap f hf σ) = f (chainMax σ) := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (chainMax_mem (barycentricMap f hf σ))
    rw [← he]
    exact hf (le_chainMax σ hx)
  grind [barycentricMap, chainMax]

def spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) : NeSpx (cmpRel P) :=
  ⟨{a, b, c}, by simp, by
    apply isSimplex_cmpRel_iff.mpr
    all_goals grind⟩

theorem spx2_le_spx3_left {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hab ≤ spx3 hab hbc := by
  simp [spx3, spx2]

theorem spx2_le_spx3_outer {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 (hab.trans hbc) ≤ spx3 hab hbc := by
  simp [spx3, spx2]

theorem spx2_le_spx3_right {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hbc ≤ spx3 hab hbc := by
  simp [spx3, spx2]

@[simp] theorem chainMax_spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    chainMax (spx3 hab hbc) = c := by
  apply le_antisymm
  all_goals grind [spx3, chainMax]

@[simp] theorem barycentricMap_spx3 (f : P → Q) (hf : Monotone f)
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    barycentricMap f hf (spx3 hab hbc) = spx3 (hf hab) (hf hbc) := by
  simp [barycentricMap, spx3]

def barycentricFlag (x : P) (e t : NeSpx (cmpRel P))
    (hxe : spx1 x ≤ e) (het : e ≤ t) : OrdTri (NeSpx (cmpRel P)) :=
  ⟨(spx1 x, e, t), hxe, het⟩

def barycentricEdge (e : OrdEdge P) : OrdEdge (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single ⟨(spx1 e.1.1, spx2 e.2), spx1_le_spx2_left e.2⟩ 1 -
    Finsupp.single ⟨(spx1 e.1.2, spx2 e.2), spx1_le_spx2_right e.2⟩ 1

def barycentricTriangle (t : OrdTri P) : OrdTri (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.1 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_left t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_left t.2.1 t.2.2)) 1

def barycentricChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] (OrdEdge (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricEdge

def barycentricChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] (OrdTri (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricTriangle

theorem barycentricChain2_boundary (c : OrdTri P →₀ ℤ) :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 c) =
      barycentricChain1 (Comb.bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rw [← Finsupp.smul_single_one t n, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simpa only [barycentricChain2, Finsupp.linearCombination_single, one_smul] using
      by
        simp  [barycentricTriangle]
        simp  [orderCx]
        simp [barycentricFlag, barycentricChain1,
          barycentricEdge, Comb.bdry2, pathChain]
        abel

theorem barycentric_mapDomain_sub {I J : Type u} (f : I → J) (x y : I →₀ ℤ) :
    Finsupp.mapDomain f (x - y) = Finsupp.mapDomain f x - Finsupp.mapDomain f y :=
  (Finsupp.mapDomain.addMonoidHom f).map_sub x y

theorem barycentricChain2_natural (f : P → Q) (hf : Monotone f) (c : OrdTri P →₀ ℤ) :
    chain2 (orderCxMap (barycentricMap f hf) (barycentricMap_monotone f hf))
      (barycentricChain2 c) = barycentricChain2 (chain2 (orderCxMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind [orderCx]
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, orderCxMap, barycentric_mapDomain_sub, Finsupp.mapDomain_add]

/-- Degenerate weak triangles have zero subdivision, so no artificial
diagonal cell survives the reverse map. -/
theorem barycentricTriangle_degenerate (t : OrdTri P)
    (ht : t.1.1 = t.1.2.1 ∨ t.1.2.1 = t.1.2.2) : barycentricTriangle t = 0 := by
  cases ht <;> simp_all [barycentricTriangle]

theorem barycentricChain2_normalization (c : OrdTri P →₀ ℤ) :
    barycentricChain2 c = barycentricChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single t n =>
    by_cases hab : t.1.1 = t.1.2.1
    · simp [barycentricChain2, barycentricTriangle_degenerate t _,
        normalizeOrdTriangle, hab]
    · by_cases hbc : t.1.2.1 = t.1.2.2
      · simp [barycentricChain2, barycentricTriangle_degenerate t _,
          normalizeOrdTriangle, hbc]
      · simp [normalizeOrdTriangle, (lt_of_le_of_ne t.2.1 hab), (lt_of_le_of_ne t.2.2 hbc),
          ordStrictInclusion2, strictOrderIncl]

/-- The last-vertex map recovers the original strict triangle with coefficient
one; the other five flags collapse and have zero normalized coefficient. -/
theorem barycentricChain2_lastVertex (c : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap (chainMax (P := P)) chainMax_monotone)
      (barycentricChain2 c)) = normalizeOrdChain2 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, orderCxMap, normalizeOrdChain2, normalizeOrdTriangle]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Full-nerve degree-two exactness for the actual path-class universal cover of the cube quotient. -/

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Degree-two exactness in the actual path-class universal cover, retaining its full
 three-cell boundary. No desired asphericity or homology premise is assumed. -/
theorem exists_universal_bdry3_of_cycle_davis (A : CommRel V) (a : Sph A)
    (z : UF (orderCx (QCube A)) (qProjCube a) →₀ ℤ)
    (hz : Comb.bdry2 (uCover (orderCx (QCube A)) (qProjCube a)) z = 0) :
    ∃ y : UOrdTet (QCube A) (qProjCube a) →₀ ℤ, uOrdBoundary3 y = z :=
  exists_uOrdBoundary3_of_cover_exact qProjCube_isPosetCover a
    (isConnected_davis A) (simplyConnected_davis A)
    (exists_cellular_bdry3_of_cycle_davis A) z hz

/-- The same exactness at every base vertex of the quotient. -/
theorem exists_universal_bdry3_of_cycle_qCube (A : CommRel V) (b : QCube A)
    (z : UF (orderCx (QCube A)) b →₀ ℤ)
    (hz : Comb.bdry2 (uCover (orderCx (QCube A)) b) z = 0) :
    ∃ y : UOrdTet (QCube A) b →₀ ℤ, uOrdBoundary3 y = z := by
  obtain ⟨a, rfl⟩ := qProjCube_isPosetCover.surj b <;> grind [exists_universal_bdry3_of_cycle_davis]

/-! Independence of actual universal-cover fillings modulo three-boundaries. -/

/-- Projected fillings of the same lifted boundary differ by an ordinary three-boundary. -/
theorem projected_fillings_difference_boundary3 (A : CommRel V) (b : QCube A)
    (c d : (uCover (orderCx (QCube A)) b).F →₀ ℤ)
    (h : Comb.bdry2 (uCover (orderCx (QCube A)) b) c =
      Comb.bdry2 (uCover (orderCx (QCube A)) b) d) :
    ∃ y : OrdTet (QCube A) →₀ ℤ,
      ordBoundary3 y = hurewicz (orderCx (QCube A)) b c -
        hurewicz (orderCx (QCube A)) b d := by
  obtain ⟨y, hy⟩ := (by
    apply exists_universal_bdry3_of_cycle_qCube A b
    simp_all : ∃ y : UOrdTet (QCube A) b →₀ ℤ, uOrdBoundary3 y = c - d)
  refine ⟨Finsupp.mapDomain (fun t  => t.1.2) y, ?_⟩
  rw [← hurewicz_uOrdBoundary3, hy, map_sub]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! Deleting the positive corner of the cube quotient creates no new boundaries: a cycle in the
link of the corner is translated to all other corners, and the signed translates cancel. -/

variable {V : Type u} [DecidableEq V] {A : CommRel V}

/-- Reversing the signs in the directions of `T`. -/
def QCube.flip (T : Finset V) (c : QCube A) : QCube A :=
  ⟨c.spx, fun v => if v ∈ c.spx then 0 else c.sgn v + if v ∈ T then 1 else 0, c.isSimplex,
    fun _ h => ite_eq_left h⟩

theorem QCube.flip_monotone (T : Finset V) : Monotone (flip (A := A) T) := fun c d h =>
  ⟨h.1, fun v (hv : v ∉ d.spx) => by
    have : v ∉ c.spx := fun i => hv (h.1 i)
    simp [flip, hv, this, h.2 v hv]⟩

theorem QCube.flip_insert {s : V} {T : Finset V} {c : QCube A} (hs : s ∈ c.spx) :
    flip (insert s T) c = flip T c :=
  QCube.ext' rfl fun v hv => by
    have : v ≠ s := fun h => hv (h ▸ hs)
    simp [flip, this]

theorem spx_nonempty_of_corner_lt {c : QCube A} (h : positiveCorner A < c) : c.spx.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.2 fun h0 => h.ne (QCube.ext' h0.symm h.le.2)

variable [Fintype V] [Nonempty V]

/-- The signed translates of a chain in the link of the corner cancel. -/
theorem sum_flip_eq_zero {u : Ch (QCube A)} (hu : u ∈ IncOn (positiveCorner A < ·)) :
    ∑ T : Finset V, (-1 : ℤ) ^ T.card • cmap (QCube.flip T) u = 0 := by
  induction hu using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨l, ⟨hl, hA⟩, rfl⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, ∀ c ∈ l, s ∈ c.spx := by
      cases l with
      | nil => exact ⟨Classical.arbitrary V, by simp⟩
      | cons a l =>
        obtain ⟨s, hs⟩ := spx_nonempty_of_corner_lt (hA a (by simp))
        exact ⟨s, List.forall_mem_cons.2 ⟨hs, fun c hc => (List.rel_of_pairwise_cons hl.pairwise hc).1 hs⟩⟩
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ s),
      Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have h1 : s ∉ T := fun h => by simpa using Finset.mem_powerset.1 hT h
    simp only [cmap_of, Finset.card_insert_of_notMem h1,
      List.map_congr_left fun c hc => QCube.flip_insert (T := T) (hs c hc)]
    simp [pow_succ]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, Finset.sum_add_distrib]
  | neg x _ hx => simp [hx]

/-- A cycle in the link of the corner bounds away from the corner. -/
theorem corner_cycle_bounds {u : Ch (QCube A)} (hu : u ∈ IncOn (positiveCorner A < ·))
    (hd : Nerve.bdry u = 0) : ∃ y ∈ IncOn (· ≠ positiveCorner A), Nerve.bdry y = u := by
  let v := positiveCorner A
  refine ⟨-∑ T ∈ Finset.univ.erase ∅, (-1 : ℤ) ^ T.card •
    consMap (QCube.flip T v) (cmap (QCube.flip T) u), neg_mem (sum_mem fun T hT => zsmul_mem ?_ _), ?_⟩
  · clear hd
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT)
    induction hu using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨l, ⟨hl, hA⟩, rfl⟩ := h
      refine of_mem_incOn (l := (v :: l).map (QCube.flip T)) (List.isChain_map_of_isChain _
        (fun _ _ h => QCube.flip_monotone T h) (List.isChain_cons.2
          ⟨fun y hy => (hA y (List.mem_of_mem_head? hy)).le, hl⟩)) (List.forall_mem_map.2
          (List.forall_mem_cons.2 ⟨fun h => ?_, fun b hb h => ?_⟩))
      · simpa [QCube.flip, v, positiveCorner, hs] using congrFun (congrArg QCube.sgn h) s
      · exact (spx_nonempty_of_corner_lt (hA b hb)).ne_empty (congrArg QCube.spx h)
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | neg x _ hx => simpa using hx
  · have h := sum_flip_eq_zero hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h
    have h0 : cmap (QCube.flip ∅) u = u := by
      rw [show QCube.flip (A := A) ∅ = id from
        funext fun c => QCube.ext' rfl fun v (hv : v ∉ c.spx) => by simp [QCube.flip, hv], cmap_id]
    simp only [map_neg, map_sum, map_zsmul, bdry_consMap, ← cmap_bdry, hd, map_zero, sub_zero]
    simp only [Finset.card_empty, pow_zero, one_smul, h0] at h
    exact (eq_neg_of_add_eq_zero_left h).symm

/-- A chain that bounds in the cube quotient bounds away from the corner. -/
theorem bounds_off_corner {z : Ch (QCube A)} (hz : z ∈ IncOn (· ≠ positiveCorner A))
    (h : ∃ y ∈ Inc (QCube A), Nerve.bdry y = z) :
    ∃ y ∈ IncOn (· ≠ positiveCorner A), Nerve.bdry y = z := by
  classical
  let v := positiveCorner A
  let π : Ch (QCube A) →+ Ch (QCube A) := FreeAbelianGroup.lift fun l => if v ∈ l then 0 else .of l
  have h1 x : π (consMap v x) = 0 :=
    ext_apply (F := π.comp (consMap v)) (G := 0) (fun l => by simp [π]) x
  have h2 {x} (hx : x ∈ IncOn (· ≠ v)) : π x = x := by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨l, ⟨_, hA⟩, rfl⟩ := h
      have : v ∉ l := fun h => hA v h rfl
      simp [π, this]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | neg x _ hx => rw [map_neg, hx]
  have key {y} (hy : y ∈ Inc (QCube A)) : ∃ a b, y = consMap v a + b ∧
      b ∈ IncOn (· ≠ v) ∧ π a ∈ IncOn (v < ·) := by
    induction hy using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨l, hl, rfl⟩ := h
      by_cases h : v ∈ l
      · cases l with
        | nil => simp at h
        | cons a t =>
          have hp := List.pairwise_cons.1 hl.pairwise
          have ha : a ≤ v := by
            obtain rfl | h := List.mem_cons.1 h
            exacts [le_rfl, hp.1 v h]
          obtain rfl : a = v := QCube.ext' (Finset.subset_empty.1 ha.1) ha.2
          refine ⟨.of t, 0, by simp, zero_mem _, ?_⟩
          by_cases h' : v ∈ t
          · simp [π, h']
          · simpa [π, h'] using of_mem_incOn hl.tail
              fun c hc => lt_of_le_of_ne (hp.1 c hc) fun h => h' (h ▸ hc)
      · exact ⟨0, .of l, by simp, of_mem_incOn hl fun a ha h' => h (h' ▸ ha), by simp⟩
    | zero => exact ⟨0, 0, by simp, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, rfl, hb, ha⟩ := hx
      obtain ⟨c, d, rfl, hd, hc⟩ := hy
      exact ⟨a + c, b + d, by rw [map_add]; abel, add_mem hb hd, by rw [map_add]; exact add_mem ha hc⟩
    | neg x _ hx =>
      obtain ⟨a, b, rfl, hb, ha⟩ := hx
      exact ⟨-a, -b, by rw [map_neg]; abel, neg_mem hb, by rw [map_neg]; exact neg_mem ha⟩
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨a, b, rfl, hb, ha⟩ := key hy
  have h3 : Nerve.bdry (consMap v a + b) = π a + Nerve.bdry b := by
    have := h2 hz
    rw [map_add, bdry_consMap, map_add, map_sub, h1, sub_zero, h2 (bdry_mem_incOn hb)] at this
    rw [map_add, bdry_consMap]
    exact this.symm
  obtain ⟨c, hc, hd⟩ := corner_cycle_bounds ha (by
    have := bdry_bdry (consMap v a + b)
    rwa [h3, map_add, bdry_bdry, add_zero] at this)
  exact ⟨c + b, add_mem hc hb, by rw [map_add, hd, h3]⟩

/-- A cycle of retained cells that bounds in the cube quotient bounds among retained cells. -/
theorem qOld_bounds {z : Ch (QOld A)} (hz : z ∈ Inc (QOld A))
    (h : ∃ y ∈ Inc (QCube A), Nerve.bdry y = cmap Subtype.val z) :
    ∃ y ∈ Inc (QOld A), Nerve.bdry y = z := by
  have hp : (fun c : QCube A => ¬(c.spx = ∅ ∧ c.sgn = 0)) = (· ≠ positiveCorner A) :=
    funext fun c => propext (not_congr ⟨fun h => QCube.ext' h.1 fun v _ => congrFun h.2 v,
      fun h => h ▸ ⟨rfl, rfl⟩⟩)
  obtain ⟨y, hy, hd⟩ := bounds_off_corner (hp ▸ cmap_val_mem_incOn _ hz) h
  obtain ⟨y, hi, rfl⟩ := exists_preimage_of_mem_incOn _ (hp ▸ hy)
  refine ⟨y, hi, cmap_val_injective _ ?_ ((cmap_bdry _ y).trans hd)⟩
  rw [hp]
  obtain ⟨s⟩ := ‹Nonempty V›
  exact ⟨QCube.flip {s} (positiveCorner A), fun h => by
    simpa [QCube.flip, positiveCorner] using congrFun (congrArg QCube.sgn h) s⟩

end FiniteChains.Davis
