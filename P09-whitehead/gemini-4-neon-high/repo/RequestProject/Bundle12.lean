module

public import RequestProject.Bundle11
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Order.WellFounded
public import RequestProject.Bundle06
public import Mathlib.Topology.Separation.Hausdorff
public import RequestProject.Bundle03
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import RequestProject.Bundle07
public import RequestProject.Bundle01
public import RequestProject.Statement
public import RequestProject.Bundle04
public import RequestProject.Bundle09
public import RequestProject.Bundle05
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u

namespace FiniteChains.Comb
section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem mathlibOrderNerveChainMap_cycle f hf
    (c : LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom)) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule Q) 1).hom
      (((mathlibOrderNerveChainMap f hf).f 2).hom c.val) = 0 := by
  let d := (mathlibOrderNerveCycleEquiv P).symm c
  have he := congrArg Subtype.val ((mathlibOrderNerveCycleEquiv P).apply_symm_apply c)
  change (Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P)) d.val = c.val at he
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain] at he
  have h := mathlibOrderNerveChainMap_two f hf d.val
  rw [he] at h
  rw [h, mathlibOrderNerve_d2, bdry2_chain2, d.property, map_zero,
    Finsupp.mapDomain_zero]

/-- The actual Mathlib chain map restricted to genuine two-cycles. -/
def mathlibOrderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom) →ₗ[ℤ]
    LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 1).hom) where
  toFun c := ⟨((mathlibOrderNerveChainMap f hf).f 2).hom c.val,
    mathlibOrderNerveChainMap_cycle f hf c⟩
  map_add' c d := Subtype.ext (map_add ((mathlibOrderNerveChainMap f hf).f 2).hom c.val d.val)
  map_smul' n c := Subtype.ext (map_smul ((mathlibOrderNerveChainMap f hf).f 2).hom n c.val)

/-- The actual cycle-kernel comparison is natural under monotone maps. -/
theorem mathlibOrderNerveCycleEquiv_natural f hf
    c :
    mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c) =
      mathlibOrderNerveCycleEquiv Q (orderNerveCycleMap f hf c) := by
  ext
  change ((mathlibOrderNerveChainMap f hf).f 2).hom
      ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P)) c.val) =
    (Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv Q))
      (chain2 (orderCxMap f hf) c.val)
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  exact mathlibOrderNerveChainMap_two f hf c.val

/-- The actual Mathlib cycle map preserves the actual three-boundary range. -/
theorem mathlibOrderNerveCycleMap_boundaries f hf :
    LinearMap.range (mathlibOrderNerveBoundary3Cycles P) ≤
      (LinearMap.range (mathlibOrderNerveBoundary3Cycles Q)).comap
        (mathlibOrderNerveCycleMap f hf) := by
  rintro c ⟨y, rfl⟩
  obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
  refine ⟨((mathlibOrderNerveChainMap f hf).f 3).hom
    (Finsupp.mapDomain (ordTetNerveEquiv P) d), ?_⟩
  ext
  change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule Q) 2).hom
      (((mathlibOrderNerveChainMap f hf).f 3).hom
        (Finsupp.mapDomain (ordTetNerveEquiv P) d)) =
    ((mathlibOrderNerveChainMap f hf).f 2).hom
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 2).hom
          (Finsupp.mapDomain (ordTetNerveEquiv P) d))
  rw [mathlibOrderNerveChainMap_three, mathlibOrderNerve_d3,
    mathlibOrderNerve_d3, mathlibOrderNerveChainMap_two, chain2_ordBoundary3]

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
    (mathlibOrderNerveCycleMap f hf) (mathlibOrderNerveCycleMap_boundaries f hf)

/-- The actual homology-quotient comparison is natural under monotone maps. -/
theorem mathlibOrderNerveH2Equiv_natural f hf
    z :
    mathlibOrderNerveQuotientH2Map f hf (mathlibOrderNerveH2Equiv P z) =
      mathlibOrderNerveH2Equiv Q (orderNerveH2Map f hf z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    change Submodule.Quotient.mk
      (mathlibOrderNerveCycleMap f hf (mathlibOrderNerveCycleEquiv P c)) =
        Submodule.Quotient.mk
          (mathlibOrderNerveCycleEquiv Q (orderNerveCycleMap f hf c))
    rw [mathlibOrderNerveCycleEquiv_natural]

/-- A proved zero homology map transports to the genuine Mathlib differential quotient map. -/
theorem mathlibOrderNerveQuotientH2Map_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    mathlibOrderNerveQuotientH2Map f hf = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (mathlibOrderNerveH2Equiv P).surjective z
  rw [mathlibOrderNerveH2Equiv_natural, hzero, LinearMap.zero_apply, (mathlibOrderNerveH2Equiv Q).map_zero,
    LinearMap.zero_apply]

open CategoryTheory CategoryTheory.Limits
def mathlibOrderNerveShortComplexMap (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveShortComplex P ⟶ mathlibOrderNerveShortComplex Q where
  τ₁ := (mathlibOrderNerveChainMap f hf).f 3
  τ₂ := (mathlibOrderNerveChainMap f hf).f 2
  τ₃ := (mathlibOrderNerveChainMap f hf).f 1
  comm₁₂ := by
    have h := (mathlibOrderNerveChainMap f hf).comm 3 2
    simpa only [mathlibOrderNerveShortComplex, AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, AlgebraicTopology.AlternatingFaceMapComplex.objD] using h
  comm₂₃ := by
    have h := (mathlibOrderNerveChainMap f hf).comm 2 1
    simpa only [mathlibOrderNerveShortComplex, AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, AlgebraicTopology.AlternatingFaceMapComplex.objD] using h

/-- Actual cycle and quotient maps form Mathlib's verified homology map data. -/
def mathlibOrderNerveLeftHomologyMapData (f : P → Q) (hf : Monotone f) :
    ShortComplex.LeftHomologyMapData (mathlibOrderNerveShortComplexMap f hf)
      (mathlibOrderNerveShortComplex P).moduleCatLeftHomologyData
      (mathlibOrderNerveShortComplex Q).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (mathlibOrderNerveCycleMap f hf)
  φH := ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf)
  commi := by
    apply ModuleCat.hom_ext
    ext c
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    ext c
    apply Subtype.ext
    have h := congrArg (fun m :
      ModuleCat.of ℤ (ComposableArrows P 3 →₀ ℤ) ⟶
        ModuleCat.of ℤ (ComposableArrows Q 2 →₀ ℤ) => m c)
      (mathlibOrderNerveShortComplexMap f hf).comm₁₂
    exact h.symm
  commπ := by
    apply ModuleCat.hom_ext
    ext c
    rfl

/-- The actual categorical homology map is conjugate to the genuine differential quotient map. -/
theorem mathlibOrderNerve_homologyMap_eq f hf :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) =
      (mathlibOrderNerveShortComplex P).moduleCatHomologyIso.hom ≫
        ModuleCat.ofHom (mathlibOrderNerveQuotientH2Map f hf) ≫
          (mathlibOrderNerveShortComplex Q).moduleCatHomologyIso.inv :=
  (mathlibOrderNerveLeftHomologyMapData f hf).homologyMap_eq

/-- A proved zero order-homology map gives the zero actual categorical homology map. -/
theorem mathlibOrderNerve_homologyMap_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) = 0 := by simp_all [zero_comp, comp_zero, mathlibOrderNerve_homologyMap_eq, mathlibOrderNerveQuotientH2Map_zero]

/-- The categorical homology comparison commutes with the actual monotone-map homology map. -/
theorem mathlibOrderNerveCategoricalH2Equiv_natural f hf
    z :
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

open CategoryTheory
theorem mathlibOrderNerveShortComplexIso_natural f hf :
    mathlibOrderNerveShortComplexMap f hf ≫ (mathlibOrderNerveShortComplexIso Q).hom =
    (mathlibOrderNerveShortComplexIso P).hom ≫
      (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  have h := (HomologicalComplex.natIsoSc' (ModuleCat ℤ) (ComplexShape.down ℕ) 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (by decide : (ComplexShape.down ℕ).Rel 3 2))
    ((ComplexShape.down ℕ).next_eq' (by decide : (ComplexShape.down ℕ).Rel 2 1))).inv.naturality
      (mathlibOrderNerveChainMap f hf)
  tauto

/-- The segment and full-chain-complex homology maps agree under the proved identification. -/
theorem mathlibOrderNerveComplex_homologyMap_natural f hf :
    ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf) ≫
      ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso Q)).hom =
    ((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
        (mathlibOrderNerveShortComplexIso P)).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) := by
  change (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ ≫
      (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ =
    (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _ ≫
      (ShortComplex.homologyFunctor (ModuleCat ℤ)).map _
  rw [← Functor.map_comp, ← Functor.map_comp, mathlibOrderNerveShortComplexIso_natural]

/-- A proved zero order-homology map induces zero on the actual full Mathlib chain complex. -/
theorem mathlibOrderNerveComplex_homologyMap_zero (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) = 0 := by
  apply (cancel_epi (((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
    (mathlibOrderNerveShortComplexIso P)).hom)).mp
  rw [← mathlibOrderNerveComplex_homologyMap_natural,
    mathlibOrderNerve_homologyMap_zero f hf hzero]
  simp_all

/-- The actual order-cell homology equivalence is natural on full chain-complex homology. -/
theorem mathlibOrderNerveComplexH2Equiv_natural f hf
    z :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z) =
      mathlibOrderNerveComplexH2Equiv Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k =>
        k (mathlibOrderNerveCategoricalH2Equiv P z))
    (mathlibOrderNerveComplex_homologyMap_natural f hf)
  change (((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (mathlibOrderNerveShortComplexIso Q)).hom)
        ((ShortComplex.homologyMap (mathlibOrderNerveShortComplexMap f hf)).hom
          (mathlibOrderNerveCategoricalH2Equiv P z)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z) at h
  rw [mathlibOrderNerveCategoricalH2Equiv_natural] at h
  exact h.symm
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def ordNerveChain0 : (P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun p => FreeAbelianGroup.of [p])

theorem ordNerveChain0_bdry1 c :
    ordNerveChain0 (bdry1 (orderCx P) c) = Nerve.bdry (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [bdry1_single]
    simp
    simp [ordNerveChain0, ordNerveChain1, orderCx, Nerve.bdryOn,
      Nerve.consMap_of, smul_sub, Finsupp.linearCombination_single]

  | _ => simp_all
theorem ordNerveChain1_mem_inc c :
    ordNerveChain1 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    simp [ordNerveChain1, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    simpa [List.isChain_cons] using e.2

  | _ => aesop
theorem ordNerveChain1_lengthProjection (c : OrdEdge P →₀ ℤ) :
    Nerve.lengthProjection 2 (ordNerveChain1 c) = ordNerveChain1 c := by
  induction c using Finsupp.induction_linear with
  | single e n => simp [ordNerveChain1]

  | _ => simp_all
theorem ordNerveChain1_chain1 (f : P → Q) hf (c : OrdEdge P →₀ ℤ) :
    ordNerveChain1 (chain1 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    change ordNerveChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
      (Finsupp.single e n)) = _
    rw [Finsupp.mapDomain_single]
    simp [ordNerveChain1, Nerve.cmap_of, orderCxMap]
  | _ => simp_all
end

section
variable {P : Type u} [PartialOrder P]
def normalizedStrictChain1 (g : P → P) (hg : Monotone g) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge P →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap g hg)).comp (chain1 (strictOrderIncl P)))

theorem normalizedStrictChain1_single (g : P → P) hg
    e n :
    normalizedStrictChain1 g hg (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(g e.1.1, g e.1.2), hg e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap g hg).onE
    (Finsupp.mapDomain (strictOrderIncl P).onE (Finsupp.single e n))) = _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, normalizeOrdChain1_single]
  rfl

theorem normalizedStrictChain1_id (c : StrictOrdEdge P →₀ ℤ) :
    normalizedStrictChain1 id monotone_id c = c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [normalizedStrictChain1_single]
    simp [normalizeOrdEdge, e.2.ne]

  | _ => simp_all
theorem normalizedStrictChain1_zero_of_comparable_equal
    (g : P → P) hg (he : ∀ {a b}, a ≤ b → g a = g b)
    (c : StrictOrdEdge P →₀ ℤ) : normalizedStrictChain1 g hg c = 0 := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [normalizedStrictChain1_single]
    simp [normalizeOrdEdge, he e.2.le]

  | _ => simp_all
theorem strict_oneCycle_comparable_boundary (g h : P → P)
    hg hh (hgh : ∀ x, g x ≤ h x)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y,
      bdry2 (strictOrderCx P) y = normalizedStrictChain1 h hh c -
        normalizedStrictChain1 g hg c := by
  let w := chain1 (strictOrderIncl P) c
  have hw : bdry1 (orderCx P) w = 0 := by
    rw [bdry1_chain1, hc, map_zero]
  let p := Nerve.prism g h (ordNerveChain1 w)
  have hp :=
    Nerve.prism_mem_inc hg hh hgh (ordNerveChain1_mem_inc w)
  have hd : Nerve.bdry (ordNerveChain1 w) = 0 := by
    rw [← ordNerveChain0_bdry1, hw, map_zero]
  have hb : Nerve.bdry p = Nerve.cmap h (ordNerveChain1 w) -
      Nerve.cmap g (ordNerveChain1 w) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain1 w)
  let b := Nerve.lengthProjection 3 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 3 b = b := Nerve.lengthProjection_idempotent _ _
  have hy : bdry2 (orderCx P) (decodeOrdNerve2 b) =
      chain1 (orderCxMap h hh) w - chain1 (orderCxMap g hg) w := by
    apply ordNerveChain1_injective
    rw [ordNerveChain1_bdry2, ordNerveChain2_decode hbi, hdeg, map_sub]
    rw [← Nerve.lengthProjection_bdry, hb, map_sub,
      ← ordNerveChain1_chain1 h hh, ← ordNerveChain1_chain1 g hg,
      ordNerveChain1_lengthProjection, ordNerveChain1_lengthProjection]
  refine ⟨normalizeOrdChain2 (decodeOrdNerve2 b), ?_⟩
  rw [bdry2_normalizeOrdChain2, hy, map_sub]
  rfl

theorem strict_oneCycle_boundary_of_roof_collapse (g h : P → P)
    (hg : Monotone g) (hh : Monotone h) (hgi : ∀ x, g x ≤ x)
    (hgh : ∀ x, g x ≤ h x) (he : ∀ {a b}, a ≤ b → h a = h b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y, bdry2 (strictOrderCx P) y = c := by
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary g id hg monotone_id hgi c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary g h hg hh hgh c hc
  refine ⟨y - z, ?_⟩
  rw [map_sub, hy, hz, normalizedStrictChain1_id,
    normalizedStrictChain1_zero_of_comparable_equal h hh he]
  abel
end

section
open FreeAbelianGroup
variable {P : Type u}
def decodeOrdVertexList : List P → P →₀ ℤ
  | [a] => Finsupp.single a 1
  | _ => 0

def decodeOrdNerve0 : Nerve.Ch P →+ (P →₀ ℤ) := lift decodeOrdVertexList

theorem decodeOrdNerve0_encode (c : P →₀ ℤ) :
    decodeOrdNerve0 (ordNerveChain0 c) = c := by
  induction c using Finsupp.induction_linear with
  | single p n => simp [ordNerveChain0, decodeOrdNerve0, decodeOrdVertexList]

  | _ => simp_all
theorem ordNerveChain0_injective : Function.Injective (ordNerveChain0 (P := P)) := by
  intro c d h
  simpa [decodeOrdNerve0_encode] using congrArg decodeOrdNerve0 h

variable [PartialOrder P]

theorem ordNerveChain1_cycle_iff c :
    Nerve.bdry (ordNerveChain1 c) = 0 ↔ bdry1 (orderCx P) c = 0 := by
  rw [← ordNerveChain0_bdry1]
  exact ⟨fun h => ordNerveChain0_injective (P := P) (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

theorem ordNerveChain1_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain1 (decodeOrdEdgeList l) = Nerve.lengthProjection 2 (of l) := by
  cases l with
  | nil => simp [decodeOrdEdgeList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdEdgeList]
    | cons b l =>
      cases l with
      | nil =>
        have h : a ≤ b := by simpa [List.isChain_cons] using hl
        simp [decodeOrdEdgeList, h, ordNerveChain1]
      | cons c l => simp [decodeOrdEdgeList]

theorem ordNerveChain1_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain1 (decodeOrdNerve1 c) = Nerve.lengthProjection 2 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx => grind [decodeOrdNerve1_of, ordNerveChain1_decode_of]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => simp_all
end

section
open FreeAbelianGroup
variable {P : Type u}
@[simp] theorem decodeOrdNerve0_of (l : List P) :
    decodeOrdNerve0 (of l) = decodeOrdVertexList l := lift_apply_of _ _

theorem ordNerveChain0_decode (c : Nerve.Ch P) :
    ordNerveChain0 (decodeOrdNerve0 c) = Nerve.lengthProjection 1 c := by
  apply Nerve.ext_apply
    (F := ordNerveChain0.toAddMonoidHom.comp decodeOrdNerve0) (G := Nerve.lengthProjection 1)
  intro l
  cases l with
  | nil => simp [decodeOrdVertexList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdVertexList, ordNerveChain0]
    | cons b l => simp [decodeOrdVertexList]
end

section
open CategoryTheory
variable (P : Type) [PartialOrder P]
def orderNerveRealization : TopCat := SSet.toTop.obj (nerve P)

/-- The canonical actual map from the poset nerve to the singular set of its realization. -/
def orderNerveRealizationUnit :
    nerve P ⟶ TopCat.toSSet.obj (orderNerveRealization P) :=
  sSetTopAdj.unit.app (nerve P)

/-- Free integral chains on the actual singular simplicial set of the realization. -/
def orderNerveRealizationSingularModule : SimplicialObject (ModuleCat ℤ) :=
  TopCat.toSSet.obj (orderNerveRealization P) ⋙ ModuleCat.free ℤ

/-- The actual realization-unit chain map into the free singular chains. -/
def orderNerveRealizationChainComparison :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶
      AlgebraicTopology.AlternatingFaceMapComplex.obj
        (orderNerveRealizationSingularModule P) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight (orderNerveRealizationUnit P) (ModuleCat.free ℤ))

/-- The canonical comparison on actual categorical second homology. -/
def orderNerveRealizationH2Comparison :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
      (AlgebraicTopology.AlternatingFaceMapComplex.obj
        (orderNerveRealizationSingularModule P)).homology 2 :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
    (orderNerveRealizationChainComparison P)

variable {P} {Q : Type} [PartialOrder Q]

/-- The actual realized map induced by a monotone map of posets. -/
def orderNerveRealizationMap (f : P → Q) (hf : Monotone f) :
    orderNerveRealization P ⟶ orderNerveRealization Q :=
  SSet.toTop.map (nerveMap hf.functor)

/-- The canonical realization-unit comparison is natural under actual monotone maps. -/
theorem orderNerveRealizationUnit_natural f hf :
    nerveMap hf.functor ≫ orderNerveRealizationUnit Q =
      orderNerveRealizationUnit P ≫ TopCat.toSSet.map (orderNerveRealizationMap f hf) :=
  sSetTopAdj.unit.naturality (nerveMap hf.functor)

/-- The actual chain map on the free singular chains induced by the realized map. -/
def orderNerveRealizationSingularChainMap (f : P → Q) (hf : Monotone f) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj
      (orderNerveRealizationSingularModule P) ⟶
    AlgebraicTopology.AlternatingFaceMapComplex.obj
      (orderNerveRealizationSingularModule Q) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map
    (CategoryTheory.Functor.whiskerRight
      (TopCat.toSSet.map (orderNerveRealizationMap f hf)) (ModuleCat.free ℤ))

/-- The actual realization comparison is natural on the actual chain complexes. -/
theorem orderNerveRealizationChainComparison_natural f hf :
    mathlibOrderNerveChainMap f hf ≫ orderNerveRealizationChainComparison Q =
      orderNerveRealizationChainComparison P ≫ orderNerveRealizationSingularChainMap f hf := by
  change (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).map _
  dsimp only [mathlibOrderNerveModuleMap]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.whiskerRight_comp,
    ← CategoryTheory.Functor.whiskerRight_comp, orderNerveRealizationUnit_natural]

/-- Naturality also holds on actual categorical second homology. -/
theorem orderNerveRealizationH2Comparison_natural f hf :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf) ≫ orderNerveRealizationH2Comparison Q =
      orderNerveRealizationH2Comparison P ≫
        (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
          (orderNerveRealizationSingularChainMap f hf) := by
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    orderNerveRealizationChainComparison_natural]
end

section
open CategoryTheory
def orderNerveRealizationSimplex (P : Type) [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    SimplexCategory.toTop.obj n ⟶ orderNerveRealization P :=
  SSet.toTopSimplex.inv.app n ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s)

/-- Realized simplex maps commute with actual monotone maps of posets. -/
theorem orderNerveRealizationSimplex_natural {P Q : Type} [PartialOrder P]
    [PartialOrder Q] (f : P → Q) (hf : Monotone f) {n : SimplexCategory}
    (s : (nerve P).obj (Opposite.op n)) :
    orderNerveRealizationSimplex P s ≫ orderNerveRealizationMap f hf =
      orderNerveRealizationSimplex Q ((nerveMap hf.functor).app _ s) := by
  unfold orderNerveRealizationSimplex orderNerveRealizationMap
  rw [Category.assoc, ← Functor.map_comp]
  congr 2

/-- Canonical realized simplices respect every simplex operator, including faces
and degeneracies. This is the attaching-map compatibility for the realization. -/
theorem orderNerveRealizationSimplex_operator (P : Type) [PartialOrder P]
    {m n : SimplexCategory} (a : m ⟶ n) (s : (nerve P).obj (Opposite.op n)) :
    SimplexCategory.toTop.map a ≫ orderNerveRealizationSimplex P s =
      orderNerveRealizationSimplex P ((nerve P).map a.op s) := by
  unfold orderNerveRealizationSimplex
  rw [← Category.assoc, SSet.toTopSimplex.inv.naturality a, Category.assoc,
    Functor.comp_map, ← Functor.map_comp]
  congr 2

/-- Every point of the actual realization lies in a canonical realized simplex. -/
theorem orderNerveRealizationSimplex_jointly_surjective (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) :
    ∃ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n))
      (z : SimplexCategory.toTop.obj n), orderNerveRealizationSimplex P s z = x := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
  have ht := CategoryTheory.Limits.isColimitOfPreserves (CategoryTheory.forget TopCat) hc
  obtain ⟨j, y, hy⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit ht x
  refine ⟨j.unop.1.unop, j.unop.2, SSet.toTopSimplex.hom.app _ y, ?_⟩
  change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
      (SSet.toTopSimplex.inv.app _ (SSet.toTopSimplex.hom.app _ y)) = x
  have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
  erw [hi]
  exact hy

/-- Continuity on the actual realization is detected by its canonical continuous simplices. -/
theorem orderNerveRealization_continuous_iff (P : Type) [PartialOrder P]
    {X : Type*} [TopologicalSpace X] (f : orderNerveRealization P → X) :
    Continuous f ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      Continuous (f ∘ orderNerveRealizationSimplex P s) := by
  constructor
  · fun_prop
  · intro h
    letI := sSetTopAdj.leftAdjoint_preservesColimits
    have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
      (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
    apply (TopCat.continuous_iff_of_isColimit _ hc f).mpr
    intro j
    have hj := (h j.unop.1.unop j.unop.2).comp
      (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous
    convert hj using 1
    all_goals try rfl
    funext y
    change f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y) =
      f (SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
        (SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y)))
    have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
    change SSet.toTopSimplex.inv.app j.unop.1.unop
      (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
    rw [hi]

/-- The actual realization has the weak topology defined by its canonical simplices. -/
theorem orderNerveRealization_isOpen_iff (P : Type) [PartialOrder P]
    U :
    IsOpen U ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      IsOpen (orderNerveRealizationSimplex P s ⁻¹' U) := by
  constructor
  · intro h n s
    exact h.preimage (orderNerveRealizationSimplex P s).hom.continuous
  · intro h
    letI := sSetTopAdj.leftAdjoint_preservesColimits
    have hc := CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
      (CategoryTheory.Presheaf.colimitOfRepresentable (nerve P))
    apply (TopCat.isOpen_iff_of_isColimit _ hc U).mpr
    intro j
    have hj := (h j.unop.1.unop j.unop.2).preimage
      (SSet.toTopSimplex.hom.app j.unop.1.unop).hom.continuous
    convert hj using 1
    all_goals try rfl
    ext y
    change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) y ∈ U ↔
      SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2)
        (SSet.toTopSimplex.inv.app j.unop.1.unop
          (SSet.toTopSimplex.hom.app j.unop.1.unop y)) ∈ U
    have hi := congrArg (fun k => k y) (SSet.toTopSimplex.hom_inv_id_app j.unop.1.unop)
    change SSet.toTopSimplex.inv.app j.unop.1.unop
      (SSet.toTopSimplex.hom.app j.unop.1.unop y) = y at hi
    rw [hi]

/-- Closedness on the actual realization is detected simplex by simplex. -/
theorem orderNerveRealization_isClosed_iff (P : Type) [PartialOrder P]
    U :
    IsClosed U ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      IsClosed (orderNerveRealizationSimplex P s ⁻¹' U) := by
  simpa [← isOpen_compl_iff, Set.preimage_compl] using
    orderNerveRealization_isOpen_iff P Uᶜ

def orderNerveAffineSimplex {P : Type} [PartialOrder P] (v : P → ℝ)
    {n} (s : (nerve P).obj (Opposite.op n)) :
    C(SimplexCategory.toTop.obj n, ℝ) where
  toFun z := ∑ i, z.down.weights i * v (s.obj i)
  continuous_toFun := by
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).continuous.comp continuous_uliftDown)).mul
      continuous_const

/-- Affine interpolation respects every actual topological simplex operator. -/
theorem orderNerveAffineSimplex_operator {P : Type} [PartialOrder P] (v : P → ℝ)
    {m n : SimplexCategory} (a : m ⟶ n) (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj m) :
    orderNerveAffineSimplex v s (SimplexCategory.toTop.map a z) =
      orderNerveAffineSimplex v ((nerve P).map a.op s) z := by
  change (∑ j, (Finsupp.mapDomain a.toOrderHom z.down.weights) j * v (s.obj j)) =
    ∑ i, z.down.weights i * v (s.obj (a.toOrderHom i))
  have hw : (fun j => (Finsupp.mapDomain a.toOrderHom z.down.weights) j) =
      FunOnFinite.linearMap ℝ ℝ a.toOrderHom z.down.weights := by
    funext j
    simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
      Finsupp.single_apply, Finset.sum_filter, eq_comm]
  change (∑ j, (fun j => (Finsupp.mapDomain a.toOrderHom z.down.weights) j) j * v (s.obj j)) = _
  rw [hw]
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  have h := Finset.sum_fiberwise Finset.univ a.toOrderHom
    (fun i => z.down.weights i * v (s.obj (a.toOrderHom i)))
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  simp_all

/-- The compatible affine functions form an actual cocone on the realized
representable-simplex diagram. -/
def orderNerveAffineCocone {P : Type} [PartialOrder P] (v : P → ℝ) :
    CategoryTheory.Limits.Cocone (Presheaf.functorToRepresentables (nerve P) ⋙ SSet.toTop) where
  pt := TopCat.of ℝ
  ι :=
    { app := fun j => SSet.toTopSimplex.hom.app j.unop.1.unop ≫
        TopCat.ofHom (orderNerveAffineSimplex v j.unop.2)
      naturality := by
        intro j k a
        apply TopCat.hom_ext
        ext z
        have hn := congrArg (fun f => f z)
          (SSet.toTopSimplex.hom.naturality a.unop.1.unop)
        change SSet.toTopSimplex.hom.app k.unop.1.unop
            (SSet.toTop.map (SSet.stdSimplex.map a.unop.1.unop) z) =
          SimplexCategory.toTop.map a.unop.1.unop
            (SSet.toTopSimplex.hom.app j.unop.1.unop z) at hn
        change orderNerveAffineSimplex v k.unop.2
            (SSet.toTopSimplex.hom.app k.unop.1.unop
              (SSet.toTop.map (SSet.stdSimplex.map a.unop.1.unop) z)) =
          orderNerveAffineSimplex v j.unop.2 (SSet.toTopSimplex.hom.app j.unop.1.unop z)
        rw [hn, orderNerveAffineSimplex_operator]
        congr 1
        exact congrArg (orderNerveAffineSimplex v) a.unop.2 }

/-- Continuous affine interpolation of arbitrary vertex values on the actual realization. -/
def orderNerveAffineRealization {P : Type} [PartialOrder P] (v : P → ℝ) :
    orderNerveRealization P ⟶ TopCat.of ℝ := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  exact (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable (nerve P))).desc (orderNerveAffineCocone v)

/-- The global affine function has the prescribed formula on each canonical simplex. -/
theorem orderNerveAffineRealization_simplex {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) :
    orderNerveRealizationSimplex P s ≫ orderNerveAffineRealization v =
      TopCat.ofHom (orderNerveAffineSimplex v s) := by
  letI := sSetTopAdj.leftAdjoint_preservesColimits
  have h := (CategoryTheory.Limits.isColimitOfPreserves SSet.toTop
    (Presheaf.colimitOfRepresentable (nerve P))).fac (orderNerveAffineCocone v)
      (Opposite.op (Functor.elementsMk (nerve P) (Opposite.op n) s))
  change SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ orderNerveAffineRealization v =
    SSet.toTopSimplex.hom.app n ≫ TopCat.ofHom (orderNerveAffineSimplex v s) at h
  unfold orderNerveRealizationSimplex
  simp_all

/-- A vertex indicator recovers each barycentric coordinate of a nondegenerate simplex. -/
theorem orderNerveAffineSimplex_indicator {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) (i : Fin (n.len + 1))
    (z : SimplexCategory.toTop.obj n) :
    orderNerveAffineSimplex (fun p => if p = s.obj i then 1 else 0) s z = z.down.weights i := by
  simp [orderNerveAffineSimplex, hs.eq_iff]

/-- Every simplex with distinct vertices is injectively realized, including its boundary. -/
theorem orderNerveRealizationSimplex_injective {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : Function.Injective s.obj) : Function.Injective (orderNerveRealizationSimplex P s) := by
  intro z w h
  apply ULift.ext
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  let v : P → ℝ := fun p => if p = s.obj i then 1 else 0
  have hf := congrArg (orderNerveAffineRealization v) h
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v s)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  erw [hc, hd] at hf
  exact (orderNerveAffineSimplex_indicator s hs i z).symm.trans
    (hf.trans (orderNerveAffineSimplex_indicator s hs i w))
theorem orderNerveAffineSimplex_indicator_pos_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) (p : P) :
    0 < orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z ↔
      p ∈ Set.range s.obj := by
  constructor
  · intro h
    by_contra hp
    have hn : ∀ i, s.obj i ≠ p := fun i hi => hp ⟨i, hi⟩
    simp [orderNerveAffineSimplex, hn] at h
  · rintro ⟨i, rfl⟩
    have hsum := Finset.single_le_sum
      (f := fun j => z.down.weights j * (if s.obj j = s.obj i then 1 else 0))
      (fun j _ => mul_nonneg (le_of_lt (hz j)) (by split_ifs <;> norm_num))
      (Finset.mem_univ i)
    have hi : z.down.weights i ≤ ∑ j, z.down.weights j * (if s.obj j = s.obj i then 1 else 0) := by simp_all
    exact (hz i).trans_le hi

/-- Two actual simplex interiors meeting in the realization have the same vertex set. -/
theorem orderNerveRealizationSimplex_interior_range_eq {P : Type} [PartialOrder P]
    {n m : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : (nerve P).obj (Opposite.op m))
    (z : SimplexCategory.toTop.obj n) (w : SimplexCategory.toTop.obj m)
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s z = orderNerveRealizationSimplex P t w) :
    Set.range s.obj = Set.range t.obj := by
  ext p
  let v : P → ℝ := fun q => if q = p then 1 else 0
  have hf := congrArg (orderNerveAffineRealization v) h
  have hc := congrArg (fun k => k z) (orderNerveAffineRealization_simplex v s)
  have hd := congrArg (fun k => k w) (orderNerveAffineRealization_simplex v t)
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex v s z at hc
  erw [hc, hd] at hf
  rw [← orderNerveAffineSimplex_indicator_pos_iff s z hz p,
    ← orderNerveAffineSimplex_indicator_pos_iff t w hw p]
  exact congrArg (fun r => 0 < r) hf ▸ Iff.rfl

/-- Nondegenerate simplices in the same dimension with meeting interiors are equal. -/
theorem orderNerveRealization_nonDegenerate_interior_eq {P : Type} [PartialOrder P]
    {n : ℕ} (s t : (nerve P).nonDegenerate n)
    (z w : SimplexCategory.toTop.obj (SimplexCategory.mk n))
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    s = t := by
  have hrange := orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property
  have he := (hs.range_inj ht).mp hrange
  ext <;> simp_all

/-- Nondegenerate simplex interiors in different dimensions cannot meet. -/
theorem orderNerveRealization_nonDegenerate_interior_dimension_eq {P : Type}
    [PartialOrder P] {n m : ℕ} (s : (nerve P).nonDegenerate n)
    (t : (nerve P).nonDegenerate m)
    (z : SimplexCategory.toTop.obj (SimplexCategory.mk n))
    (w : SimplexCategory.toTop.obj (SimplexCategory.mk m))
    (hz : ∀ i, 0 < z.down.weights i) (hw : ∀ i, 0 < w.down.weights i)
    (h : orderNerveRealizationSimplex P s.val z = orderNerveRealizationSimplex P t.val w) :
    n = m := by
  have hrange := orderNerveRealizationSimplex_interior_range_eq s.val t.val z w hz hw h
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_injective t.val).mp t.property
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj hs).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective t.val.obj ht).symm))
  simp at hc
  omega


open Simplicial
theorem orderNerveRealization_nonDegenerate_jointly_surjective (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌), orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
    refine ⟨m, t, SimplexCategory.toTop.map a z, ?_⟩
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
    rw [← ht] at h
    exact h.trans hz
theorem topologicalSimplex_zero_coordinate_face {n}
    z i
    (hi : z.down.weights i = 0) :
    ∃ w : SimplexCategory.toTop.obj ⦋n⦌, SimplexCategory.toTop.map (SimplexCategory.δ i) w = z := by
  let zold := TopologicalSingular.simplexCoordinates (n + 1) z.down
  have hiold : zold.val i = 0 := hi
  let w : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun j => zold.val (i.succAbove j), fun j => zold.property.1 _, by
      have hs := zold.property.2
      rw [Fin.sum_univ_succAbove (fun j : Fin (n + 2) => zold.val j) i,
        hiold, zero_add] at hs
      exact hs⟩
  refine ⟨ULift.up ((TopologicalSingular.simplexCoordinates n).symm w), ?_⟩
  apply ULift.ext
  apply (TopologicalSingular.simplexCoordinates (n + 1)).injective
  change TopologicalSingular.simplexCoordinates (n + 1)
    (Convexity.StdSimplex.map i.succAbove ((TopologicalSingular.simplexCoordinates n).symm w)) = zold
  rw [TopologicalSingular.simplexCoordinates_map, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = zold.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · simp_all
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Every point on a nondegenerate simplex belongs to the interior of a
nondegenerate face of no larger dimension. -/
theorem orderNerveRealizationSimplex_interior_representative (P : Type) [PartialOrder P]
    n (s : (nerve P).nonDegenerate n) z :
    ∃ (m : ℕ) (_ : m ≤ n) (t : (nerve P).nonDegenerate m)
      (w : SimplexCategory.toTop.obj ⦋m⦌),
      (∀ i, 0 < w.down.weights i) ∧
        orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    by_cases hz : ∀ i, 0 < z.down.weights i
    · tauto
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hi0 := le_antisymm hi (z.down.weights_nonneg i)
      obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i hi0
      have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property
      have ht : (nerve P).map (SimplexCategory.δ i).op s.val ∈
          (nerve P).nonDegenerate n := by
        rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
        exact hs.comp Fin.succAbove_right_injective
      obtain ⟨m, hm, t, u, hu, he⟩ := ih ⟨_, ht⟩ w
      refine ⟨m, hm.trans (Nat.le_succ n), t, u, hu, he.trans ?_⟩
      have h := congrArg (fun k => k w)
        (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s.val)
      change orderNerveRealizationSimplex P s.val
        (SimplexCategory.toTop.map (SimplexCategory.δ i) w) = _ at h
      rw [hw] at h
      exact h.symm

/-- Every actual realization point lies in an actual nondegenerate simplex interior. -/
theorem orderNerveRealization_interior_cover (P : Type) [PartialOrder P]
    x :
    ∃ (n : ℕ) (s : (nerve P).nonDegenerate n)
      (z : SimplexCategory.toTop.obj ⦋n⦌),
      (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x := by
  obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
  obtain ⟨m, _, t, w, hw, he⟩ := orderNerveRealizationSimplex_interior_representative P n s z
  grind

/-- Every boundary point of an actual simplex is represented in one of its finitely
many codimension-one faces. -/
theorem orderNerveRealizationSimplex_boundary_face {P : Type} [PartialOrder P]
    {n} s
    z (hz : ¬ ∀ i, 0 < z.down.weights i) :
    ∃ (i : Fin (n + 2)) (w : SimplexCategory.toTop.obj ⦋n⦌),
      orderNerveRealizationSimplex P ((nerve P).map (SimplexCategory.δ i).op s) w =
        orderNerveRealizationSimplex P s z := by
  push_neg at hz
  obtain ⟨i, hi⟩ := hz
  have hi0 := le_antisymm hi (z.down.weights_nonneg i)
  obtain ⟨w, hw⟩ := topologicalSimplex_zero_coordinate_face z i hi0
  refine ⟨i, w, ?_⟩
  have h := congrArg (fun k => k w)
    (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s)
  simp_all

/-- Every face of an actual nondegenerate poset-nerve simplex remains nondegenerate. -/
theorem orderNerve_nonDegenerate_face {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate (n + 1)) i :
    (nerve P).map (SimplexCategory.δ i).op s.val ∈ (nerve P).nonDegenerate n := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_injective]
  exact ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property).comp
    Fin.succAbove_right_injective

/-- The boundary of every nondegenerate simplex maps into a finite family of
actual lower-dimensional closed simplex images. -/
theorem orderNerveRealizationSimplex_boundary_finite_faces {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate (n + 1)) :
    ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ z : SimplexCategory.toTop.obj ⦋n + 1⦌,
        (¬ ∀ i, 0 < z.down.weights i) →
        ∃ t ∈ I, ∃ w : SimplexCategory.toTop.obj ⦋n⦌,
          orderNerveRealizationSimplex P t.val w = orderNerveRealizationSimplex P s.val z := by
  let face : Fin (n + 2) → (nerve P).nonDegenerate n := fun i =>
    ⟨(nerve P).map (SimplexCategory.δ i).op s.val, orderNerve_nonDegenerate_face s i⟩
  refine ⟨Finset.univ.image face, ?_⟩
  intro z hz
  obtain ⟨i, w, hw⟩ := orderNerveRealizationSimplex_boundary_face s.val z hz
  aesop


def orderNerveRealizationCoordinates (P : Type) [PartialOrder P] :
    C(orderNerveRealization P, P → ℝ) where
  toFun x p := orderNerveAffineRealization (fun q => if q = p then 1 else 0) x
  continuous_toFun := continuous_pi (fun p =>
    (orderNerveAffineRealization (fun q => if q = p then 1 else 0)).hom.continuous)

/-- Global barycentric coordinates separate all points of the actual realization. -/
theorem orderNerveRealizationCoordinates_injective (P : Type) [PartialOrder P] :
    Function.Injective (orderNerveRealizationCoordinates P) := by
  intro x y h
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  obtain ⟨m, t, w, hw, hy⟩ := orderNerveRealization_interior_cover P y
  have hv : ∀ p, orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s.val z =
      orderNerveAffineSimplex (fun q => if q = p then 1 else 0) t.val w := by
    intro p
    have hc := congrArg (fun k => k z)
      (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s.val)
    have hd := congrArg (fun k => k w)
      (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) t.val)
    change orderNerveAffineRealization (fun q => if q = p then 1 else 0)
      (orderNerveRealizationSimplex P s.val z) = _ at hc
    change orderNerveAffineRealization (fun q => if q = p then 1 else 0)
      (orderNerveRealizationSimplex P t.val w) = _ at hd
    rw [hx] at hc
    rw [hy] at hd
    exact hc.symm.trans ((congrFun h p).trans hd)
  have hrange : Set.range s.val.obj = Set.range t.val.obj := by
    ext p
    rw [← orderNerveAffineSimplex_indicator_pos_iff s.val z hz p,
      ← orderNerveAffineSimplex_indicator_pos_iff t.val w hw p, hv p]
  have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s.val).mp s.property
  have ht := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t.val).mp t.property
  have hc := Nat.card_congr ((Equiv.ofInjective s.val.obj hs.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective t.val.obj ht.injective).symm))
  simp at hc
  have hnm : n = m := by omega
  subst m
  have hst : s = t := by
    apply Subtype.ext
    exact CategoryTheory.Functor.ext (fun i => congrFun ((hs.range_inj ht).mp hrange) i)
  subst t
  have hzw : z = w := by
    apply ULift.ext
    apply Convexity.StdSimplex.ext
    apply Finsupp.ext
    intro i
    exact (orderNerveAffineSimplex_indicator s.val hs.injective i z).symm.trans
      ((hv (s.val.obj i)).trans (orderNerveAffineSimplex_indicator s.val hs.injective i w))
  simp_all

/-- The actual geometric realization of every poset nerve is Hausdorff. -/
instance orderNerveRealization_t2Space (P : Type) [PartialOrder P] :
    T2Space (orderNerveRealization P) :=
  T2Space.of_injective_continuous (orderNerveRealizationCoordinates_injective P)
    (orderNerveRealizationCoordinates P).continuous

/-- Nondegenerate realization simplices are closed embeddings of their compact domains. -/
theorem orderNerveRealization_nonDegenerate_isClosedEmbedding {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) :
    Topology.IsClosedEmbedding (orderNerveRealizationSimplex P s.val) := by
  haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
    inferInstanceAs (CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
  exact (orderNerveRealizationSimplex P s.val).hom.continuous.isClosedEmbedding
    (orderNerveRealizationSimplex_injective s.val
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property))

theorem orderNerveRealization_nonDegenerate_isClosed_iff (P : Type) [PartialOrder P]
    A :
    IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (orderNerveRealizationSimplex P s.val ⁻¹' A) := by
  constructor
  · intro h n s
    exact h.preimage (orderNerveRealizationSimplex P s.val).hom.continuous
  · intro h
    apply (orderNerveRealization_isClosed_iff P A).mpr
    intro n s
    induction n using SimplexCategory.rec with | _ n =>
      obtain ⟨m, a, _, t, ht⟩ := (nerve P).exists_nonDegenerate s
      have hc := (h m t).preimage (SimplexCategory.toTop.map a).hom.continuous
      convert hc using 1
      ext z
      have ha := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a t.val)
      rw [← ht] at ha
      exact iff_of_eq (congrArg (fun x => x ∈ A) ha.symm)

/-- The actual realization has weak topology with respect to its nondegenerate
closed simplex images, in the form required by the CW constructor. -/
theorem orderNerveRealization_isClosed_iff_inter_simplex_range (P : Type) [PartialOrder P]
    A :
    IsClosed A ↔ ∀ (n : ℕ) (s : (nerve P).nonDegenerate n),
      IsClosed (A ∩ Set.range (orderNerveRealizationSimplex P s.val)) := by
  constructor
  · intro h n s
    exact h.inter (orderNerveRealization_nonDegenerate_isClosedEmbedding s).isClosed_range
  · intro h
    apply (orderNerveRealization_nonDegenerate_isClosed_iff P A).mpr
    intro n s
    have hc := (h n s).preimage (orderNerveRealizationSimplex P s.val).hom.continuous
    convert hc using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun hz => ⟨hz, ⟨z, rfl⟩⟩, fun hz => hz.1⟩
def orderNerveSimplexClosedBallHomeomorph n :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ (Metric.closedBall 0 1 : Set (Fin n → ℝ)) :=
  (TopologicalSingular.simplexCoordinates n).trans (standardSimplexClosedBallHomeomorph n)

theorem orderNerveSimplexClosedBallHomeomorph_positive_iff n
    z :
    (∀ i, 0 < z.weights i) ↔ (orderNerveSimplexClosedBallHomeomorph n z).val ∈ Metric.ball 0 1 := by
  exact standardSimplexClosedBallHomeomorph_positive_iff n
    (TopologicalSingular.simplexCoordinates n z)

/-- A genuine continuous closed-ball characteristic chart in the actual realization. -/
def orderNerveClosedBallChart {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) :
    C((Metric.closedBall 0 1 : Set (Fin n → ℝ)), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P s.val
    (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm x))
  continuous_toFun := (orderNerveRealizationSimplex P s.val).hom.continuous.comp
    (continuous_uliftUp.comp (orderNerveSimplexClosedBallHomeomorph n).symm.continuous)

/-- Closed-ball and canonical simplex charts have exactly the same actual image. -/
theorem orderNerveClosedBallChart_range {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    Set.range (orderNerveClosedBallChart s) = Set.range (orderNerveRealizationSimplex P s.val) := by
  ext x
  constructor
  · aesop
  · rintro ⟨z, rfl⟩
    refine ⟨orderNerveSimplexClosedBallHomeomorph n z.down, ?_⟩
    change orderNerveRealizationSimplex P s.val
      (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm
        (orderNerveSimplexClosedBallHomeomorph n z.down))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl

/-- The closed-ball chart is injective. -/
theorem orderNerveClosedBallChart_injective {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) : Function.Injective (orderNerveClosedBallChart s) :=
  (orderNerveRealizationSimplex_injective s.val
    ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s.val).mp s.property)).comp
      (ULift.up_injective.comp (orderNerveSimplexClosedBallHomeomorph n).symm.injective)


def orderNerveCharacteristicFunction {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) (x : Fin n → ℝ) : orderNerveRealization P :=
  if hx : x ∈ Metric.closedBall 0 1 then orderNerveClosedBallChart s ⟨x, hx⟩
  else orderNerveClosedBallChart s ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

 theorem orderNerveCharacteristicFunction_closedBall {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) (x : (Metric.closedBall 0 1 : Set (Fin n → ℝ))) :
    orderNerveCharacteristicFunction s x.val = orderNerveClosedBallChart s x := by
  simp [orderNerveCharacteristicFunction, x.property]

 theorem orderNerveCharacteristicFunction_continuousOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicFunction s) (Metric.closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : (Metric.closedBall 0 1 : Set (Fin n → ℝ)).domRestrict
      (orderNerveCharacteristicFunction s) = orderNerveClosedBallChart s := by
    funext x
    exact orderNerveCharacteristicFunction_closedBall s x
  rw [h]
  exact (orderNerveClosedBallChart s).continuous

 theorem orderNerveCharacteristicFunction_injOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    Set.InjOn (orderNerveCharacteristicFunction s) (Metric.ball 0 1) := by
  intro x hx y hy h
  have hx' := Metric.ball_subset_closedBall hx
  have hy' := Metric.ball_subset_closedBall hy
  have hc : orderNerveClosedBallChart s ⟨x, hx'⟩ = orderNerveClosedBallChart s ⟨y, hy'⟩ := by
    simpa only [orderNerveCharacteristicFunction_closedBall s ⟨x, hx'⟩,
      orderNerveCharacteristicFunction_closedBall s ⟨y, hy'⟩] using h
  exact congrArg Subtype.val (orderNerveClosedBallChart_injective s hc)

/-- The genuine realization characteristic map as a PartialEquiv with open-ball source. -/
def orderNerveCharacteristicMap {P : Type} [PartialOrder P]
    {n} (s : (nerve P).nonDegenerate n) : PartialEquiv (Fin n → ℝ) (orderNerveRealization P) :=
  (orderNerveCharacteristicFunction_injOn s).toPartialEquiv
    (orderNerveCharacteristicFunction s) (Metric.ball 0 1)

 theorem orderNerveCharacteristicMap_source {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    (orderNerveCharacteristicMap s).source = Metric.ball 0 1 := rfl

 theorem orderNerveCharacteristicMap_continuousOn {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicMap s) (Metric.closedBall 0 1) :=
  orderNerveCharacteristicFunction_continuousOn s

/-- The inverse characteristic map is continuous on its actual open-cell target. -/
theorem orderNerveCharacteristicMap_continuousOn_symm {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    ContinuousOn (orderNerveCharacteristicMap s).symm (orderNerveCharacteristicMap s).target := by
  let e := orderNerveCharacteristicMap s
  let g : e.target → (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := fun x =>
    ⟨e.symm x.val, Metric.ball_subset_closedBall (by
      have h := e.map_target x.property
      exact h)⟩
  have hc :=
    ((orderNerveClosedBallChart s).continuous.isClosedEmbedding
      (orderNerveClosedBallChart_injective s)).isEmbedding
  have hg : Continuous g := by
    apply hc.isInducing.continuous_iff.mpr
    have he : orderNerveClosedBallChart s ∘ g = (Subtype.val : e.target → orderNerveRealization P) := by
      funext x
      have h := orderNerveCharacteristicFunction_closedBall s (g x)
      exact h.symm.trans (e.right_inv x.property)
    rw [he]
    exact continuous_subtype_val
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp hg

theorem orderNerveCharacteristicMap_closedCell {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate n) :
    orderNerveCharacteristicMap s '' Metric.closedBall 0 1 =
      Set.range (orderNerveRealizationSimplex P s.val) := by
  rw [← orderNerveClosedBallChart_range s]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, (orderNerveCharacteristicFunction_closedBall s ⟨u, hu⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, orderNerveCharacteristicFunction_closedBall s u⟩

/-- The open characteristic cell consists exactly of the positive-coordinate simplex points. -/
theorem orderNerveCharacteristicMap_openCell {P : Type} [PartialOrder P]
    {n} s :
    orderNerveCharacteristicMap s '' Metric.ball 0 1 =
      {x | ∃ z : SimplexCategory.toTop.obj ⦋n⦌,
        (∀ i, 0 < z.down.weights i) ∧ orderNerveRealizationSimplex P s.val z = x} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hc := Metric.ball_subset_closedBall hu
    let v : (Metric.closedBall 0 1 : Set (Fin n → ℝ)) := ⟨u, hc⟩
    let z := (orderNerveSimplexClosedBallHomeomorph n).symm v
    refine ⟨ULift.up z, ?_, ?_⟩
    · grind [Homeomorph.apply_symm_apply, orderNerveSimplexClosedBallHomeomorph_positive_iff]
    · exact (orderNerveCharacteristicFunction_closedBall s v).symm
  · rintro ⟨z, hz, rfl⟩
    let u := orderNerveSimplexClosedBallHomeomorph n z.down
    have hu :=
      (orderNerveSimplexClosedBallHomeomorph_positive_iff n z.down).mp hz
    refine ⟨u.val, hu, ?_⟩
    rw [show orderNerveCharacteristicMap s u.val = orderNerveClosedBallChart s u from
      orderNerveCharacteristicFunction_closedBall s u]
    change orderNerveRealizationSimplex P s.val
      (ULift.up ((orderNerveSimplexClosedBallHomeomorph n).symm
        (orderNerveSimplexClosedBallHomeomorph n z.down))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl


/-- The actual closed characteristic cells cover the entire realization. -/
theorem orderNerveCharacteristicMap_union (P : Type) [PartialOrder P] :
    (⋃ (n : ℕ) (s : (nerve P).nonDegenerate n),
      orderNerveCharacteristicMap s '' Metric.closedBall 0 1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, s, z, hz⟩ := orderNerveRealization_nonDegenerate_jointly_surjective P x
  apply Set.mem_iUnion.mpr
  refine ⟨n, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
  rw [orderNerveCharacteristicMap_closedCell]
  exact ⟨z, hz⟩

/-- The characteristic closed cells give the weak topology of the actual realization. -/
theorem orderNerveCharacteristicMap_isClosed (P : Type) [PartialOrder P]
    (A : Set (orderNerveRealization P))
    (h : ∀ n (s : (nerve P).nonDegenerate n),
      IsClosed (A ∩ orderNerveCharacteristicMap s '' Metric.closedBall 0 1)) : IsClosed A := by
  apply (orderNerveRealization_isClosed_iff_inter_simplex_range P A).mpr
  intro n s
  simp_all [orderNerveCharacteristicMap_closedCell]

/-- Characteristic sphere boundaries lie in finitely many codimension-one closed cells. -/
theorem orderNerveCharacteristicMap_boundary {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).nonDegenerate (n + 1)) :
    ∃ I : Finset ((nerve P).nonDegenerate n),
      ∀ x ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1,
        ∃ t ∈ I, orderNerveCharacteristicMap s x ∈
          orderNerveCharacteristicMap t '' Metric.closedBall 0 1 := by
  obtain ⟨I, hI⟩ := orderNerveRealizationSimplex_boundary_finite_faces s
  refine ⟨I, ?_⟩
  intro x hx
  have hxc := Metric.sphere_subset_closedBall hx
  let u : (Metric.closedBall 0 1 : Set (Fin (n + 1) → ℝ)) := ⟨x, hxc⟩
  let z := (orderNerveSimplexClosedBallHomeomorph (n + 1)).symm u
  have hz : ¬ ∀ i, 0 < z.weights i := by
    intro hp
    have hb := (orderNerveSimplexClosedBallHomeomorph_positive_iff (n + 1) z).mp hp
    rw [Homeomorph.apply_symm_apply] at hb
    have he := Metric.mem_sphere.mp hx
    have hl := Metric.mem_ball.mp hb
    rw [he] at hl
    exact (lt_irrefl _ hl)
  obtain ⟨t, ht, w, hw⟩ := hI (ULift.up z) hz
  refine ⟨t, ht, ?_⟩
  rw [orderNerveCharacteristicMap_closedCell]
  refine ⟨w, ?_⟩
  exact hw.trans (orderNerveCharacteristicFunction_closedBall s u).symm

open Simplicial Topology
instance orderNerveRealization_cwComplex (P : Type) [PartialOrder P] :
    CWComplex (Set.univ : Set (orderNerveRealization P)) where
  cell n := (nerve P).nonDegenerate n
  map _ s := orderNerveCharacteristicMap s
  source_eq _ s := orderNerveCharacteristicMap_source s
  continuousOn _ s := orderNerveCharacteristicMap_continuousOn s
  continuousOn_symm _ s := orderNerveCharacteristicMap_continuousOn_symm s
  pairwiseDisjoint' := (fun P => by
      intro a _ b _ hab
      apply Set.disjoint_left.mpr
      intro x hxa hxb
      rcases a with ⟨n, s⟩
      rcases b with ⟨m, t⟩
      dsimp only at hxa hxb
      rw [orderNerveCharacteristicMap_openCell] at hxa hxb
      obtain ⟨z, hz, hx⟩ := hxa
      obtain ⟨w, hw, hy⟩ := hxb
      have he := hx.trans hy.symm
      have hnm := orderNerveRealization_nonDegenerate_interior_dimension_eq s t z w hz hw he
      subst m
      grind [orderNerveRealization_nonDegenerate_interior_eq]) P
  mapsTo' := by
    intro n s
    cases n with
    | zero =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      have he := Metric.mem_sphere.mp hx
      rw [hx0, dist_self] at he
      norm_num at he
    | succ n =>
      obtain ⟨I, hI⟩ := orderNerveCharacteristicMap_boundary s
      let J : ∀ m, Finset ((nerve P).nonDegenerate m) := fun m =>
        if h : m = n then h.symm ▸ I else ∅
      refine ⟨J, ?_⟩
      intro x hx
      obtain ⟨t, ht, hcell⟩ := hI x hx
      simp only [Set.mem_iUnion]
      refine ⟨n, Nat.lt_succ_self n, t, ?_, hcell⟩
      simpa only [J, dif_pos rfl] using ht
  closed' A _ h := orderNerveCharacteristicMap_isClosed P A h
  union' := orderNerveCharacteristicMap_union P

/-- The actual CW realization has no cells above the proved simplicial dimension. -/
theorem orderNerveRealization_cell_isEmpty (P : Type) [PartialOrder P]
    d [(nerve P).HasDimensionLE d] n (hn : d < n) :
    IsEmpty (RelCWComplex.cell (Set.univ : Set (orderNerveRealization P)) n) := by
  constructor
  intro s
  exact (not_le_of_gt hn) ((nerve P).dim_le_of_nonDegenerate s d)

def orderNerveRealizationVertex {P : Type} [PartialOrder P] (p : P) :
    orderNerveRealization P :=
  orderNerveRealizationSimplex P (n := ⦋0⦌) (ComposableArrows.mk₀ p) default

/-- Every vertex of a simplex belongs to its actual canonical image. -/
theorem orderNerveRealizationVertex_mem_simplex {P : Type} [PartialOrder P]
    {n} s i :
    ∃ z : SimplexCategory.toTop.obj n,
      orderNerveRealizationSimplex P s z = orderNerveRealizationVertex (s.obj i) := by
  let a : ⦋0⦌ ⟶ n := SimplexCategory.mkHom (OrderHom.const _ i)
  refine ⟨SimplexCategory.toTop.map a default, ?_⟩
  have h := congrArg (fun k => k default) (orderNerveRealizationSimplex_operator P a s)
  tauto

/-- Every actual simplex point is joined by a continuous path to each of its vertices. -/
theorem orderNerveRealizationSimplex_joined_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (i : Fin (n.len + 1)) :
    Joined (orderNerveRealizationSimplex P s z) (orderNerveRealizationVertex (s.obj i)) := by
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s i
  have h : Joined (orderNerveRealizationSimplex P s z) (orderNerveRealizationSimplex P s w) :=
    ⟨(PathConnectedSpace.joined z w).somePath.map
      (orderNerveRealizationSimplex P s).hom.continuous⟩
  simp_all

/-- Comparable poset vertices are joined in the actual realization. -/
theorem orderNerveRealizationVertex_joined_of_le {P : Type} [PartialOrder P]
    {p q : P} (h : p ≤ q) : Joined (orderNerveRealizationVertex p) (orderNerveRealizationVertex q) := by
  let s := ComposableArrows.mk₁ (homOfLE h)
  let z : SimplexCategory.toTop.obj ⦋1⦌ := Classical.choice inferInstance
  have hp := orderNerveRealizationSimplex_joined_vertex s z (0 : Fin 2)
  have hq := orderNerveRealizationSimplex_joined_vertex s z (1 : Fin 2)
  exact hp.symm.trans hq

/-- Actual realization vertices joined by a combinatorial edge path are topologically joined. -/
theorem orderNerveRealizationVertex_joined_of_isPath {P : Type} [PartialOrder P]
    {a b : P} {p : List (OrdEdge P × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    Joined (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) := by
  induction p generalizing a with
  | nil => aesop
  | cons e p ih =>
    rcases hp with ⟨rfl, hp⟩
    have he : Joined
        (orderNerveRealizationVertex (P := P) (germSrc (orderCx P).src (orderCx P).tgt e))
        (orderNerveRealizationVertex (P := P) (germTgt (orderCx P).src (orderCx P).tgt e)) := by
      rcases e with ⟨e, o⟩
      cases o
      · exact (orderNerveRealizationVertex_joined_of_le e.property).symm
      · exact orderNerveRealizationVertex_joined_of_le e.property
    exact he.trans (ih hp)

/-- A nonempty combinatorially connected poset has path-connected actual realization. -/
theorem orderNerveRealization_pathConnectedSpace (P : Type) [PartialOrder P] [Nonempty P]
    (hP : IsConnected (orderCx P)) : PathConnectedSpace (orderNerveRealization P) where
  nonempty := ⟨orderNerveRealizationVertex (Classical.choice (inferInstance : Nonempty P))⟩
  joined x y := by
    obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    obtain ⟨m, t, w, hy⟩ := orderNerveRealizationSimplex_jointly_surjective P y
    have hs := orderNerveRealizationSimplex_joined_vertex s z (0 : Fin (n.len + 1))
    have ht := orderNerveRealizationSimplex_joined_vertex t w (0 : Fin (m.len + 1))
    rw [hx] at hs
    rw [hy] at ht
    obtain ⟨p, hp⟩ := hP (s.obj 0) (t.obj 0)
    exact hs.trans ((orderNerveRealizationVertex_joined_of_isPath hp).trans ht.symm)

def orderNerveRealizationSupported (P : Type) [PartialOrder P] (A : Set P) :
    Set (orderNerveRealization P) :=
  {x | ∀ p, p ∉ A → orderNerveRealizationCoordinates P x p = 0}

/-- A simplex supported on a vertex subset has its entire closed image supported there. -/
theorem orderNerveRealizationSimplex_supported {P : Type} [PartialOrder P] (A : Set P)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) :
    Set.range (orderNerveRealizationSimplex P s) ⊆ orderNerveRealizationSupported P A := by
  rintro x ⟨z, rfl⟩ p hp
  have h := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
    orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z at h
  rw [h]
  have hn : ∀ i, s.obj i ≠ p := fun i he => hp (he ▸ hs i)
  simp [orderNerveAffineSimplex, hn]

/-- The supported carrier is exactly the union of the open cells whose vertices are selected. -/
theorem orderNerveRealizationSupported_union (P : Type) [PartialOrder P] (A : Set P) :
    (⋃ (n : ℕ) (s : {s : (nerve P).nonDegenerate n // ∀ i, s.val.obj i ∈ A}),
      orderNerveCharacteristicMap s.val '' Metric.ball 0 1) = orderNerveRealizationSupported P A := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hn
    apply orderNerveRealizationSimplex_supported A s.val.val s.property
    exact (orderNerveCharacteristicMap_closedCell s.val ▸
      Set.image_mono Metric.ball_subset_closedBall hx)
  · intro x hx
    obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
    have hs : ∀ i, s.val.obj i ∈ A := by
      intro i
      by_contra hi
      have hc := hx (s.val.obj i) hi
      have hf := congrArg (fun k => k z)
        (orderNerveAffineRealization_simplex (fun q => if q = s.val.obj i then 1 else 0) s.val)
      change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s.val z)
        (s.val.obj i) =
        orderNerveAffineSimplex (fun q => if q = s.val.obj i then 1 else 0) s.val z at hf
      rw [he, hc] at hf
      have hp := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz (s.val.obj i)).mpr ⟨i, rfl⟩
      rw [← hf] at hp
      exact lt_irrefl _ hp
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩⟩
    rw [orderNerveCharacteristicMap_openCell]
    exact ⟨z, hz, he⟩

/-- A genuine Mathlib CW subcomplex selecting all simplices supported on a vertex subset. -/
def orderNerveRealizationSubcomplex (P : Type) [PartialOrder P] (A : Set P) :
    CWComplex.Subcomplex (Set.univ : Set (orderNerveRealization P)) :=
  CWComplex.Subcomplex.mk' Set.univ (orderNerveRealizationSupported P A)
    (fun n => (setOf fun s : (nerve P).nonDegenerate n => ∀ i, s.val.obj i ∈ A))
    (by
      intro n s
      change orderNerveCharacteristicMap s.val '' Metric.closedBall 0 1 ⊆ _
      rw [orderNerveCharacteristicMap_closedCell]
      exact orderNerveRealizationSimplex_supported A s.val.val s.property)
    (by
      exact orderNerveRealizationSupported_union P A)

/-- Selecting more vertices enlarges the actual supported subcomplex. -/
theorem orderNerveRealizationSubcomplex_mono {P : Type} [PartialOrder P]
    {A B} (h : A ⊆ B) :
    (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) ⊆
      orderNerveRealizationSubcomplex P B := by tauto

/-- The actual realization vertices have the expected indicator barycentric coordinates. -/
theorem orderNerveRealizationCoordinates_vertex {P : Type} [PartialOrder P] p q :
    orderNerveRealizationCoordinates P (orderNerveRealizationVertex p) q =
      if p = q then 1 else 0 := by
  have h := congrArg (fun k => k (default : SimplexCategory.toTop.{0}.obj ⦋0⦌))
    (orderNerveAffineRealization_simplex (fun r => if r = q then 1 else 0)
      (n := ⦋0⦌) (ComposableArrows.mk₀ p))
  change orderNerveRealizationCoordinates P (orderNerveRealizationVertex p) q =
    orderNerveAffineSimplex.{0} (fun r => if r = q then 1 else 0)
      (n := ⦋0⦌) (ComposableArrows.mk₀ p) default at h
  rw [h]
  haveI : Unique (Fin (⦋0⦌.len + 1)) := by
    simpa using (inferInstance : Unique (Fin 1))
  simp only [orderNerveAffineSimplex, ContinuousMap.coe_mk, ComposableArrows.mk₀]
  simp_all

/-- A realization vertex belongs to the supported subcomplex exactly when it is selected. -/
theorem orderNerveRealizationVertex_mem_subcomplex {P : Type} [PartialOrder P]
    A p :
    orderNerveRealizationVertex p ∈ orderNerveRealizationSubcomplex P A ↔ p ∈ A := by
  constructor
  · intro hx
    by_contra hp
    have h := hx p hp
    rw [orderNerveRealizationCoordinates_vertex] at h
    simp at h
  · intro hp q hq
    have hne : p ≠ q := fun he => hq (he ▸ hp)
    rw [orderNerveRealizationCoordinates_vertex, if_neg hne]

open Opposite AlgebraicTopology
open TopologicalSingular
open scoped Simplicial

/-- The actual continuous singular simplex associated with an order simplex. -/
def orderNerveSingularSimplex {P : Type} [PartialOrder P]
    {n} (s : (nerve P).obj (op ⦋n⦌)) :
    Simplex (orderNerveRealization P) n :=
  (simplicesMathlibIso (orderNerveRealization P)).inv.app (op ⦋n⦌)
    ((orderNerveRealizationUnit P).app (op ⦋n⦌) s)

theorem orderNerveSingularSimplex_apply {P : Type} [PartialOrder P]
    {n} s z :
    orderNerveSingularSimplex s z = orderNerveRealizationSimplex P s (ULift.up ((simplexCoordinates n).symm z)) := rfl

theorem orderNerveSingularSimplex_face {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).obj (op ⦋n + 1⦌)) (i : Fin (n + 2)) :
    face i (orderNerveSingularSimplex s) = orderNerveSingularSimplex ((nerve P).δ i s) := by
  apply ContinuousMap.ext
  intro z
  rw [face_apply, orderNerveSingularSimplex_apply, orderNerveSingularSimplex_apply]
  have h := congrArg (fun f => f (ULift.up ((simplexCoordinates n).symm z)))
    (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s)
  change orderNerveRealizationSimplex P s
    (ULift.up (Convexity.StdSimplex.map (SimplexCategory.δ i) ((simplexCoordinates n).symm z))) = _ at h
  have he : Convexity.StdSimplex.map (SimplexCategory.δ i) ((simplexCoordinates n).symm z) =
      (simplexCoordinates (n + 1)).symm (stdSimplex.map (SimplexCategory.δ i) z) := by
    apply (simplexCoordinates (n + 1)).injective
    rw [simplexCoordinates_map, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rw [he] at h
  exact h

theorem orderNerveSingularSimplex_supported {P : Type} [PartialOrder P]
    {n : ℕ} (A : Set P) (s : (nerve P).obj (op ⦋n⦌))
    (hs : ∀ i, s.obj i ∈ A) (z : Domain n) :
    orderNerveSingularSimplex s z ∈ (orderNerveRealizationSubcomplex P A :
      Set (orderNerveRealization P)) := by
  rw [orderNerveSingularSimplex_apply]
  exact orderNerveRealizationSimplex_supported A s hs ⟨ULift.up ((simplexCoordinates n).symm z), rfl⟩

/-- The canonical chain comparison, with explicit continuous simplices as basis. -/
def orderNerveExplicitSingularMap (P : Type) [PartialOrder P] :
    AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶ complex (orderNerveRealization P) :=
  orderNerveRealizationChainComparison P ≫ (freeComplexMathlibIso (orderNerveRealization P)).inv

theorem orderNerveExplicitSingularMap_single {P : Type} [PartialOrder P]
    n s r :
    (orderNerveExplicitSingularMap P).f n (Finsupp.single s r) =
      Finsupp.single (orderNerveSingularSimplex s) r := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single s r)) = _
  simp [Finsupp.mapDomain_single]
  rfl
end

section
open CategoryTheory AlgebraicTopology TopologicalSingular
def orderCellSingularChain1 {P : Type} [PartialOrder P] :
    (OrdEdge P →₀ ℤ) →ₗ[ℤ] Chain (orderNerveRealization P) 1 :=
  ((orderNerveExplicitSingularMap P).f 1).hom.comp
    (Finsupp.lmapDomain ℤ ℤ (ordEdgeNerveEquiv P))

def orderCellSingularChain2 {P : Type} [PartialOrder P] :
    (OrdTri P →₀ ℤ) →ₗ[ℤ] Chain (orderNerveRealization P) 2 :=
  ((orderNerveExplicitSingularMap P).f 2).hom.comp
    (Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P))

theorem orderCellSingularChain1_single {P : Type} [PartialOrder P] e r :
    orderCellSingularChain1 (Finsupp.single e r) =
      Finsupp.single (orderNerveSingularSimplex (ordEdgeNerveEquiv P e)) r := by
  change (orderNerveExplicitSingularMap P).f 1
    (Finsupp.mapDomain (ordEdgeNerveEquiv P) (Finsupp.single e r)) = _
  rw [Finsupp.mapDomain_single]
  exact orderNerveExplicitSingularMap_single _ _ _

theorem orderCellSingularChain2_single {P : Type} [PartialOrder P] t r :
    orderCellSingularChain2 (Finsupp.single t r) =
      Finsupp.single (orderNerveSingularSimplex (ordTriNerveEquiv P t)) r := by
  change (orderNerveExplicitSingularMap P).f 2
    (Finsupp.mapDomain (ordTriNerveEquiv P) (Finsupp.single t r)) = _
  rw [Finsupp.mapDomain_single]
  exact orderNerveExplicitSingularMap_single _ _ _

/-- The canonical realized cellular two-chain has exactly its singular boundary. -/
theorem orderCellSingularChain2_boundary {P : Type} [PartialOrder P] c :
    boundary 1 (orderCellSingularChain2 c) = orderCellSingularChain1 (bdry2 (orderCx P) c) := by
  have h := congrArg (fun f => f (Finsupp.mapDomain (ordTriNerveEquiv P) c))
    ((orderNerveExplicitSingularMap P).comm 2 1).symm
  rw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at h
  change (orderNerveExplicitSingularMap P).f 1
      ((AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
        (Finsupp.mapDomain (ordTriNerveEquiv P) c)) =
    boundary 1 (orderCellSingularChain2 c) at h
  rw [mathlibOrderNerve_d2] at h
  exact h.symm

open CategoryTheory Simplicial
theorem orderNerveAffineRealization_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf (v : Q → ℝ) x :
    orderNerveAffineRealization v (orderNerveRealizationMap f hf x) =
      orderNerveAffineRealization (v ∘ f) x := by
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  subst x
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)
  erw [hn]
  have hq := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v ((nerveMap hf.functor).app _ s))
  have hp := congrArg (fun k => k z) (orderNerveAffineRealization_simplex (v ∘ f) s)
  aesop

/-- An injective monotone map preserves each actual barycentric coordinate at its image vertex. -/
theorem orderNerveRealizationCoordinates_map_injective {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hi : Function.Injective f) x p :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) (f p) =
      orderNerveRealizationCoordinates P x p := by
  change orderNerveAffineRealization (fun q => if q = f p then 1 else 0)
    (orderNerveRealizationMap f hf x) = _
  rw [orderNerveAffineRealization_natural]
  have hv : ((fun q => if q = f p then (1 : ℝ) else 0) ∘ f) =
      (fun q => if q = p then 1 else 0) := by
    funext q
    simp [Function.comp_apply, hi.eq_iff]
  rw [hv]
  rfl

/-- Injective monotone maps induce injective maps of the actual geometric realizations. -/
theorem orderNerveRealizationMap_injective {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (orderNerveRealizationMap f hf) := by
  intro x y h
  apply orderNerveRealizationCoordinates_injective P
  funext p
  have hc := congrArg (fun z => orderNerveRealizationCoordinates Q z (f p)) h
  grind [orderNerveRealizationCoordinates_map_injective]

/-- Vertices outside the image of a monotone map have zero coordinate in its realization. -/
theorem orderNerveRealizationCoordinates_map_outside {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    x q (hq : q ∉ Set.range f) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q = 0 := by
  change orderNerveAffineRealization (fun r => if r = q then 1 else 0)
    (orderNerveRealizationMap f hf x) = 0
  rw [orderNerveAffineRealization_natural]
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  subst x
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex ((fun r => if r = q then (1 : ℝ) else 0) ∘ f) s)
  simp_all [orderNerveAffineSimplex]

/-- The image of a realized monotone map lies in the genuine CW subcomplex
supported on its image vertices. -/
theorem orderNerveRealizationMap_mem_subcomplex {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    x :
    orderNerveRealizationMap f hf x ∈
      (orderNerveRealizationSubcomplex Q (Set.range f) : Set (orderNerveRealization Q)) := by
  intro q hq
  exact orderNerveRealizationCoordinates_map_outside f hf x q hq

/-- Lift a simplex whose vertices lie in a subset to the induced subposet. -/
def orderNerveSimplexSubtype {P : Type} [PartialOrder P] (A : Set P)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) : (nerve A).obj (Opposite.op n) where
  obj i := ⟨s.obj i, hs i⟩
  map h := homOfLE (leOfHom (s.map h))

/-- Realizing the induced subposet has exactly the supported CW subcomplex as its image. -/
theorem orderNerveRealizationSubtype_range {P : Type} [PartialOrder P] (A : Set P) :
    Set.range (orderNerveRealizationMap (Subtype.val : A → P)
      (fun _ _ h => h)) =
      (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, rfl⟩
    have h := orderNerveRealizationMap_mem_subcomplex (Subtype.val : A → P)
      (fun _ _ h => h) y
    simpa using h
  · intro x hx
    change x ∈ orderNerveRealizationSupported P A at hx
    rw [← orderNerveRealizationSupported_union P A] at hx
    obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hx
    rw [orderNerveCharacteristicMap_openCell] at hx
    obtain ⟨z, _, hz⟩ := hx
    let t := orderNerveSimplexSubtype A s.val.val s.property
    refine ⟨orderNerveRealizationSimplex A t z, ?_⟩
    have ht : (nerveMap (show Monotone (Subtype.val : A → P) from
        fun _ _ h => h).functor).app _ t = s.val.val := by
      exact CategoryTheory.Functor.ext (fun _ => rfl)
    have he := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural (Subtype.val : A → P)
        (fun _ _ h => h) t)
    rw [ht] at he
    exact he.trans hz
theorem orderNerveRealizationCoordinates_simplex {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (p : P) :
    orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
      orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z :=
  congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)

theorem orderNerveRealizationCoordinates_nonneg {P : Type} [PartialOrder P]
    (x : orderNerveRealization P) (p : P) :
    0 ≤ orderNerveRealizationCoordinates P x p := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  rw [orderNerveRealizationCoordinates_simplex]
  change 0 ≤ ∑ i, z.down.weights i * (if s.obj i = p then 1 else 0)
  apply Finset.sum_nonneg
  intro i _
  aesop

theorem orderNerveRealizationCoordinates_sum {P : Type} [PartialOrder P] [Fintype P]
    x : ∑ p, orderNerveRealizationCoordinates P x p = 1 := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  simp [orderNerveRealizationCoordinates_simplex, orderNerveAffineSimplex,
    ContinuousMap.coe_mk]
  rw [Finset.sum_comm]
  simp

theorem orderNerveRealizationCoordinates_support_chain {P : Type} [PartialOrder P]
    x :
    IsChain (· ≤ ·) {p | 0 < orderNerveRealizationCoordinates P x p} := by
  obtain ⟨n, s, z, hz, rfl⟩ := orderNerveRealization_interior_cover P x
  intro p hp q hq _
  rw [Set.mem_setOf_eq, orderNerveRealizationCoordinates_simplex] at hp hq
  obtain ⟨i, rfl⟩ := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz p).mp hp
  obtain ⟨j, rfl⟩ := (orderNerveAffineSimplex_indicator_pos_iff s.val z hz q).mp hq
  rcases le_total i j with hij | hij
  · exact Or.inl (leOfHom (s.val.map (homOfLE hij)))
  · exact Or.inr (leOfHom (s.val.map (homOfLE hij)))

/-- Every probability vector whose positive support is a chain represents
an actual point of the geometric realization, with precisely those coordinates. -/
theorem orderNerveRealizationCoordinates_exists {P : Type} [PartialOrder P] [Fintype P]
    (c : P → ℝ) (hc : ∀ p, 0 ≤ c p) (hsum : ∑ p, c p = 1)
    (hchain : IsChain (· ≤ ·) {p | 0 < c p}) :
    ∃ x, ∀ p, orderNerveRealizationCoordinates P x p = c p := by
  let A := {p : P // 0 < c p}
  have hzero : ∀ p, ¬ 0 < c p → c p = 0 :=
    fun p hp => le_antisymm (le_of_not_gt hp) (hc p)
  have hA : ∑ p : A, c p.val = 1 := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => 0 < c p) c
    have hz : (∑ p : {p : P // ¬ 0 < c p}, c p.val) = 0 :=
      Finset.sum_eq_zero (fun p _ => hzero p.val p.property)
    rw [hz, add_zero, hsum] at h
    exact h
  have hne : Nonempty A := by
    by_contra hn
    haveI : IsEmpty A := not_nonempty_iff.mp hn
    simp at hA
  letI : Nonempty A := hne
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hchain.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e : A ≃o Fin (n + 1) := (Fintype.orderIsoFinOfCardEq A hn).symm
  let s : (nerve P).obj (Opposite.op ⦋n⦌) :=
    (show Monotone (fun i => (e.symm i).val) from
      fun _ _ hij => e.symm.monotone hij).functor
  have hs : Function.Injective s.obj := Subtype.val_injective.comp e.symm.injective
  let zold : stdSimplex ℝ (Fin (n + 1)) := ⟨fun i => c (s.obj i),
    ⟨fun i => hc (s.obj i), by
      exact (e.symm.toEquiv.sum_comp (fun a => c a.val)).trans hA⟩⟩
  let z : SimplexCategory.toTop.obj ⦋n⦌ :=
    ULift.up ((TopologicalSingular.simplexCoordinates n).symm zold)
  refine ⟨orderNerveRealizationSimplex P s z, ?_⟩
  intro p
  by_cases hp : 0 < c p
  · let i := e ⟨p, hp⟩
    have hi : s.obj i = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)
    calc
      orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) p =
          orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) (s.obj i) :=
        congrArg (orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z)) hi.symm
      _ = z.down.weights i := (orderNerveRealizationCoordinates_simplex s z (s.obj i)).trans
        (orderNerveAffineSimplex_indicator s hs i z)
      _ = c p := by
        simpa [z, TopologicalSingular.simplexCoordinates_symm_weights_apply] using congrArg c hi
  · have hn : ∀ i, s.obj i ≠ p := by
      intro i hi
      exact hp (hi ▸ (e.symm i).property)
    rw [orderNerveRealizationCoordinates_simplex]
    simp [orderNerveAffineSimplex, ContinuousMap.coe_mk, hn, mul_zero, Finset.sum_const_zero, hzero p hp]


open CategoryTheory Simplicial Topology
theorem orderNerveRealizationSimplex_subtype {P : Type} [PartialOrder P] (A : Set P)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (hs : ∀ i, s.obj i ∈ A) (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)
      (orderNerveRealizationSimplex A (orderNerveSimplexSubtype A s hs) z) =
      orderNerveRealizationSimplex P s z := by
  have ht : (nerveMap (show Monotone (Subtype.val : A → P) from
      fun _ _ h => h).functor).app _ (orderNerveSimplexSubtype A s hs) = s := by
    exact CategoryTheory.Functor.ext (fun _ => rfl)
  have he := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_natural (Subtype.val : A → P)
      (fun _ _ h => h) (orderNerveSimplexSubtype A s hs))
  simp_all

/-- Induced-subposet realization inclusions are closed maps in the actual CW topology. -/
theorem orderNerveRealizationSubtype_isClosedMap {P : Type} [PartialOrder P] (A : Set P) :
    IsClosedMap (orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)) := by
  intro B hB
  let f := orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)
  apply (CWComplex.closed (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P))
    (f '' B) ?_).mpr
  · intro n j
    change IsClosed (f '' B ∩ orderNerveCharacteristicMap j.val '' Metric.closedBall 0 1)
    rw [orderNerveCharacteristicMap_closedCell]
    haveI : CompactSpace (SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
      inferInstanceAs (CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    let t := orderNerveSimplexSubtype A j.val.val j.property
    have he : f '' B ∩ Set.range (orderNerveRealizationSimplex P j.val.val) =
        orderNerveRealizationSimplex P j.val.val ''
          (orderNerveRealizationSimplex A t ⁻¹' B) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, hxy⟩, ⟨z, hzx⟩⟩
        refine ⟨z, ?_, hzx⟩
        have hz : f (orderNerveRealizationSimplex A t z) = f y := by
          rw [orderNerveRealizationSimplex_subtype]
          exact hzx.trans hxy.symm
        change orderNerveRealizationSimplex A t z ∈ B
        rw [orderNerveRealizationMap_injective (Subtype.val : A → P)
          (fun _ _ h => h) Subtype.val_injective hz]
        exact hy
      · grind [orderNerveRealizationSimplex_subtype]
    rw [he]
    exact ((hB.preimage (orderNerveRealizationSimplex A t).hom.continuous).isCompact.image
      (orderNerveRealizationSimplex P j.val.val).hom.continuous).isClosed
  · rintro x ⟨y, _, rfl⟩
    have h := orderNerveRealizationMap_mem_subcomplex (Subtype.val : A → P)
      (fun _ _ h => h) y
    simpa using h

/-- The actual realization inclusion of an induced subposet is a closed embedding. -/
theorem orderNerveRealizationSubtype_isClosedEmbedding {P : Type} [PartialOrder P]
    (A : Set P) :
    IsClosedEmbedding (orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h)).hom.continuous
    (orderNerveRealizationMap_injective (Subtype.val : A → P)
      (fun _ _ h => h) Subtype.val_injective)
    (orderNerveRealizationSubtype_isClosedMap A)

/-- The induced-subposet realization is homeomorphic to the genuine supported CW carrier. -/
def orderNerveRealizationSubtypeHomeomorph {P : Type} [PartialOrder P]
    (A : Set P) : orderNerveRealization A ≃ₜ
      (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) :=
  (orderNerveRealizationSubtype_isClosedEmbedding A).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (orderNerveRealizationSubtype_range A))

/-- The carrier homeomorphism is the actual realized inclusion on points. -/
theorem orderNerveRealizationSubtypeHomeomorph_coe {P : Type} [PartialOrder P]
    (A : Set P) (x : orderNerveRealization A) :
    (orderNerveRealizationSubtypeHomeomorph A x).val =
      orderNerveRealizationMap (Subtype.val : A → P) (fun _ _ h => h) x := by
  rfl

variable {P : Type} [PartialOrder P] {J : Type} (A : J → Set P)
def orderNervePieceMap (j : J) : C(orderNerveRealization (A j), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap (Subtype.val : A j → P) (fun _ _ h => h),
    (orderNerveRealizationMap (Subtype.val : A j → P) (fun _ _ h => h)).hom.continuous⟩

def orderNervePieceQuotient : C((Σ j, orderNerveRealization (A j)), orderNerveRealization P) :=
  ⟨fun x => orderNervePieceMap A x.1 x.2,
    continuous_sigma (fun j => (orderNervePieceMap A j).continuous)⟩

variable (hc : ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
  ∃ j, ∀ i, s.obj i ∈ A j)

include hc in
theorem orderNervePieceQuotient_surjective : Function.Surjective (orderNervePieceQuotient A) := by
  intro x
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨j, hj⟩ := hc n s
  exact ⟨⟨j, orderNerveRealizationSimplex (A j) (orderNerveSimplexSubtype (A j) s hj) z⟩,
    orderNerveRealizationSimplex_subtype (A j) s hj z⟩

include hc in
theorem orderNervePieceQuotient_isQuotientMap : IsQuotientMap (orderNervePieceQuotient A) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨orderNervePieceQuotient_surjective A hc, ?_⟩
  intro T
  constructor
  · exact fun hT => hT.preimage (orderNervePieceQuotient A).continuous
  · intro hT
    apply (orderNerveRealization_isClosed_iff P T).mpr
    intro n s
    obtain ⟨j, hj⟩ := hc n s
    have hjT := (isClosed_sigma_iff.mp hT) j
    have hz := hjT.preimage
      (orderNerveRealizationSimplex (A j) (orderNerveSimplexSubtype (A j) s hj)).hom.continuous
    convert hz using 1
    ext z
    exact iff_of_eq (congrArg (fun x => x ∈ T)
      (orderNerveRealizationSimplex_subtype (A j) s hj z).symm)

theorem orderNerveRealizationSupported_inter B C :
    orderNerveRealizationSupported P (B ∩ C) =
      orderNerveRealizationSupported P B ∩ orderNerveRealizationSupported P C := by
  ext x
  constructor
  · intro h
    exact ⟨fun p hp => h p (fun hpc => hp hpc.1),
      fun p hp => h p (fun hpc => hp hpc.2)⟩
  · rintro ⟨hB, hC⟩ p hp
    by_cases hb : p ∈ B
    · aesop
    · exact hB p hb

theorem orderNerveRealizationSubtype_preimage_supported (B C : Set P) :
    (orderNerveRealizationMap (Subtype.val : B → P) (fun _ _ h => h)) ⁻¹'
        orderNerveRealizationSupported P C =
      orderNerveRealizationSupported B {b | b.val ∈ C} := by
  ext x
  constructor
  · intro hx b hb
    have h := hx b.val hb
    simpa [orderNerveRealizationCoordinates_map_injective
      (Subtype.val : B → P) (fun _ _ h => h) Subtype.val_injective] using h
  · intro hx p hp
    by_cases hb : p ∈ B
    · have h := hx ⟨p, hb⟩ hp
      exact (orderNerveRealizationCoordinates_map_injective
        (Subtype.val : B → P) (fun _ _ h => h) Subtype.val_injective x ⟨p, hb⟩).trans h
    · simp_all [orderNerveRealizationCoordinates_map_outside]
end

section
open CategoryTheory
def orderNerveSingularH2Comparison (P : Type) [PartialOrder P] :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) :=
  orderNerveRealizationH2Comparison P ≫
    (FiniteChains.freeSingularHomologyIso (orderNerveRealization P) 2).hom

/-- The actual singular-homology comparison is natural for monotone maps. -/
theorem orderNerveSingularH2Comparison_natural {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) ≫ orderNerveSingularH2Comparison Q =
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) := by
  unfold orderNerveSingularH2Comparison
  rw [← Category.assoc, orderNerveRealizationH2Comparison_natural, Category.assoc]
  change _ ≫ ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map (orderNerveRealizationMap f hf))
          (ModuleCat.free ℤ))) ≫ _) = _
  rw [FiniteChains.freeSingularHomologyIso_natural, Category.assoc]

/-- A zero order-homology pushdown annihilates all singular classes in the comparison image. -/
theorem orderNerveSingularH2Comparison_pushdown_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) = 0 := by
  rw [← orderNerveSingularH2Comparison_natural,
    mathlibOrderNerveComplex_homologyMap_zero f hf hzero]
  simp_all

/-- The actual order-cell second-homology classes map to genuine singular classes. -/
def orderCellSingularH2Map (P : Type) [PartialOrder P] :
    OrderNerveH2 P →ₗ[ℤ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) :=
  (orderNerveSingularH2Comparison P).hom.comp
    (mathlibOrderNerveComplexH2Equiv P).toLinearMap

/-- Naturality of the comparison from actual order-cell classes to singular classes. -/
theorem orderCellSingularH2Map_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    f hf z :
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)).hom
        (orderCellSingularH2Map P z)) = orderCellSingularH2Map Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k :
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization Q)) =>
      k (mathlibOrderNerveComplexH2Equiv P z))
    (orderNerveSingularH2Comparison_natural f hf)
  change (orderNerveSingularH2Comparison Q).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z)) =
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)).hom
        (orderCellSingularH2Map P z)) at h
  rw [mathlibOrderNerveComplexH2Equiv_natural] at h
  exact h.symm

open Topology
def orderNerveTwoComplex (P : Type) [PartialOrder P] [Nonempty P]
    [(nerve P).HasDimensionLE 2] (hP : IsConnected (orderCx P)) : Whitehead.TwoComplex := by
  letI : PathConnectedSpace (orderNerveRealization P) := orderNerveRealization_pathConnectedSpace P hP
  exact
    { space := orderNerveRealization P
      topology := inferInstance
      hausdorff := inferInstance
      cw := inferInstance
      connected := inferInstance
      dimension := fun n hn => orderNerveRealization_cell_isEmpty P 2 n hn }

open Simplicial
theorem orderNerveRealizationMap_comp {P Q R : Type}
    [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (f : P → Q) (hf : Monotone f) (g : Q → R) (hg : Monotone g)
    (x : orderNerveRealization P) :
    orderNerveRealizationMap g hg (orderNerveRealizationMap f hf x) =
      orderNerveRealizationMap (g ∘ f) (hg.comp hf) x := by
  change (SSet.toTop.map (nerveMap hf.functor) ≫
    SSet.toTop.map (nerveMap hg.functor)) x = _
  rw [← Functor.map_comp]
  rfl

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset cover reflects order in every common upper interval. -/
theorem le_of_le_above (hf : IsPosetCover f) {a b v}
    (ha : v ≤ a) (hb : v ≤ b) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a (f b) h
  have hc := hf.up_inj (ha.trans hac) hb hfc
  exact hc ▸ hac

/-- Every actual simplex has an actual simplex lift through a poset cover. -/
theorem exists_simplex_lift (hf : IsPosetCover f) {n}
    s :
    ∃ t : (nerve P).obj (Opposite.op n), (nerveMap hf.mono.functor).app _ t = s := by
  obtain ⟨a, ha⟩ := hf.surj (s.obj 0)
  have hu : ∀ i, ∃ b, a ≤ b ∧ f b = s.obj i := by
    intro i
    have hi : f a ≤ s.obj i := by
      rw [ha]
      exact leOfHom (s.map (homOfLE (Fin.zero_le i)))
    obtain ⟨b, hb, _⟩ := hf.up a (s.obj i) hi
    exact ⟨b, hb⟩
  choose b hb hfb using hu
  let t : (nerve P).obj (Opposite.op n) :=
    { obj := b
      map := fun h => homOfLE (hf.le_of_le_above (hb _) (hb _) (by
        rw [hfb, hfb]
        exact leOfHom (s.map h))) }
  refine ⟨t, ?_⟩
  exact CategoryTheory.Functor.ext hfb

/-- The actual realized map of a poset cover is surjective. -/
theorem realizationMap_surjective (hf : IsPosetCover f) :
    Function.Surjective (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective Q x
  obtain ⟨t, ht⟩ := hf.exists_simplex_lift s
  refine ⟨orderNerveRealizationSimplex P t z, ?_⟩
  have he := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf.mono t)
  simp_all

end IsPosetCover
end

section
variable {P : Type u} [PartialOrder P] (S : Set P)
def ordSubposetIncl : Hom (orderCx S) (orderCx P) :=
  orderCxMap Subtype.val (fun _ _ h => h)

theorem ordSubposetIncl_onE_injective :
    Function.Injective (ordSubposetIncl S).onE := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e => e.1.1) h
  · exact congrArg (fun e => e.1.2) h

theorem ordSubposetIncl_onF_injective :
    Function.Injective (ordSubposetIncl S).onF := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t => t.1.1) h
  · apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun t => t.1.2.1) h
    · exact congrArg (fun t => t.1.2.2) h

/-- A triangle is in the induced subcomplex exactly when its three vertices lie in it. -/
theorem ordSubposetIncl_onF_range t :
    t ∈ Set.range (ordSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(⟨t.1.1, ha⟩, ⟨t.1.2.1, hb⟩, ⟨t.1.2.2, hc⟩), t.2⟩,
      Subtype.ext rfl⟩

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_ordSubposet_cycle c
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ d,
      chain2 (ordSubposetIncl S) d = c ∧ bdry2 (orderCx S) d = 0 := by
  let d := Finsupp.comapDomain (ordSubposetIncl S).onF c
    (ordSubposetIncl_onF_injective S).injOn
  have hd : chain2 (ordSubposetIncl S) d = c :=
    Finsupp.mapDomain_comapDomain _ (ordSubposetIncl_onF_injective S) c
      (fun t ht => (ordSubposetIncl_onF_range S t).mpr (hs t ht))
  refine ⟨d, hd, ?_⟩
  apply Finsupp.mapDomain_injective (ordSubposetIncl_onE_injective S)
  change chain1 (ordSubposetIncl S) (bdry2 (orderCx S) d) =
    Finsupp.mapDomain _ 0
  rw [Finsupp.mapDomain_zero, ← bdry2_chain2, hd, hc]
end

section
variable {P : Type u} [PartialOrder P]
def StrictOrdTet (P : Type u) [PartialOrder P] :=
  {t : P × P × P × P // t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2}

def strictOrdTetBoundary (t : StrictOrdTet P) : StrictOrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def strictOrdBoundary3 : (StrictOrdTet P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTri P →₀ ℤ) := Finsupp.linearCombination ℤ strictOrdTetBoundary

def normalizeOrdTetrahedron (t : OrdTet P) : StrictOrdTet P →₀ ℤ := by
  classical
  exact if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2.1 ∧ t.1.2.2.1 < t.1.2.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTet P →₀ ℤ) := Finsupp.linearCombination ℤ normalizeOrdTetrahedron

/-- Repeated-vertex tetrahedra normalize compatibly with every boundary face. -/
theorem normalizeOrdTetBoundary (t : OrdTet P) :
    normalizeOrdChain2 (ordTetBoundary t) =
      strictOrdBoundary3 (normalizeOrdTetrahedron t) := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases he1 : a = b
  · subst b
    simp [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle,
      normalizeOrdTetrahedron]
  · by_cases he2 : b = c
    · subst c
      simp [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle,
        normalizeOrdTetrahedron]
    · by_cases he3 : c = d
      · subst d
        simp [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle,
          normalizeOrdTetrahedron]
      · have hab' := lt_of_le_of_ne hab he1
        have hbc' := lt_of_le_of_ne hbc he2
        have hcd' := lt_of_le_of_ne hcd he3
        simp [ordTetBoundary, normalizeOrdChain2, normalizeOrdTriangle,
          normalizeOrdTetrahedron, strictOrdBoundary3, strictOrdTetBoundary,
          hab', hbc', hcd', hab'.trans hbc', hbc'.trans hcd']

/-- Normalization commutes with the full three-boundary on arbitrary finite chains. -/
theorem normalizeOrdChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 c) = strictOrdBoundary3 (normalizeOrdChain3 c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        normalizeOrdTetBoundary, normalizeOrdChain3, Finsupp.linearCombination_single,
        map_smul]

  | _ => simp_all
/-- A full weak-nerve boundary normalizes to an actual strict three-boundary. -/
theorem normalized_boundary3 (c : OrdTri P →₀ ℤ)
    (h : ∃ y, ordBoundary3 y = c) :
    ∃ y, strictOrdBoundary3 y = normalizeOrdChain2 c := by
  obtain ⟨y, rfl⟩ := h
  simp [normalizeOrdChain2_ordBoundary3]
def ordStrictInclusion1 : (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ]
    (OrdEdge P →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onE

theorem ordNormalization_one_boundary c :
    bdry2 (orderCx P) (ordNormalizationHomotopy1 c) =
      c - ordStrictInclusion1 (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]; abel
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    by_cases he : a = b
    · subst b
      simp [ordNormalizationHomotopy1, normalizeOrdChain1, normalizeOrdEdge,
        ordStrictInclusion1, bdry2, orderCx, pathChain]
    · simp [ordNormalizationHomotopy1, normalizeOrdChain1, normalizeOrdEdge,
        ordStrictInclusion1, strictOrderIncl, he]

theorem weak_oneCycle_filling_of_strict
    (hfill : ∀ c, bdry1 (strictOrderCx P) c = 0 →
      ∃ y, bdry2 (strictOrderCx P) y = c)
    (c : OrdEdge P →₀ ℤ) (hc : bdry1 (orderCx P) c = 0) :
    ∃ y, bdry2 (orderCx P) y = c := by
  have hn : bdry1 (strictOrderCx P) (normalizeOrdChain1 c) = 0 := by
    rw [bdry1_normalizeOrdChain1, hc]
  obtain ⟨y, hy⟩ := hfill _ hn
  have hy' : bdry2 (orderCx P) (ordStrictInclusion2 y) =
      ordStrictInclusion1 (normalizeOrdChain1 c) := by
    erw [bdry2_chain2, hy]
    rfl
  refine ⟨ordStrictInclusion2 y + ordNormalizationHomotopy1 c, ?_⟩
  rw [map_add, hy', ordNormalization_one_boundary]
  abel

def strictOrdTetWeak (t : StrictOrdTet P) : OrdTet P :=
  ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩

theorem ordBoundary3_strict_inclusion (y : StrictOrdTet P →₀ ℤ) :
    ordBoundary3 (Finsupp.mapDomain strictOrdTetWeak y) =
      ordStrictInclusion2 (strictOrdBoundary3 y) := by
  induction y using Finsupp.induction_linear with
  | single t n =>
    rw [Finsupp.mapDomain_single, ordBoundary3, Finsupp.linearCombination_single,
      strictOrdBoundary3, Finsupp.linearCombination_single, map_smul]
    congr 1
    simp [strictOrdTetBoundary, map_sub, map_add]
    simp [ordTetBoundary, strictOrdTetWeak, ordStrictInclusion2, strictOrderIncl]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
theorem weak_twoCycle_filling_of_strict
    (hfill : ∀ c, bdry2 (strictOrderCx P) c = 0 →
      ∃ y, strictOrdBoundary3 y = c)
    (c : OrdTri P →₀ ℤ) (hc : bdry2 (orderCx P) c = 0) :
    ∃ y, ordBoundary3 y = c := by
  obtain ⟨y, hy⟩ := hfill _ (normalizeOrdChain2_cycle c hc)
  refine ⟨Finsupp.mapDomain strictOrdTetWeak y + ordNormalizationHomotopy2 c, ?_⟩
  rw [map_add, ordBoundary3_strict_inclusion, hy, ← ordNormalization_cycle_boundary c hc]
  abel

theorem ordNerveChain3_mem_inc c :
    ordNerveChain3 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [ordNerveChain3, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    simpa [List.isChain_cons] using t.2

  | _ => aesop
theorem nerve_oneCycle_filling_of_strict
    (hfill : ∀ c, bdry1 (strictOrderCx P) c = 0 →
      ∃ y, bdry2 (strictOrderCx P) y = c)
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    rw [ordNerveChain1_decode hi, hd]
  have hcyc :=
    (ordNerveChain1_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := weak_oneCycle_filling_of_strict hfill _ hcyc
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]

theorem nerve_twoCycle_filling_of_strict
    (hfill : ∀ c, bdry2 (strictOrderCx P) c = 0 →
      ∃ y, strictOrdBoundary3 y = c)
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 3 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    rw [ordNerveChain2_decode hi, hd]
  have hcyc :=
    (ordNerveChain2_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := weak_twoCycle_filling_of_strict hfill _ hcyc
  refine ⟨ordNerveChain3 y, ordNerveChain3_mem_inc y, ?_⟩
  rw [← ordNerveChain2_ordBoundary3, hy, he]

theorem normalizeOrdChain2_support (z : OrdTri P →₀ ℤ) t
    (ht : t ∈ (normalizeOrdChain2 z).support) :
    ∃ a ∈ z.support, a.1 = t.1 := by
  obtain ⟨a, ha, hta⟩ := Finsupp.mem_support_finset_sum t ht
  have hn : normalizeOrdTriangle a t ≠ 0 := by simp_all
  unfold normalizeOrdTriangle at hn
  split_ifs at hn with h
  · grind
  · simp at hn

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def normalizedStrictChain2 (f : P → Q) (hf : Monotone f) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (StrictOrdTri Q →₀ ℤ) :=
  normalizeOrdChain2.comp ((chain2 (orderCxMap f hf)).comp (chain2 (strictOrderIncl P)))

/-- Mapping a weak two-chain and then normalizing agrees with first normalizing its
source and applying the actual normalized strict chain map. -/
theorem normalizeOrdChain2_map (f : P → Q) hf (z : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap f hf) z) =
      normalizedStrictChain2 f hf (normalizeOrdChain2 z) := by
  induction z using Finsupp.induction_linear with
  | single t n =>
      obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
      by_cases he1 : a = b
      · subst b
        simp [normalizedStrictChain2, chain2, orderCxMap, normalizeOrdChain2,
          normalizeOrdTriangle]
      · by_cases he2 : b = c
        · subst c
          simp [normalizedStrictChain2, chain2, orderCxMap, normalizeOrdChain2,
            normalizeOrdTriangle]
        · have hab' := lt_of_le_of_ne hab he1
          have hbc' := lt_of_le_of_ne hbc he2
          have hs : normalizeOrdChain2
              (Finsupp.single (⟨(a, b, c), hab, hbc⟩ : OrdTri P) n) =
              Finsupp.single (⟨(a, b, c), hab', hbc'⟩ : StrictOrdTri P) n := by
            simp [normalizeOrdChain2, normalizeOrdTriangle, hab', hbc']
          rw [hs]
          change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
              (Finsupp.single (⟨(a, b, c), hab, hbc⟩ : OrdTri P) n)) =
            normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
              (Finsupp.mapDomain (strictOrderIncl P).onF
                (Finsupp.single (⟨(a, b, c), hab', hbc'⟩ : StrictOrdTri P) n)))
          simp [Finsupp.mapDomain_single]
          rfl

  | _ => simp_all
theorem normalizedStrictChain2_single (f : P → Q) hf
    t n :
    normalizedStrictChain2 f hf (Finsupp.single t n) =
      n • normalizeOrdTriangle ((orderCxMap f hf).onF ((strictOrderIncl P).onF t)) := by
  change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
    (Finsupp.mapDomain (strictOrderIncl P).onF (Finsupp.single t n))) = _
  simp_all
end

section
variable {P : Type u} [PartialOrder P]
theorem bdry2_normalizedStrictChain2 g hg
    c :
    bdry2 (strictOrderCx P) (normalizedStrictChain2 g hg c) =
      normalizedStrictChain1 g hg (bdry2 (strictOrderCx P) c) := by
  change bdry2 (strictOrderCx P)
    (normalizeOrdChain2 (chain2 (orderCxMap g hg) (chain2 (strictOrderIncl P) c))) =
    normalizeOrdChain1 (chain1 (orderCxMap g hg)
      (chain1 (strictOrderIncl P) (bdry2 (strictOrderCx P) c)))
  rw [bdry2_normalizeOrdChain2, bdry2_chain2, bdry2_chain2]
theorem normalizedStrictChain2_zero_of_comparable_equal (g : P → P) hg
    (he : ∀ {a b}, a ≤ b → g a = g b) (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 g hg c = 0 := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [normalizedStrictChain2_single]
    have ht := he t.2.1.le
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, ht]

  | _ => simp_all
/-- A downward monotone map that identifies comparable vertices gives genuine finite
strict three-fillings of all strict two-cycles, even when the poset is disconnected. -/
theorem strict_cycle_boundary_of_downward_collapse (g : P → P) (hg : Monotone g)
    (hle : ∀ x, g x ≤ x) (he : ∀ {a b}, a ≤ b → g a = g b)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y, strictOrdBoundary3 y = c := by
  let w := chain2 (strictOrderIncl P) c
  have hw : bdry2 (orderCx P) w = 0 := by
    rw [bdry2_chain2, hc, map_zero]
  obtain ⟨y, hy⟩ := ordCycle_downward_boundary g hg hle w hw
  have hn : normalizeOrdChain2 w = c := normalizeOrdChain2_inclusion c
  have hz : normalizeOrdChain2 (Finsupp.mapDomain (downwardOrdTriangleMap g hg) w) = 0 := by
    exact normalizedStrictChain2_zero_of_comparable_equal g hg he c
  have h := congrArg normalizeOrdChain2 hy
  grind [normalizeOrdChain2_ordBoundary3, sub_zero]

theorem strict_cycle_comparable_boundary (g h : P → P)
    hg hh (hgh : ∀ x, g x ≤ h x)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y,
      strictOrdBoundary3 y = normalizedStrictChain2 h hh c -
        normalizedStrictChain2 g hg c := by
  let w := chain2 (strictOrderIncl P) c
  have hw : bdry2 (orderCx P) w = 0 := by
    rw [bdry2_chain2, hc, map_zero]
  let p := Nerve.prism g h (ordNerveChain2 w)
  have hp :=
    Nerve.prism_mem_inc hg hh hgh (ordNerveChain2_mem_inc w)
  have hd := (ordNerveChain2_cycle_iff w).mpr hw
  have hb : Nerve.bdry p = Nerve.cmap h (ordNerveChain2 w) -
      Nerve.cmap g (ordNerveChain2 w) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain2 w)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent _ _
  have hy : ordBoundary3 (decodeOrdNerve3 b) =
      chain2 (orderCxMap h hh) w - chain2 (orderCxMap g hg) w := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub]
    rw [← Nerve.lengthProjection_bdry, hb, map_sub,
      ← ordNerveChain2_chain2 h hh, ← ordNerveChain2_chain2 g hg,
      ordNerveChain2_lengthProjection, ordNerveChain2_lengthProjection]
  refine ⟨normalizeOrdChain3 (decodeOrdNerve3 b), ?_⟩
  have hn := congrArg normalizeOrdChain2 hy
  rw [normalizeOrdChain2_ordBoundary3, map_sub] at hn
  exact hn

theorem normalizedStrictChain2_id (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 id monotone_id c = c := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [normalizedStrictChain2_single]
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, t.2.1, t.2.2]

  | _ => simp_all
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem normalizedStrictChain2_zero_of_injOn (f : P → Q) hf
    S (hinj : Set.InjOn f S) (r : StrictOrdTri P →₀ ℤ)
    (hr : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hz : normalizedStrictChain2 f hf r = 0) : r = 0 := by
  classical
  let D := {t : StrictOrdTri P // t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S}
  let incl : D → StrictOrdTri P := Subtype.val
  have hstrict (t : D) : f t.1.1.1 < f t.1.1.2.1 ∧ f t.1.1.2.1 < f t.1.1.2.2 := by
    constructor
    · exact lt_of_le_of_ne (hf t.1.2.1.le)
        (fun he => t.1.2.1.ne (hinj t.2.1 t.2.2.1 he))
    · exact lt_of_le_of_ne (hf t.1.2.2.le)
        (fun he => t.1.2.2.ne (hinj t.2.2.1 t.2.2.2 he))
  let image : D → StrictOrdTri Q := fun t =>
    ⟨(f t.1.1.1, f t.1.1.2.1, f t.1.1.2.2), hstrict t⟩
  have himage : Function.Injective image := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact hinj a.2.1 b.2.1 (congrArg (fun t => t.1.1) he)
    · apply Prod.ext
      · exact hinj a.2.2.1 b.2.2.1 (congrArg (fun t => t.1.2.1) he)
      · exact hinj a.2.2.2 b.2.2.2 (congrArg (fun t => t.1.2.2) he)
  let z := r.comapDomain incl Subtype.val_injective.injOn
  have hrecon : Finsupp.mapDomain incl z = r := by
    apply Finsupp.mapDomain_comapDomain _ Subtype.val_injective
    intro t ht
    exact ⟨⟨t, hr t ht⟩, rfl⟩
  have hmap (w : D →₀ ℤ) :
      normalizedStrictChain2 f hf (Finsupp.mapDomain incl w) = Finsupp.mapDomain image w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w z hw hz => simp only [Finsupp.mapDomain_add, map_add, hw, hz]
    | single t n =>
        rw [Finsupp.mapDomain_single, normalizedStrictChain2_single, Finsupp.mapDomain_single]
        have hn : normalizeOrdTriangle ((orderCxMap f hf).onF ((strictOrderIncl P).onF (incl t))) =
            Finsupp.single (image t) 1 := by
          change (if h : f t.1.1.1 < f t.1.1.2.1 ∧ f t.1.1.2.1 < f t.1.1.2.2 then
            Finsupp.single (⟨(f t.1.1.1, f t.1.1.2.1, f t.1.1.2.2), h⟩ : StrictOrdTri Q) 1
            else 0) = Finsupp.single (image t) 1
          rw [dif_pos (hstrict t)]
        rw [hn]
        simp
  have hz' : Finsupp.mapDomain image z = 0 := by rw [← hmap, hrecon, hz]
  have he := Finsupp.mapDomain_injective himage (hz'.trans Finsupp.mapDomain_zero.symm)
  simp_all
end

section
variable {P : Type u} [PartialOrder P]
theorem order_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    c (hc : bdry1 (orderCx P) c = 0) :
    ∃ y, bdry2 (orderCx P) y = c := by
  let r := fun v => Quotient.out (orderComponentLabel P v)
  have hr (e : OrdEdge P) : r e.1.1 = r e.1.2 :=
    congrArg Quotient.out (orderComponentLabel_eq_of_le e.2)
  have hreach (v : P) : Reach (orderCx P) (r v) v :=
    (orderComponentLabel_eq_iff _ _).mp (Quotient.out_eq _)
  choose p hp using hreach
  have hface (e : (orderCx P).E) : ∃ y,
      bdry2 (orderCx P) y = Finsupp.single e (1 : ℤ) + pathChain (p e.1.1) -
        pathChain (p e.1.2) := by
    let l := p e.1.1 ++ [(e, true)] ++ revPath (p e.1.2)
    have hrev : IsPath (orderCx P).src (orderCx P).tgt (revPath (p e.1.2))
        e.1.2 (r e.1.1) := by
      rw [hr e]
      exact isPath_revPath (hp e.1.2)
    have hl :=
      ((hp e.1.1).append (show IsPath (orderCx P).src (orderCx P).tgt
        [(e, true)] e.1.1 e.1.2 from ⟨rfl, rfl⟩)).append hrev
    obtain ⟨y, hy⟩ := (hsc _ l hl).exists_boundary
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s : (P →₀ ℤ) →ₗ[ℤ] (OrdEdge P →₀ ℤ) :=
    Finsupp.linearCombination ℤ (fun v => pathChain (p v))
  let t :=
    Finsupp.linearCombination ℤ f
  have hs (v : P) : s (Finsupp.single v 1) = pathChain (p v) := by
    simp [s]
  have ht (z : OrdEdge P →₀ ℤ) : bdry2 (orderCx P) (t z) =
      z - s (bdry1 (orderCx P) z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      rw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_add, smul_sub]
      simp
      simp only [orderCx]
      abel
  exact ⟨t c, by rw [ht, hc, map_zero, sub_zero]⟩

theorem nerve_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    rw [ordNerveChain1_decode hi, hd]
  have hcyc :=
    (ordNerveChain1_cycle_iff _).mp (by rw [he]; exact hc)
  obtain ⟨y, hy⟩ := order_oneCycle_filling_of_simplyConnected hsc _ hcyc
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f g : P → Q) (hf : Monotone f) (hg : Monotone g) (hfg : ∀ x, f x ≤ g x)
def ordMapPrismEdge (e : OrdEdge P) : OrdTri Q →₀ ℤ :=
  Finsupp.single ⟨(f e.1.1, g e.1.1, g e.1.2), hfg _, hg e.2⟩ 1 -
  Finsupp.single ⟨(f e.1.1, f e.1.2, g e.1.2), hf e.2, hfg _⟩ 1

def ordMapPrismTriangle (t : OrdTri P) : OrdTet Q →₀ ℤ :=
  Finsupp.single ⟨(f t.1.1, g t.1.1, g t.1.2.1, g t.1.2.2),
    hfg _, hg t.2.1, hg t.2.2⟩ 1 -
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, g t.1.2.1, g t.1.2.2),
    hf t.2.1, hfg _, hg t.2.2⟩ 1 +
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, f t.1.2.2, g t.1.2.2),
    hf t.2.1, hf t.2.2, hfg _⟩ 1

def ordMapPrism1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] (OrdTri Q →₀ ℤ) :=
  Finsupp.linearCombination ℤ (ordMapPrismEdge f g hf hg hfg)

def ordMapPrism2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] (OrdTet Q →₀ ℤ) :=
  Finsupp.linearCombination ℤ (ordMapPrismTriangle f g hf hg hfg)

theorem ordMapPrism_triangle_identity t :
    ordBoundary3 (ordMapPrismTriangle f g hf hg hfg t) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) (Finsupp.single t 1)) =
    chain2 (orderCxMap g hg) (Finsupp.single t 1) -
      chain2 (orderCxMap f hf) (Finsupp.single t 1) := by
  simp [ordMapPrismTriangle, ordMapPrism1, ordMapPrismEdge, ordBoundary3,
    ordTetBoundary, Comb.bdry2, orderCx, pathChain, chain2, orderCxMap]
  abel

theorem ordMapPrism_identity c :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) c) =
    chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp [map_add]
    rw [add_add_add_comm, hc, hd]
    abel
  | single t n =>
    have h := congrArg (fun z => n • z)
      (ordMapPrism_triangle_identity f g hf hg hfg t)
    simp [smul_add, smul_sub] at h
    rw [← map_smul (chain2 (orderCxMap g hg)), ← map_smul (chain2 (orderCxMap f hf)),
      Finsupp.smul_single, smul_eq_mul, mul_one] at h
    simpa [ordMapPrism2, Comb.bdry2] using h

/-- Actual finite tetrahedra comparing the images of a cellular cycle. -/
theorem ordMapPrism_cycle c (hc : Comb.bdry2 (orderCx P) c = 0) :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) =
      chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  have h := ordMapPrism_identity f g hf hg hfg c
  simp_all
end

section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem uOrderMap_monotone (f : P → Q) hf a :
    Monotone (α := UOrder P a) (β := UOrder Q (f a))
      (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf)) := by
  intro v w hvw
  have he (v : UOrder P a) :
      uOrderEnd (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) = f (uOrderEnd v) :=
    @endV_univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v
  refine ⟨(he v).le.trans ((hf hvw.1).trans (he w).ge), ?_⟩
  have h := univLiftV_extend (X := orderCx P) (Y := orderCx Q) a (orderCxMap f hf) (eb := ordPos hvw.1) (c := v) rfl
  have hw : extend (ordPos hvw.1) v = w := hvw.2
  rw [hw] at h
  change extend (ordPos _) (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) = _
  calc
    _ = extend ((orderCxMap f hf).onE (ordPos hvw.1).1, true)
        (@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v) := by
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (he v) (he w)
      · rfl
    _ = _ := h.symm

/-- Functorial map between the actual ordered universal covers. -/
def uOrderMap f (hf : Monotone f) a :
    UOrder P a →o UOrder Q (f a) :=
  ⟨@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf), uOrderMap_monotone f hf a⟩

theorem uOrderMap_end (f : P → Q) hf a v :
    uOrderEnd (uOrderMap f hf a v) = f (uOrderEnd v) :=
  @endV_univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) v

theorem uOrderMap_realization_projection (f : P → Q) hf a
    x :
    orderNerveRealizationMap uOrderEnd uOrderEnd_monotone
      (orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone x) =
    orderNerveRealizationMap f hf
      (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone x) := by
  rw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hm : (⟨uOrderEnd ∘ uOrderMap f hf a,
      uOrderEnd_monotone.comp (uOrderMap f hf a).monotone⟩ :
      {g : UOrder P a → Q // Monotone g}) =
      ⟨f ∘ uOrderEnd, hf.comp uOrderEnd_monotone⟩ :=
    Subtype.ext (funext (uOrderMap_end f hf a))
  simp_all
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
theorem strict_twoCycle_cover_lower_cone (hf : IsPosetCover f) (b : Q)
    (hb : ∀ q, b ≤ q) (c : StrictOrdTri P →₀ ℤ)
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y, strictOrdBoundary3 y = c := by
  let g := hf.downTransform (fun _ => b) hb
  have hg := hf.downTransform_monotone _ (fun _ _ _ => le_refl _) hb
  have hgle := hf.downTransform_le _ hb
  have he : ∀ {v w}, v ≤ w → g v = g w := by
    intro v w hvw
    have hv := hf.downTransform_spec (fun _ => b) hb v
    have hw := hf.downTransform_spec (fun _ => b) hb w
    exact hf.down_inj (hv.1.trans hvw) hw.1 (hv.2.trans hw.2.symm)
  exact strict_cycle_boundary_of_downward_collapse g hg hgle he c hc
theorem strict_oneCycle_cover_roof (hf : IsPosetCover f) (g : Q → Q)
    (hmono : Monotone g) (hg : ∀ q, g q ≤ q) b (hb : ∀ q, g q ≤ b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y, bdry2 (strictOrderCx P) y = c :=
  strict_oneCycle_boundary_of_roof_collapse
    (hf.downTransform g hg) (hf.roofTransform g hg b hb)
    (hf.downTransform_monotone g hmono hg)
    (hf.roofTransform_monotone g hg b hb hmono)
    (hf.downTransform_le g hg)
    (fun a => (hf.roofTransform_spec g hg b hb a).1)
    (fun {_ _} h => hf.roofTransform_comparable_equal g hg b hb hmono h) c hc

theorem exists_cover_zigzag_contraction (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) b (hlb : ∀ x, l x ≤ b) :
    ∃ L R E : P → P, Monotone L ∧ Monotone R ∧ Monotone E ∧
      (∀ x, x ≤ R x) ∧ (∀ x, L x ≤ R x) ∧ (∀ x, L x ≤ E x) ∧
      (∀ {x y}, x ≤ y → E x = E y) := by
  let R := hf.upTransform r hir
  have hR := hf.upTransform_monotone r hr hir
  have hlR : ∀ x, l (f x) ≤ f (R x) := by
    intro x
    rw [(hf.upTransform_spec r hir x).2]
    exact hlr (f x)
  let L := hf.lowerMapLift R (l ∘ f) hlR
  have hL := hf.lowerMapLift_monotone R (l ∘ f) hR (hl.comp hf.mono) hlR
  have hLb : ∀ x, f (L x) ≤ b := by
    intro x
    rw [(hf.lowerMapLift_spec R (l ∘ f) hlR x).2]
    exact hlb (f x)
  let E := hf.upperMapLift L (fun _ => b) hLb
  refine ⟨L, R, E, hL, hR,
    hf.upperMapLift_monotone L (fun _ => b) hL (fun _ _ _ => le_refl _) hLb,
    hf.le_upTransform r hir, ?_, ?_, ?_⟩
  · intro x
    exact (hf.lowerMapLift_spec R (l ∘ f) hlR x).1
  · intro x
    exact (hf.upperMapLift_spec L (fun _ => b) hLb x).1
  · intro x y hxy
    exact hf.upperMapLift_constant_comparable L hL b hLb hxy

theorem strict_oneCycle_cover_zigzag (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) b (hlb : ∀ x, l x ≤ b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_oneCycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain1_id,
    normalizedStrictChain1_zero_of_comparable_equal E hE hconst]
  abel_nf
  simp

theorem strict_twoCycle_cover_zigzag (hf : IsPosetCover f)
    (l r : Q → Q) (hl : Monotone l) (hr : Monotone r)
    (hir : ∀ x, x ≤ r x) (hlr : ∀ x, l x ≤ r x) b (hlb : ∀ x, l x ≤ b)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 d = c := by
  obtain ⟨L, R, E, hL, hR, hE, hiR, hLR, hLE, hconst⟩ :=
    exists_cover_zigzag_contraction hf l r hl hr hir hlr b hlb
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id R monotone_id hR hiR c hc
  obtain ⟨z, hz⟩ := strict_cycle_comparable_boundary L R hL hR hLR c hc
  obtain ⟨w, hw⟩ := strict_cycle_comparable_boundary L E hL hE hLE c hc
  refine ⟨z - y - w, ?_⟩
  rw [map_sub, map_sub, hz, hy, hw, normalizedStrictChain2_id,
    normalizedStrictChain2_zero_of_comparable_equal E hE hconst]
  abel

end

section
variable {P : Type} [PartialOrder P]
def ordTriangleCoefficient (t : OrdTri P) : Nerve.Ch P →+ ℤ := by
  classical
  exact FreeAbelianGroup.lift (fun l =>
    if l = [t.1.1, t.1.2.1, t.1.2.2] then 1 else 0)

/-- Reading a flag coefficient in the full nerve agrees with reading its cellular coordinate. -/
theorem ordTriangleCoefficient_encode t (c : OrdTri P →₀ ℤ) :
    ordTriangleCoefficient t (ordNerveChain2 c) = c t := by
  induction c using Finsupp.induction_linear with
  | single w n =>
    have he : [w.1.1, w.1.2.1, w.1.2.2] = [t.1.1, t.1.2.1, t.1.2.2] ↔ w = t := by
      constructor
      · grind [Subtype.ext, Prod.ext]
      · simp_all
    simp [ordNerveChain2, ordTriangleCoefficient, FreeAbelianGroup.lift_apply_of,
      Finsupp.single_apply, he]

  | _ => simp_all
theorem normalizeOrdChain2_apply c t :
    normalizeOrdChain2 c t = c ((strictOrderIncl P).onF t) := by
  induction c using Finsupp.induction_linear with
  | single w n =>
    rw [normalizeOrdChain2_single]
    by_cases hw : w.1.1 < w.1.2.1 ∧ w.1.2.1 < w.1.2.2
    · have he : (⟨w.1, hw⟩ : StrictOrdTri P) = t ↔ w = (strictOrderIncl P).onF t := by
        constructor <;> intro h <;> apply Subtype.ext
        · aesop
        · aesop
      simp [normalizeOrdTriangle, hw, Finsupp.single_apply, he]
    · have he : w ≠ (strictOrderIncl P).onF t := by
        intro h
        apply hw
        simpa [h, strictOrderIncl] using t.2
      simp [normalizeOrdTriangle, hw, he]
  | _ => simp_all
end

section
open CategoryTheory
variable (P : Type u) [PartialOrder P]
def vertexNerveEquiv : P ≃ (nerve P).nonDegenerate 0 where
  toFun p := ⟨ComposableArrows.mk₀ p,
    (PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mpr
      (fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j)⟩
  invFun s := s.val.obj 0
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    exact ComposableArrows.ext₀ rfl

def strictEdgeNerveEquiv : StrictOrdEdge P ≃ (nerve P).nonDegenerate 1 where
  toFun e := ⟨ordEdgeNerveEquiv P ⟨e.val, e.property.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    exact e.property⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    exact (ordEdgeNerveEquiv P).apply_symm_apply s.val

def strictTriNerveEquiv : StrictOrdTri P ≃ (nerve P).nonDegenerate 2 where
  toFun t := ⟨ordTriNerveEquiv P ⟨t.val, t.property.1.le, t.property.2.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    all_goals first | exact t.property.1 | exact t.property.2 |
      exact t.property.1.trans t.property.2⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1, s.val.obj 2),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    exact (ordTriNerveEquiv P).apply_symm_apply s.val
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem normalizedStrictChain2_eq_strict (f : P → Q) hf
    (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 f hf.monotone c = chain2 (strictOrderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    have h01 := hf t.2.1
    have h12 := hf t.2.2
    change normalizeOrdChain2 (Finsupp.mapDomain (orderCxMap f hf.monotone).onF
      (Finsupp.mapDomain (strictOrderIncl P).onF (Finsupp.single t n))) =
      Finsupp.mapDomain (strictOrderCxMap f hf).onF (Finsupp.single t n)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      normalizeOrdChain2_single]
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, strictOrderCxMap, h01, h12]


  | _ => simp_all
/-- Actual strict maps commute with genuine normalization of arbitrary finite weak chains. -/
theorem normalizeOrdChain2_strict_map (f : P → Q) hf
    (c : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap f hf.monotone) c) =
      chain2 (strictOrderCxMap f hf) (normalizeOrdChain2 c) := by
  rw [normalizeOrdChain2_map, normalizedStrictChain2_eq_strict]
end

section
variable {P : Type u} [PartialOrder P] {a : P}
theorem uOrderFace_deck (g : Pi1 (orderCx P) a) (t : OrdTri (UOrder P a)) :
    uOrderFace ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF t) =
      deckF g (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g t.1.1), endV (deckV g t.1.2.1), endV (deckV g t.1.2.2)) =
      (endV t.1.1, endV t.1.2.1, endV t.1.2.2)
    simp [endV_deckV]
end

section
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
  (f : P → Q) (hf : IsPosetCover f) (g : R → Q) (hg : Monotone g)
def strictPullbackOriginal :
    Hom (strictOrderCx (PosetCoverPullback f g)) (orderCx P) :=
  (orderCxMap (posetPullbackOriginal f g) (posetPullbackOriginal_monotone f g)).comp
    (strictOrderIncl _)

def strictPullbackProjection :
    Hom (strictOrderCx (PosetCoverPullback f g)) (strictOrderCx R) :=
  strictOrderCxMap (posetPullbackProjection f g) (hf.pullback g hg).strictMono

theorem pullback_lt {a b : PosetCoverPullback f g}
    (hp : a.1.1 ≤ b.1.1) (hr : a.1.2 < b.1.2) : a < b :=
  lt_iff_le_not_ge.mpr ⟨⟨hp, hr.le⟩, fun h => (not_le_of_gt hr) h.2⟩

variable {K : Complex2.{u}} (r : Hom K (orderCx P)) (s : Hom K (strictOrderCx R))
  (h : (orderCxMap f hf.mono).comp r =
    (orderCxMap g hg).comp ((strictOrderIncl R).comp s))

def strictPullbackVertex (a : K.V) : PosetCoverPullback f g :=
  ⟨(r.onV a, s.onV a), congrArg (fun k => k.onV a) h⟩

def strictPullbackEdge (e : K.E) : StrictOrdEdge (PosetCoverPullback f g) := by
  have he := congrArg (fun k => k.onE e) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onE e).1.1, (s.onE e).1.1), congrArg (fun x => x.1.1) he⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onE e).1.2, (s.onE e).1.2), congrArg (fun x => x.1.2) he⟩
  exact ⟨(a, b), pullback_lt f g (r.onE e).2 (s.onE e).2⟩

def strictPullbackFace (t : K.F) : StrictOrdTri (PosetCoverPullback f g) := by
  have ht := congrArg (fun k => k.onF t) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onF t).1.1, (s.onF t).1.1), congrArg (fun x => x.1.1) ht⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.1, (s.onF t).1.2.1), congrArg (fun x => x.1.2.1) ht⟩
  let c : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.2, (s.onF t).1.2.2), congrArg (fun x => x.1.2.2) ht⟩
  exact ⟨(a, b, c), pullback_lt f g (r.onF t).2.1 (s.onF t).2.1,
    pullback_lt f g (r.onF t).2.2 (s.onF t).2.2⟩

theorem strictPullbackEdge_first (e : K.E) :
    (strictPullbackOriginal f g).onE (strictPullbackEdge f hf g hg r s h e) = r.onE e := rfl

theorem strictPullbackEdge_second e :
    (strictPullbackProjection f hf g hg).onE (strictPullbackEdge f hf g hg r s h e) =
      s.onE e := rfl

theorem strictPullbackFace_first (t : K.F) :
    (strictPullbackOriginal f g).onF (strictPullbackFace f hf g hg r s h t) = r.onF t := rfl

theorem strictPullbackFace_second t :
    (strictPullbackProjection f hf g hg).onF (strictPullbackFace f hf g hg r s h t) =
      s.onF t := rfl

theorem list_eq_of_two_maps {A B C : Type*} (p : A → B) (q : A → C)
    (hi : ∀ x y, p x = p y → q x = q y → x = y)
    (l m : List A) (hp : l.map p = m.map p) (hq : l.map q = m.map q) : l = m := by
  induction l generalizing m with
  | nil => simp_all
  | cons x l ih =>
      cases m with
      | nil => cases hp
      | cons y m => grind

theorem pullback_germ_ext
    (x y : (strictOrderCx (PosetCoverPullback f g)).E × Bool)
    (hp : ((strictPullbackOriginal f g).onE x.1, x.2) =
      ((strictPullbackOriginal f g).onE y.1, y.2))
    (hq : ((strictPullbackProjection f hf g hg).onE x.1, x.2) =
      ((strictPullbackProjection f hf g hg).onE y.1, y.2)) : x = y := by
  have hb := congrArg (fun e => e.2) hp
  refine Prod.ext ?_ hb
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e => e.1.1.1) hp)
      (congrArg (fun e => e.1.1.1) hq)
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e => e.1.1.2) hp)
      (congrArg (fun e => e.1.1.2) hq)

/-- Two genuinely commuting cellular maps produce a cellular map into the
actual ordered fibre product. Its attaching paths follow from both projections. -/
def strictOrderPullbackHom :
    Hom K (strictOrderCx (PosetCoverPullback f g)) where
  onV := strictPullbackVertex f hf g hg r s h
  onE := strictPullbackEdge f hf g hg r s h
  onF := strictPullbackFace f hf g hg r s h
  src_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.src_onE e) (s.src_onE e)
  tgt_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.tgt_onE e) (s.tgt_onE e)
  base_onF t := by
    apply Subtype.ext
    exact Prod.ext (r.base_onF t) (s.base_onF t)
  att_onF t := by
    apply list_eq_of_two_maps
      (fun e => ((strictPullbackOriginal f g).onE e.1, e.2))
      (fun e => ((strictPullbackProjection f hf g hg).onE e.1, e.2))
      (pullback_germ_ext f hf g hg)
    · rw [← (strictPullbackOriginal f g).att_onF]
      rw [strictPullbackFace_first]
      simpa only [List.map_map, Function.comp_def, strictPullbackEdge_first]
        using r.att_onF t
    · rw [← (strictPullbackProjection f hf g hg).att_onF]
      rw [strictPullbackFace_second]
      simpa only [List.map_map, Function.comp_def, strictPullbackEdge_second]
        using s.att_onF t
end

section
variable {P : Type u} [PartialOrder P] (S : Set P)
def strictSubposetIncl : Hom (strictOrderCx S) (strictOrderCx P) :=
  strictOrderCxMap Subtype.val (fun _ _ h => h)

theorem strictSubposetIncl_onE_injective :
    Function.Injective (strictSubposetIncl S).onE := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e => e.1.1) h
  · exact congrArg (fun e => e.1.2) h

theorem strictSubposetIncl_onF_injective :
    Function.Injective (strictSubposetIncl S).onF := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t => t.1.1) h
  · apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun t => t.1.2.1) h
    · exact congrArg (fun t => t.1.2.2) h

/-- A triangle is in the induced subcomplex exactly when its three vertices lie in it. -/
theorem strictSubposetIncl_onF_range t :
    t ∈ Set.range (strictSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨(⟨t.1.1, ha⟩, ⟨t.1.2.1, hb⟩, ⟨t.1.2.2, hc⟩), t.2⟩,
      Subtype.ext rfl⟩

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_strictSubposet_cycle c
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d,
      chain2 (strictSubposetIncl S) d = c ∧ bdry2 (strictOrderCx S) d = 0 := by
  let d := Finsupp.comapDomain (strictSubposetIncl S).onF c
    (strictSubposetIncl_onF_injective S).injOn
  have hd : chain2 (strictSubposetIncl S) d = c :=
    Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) c
      (fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht))
  refine ⟨d, hd, ?_⟩
  apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective S)
  change chain1 (strictSubposetIncl S) (bdry2 (strictOrderCx S) d) =
    Finsupp.mapDomain _ 0
  rw [Finsupp.mapDomain_zero, ← bdry2_chain2, hd, hc]
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f : P → Q) (hf : StrictMono f) (c : Q) (hc : ∀ x, f x < c)
def strictTopConeEdgeTriangle (e : (strictOrderCx P).E) : (strictOrderCx Q).F :=
  ⟨(f e.1.1, f e.1.2, c), hf e.2, hc _⟩

def strictTopConeEdgeChain : ((strictOrderCx P).E →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1)

def strictTopConeRadialEdge (x : P) : (strictOrderCx Q).E := ⟨(f x, c), hc x⟩

def strictTopConeRadialChain : (P →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => Finsupp.single (strictTopConeRadialEdge f c hc x) 1)

theorem strictTopConeEdgeTriangle_boundary e :
    bdry2 (strictOrderCx Q) (Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1) =
      Finsupp.single ((strictOrderCxMap f hf).onE e) 1 +
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.2) 1 -
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.1) 1 := by
  simp [bdry2, strictTopConeEdgeTriangle, strictTopConeRadialEdge,
    strictOrderCx, strictOrderCxMap, pathChain]
  abel

theorem strictTopConeEdgeChain_boundary z :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z +
        strictTopConeRadialChain f c hc (bdry1 (strictOrderCx P) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add, map_add]; abel
  | single e n =>
      rw [strictTopConeEdgeChain, Finsupp.linearCombination_single, map_smul,
        strictTopConeEdgeTriangle_boundary]
      change _ = Finsupp.mapDomain (strictOrderCxMap f hf).onE (Finsupp.single e n) + _
      rw [Finsupp.mapDomain_single]
      simp [strictTopConeRadialChain, bdry1, smul_add, smul_sub]
      abel

/-- Every mapped strict edge cycle has an explicit nondegenerate upper-cone filling. -/
theorem strictTopConeEdgeChain_cycle_boundary z
    (hz : bdry1 (strictOrderCx P) z = 0) :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z := by
  rw [strictTopConeEdgeChain_boundary, hz, map_zero, add_zero]

/-- Every triangle of the upper fan ends at its actual cone vertex. -/
theorem strictTopConeEdgeChain_eq_zero_off_top z
    t (ht : t.1.2.2 ≠ c) :
    strictTopConeEdgeChain f hf c hc z t = 0 := by
  induction z using Finsupp.induction_linear with
  | single e n =>
      have hne : strictTopConeEdgeTriangle f hf c hc e ≠ t := by
        intro h
        exact ht (congrArg (fun a => a.1.2.2) h).symm
      simp [strictTopConeEdgeChain, hne]
  | _ => simp_all
def strictTopConeTriangleTetrahedron (t : (strictOrderCx P).F) : StrictOrdTet Q :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2, c), hf t.2.1, hf t.2.2, hc _⟩

def strictTopConeTriangleChain : ((strictOrderCx P).F →₀ ℤ) →ₗ[ℤ] (StrictOrdTet Q →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (strictTopConeTriangleTetrahedron f hf c hc)

/-- The sign of the upper cone is fixed by the actual alternating tetrahedron boundary. -/
theorem strictTopConeTriangleTetrahedron_boundary t :
    strictOrdTetBoundary (strictTopConeTriangleTetrahedron f hf c hc t) =
      strictTopConeEdgeChain f hf c hc (bdry2 (strictOrderCx P) (Finsupp.single t 1)) -
        Finsupp.single ((strictOrderCxMap f hf).onF t) 1 := by
  rw [bdry2_single (X := strictOrderCx P)]
  simp [one_smul]
  simp [pathChain, strictOrderCx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp [strictOrdTetBoundary, strictTopConeTriangleTetrahedron, strictTopConeEdgeChain, strictTopConeEdgeTriangle,
    strictOrderCx, strictOrderCxMap]
  erw [map_add, map_add, map_neg]
  erw [Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp [one_smul]
  abel

theorem strictTopConeTriangleChain_boundary z :
    strictOrdBoundary3 (strictTopConeTriangleChain f hf c hc z) =
      strictTopConeEdgeChain f hf c hc (bdry2 (strictOrderCx P) z) - chain2 (strictOrderCxMap f hf) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add, map_add]; abel
  | single t n =>
      change strictOrdBoundary3 (Finsupp.mapDomain (strictTopConeTriangleTetrahedron f hf c hc)
        (Finsupp.single t n)) = _
      rw [Finsupp.mapDomain_single, strictOrdBoundary3, Finsupp.linearCombination_single,
        strictTopConeTriangleTetrahedron_boundary, smul_sub]
      change _ = _ - Finsupp.mapDomain (strictOrderCxMap f hf).onF (Finsupp.single t n)
      rw [Finsupp.mapDomain_single]
      simp [bdry2]

end

section
variable {P : Type u} [PartialOrder P]
def strictLowerIncl (c : P) : Hom (strictOrderCx (Set.Iio c)) (strictOrderCx P) :=
  strictOrderCxMap Subtype.val (fun _ _ h => h)
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f : P → Q) (hf : StrictMono f) (c : Q) (hc : ∀ x, f x < c) (hfi : Function.Injective f)
include hfi in
theorem strictTopConeEdgeTriangle_injective :
    Function.Injective (strictTopConeEdgeTriangle f hf c hc) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · exact hfi (congrArg (fun t => t.1.1) h)
  · exact hfi (congrArg (fun t => t.1.2.1) h)

theorem strictTopConeEdgeChain_eq_mapDomain z :
    strictTopConeEdgeChain f hf c hc z =
      Finsupp.mapDomain (strictTopConeEdgeTriangle f hf c hc) z := by
  induction z using Finsupp.induction_linear with
  | single e n => simp [strictTopConeEdgeChain]

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
include hfi in
theorem strictTopConeEdgeChain_injective :
    Function.Injective (strictTopConeEdgeChain f hf c hc) := by
  intro z w h
  grind [strictTopConeEdgeChain_eq_mapDomain, Finsupp.mapDomain_injective, strictTopConeEdgeTriangle_injective]

include hfi in
theorem strictTopConeTriangleTetrahedron_injective :
    Function.Injective (strictTopConeTriangleTetrahedron f hf c hc) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact hfi (congrArg (fun a => a.1.1) h)
  · apply Prod.ext
    · exact hfi (congrArg (fun a => a.1.2.1) h)
    · exact hfi (congrArg (fun a => a.1.2.2.1) h)
end

section
variable {P : Type u} [PartialOrder P]
def strictTriangleEdge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.1, t.1.2.1), t.2.1⟩
def strictTriangleEdge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
def strictTriangleEdge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- The genuine cellular boundary of a strict triangle, with its actual orientations. -/
theorem strictTriangle_bdry2_single t n :
    bdry2 (strictOrderCx P) (Finsupp.single t n) =
      Finsupp.single (strictTriangleEdge01 t) n +
      Finsupp.single (strictTriangleEdge12 t) n -
      Finsupp.single (strictTriangleEdge02 t) n := by
  rw [bdry2_single]
  simp only [strictOrderCx, pathChain_cons, pathChain_nil, if_true, Bool.false_eq_true,
    if_false, add_zero]
  rw [smul_add, smul_add, smul_neg]
  simp
  rw [sub_eq_add_neg, add_assoc]
  rfl
def StrictBelow (v : P) := {p : P // p < v}

instance (v : P) : PartialOrder (StrictBelow v) := Subtype.partialOrder _

def strictRayEdge (v : P) (e : StrictOrdEdge P) : StrictBelow v →₀ ℤ := by
  classical
  exact if h : e.1.2 = v then Finsupp.single ⟨e.1.1, h ▸ e.2⟩ 1 else 0

def strictRayChain (v : P) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictBelow v →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictRayEdge v)

def strictTopLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictBelow v) →₀ ℤ := by
  classical
  exact if h : t.1.2.2 = v then Finsupp.single
    ⟨(⟨t.1.1, h ▸ t.2.1.trans t.2.2⟩, ⟨t.1.2.1, h ▸ t.2.2⟩), t.2.1⟩ 1 else 0

def strictTopLinkChain (v : P) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (StrictBelow v) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictTopLinkTriangle v)

/-- At a maximal vertex, extracting cone rays from the actual triangle boundary
is the actual boundary of the extracted link edge chain. -/
theorem strictTopLink_boundary v (hm : ∀ p, v ≤ p → p = v)
    c :
    strictRayChain v (bdry2 (strictOrderCx P) c) =
      bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.2.2 (he ▸ t.2.2.le)
      exact (ne_of_lt t.2.2) (he.trans ht.symm)
    rw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.2.2 = v
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht,
        bdry1, strictOrderCx, smul_sub]
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht]

  | _ => simp_all
/-- Genuine cover two-cycles give genuine one-cycles in the link of each maximal apex. -/
theorem strictTopLink_cycle v (hm : ∀ p, v ≤ p → p = v)
    c (hc : bdry2 (strictOrderCx P) c = 0) :
    bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) = 0 := by
  rw [← strictTopLink_boundary v hm, hc, map_zero]

end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
def strictBelowCongr {a b : P} (h : a = b) : StrictBelow a ≃o StrictBelow b := by
  cases h
  exact OrderIso.refl _

namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- The order in a common lower interval is reflected by an actual covering projection. -/
theorem le_of_le_below {a b v} (ha : a ≤ v) (hb : b ≤ v) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hcb, hfc⟩, _⟩ := hf.down b (f a) h
  have hc := hf.down_inj (hcb.trans hb) ha hfc
  exact hc ▸ hcb

def lowerIntervalLift v (q : StrictBelow (f v)) : StrictBelow v := by
  let a := Classical.choose (hf.down v q.1 q.2.le)
  have hs : a ≤ v ∧ f a = q.1 := (Classical.choose_spec (hf.down v q.1 q.2.le)).1
  exact ⟨a, lt_of_le_of_ne hs.1 (by
    intro he
    exact (ne_of_lt q.2) (hs.2.symm.trans (congrArg f he)))⟩

theorem lowerIntervalLift_projection v q :
    f (hf.lowerIntervalLift v q).1 = q.1 :=
  (Classical.choose_spec (hf.down v q.1 q.2.le)).1.2

/-- Genuine lower intervals of a poset cover are isomorphic to their projected intervals. -/
def lowerIntervalOrderIso v : StrictBelow v ≃o StrictBelow (f v) where
  toFun p := ⟨f p.1, hf.strictMono p.2⟩
  invFun := hf.lowerIntervalLift v
  left_inv p := Subtype.ext (hf.down_inj (hf.lowerIntervalLift v _).2.le p.2.le
    (hf.lowerIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.lowerIntervalLift_projection v q)
  map_rel_iff' {a b} := ⟨fun h => hf.le_of_le_below a.2.le b.2.le h, fun h => hf.mono h⟩

end IsPosetCover
end

section
open CategoryTheory Simplicial Topology
variable {P J : Type} [PartialOrder P] (S : J → P → Prop)
abbrev ConeAdjBase := coneAdjBaseSet (S := S)
abbrev ConeAdjDisk (j : J) := Set.Iic (ConeAdj.apex (S := S) j)
abbrev ConeAdjBoundary (j : J) :=
  setOf (fun x : ConeAdjDisk S j => x.val ∈ ConeAdjBase S)

/-- The old boundary of a cone is exactly its strict lower interval. -/
def coneAdjBoundaryOrderIso (j : J) : ConeAdjBoundary S j ≃o StrictBelow (ConeAdj.apex (S := S) j) where
  toFun x := ⟨x.val.val, lt_of_le_of_ne x.val.property (by
    intro h
    obtain ⟨p, hp⟩ := x.property
    exact Sum.inl_ne_inr (hp.trans h))⟩
  invFun x := ⟨⟨x.val, x.property.le⟩, by
    rcases x with ⟨q, hq⟩
    cases q with
    | inl p => exact ⟨p, rfl⟩
    | inr k =>
        have hk : k = j := hq.le
        subst k
        exact (lt_irrefl _ hq).elim⟩
  left_inv x := rfl
  right_inv x := rfl
  map_rel_iff' := Iff.rfl

def coneAdjRealizationOld :
    C(orderNerveRealization (ConeAdjBase S), orderNerveRealization (ConeAdj S)) :=
  ⟨orderNerveRealizationMap Subtype.val (fun _ _ h => h),
    (orderNerveRealizationMap Subtype.val (fun _ _ h => h)).hom.continuous⟩

def coneAdjRealizationCell :
    C((Σ j, orderNerveRealization (ConeAdjDisk S j)),
      orderNerveRealization (ConeAdj S)) :=
  ⟨fun z => orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2,
    continuous_sigma (fun _ =>
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h)).hom.continuous)⟩

def coneAdjRealizationBoundary :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      (Σ j, orderNerveRealization (ConeAdjDisk S j))) :=
  ⟨fun z => ⟨z.1, orderNerveRealizationMap Subtype.val (fun _ _ h => h) z.2⟩,
    continuous_sigma (fun j => (continuous_sigmaMk
      (σ := fun k => orderNerveRealization (ConeAdjDisk S k)) (i := j)).comp
      (orderNerveRealizationMap (Subtype.val : ConeAdjBoundary S j → ConeAdjDisk S j)
        (fun _ _ h => h)).hom.continuous)⟩

def coneAdjBoundaryToBase (j : J) : ConeAdjBoundary S j → ConeAdjBase S :=
  fun x => ⟨x.val.val, x.property⟩

theorem coneAdjBoundaryToBase_monotone j : Monotone (coneAdjBoundaryToBase S j) :=
  fun _ _ h => h

def coneAdjRealizationAttaching :
    C((Σ j, orderNerveRealization (ConeAdjBoundary S j)),
      orderNerveRealization (ConeAdjBase S)) :=
  ⟨fun z => orderNerveRealizationMap (coneAdjBoundaryToBase S z.1)
      (coneAdjBoundaryToBase_monotone S z.1) z.2,
    continuous_sigma (fun j =>
      (orderNerveRealizationMap (coneAdjBoundaryToBase S j)
        (coneAdjBoundaryToBase_monotone S j)).hom.continuous)⟩

theorem coneAdjRealization_boundary_commutes
    z :
    coneAdjRealizationOld S (coneAdjRealizationAttaching S z) =
      coneAdjRealizationCell S (coneAdjRealizationBoundary S z) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem coneAdjRealizationOld_range :
    Set.range (coneAdjRealizationOld S) =
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjBase S) :=
  orderNerveRealizationSubtype_range (ConeAdjBase S)

theorem coneAdjRealizationBoundary_range j
    x :
    (⟨j, x⟩ : Σ k, orderNerveRealization (ConeAdjDisk S k)) ∈
        Set.range (coneAdjRealizationBoundary S) ↔
      x ∈ orderNerveRealizationSupported (ConeAdjDisk S j) (ConeAdjBoundary S j) := by
  change _ ↔ x ∈ (orderNerveRealizationSubcomplex (ConeAdjDisk S j)
    (ConeAdjBoundary S j) : Set (orderNerveRealization (ConeAdjDisk S j)))
  rw [← orderNerveRealizationSubtype_range (ConeAdjBoundary S j)]
  constructor
  · rintro ⟨⟨k, z⟩, h⟩
    have hk : k = j := congrArg Sigma.fst h
    subst k
    exact ⟨z, eq_of_heq (Sigma.mk.inj h).2⟩
  · aesop

theorem coneAdjRealizationCell_boundary_iff
    (z : Σ j, orderNerveRealization (ConeAdjDisk S j)) :
    coneAdjRealizationCell S z ∈ Set.range (coneAdjRealizationOld S) ↔
      z ∈ Set.range (coneAdjRealizationBoundary S) := by
  rcases z with ⟨j, x⟩
  rw [coneAdjRealizationOld_range, coneAdjRealizationBoundary_range]
  exact Set.ext_iff.mp
    (orderNerveRealizationSubtype_preimage_supported (ConeAdjDisk S j) (ConeAdjBase S)) x

theorem coneAdj_disks_inter_subset_base {j k} (hjk : j ≠ k) :
    ConeAdjDisk S j ∩ ConeAdjDisk S k ⊆ ConeAdjBase S := by
  rintro (p | l) ⟨hj, hk⟩
  · exact ⟨p, rfl⟩
  · exact (hjk ((show l = j from hj).symm.trans (show l = k from hk))).elim

theorem coneAdjRealizationCell_inter_base {j k} (hjk : j ≠ k)
    x
    y
    (h : coneAdjRealizationCell S ⟨j, x⟩ = coneAdjRealizationCell S ⟨k, y⟩) :
    coneAdjRealizationCell S ⟨j, x⟩ ∈ Set.range (coneAdjRealizationOld S) := by
  rw [coneAdjRealizationOld_range]
  have hx : coneAdjRealizationCell S ⟨j, x⟩ ∈
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjDisk S j) := by
    change _ ∈ (orderNerveRealizationSubcomplex (ConeAdj S) (ConeAdjDisk S j) :
      Set (orderNerveRealization (ConeAdj S)))
    rw [← orderNerveRealizationSubtype_range (ConeAdjDisk S j)]
    exact ⟨x, rfl⟩
  have hy : coneAdjRealizationCell S ⟨j, x⟩ ∈
      orderNerveRealizationSupported (ConeAdj S) (ConeAdjDisk S k) := by
    change _ ∈ (orderNerveRealizationSubcomplex (ConeAdj S) (ConeAdjDisk S k) :
      Set (orderNerveRealization (ConeAdj S)))
    rw [h, ← orderNerveRealizationSubtype_range (ConeAdjDisk S k)]
    exact ⟨y, rfl⟩
  intro p hp
  by_cases hpj : p ∈ ConeAdjDisk S j
  · apply hy p
    intro hpk
    exact hp (coneAdj_disks_inter_subset_base S hjk ⟨hpj, hpk⟩)
  · exact hx p hpj

theorem coneAdjRealizationCell_injective_off_boundary
    z t
    (hz : z ∉ Set.range (coneAdjRealizationBoundary S))
    (_ht : t ∉ Set.range (coneAdjRealizationBoundary S))
    (he : coneAdjRealizationCell S z = coneAdjRealizationCell S t) : z = t := by
  rcases z with ⟨j, x⟩
  rcases t with ⟨k, y⟩
  by_cases hjk : j = k
  · subst k
    exact congrArg (Sigma.mk j) (orderNerveRealizationMap_injective
      (Subtype.val : ConeAdjDisk S j → ConeAdj S) (fun _ _ h => h)
      Subtype.val_injective he)
  · exact (hz ((coneAdjRealizationCell_boundary_iff S ⟨j, x⟩).mp
      (coneAdjRealizationCell_inter_base S hjk x y he))).elim

/-- Every simplex is entirely old or is contained in one cone lower ideal. -/
theorem coneAdj_simplex_in_piece n
    (s : (nerve (ConeAdj S)).obj (Opposite.op n)) :
    (∀ i, s.obj i ∈ ConeAdjBase S) ∨
      ∃ j, ∀ i, s.obj i ∈ ConeAdjDisk S j := by
  have hlast (i : Fin (n.len + 1)) :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj (Fin.last n.len) with
  | inl p =>
      exact Or.inl (fun i => coneAdjBaseSet_down_closed
        (show s.obj (Fin.last n.len) ∈ ConeAdjBase S by rw [he]; exact ⟨p, rfl⟩)
        (hlast i))
  | inr j => aesop

theorem coneAdjRealization_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (coneAdjRealizationOld S) (coneAdjRealizationCell S)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective (ConeAdj S) x
    rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
    · exact ⟨Sum.inl (orderNerveRealizationSimplex (ConeAdjBase S)
        (orderNerveSimplexSubtype (ConeAdjBase S) s h) z),
        orderNerveRealizationSimplex_subtype (ConeAdjBase S) s h z⟩
    · exact ⟨Sum.inr ⟨j, orderNerveRealizationSimplex (ConeAdjDisk S j)
        (orderNerveSimplexSubtype (ConeAdjDisk S j) s h) z⟩,
        orderNerveRealizationSimplex_subtype (ConeAdjDisk S j) s h z⟩
  · intro T
    constructor
    · intro hT
      exact hT.preimage ((coneAdjRealizationOld S).continuous.sumElim
        (coneAdjRealizationCell S).continuous)
    · intro hT
      apply (orderNerveRealization_isClosed_iff (ConeAdj S) T).mpr
      intro n s
      rcases coneAdj_simplex_in_piece S n s with h | ⟨j, h⟩
      · have hb := hT.preimage (continuous_inl : Continuous
          (Sum.inl : orderNerveRealization (ConeAdjBase S) →
            orderNerveRealization (ConeAdjBase S) ⊕
              (Σ j, orderNerveRealization (ConeAdjDisk S j))))
        have ht := hb.preimage
          (orderNerveRealizationSimplex (ConeAdjBase S)
            (orderNerveSimplexSubtype (ConeAdjBase S) s h)).hom.continuous
        convert ht using 1
        ext z
        exact iff_of_eq (congrArg (fun y => y ∈ T)
          (orderNerveRealizationSimplex_subtype (ConeAdjBase S) s h z).symm)
      · have hc := hT.preimage ((continuous_inr : Continuous
          (Sum.inr : (Σ j, orderNerveRealization (ConeAdjDisk S j)) →
            orderNerveRealization (ConeAdjBase S) ⊕
              (Σ j, orderNerveRealization (ConeAdjDisk S j)))).comp
          (continuous_sigmaMk (σ := fun k => orderNerveRealization (ConeAdjDisk S k)) (i := j)))
        have ht := hc.preimage
          (orderNerveRealizationSimplex (ConeAdjDisk S j)
            (orderNerveSimplexSubtype (ConeAdjDisk S j) s h)).hom.continuous
        convert ht using 1
        ext z
        exact iff_of_eq (congrArg (fun y => y ∈ T)
          (orderNerveRealizationSimplex_subtype (ConeAdjDisk S j) s h z).symm)

/-- The topological attachment is the actual nerve realization, with
the actual old inclusion and the actual cone inclusions. -/
def coneAdjRealizationAttachmentHomeomorph :
    RelativeAttachment.Space (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
      ≃ₜ orderNerveRealization (ConeAdj S) :=
  RelativeAttachment.attachmentQuotientHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjRealizationOld S) (coneAdjRealizationCell S)
    (coneAdjRealization_boundary_commutes S)
    (orderNerveRealizationMap_injective Subtype.val (fun _ _ h => h) Subtype.val_injective)
    (coneAdjRealizationCell_boundary_iff S)
    (coneAdjRealizationCell_injective_off_boundary S)
    (coneAdjRealization_piece_isQuotientMap S)

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_old
    x :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.old (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationOld S x :=
  RelativeAttachment.attachmentQuotientHomeomorph_old _ _ _ _ _ _ _ _ _ x

@[simp] theorem coneAdjRealizationAttachmentHomeomorph_cell
    x :
    coneAdjRealizationAttachmentHomeomorph S
      (RelativeAttachment.cell (coneAdjRealizationAttaching S)
        (coneAdjRealizationBoundary S) x) = coneAdjRealizationCell S x :=
  RelativeAttachment.attachmentQuotientHomeomorph_cell _ _ _ _ _ _ _ _ _ x
end

section
open CategoryTheory Topology
def orderNerveVertexStar (P : Type) [PartialOrder P] (v : P) : Set P :=
  {a | a ≤ v ∨ v ≤ a}

/-- Identity vertex maps induce identity maps of the actual realization. -/
theorem orderNerveRealizationMap_id (P : Type) [PartialOrder P]
    (x : orderNerveRealization P) : orderNerveRealizationMap id monotone_id x = x := by
  change SSet.toTop.map (𝟙 (nerve P)) x = x
  simp_all

/-- Every order isomorphism induces a homeomorphism of the actual realizations. -/
def orderNerveRealizationOrderIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : orderNerveRealization P ≃ₜ orderNerveRealization Q where
  toFun := orderNerveRealizationMap e e.monotone
  invFun := orderNerveRealizationMap e.symm e.symm.monotone
  left_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : (e.symm ∘ e : P → P) = id := by
      funext p
      exact e.symm_apply_apply p
    simp only [he, orderNerveRealizationMap_id]
  right_inv x := by
    rw [orderNerveRealizationMap_comp]
    have he : (e ∘ e.symm : Q → Q) = id := by
      funext q
      exact e.apply_symm_apply q
    simp only [he, orderNerveRealizationMap_id]
  continuous_toFun := (orderNerveRealizationMap e e.monotone).hom.continuous
  continuous_invFun := (orderNerveRealizationMap e.symm e.symm.monotone).hom.continuous

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset covering reflects order among vertices comparable with one fixed vertex. -/
theorem le_of_le_vertexStar (hf : IsPosetCover f) {a b v}
    (ha : a ∈ orderNerveVertexStar P v) (hb : b ∈ orderNerveVertexStar P v)
    (h : f a ≤ f b) : a ≤ b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hf.le_of_le_below ha hb h
  · exact ha.trans hb
  · have hea := le_antisymm (h.trans (hf.mono hb)) (hf.mono ha)
    have heb := le_antisymm (hf.mono hb) ((hf.mono ha).trans h)
    have hia := hf.up_inj ha (le_refl v) hea
    have hib := hf.down_inj hb (le_refl v) heb
    rw [hia, hib]
  · exact hf.le_of_le_above ha hb h

/-- The covering projection restricts to the comparable-vertex star. -/
def vertexStarMap (hf : IsPosetCover f) v :
    orderNerveVertexStar P v → orderNerveVertexStar Q (f v) :=
  fun a => ⟨f a.val, a.property.elim (fun h => Or.inl (hf.mono h))
    (fun h => Or.inr (hf.mono h))⟩

/-- Restricted star projections are bijective, by unique upper and lower interval lifts. -/
theorem vertexStarMap_bijective (hf : IsPosetCover f) v :
    Function.Bijective (hf.vertexStarMap v) := by
  constructor
  · intro a b h
    have he := congrArg Subtype.val h
    ext
    exact le_antisymm (hf.le_of_le_vertexStar a.property b.property he.le)
      (hf.le_of_le_vertexStar b.property a.property he.symm.le)
  · intro q
    rcases q.property with hq | hq
    · obtain ⟨a, ⟨hav, hfa⟩, _⟩ := hf.down v q.val hq
      exact ⟨⟨a, Or.inl hav⟩, Subtype.ext hfa⟩
    · obtain ⟨a, ⟨hva, hfa⟩, _⟩ := hf.up v q.val hq
      exact ⟨⟨a, Or.inr hva⟩, Subtype.ext hfa⟩

/-- The actual comparable-vertex stars of a poset cover are order isomorphic. -/
def vertexStarOrderIso (hf : IsPosetCover f) v :
    orderNerveVertexStar P v ≃o orderNerveVertexStar Q (f v) where
  toEquiv := Equiv.ofBijective (hf.vertexStarMap v) (hf.vertexStarMap_bijective v)
  map_rel_iff' := by
    intro a b
    exact ⟨fun h => hf.le_of_le_vertexStar a.property b.property h, fun h => hf.mono h⟩

/-- The closed vertex stars have genuinely homeomorphic actual realizations. -/
def vertexStarRealizationHomeomorph (hf : IsPosetCover f) v :
    orderNerveRealization (orderNerveVertexStar P v) ≃ₜ
      orderNerveRealization (orderNerveVertexStar Q (f v)) :=
  orderNerveRealizationOrderIso (hf.vertexStarOrderIso v)

end IsPosetCover
end

section
open CategoryTheory Simplicial
def orderNerveRealizationOpenStar (P : Type) [PartialOrder P] (v : P) :
    Set (orderNerveRealization P) := {x | 0 < orderNerveRealizationCoordinates P x v}

/-- Coordinate positivity defines an open subset of the actual realization. -/
theorem orderNerveRealizationOpenStar_isOpen (P : Type) [PartialOrder P] v :
    IsOpen (orderNerveRealizationOpenStar P v) := by
  exact isOpen_Ioi.preimage ((continuous_apply v).comp
    (orderNerveRealizationCoordinates P).continuous)

/-- On simplex interiors, open-star membership is exactly vertex membership. -/
theorem orderNerveRealizationSimplex_mem_openStar_iff {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (z : SimplexCategory.toTop.obj n) (hz : ∀ i, 0 < z.down.weights i) (v : P) :
    orderNerveRealizationSimplex P s z ∈ orderNerveRealizationOpenStar P v ↔
      v ∈ Set.range s.obj := by
  have he := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun p => if p = v then 1 else 0) s)
  change orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) v =
    orderNerveAffineSimplex (fun p => if p = v then 1 else 0) s z at he
  change 0 < orderNerveRealizationCoordinates P (orderNerveRealizationSimplex P s z) v ↔ _
  rw [he]
  exact orderNerveAffineSimplex_indicator_pos_iff s z hz v

/-- Actual open vertex stars cover the whole realization. -/
theorem orderNerveRealizationOpenStar_cover (P : Type) [PartialOrder P]
    x : ∃ v, x ∈ orderNerveRealizationOpenStar P v := by
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  refine ⟨s.val.obj 0, ?_⟩
  rw [← he]
  exact (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz _).mpr ⟨0, rfl⟩

/-- Every point of an open star lies in the genuine comparable-vertex CW carrier. -/
theorem orderNerveRealizationOpenStar_subset_subcomplex {P : Type} [PartialOrder P]
    v : orderNerveRealizationOpenStar P v ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  intro x hx
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  rw [← he] at hx ⊢
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hx
  apply orderNerveRealizationSimplex_supported (orderNerveVertexStar P v) s.val _ ⟨z, rfl⟩
  intro j
  rcases le_total j i with h | h
  · exact Or.inl (hi ▸ leOfHom (s.val.map (homOfLE h)))
  · exact Or.inr (hi ▸ leOfHom (s.val.map (homOfLE h)))

/-- Open stars over distinct lifts of one vertex are disjoint. -/
theorem IsPosetCover.realizationOpenStar_disjoint {P Q : Type}
    [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)
    {a b : P} (hab : a ≠ b) (he : f a = f b) :
    Disjoint (orderNerveRealizationOpenStar P a) (orderNerveRealizationOpenStar P b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx] at hxa hxb
  obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz a).mp hxa
  obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz b).mp hxb
  have hij : f (s.val.obj i) = f (s.val.obj j) := by rw [hi, hj, he]
  rcases le_total i j with h | h
  · have hs := hf.up_inj (le_refl (s.val.obj i))
      (leOfHom (s.val.map (homOfLE h))) hij
    exact hab (hi.symm.trans (hs.trans hj))
  · have hs := hf.up_inj (le_refl (s.val.obj j))
      (leOfHom (s.val.map (homOfLE h))) hij.symm
    exact hab (hi.symm.trans (hs.symm.trans hj))

/-- The preimage of an open star is exactly the union of stars at its lifted vertices. -/
theorem orderNerveRealizationMap_mem_openStar_iff {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf
    x q :
    orderNerveRealizationMap f hf x ∈ orderNerveRealizationOpenStar Q q ↔
      ∃ p, f p = q ∧ x ∈ orderNerveRealizationOpenStar P p := by
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  rw [← hx]
  have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s.val)
  erw [hn, orderNerveRealizationSimplex_mem_openStar_iff _ z hz]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨s.val.obj i, hi, ?_⟩
    exact (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz _).mpr ⟨i, rfl⟩
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨i, hi⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz p).mp hxp
    exact ⟨i, (congrArg f hi).trans hp⟩

variable {P : Type} [PartialOrder P]
def orderReach (a : P) : Set P :=
  {b | ∃ p, IsPath (orderCx P).src (orderCx P).tgt p a b}

theorem orderReach_le_iff (a : P) {b c : P} (h : b ≤ c) :
    b ∈ orderReach a ↔ c ∈ orderReach a := by
  let e : (orderCx P).E := ⟨(b, c), h⟩
  constructor
  · rintro ⟨p, hp⟩
    have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, true)] b c := ⟨rfl, rfl⟩
    exact ⟨p ++ [(e, true)], hp.append hs⟩
  · rintro ⟨p, hp⟩
    have hs : IsPath (orderCx P).src (orderCx P).tgt [(e, false)] c b := ⟨rfl, rfl⟩
    exact ⟨p ++ [(e, false)], hp.append hs⟩

theorem orderNerveRealizationSubcomplex_isClosed A :
    IsClosed (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) := by
  rw [← orderNerveRealizationSubtype_range A]
  exact (orderNerveRealizationSubtype_isClosedEmbedding A).isClosed_range

theorem orderReach_realization_compl (a : P) :
    (orderNerveRealizationSubcomplex P (orderReach a) : Set (orderNerveRealization P))ᶜ =
      orderNerveRealizationSubcomplex P (orderReach a)ᶜ := by
  let A := orderReach a
  have hcover : ∀ x,
      x ∈ orderNerveRealizationSubcomplex P A ∨
        x ∈ orderNerveRealizationSubcomplex P Aᶜ := by
    intro x
    obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
    have hm := fun i =>
      orderReach_le_iff a (leOfHom (s.map (homOfLE (Fin.zero_le i))))
    by_cases h : s.obj 0 ∈ A
    · exact Or.inl (orderNerveRealizationSimplex_supported A s
        (fun i => (hm i).mp h) ⟨z, rfl⟩)
    · exact Or.inr (orderNerveRealizationSimplex_supported Aᶜ s
        (fun i hi => h ((hm i).mpr hi)) ⟨z, rfl⟩)
  have hdisjoint : ∀ x,
      x ∈ orderNerveRealizationSubcomplex P A →
      x ∈ orderNerveRealizationSubcomplex P Aᶜ → False := by
    intro x hx hy
    obtain ⟨v, hv⟩ := orderNerveRealizationOpenStar_cover P x
    have hzero : orderNerveRealizationCoordinates P x v = 0 := by
      by_cases h : v ∈ A
      · tauto
      · exact hx v h
    change 0 < orderNerveRealizationCoordinates P x v at hv
    rw [hzero] at hv
    exact lt_irrefl _ hv
  ext x
  constructor
  · intro hx
    exact (hcover x).resolve_left hx
  · tauto

theorem orderCx_isConnected_of_realization [PreconnectedSpace (orderNerveRealization P)] :
    IsConnected (orderCx P) := by
  intro a b
  change P at a b
  let A := orderNerveRealizationSubcomplex P (orderReach a)
  have ha :=
    (orderNerveRealizationVertex_mem_subcomplex (orderReach a) a).mpr ⟨[], rfl⟩
  have hopen : IsOpen (A : Set (orderNerveRealization P)) := by
    apply isClosed_compl_iff.mp
    rw [orderReach_realization_compl]
    exact orderNerveRealizationSubcomplex_isClosed _
  have hall :=
    (show IsClopen (A : Set (orderNerveRealization P)) from
      ⟨orderNerveRealizationSubcomplex_isClosed _, hopen⟩).eq_univ ⟨_, ha⟩
  have hb : orderNerveRealizationVertex b ∈ (A : Set (orderNerveRealization P)) := by simp_all
  exact (orderNerveRealizationVertex_mem_subcomplex (orderReach a) b).mp hb
end

section
open CategoryTheory Simplicial
open scoped unitInterval
theorem orderNerveRealization_continuous_prod_iff (P : Type) [PartialOrder P]
    {T X : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace X]
    (f : T × orderNerveRealization P → X) :
    Continuous f ↔ ∀ (n : SimplexCategory) (s : (nerve P).obj (Opposite.op n)),
      Continuous (fun p : T × SimplexCategory.toTop.obj n =>
        f (p.1, orderNerveRealizationSimplex P s p.2)) := by
  constructor
  · fun_prop
  · intro h
    have ht : ∀ x, Continuous (fun t : T => f (t, x)) := by
      intro x
      obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
      exact (h n s).comp (continuous_id.prodMk continuous_const)
    let g : orderNerveRealization P → C(T, X) := fun x => ⟨_, ht x⟩
    have hg : Continuous g := by
      apply (orderNerveRealization_continuous_iff P g).mpr
      intro n s
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (h n s).comp continuous_swap
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨g, hg⟩).comp continuous_swap

/-- Adjoining a vertex comparable with every vertex of a simplex gives a larger
simplex, together with a simplex operator containing the original one. -/
theorem orderNerveSimplex_extend_vertex {P : Type} [PartialOrder P]
    {n} s v
    (hv : ∀ i, s.obj i ≤ v ∨ v ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (j : Fin (m.len + 1)),
      (nerve P).map a.op u = s ∧ u.obj j = v := by
  let A := insert v (Set.range s.obj)
  have hA : IsChain (· ≤ ·) A := by
    intro x hx y hy _
    rcases hx with rfl | ⟨i, rfl⟩
    · grind
    · rcases hy with rfl | ⟨j, rfl⟩
      · exact hv i
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (s.map (homOfLE h)))
        · exact Or.inr (leOfHom (s.map (homOfLE h)))
  letI : Fintype A := (Set.finite_range s.obj |>.insert v).fintype
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hA.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  let av : A := ⟨v, Set.mem_insert v _⟩
  letI : Nonempty A := ⟨av⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e := (Fintype.orderIsoFinOfCardEq A hk).symm
  let u :=
    (show Monotone (fun i => (e.symm i).val) from
      fun _ _ h => e.symm.monotone h).functor
  let a := SimplexCategory.mkHom
    ⟨fun i => e ⟨s.obj i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (s.map (homOfLE h)))⟩
  refine ⟨⦋k⦌, u, a, e av, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext (fun i =>
      congrArg Subtype.val (e.symm_apply_apply
        ⟨s.obj i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩))
  · aesop

/-- Straight-line interpolation inside a topological simplex. -/
def topologicalSimplexBlend {n}
    (t : I) (z w : SimplexCategory.toTop.obj n) : SimplexCategory.toTop.obj n :=
  ULift.up ((TopologicalSingular.simplexCoordinates n.len).symm
    ⟨(1 - (t : ℝ)) • (TopologicalSingular.simplexCoordinates n.len z.down).val +
      (t : ℝ) • (TopologicalSingular.simplexCoordinates n.len w.down).val,
      convex_stdSimplex ℝ _ (TopologicalSingular.simplexCoordinates n.len z.down).property
        (TopologicalSingular.simplexCoordinates n.len w.down).property
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩)

theorem topologicalSimplexBlend_continuous {n} :
    Continuous (fun p : I × (SimplexCategory.toTop.obj n × SimplexCategory.toTop.obj n) =>
      topologicalSimplexBlend p.1 p.2.1 p.2.2) := by
  unfold topologicalSimplexBlend
  fun_prop

theorem orderNerveAffineSimplex_blend {P : Type} [PartialOrder P] (v : P → ℝ)
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : I) (z w : SimplexCategory.toTop.obj n) :
    orderNerveAffineSimplex v s (topologicalSimplexBlend t z w) =
      (1 - (t : ℝ)) * orderNerveAffineSimplex v s z +
        (t : ℝ) * orderNerveAffineSimplex v s w := by
  simp [orderNerveAffineSimplex, ContinuousMap.coe_mk, topologicalSimplexBlend,
    TopologicalSingular.simplexCoordinates_symm_weights_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]; rfl

/-- The affine interpolation formula in global coordinates. -/
theorem orderNerveRealizationCoordinates_blend {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (t : I) (z w : SimplexCategory.toTop.obj n) (p : P) :
    orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s (topologicalSimplexBlend t z w)) p =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s z) p +
      (t : ℝ) * orderNerveRealizationCoordinates P
        (orderNerveRealizationSimplex P s w) p := by
  have h (z : SimplexCategory.toTop.obj n) := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex (fun q => if q = p then 1 else 0) s)
  change ∀ z, orderNerveAffineRealization (fun q => if q = p then 1 else 0)
    (orderNerveRealizationSimplex P s z) =
    orderNerveAffineSimplex (fun q => if q = p then 1 else 0) s z at h
  change orderNerveAffineRealization _ (orderNerveRealizationSimplex P s _) =
    (1 - (t : ℝ)) * orderNerveAffineRealization _ (orderNerveRealizationSimplex P s z) +
    (t : ℝ) * orderNerveAffineRealization _ (orderNerveRealizationSimplex P s w)
  rw [h, h, h, orderNerveAffineSimplex_blend]

/-- A vertex comparable with the whole poset can be joined affinely to every
realization point, with a uniquely prescribed global coordinate vector. -/
theorem orderNerveRealization_cone_exists {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) (x : orderNerveRealization P) :
    ∃ y, ∀ p,
      orderNerveRealizationCoordinates P y p =
        (1 - (t : ℝ)) * orderNerveRealizationCoordinates P x p +
        (t : ℝ) * (if v = p then 1 else 0) := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v (fun i => hv (s.obj i))
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator P a u)
  change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a z) =
    orderNerveRealizationSimplex P ((nerve P).map a.op u) z at hz
  rw [hs] at hz
  refine ⟨orderNerveRealizationSimplex P u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) w), fun p => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, hz, hw,
    orderNerveRealizationCoordinates_vertex]

/-- The affine cone towards a universally comparable vertex. -/
def orderNerveRealizationCone {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (t : I) (x : orderNerveRealization P) :
    orderNerveRealization P := (orderNerveRealization_cone_exists v hv t x).choose

theorem orderNerveRealizationCone_coordinates {P : Type} [PartialOrder P]
    v hv t x p :
    orderNerveRealizationCoordinates P (orderNerveRealizationCone v hv t x) p =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates P x p +
      (t : ℝ) * (if v = p then 1 else 0) :=
  (orderNerveRealization_cone_exists v hv t x).choose_spec p

/-- The affine cone is jointly continuous in the weak CW topology, without any
local finiteness hypothesis on the poset. -/
theorem orderNerveRealizationCone_continuous {P : Type} [PartialOrder P]
    v (hv : ∀ p, p ≤ v ∨ v ≤ p) :
    Continuous (fun tx : I × orderNerveRealization P =>
      orderNerveRealizationCone v hv tx.1 tx.2) := by
  apply (orderNerveRealization_continuous_prod_iff P _).mpr
  intro n s
  obtain ⟨m, u, a, j, hs, hj⟩ := orderNerveSimplex_extend_vertex s v (fun i => hv (s.obj i))
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex u j
  rw [hj] at hw
  have hz (z : SimplexCategory.toTop.obj n) := congrArg (fun k => k z)
    (orderNerveRealizationSimplex_operator P a u)
  have he : (fun tx : I × SimplexCategory.toTop.obj n =>
      orderNerveRealizationCone v hv tx.1 (orderNerveRealizationSimplex P s tx.2)) =
      (fun tx => orderNerveRealizationSimplex P u
        (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2) w)) := by
    funext tx
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_blend, hw,
      orderNerveRealizationCoordinates_vertex]
    have hz' := hz tx.2
    change orderNerveRealizationSimplex P u (SimplexCategory.toTop.map a tx.2) =
      orderNerveRealizationSimplex P ((nerve P).map a.op u) tx.2 at hz'
    rw [hs] at hz'
    rw [hz']
  rw [he]
  exact (orderNerveRealizationSimplex P u).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp
      (continuous_fst.prodMk (((SimplexCategory.toTop.map a).hom.continuous.comp
        continuous_snd).prodMk continuous_const)))

@[simp] theorem orderNerveRealizationCone_zero {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (x : orderNerveRealization P) :
    orderNerveRealizationCone v hv 0 x = x := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRealizationCone_one {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) (x : orderNerveRealization P) :
    orderNerveRealizationCone v hv 1 x = orderNerveRealizationVertex v := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  simp [orderNerveRealizationCone_coordinates, orderNerveRealizationCoordinates_vertex]

/-- A poset with a universally comparable vertex has contractible realization. -/
theorem orderNerveRealization_contractible_of_comparable {P : Type} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p) : ContractibleSpace (orderNerveRealization P) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨orderNerveRealizationVertex v, ⟨?_⟩⟩
  exact
    { toFun := fun tx => orderNerveRealizationCone v hv tx.1 tx.2
      continuous_toFun := orderNerveRealizationCone_continuous v hv
      map_zero_left := fun x => orderNerveRealizationCone_zero v hv x
      map_one_left := fun x => orderNerveRealizationCone_one v hv x }
end

section
open CategoryTheory Simplicial
variable {P : Type} [PartialOrder P]
theorem orderNerveSimplex_common {n k}
    s t
    (hc : ∀ i j, s.obj i ≤ t.obj j ∨ t.obj j ≤ s.obj i) :
    ∃ (m : SimplexCategory) (u : (nerve P).obj (Opposite.op m))
      (a : n ⟶ m) (b : k ⟶ m),
      (nerve P).map a.op u = s ∧ (nerve P).map b.op u = t := by
  let A := Set.range s.obj ∪ Set.range t.obj
  have hA : IsChain (· ≤ ·) A := by
    intro x hx y hy _
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (s.map (homOfLE h)))
        · exact Or.inr (leOfHom (s.map (homOfLE h)))
      · exact hc i j
    · rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · grind
      · rcases le_total i j with h | h
        · exact Or.inl (leOfHom (t.map (homOfLE h)))
        · exact Or.inr (leOfHom (t.map (homOfLE h)))
  letI : Fintype A := ((Set.finite_range s.obj).union (Set.finite_range t.obj)).fintype
  letI : LinearOrder A :=
    { Subtype.partialOrder _ with
      le_total := fun x y => hA.total x.property y.property
      toDecidableLE := Subtype.decidableLE
      toDecidableLT := Subtype.decidableLT
      toDecidableEq := Subtype.instDecidableEq }
  letI : Nonempty A := ⟨⟨s.obj 0, Or.inl ⟨0, rfl⟩⟩⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := A)))
  let e := (Fintype.orderIsoFinOfCardEq A hr).symm
  let u :=
    (show Monotone (fun i => (e.symm i).val) from
      fun _ _ h => e.symm.monotone h).functor
  let a := SimplexCategory.mkHom
    ⟨fun i => e ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (s.map (homOfLE h)))⟩
  let b := SimplexCategory.mkHom
    ⟨fun i => e ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩,
      fun _ _ h => e.monotone (leOfHom (t.map (homOfLE h)))⟩
  refine ⟨⦋r⦌, u, a, b, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext (fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨s.obj i, Or.inl ⟨i, rfl⟩⟩))
  · exact CategoryTheory.Functor.ext (fun i =>
      congrArg Subtype.val (e.symm_apply_apply ⟨t.obj i, Or.inr ⟨i, rfl⟩⟩))
end

section
open CategoryTheory
open scoped unitInterval
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
variable (f : P → Q) (hf : Monotone f) (g : P → Q) (hg : Monotone g)
variable (hc : ∀ p q, p ≤ q ∨ q ≤ p → f p ≤ g q ∨ g q ≤ f p)
include hc

/-- Cross-comparability gives a common target simplex for both actual maps
on each source simplex. This is stronger than pointwise comparison. -/
theorem orderNerveSimplex_common_maps {n}
    s :
    ∃ (m : SimplexCategory) (u : (nerve Q).obj (Opposite.op m))
      (a b : n ⟶ m),
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map a z) =
        orderNerveRealizationMap f hf (orderNerveRealizationSimplex P s z)) ∧
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map b z) =
        orderNerveRealizationMap g hg (orderNerveRealizationSimplex P s z)) := by
  have hcross : ∀ i j, f (s.obj i) ≤ g (s.obj j) ∨ g (s.obj j) ≤ f (s.obj i) := by
    intro i j
    apply hc
    rcases le_total i j with h | h
    · exact Or.inl (leOfHom (s.map (homOfLE h)))
    · exact Or.inr (leOfHom (s.map (homOfLE h)))
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common
    ((nerveMap hf.functor).app _ s) ((nerveMap hg.functor).app _ s) hcross
  refine ⟨m, u, a, b, ?_, ?_⟩
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q a u)
    rw [ha] at h
    have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)
    exact h.trans hn.symm
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q b u)
    rw [hb] at h
    have hn := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural g hg s)
    exact h.trans hn.symm

theorem orderNerveRealization_blend_exists (t : I) (x : orderNerveRealization P) :
    ∃ y, ∀ q,
      orderNerveRealizationCoordinates Q y q =
        (1 - (t : ℝ)) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
        (t : ℝ) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
  refine ⟨orderNerveRealizationSimplex Q u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) (SimplexCategory.toTop.map b z)),
    fun q => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, ha, hb]

/-- The unique affine interpolation, defined in global barycentric coordinates. -/
def orderNerveRealizationBlend (t : I) (x : orderNerveRealization P) :
    orderNerveRealization Q := (orderNerveRealization_blend_exists f hf g hg hc t x).choose

theorem orderNerveRealizationBlend_coordinates t x q :
    orderNerveRealizationCoordinates Q (orderNerveRealizationBlend f hf g hg hc t x) q =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
      (t : ℝ) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q :=
  (orderNerveRealization_blend_exists f hf g hg hc t x).choose_spec q

/-- Joint continuity holds in the actual weak CW topology, including infinite posets. -/
theorem orderNerveRealizationBlend_continuous :
    Continuous (fun tx : I × orderNerveRealization P =>
      orderNerveRealizationBlend f hf g hg hc tx.1 tx.2) := by
  apply (orderNerveRealization_continuous_prod_iff P _).mpr
  intro n s
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
  have he : (fun tx : I × SimplexCategory.toTop.obj n =>
      orderNerveRealizationBlend f hf g hg hc tx.1 (orderNerveRealizationSimplex P s tx.2)) =
      (fun tx => orderNerveRealizationSimplex Q u
        (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2)
          (SimplexCategory.toTop.map b tx.2))) := by
    funext tx
    apply orderNerveRealizationCoordinates_injective Q
    funext q
    rw [orderNerveRealizationBlend_coordinates, orderNerveRealizationCoordinates_blend, ha, hb]
  rw [he]
  exact (orderNerveRealizationSimplex Q u).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp
      (continuous_fst.prodMk
        (((SimplexCategory.toTop.map a).hom.continuous.comp continuous_snd).prodMk
          ((SimplexCategory.toTop.map b).hom.continuous.comp continuous_snd))))

@[simp] theorem orderNerveRealizationBlend_zero x :
    orderNerveRealizationBlend f hf g hg hc 0 x = orderNerveRealizationMap f hf x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

@[simp] theorem orderNerveRealizationBlend_one x :
    orderNerveRealizationBlend f hf g hg hc 1 x = orderNerveRealizationMap g hg x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

/-- A concrete topological homotopy between maps with cross-comparable images. -/
def orderNerveRealizationContiguousHomotopy :
    ContinuousMap.Homotopy
      (⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ :
        C(orderNerveRealization P, orderNerveRealization Q))
      ⟨orderNerveRealizationMap g hg, (orderNerveRealizationMap g hg).hom.continuous⟩ where
  toFun tx := orderNerveRealizationBlend f hf g hg hc tx.1 tx.2
  continuous_toFun := orderNerveRealizationBlend_continuous f hf g hg hc
  map_zero_left := orderNerveRealizationBlend_zero f hf g hg hc
  map_one_left := orderNerveRealizationBlend_one f hf g hg hc
end

section
def orderNerveNestedCarrierHomeomorph {X : Type} [TopologicalSpace X]
    (S C : Set X) (h : S ⊆ C) : S ≃ₜ {x : C // x.val ∈ S} where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- The actual supported closed-star carriers are homeomorphic under a poset cover. -/
def vertexStarCarrierHomeomorph (hf : IsPosetCover f) v :
    (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P)) ≃ₜ
    (orderNerveRealizationSubcomplex Q (orderNerveVertexStar Q (f v)) :
      Set (orderNerveRealization Q)) :=
  (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm.trans
    ((hf.vertexStarRealizationHomeomorph v).trans
      (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar Q (f v))))

/-- The closed-star carrier homeomorphism agrees with the actual realized projection. -/
theorem vertexStarCarrierHomeomorph_coe (hf : IsPosetCover f) v
    x :
    (hf.vertexStarCarrierHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    (orderNerveVertexStar P v)).surjective x
  change (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar Q (f v))
    (hf.vertexStarRealizationHomeomorph v
      ((orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm
        (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v) y)))).val = _
  rw [Homeomorph.symm_apply_apply, orderNerveRealizationSubtypeHomeomorph_coe,
    orderNerveRealizationSubtypeHomeomorph_coe]
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

/-- On a lifted closed star, the center coordinate is preserved by the projection. -/
theorem vertexStarCarrier_coordinate (hf : IsPosetCover f) v
    (x : (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P))) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf.mono x.val) (f v) =
      orderNerveRealizationCoordinates P x.val v := by
  obtain ⟨y, rfl⟩ := (orderNerveRealizationSubtypeHomeomorph
    (orderNerveVertexStar P v)).surjective x
  rw [orderNerveRealizationSubtypeHomeomorph_coe]
  change orderNerveAffineRealization (fun q => if q = f v then 1 else 0)
    (orderNerveRealizationMap f hf.mono
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h) y)) =
    orderNerveAffineRealization (fun p => if p = v then 1 else 0)
      (orderNerveRealizationMap Subtype.val (fun _ _ h => h) y)
  rw [orderNerveAffineRealization_natural, orderNerveAffineRealization_natural,
    orderNerveAffineRealization_natural]
  have hv : (((fun q => if q = f v then (1 : ℝ) else 0) ∘ f) ∘
      (Subtype.val : orderNerveVertexStar P v → P)) =
      ((fun p => if p = v then (1 : ℝ) else 0) ∘ Subtype.val) := by
    funext p
    have he : f p.val = f v ↔ p.val = v := by
      constructor
      · intro h
        rcases p.property with hp | hp
        · exact hf.down_inj hp (le_refl v) h
        · exact hf.up_inj hp (le_refl v) h
      · simp_all
    simp [Function.comp_apply, he]
  rw [hv]

/-- Each lifted open star is genuinely homeomorphic to its target open star. -/
def vertexOpenStarHomeomorph (hf : IsPosetCover f) v :
    orderNerveRealizationOpenStar P v ≃ₜ orderNerveRealizationOpenStar Q (f v) :=
  (orderNerveNestedCarrierHomeomorph _ _
    (orderNerveRealizationOpenStar_subset_subcomplex v)).trans
    (((hf.vertexStarCarrierHomeomorph v).subtype (p := fun x =>
      x.val ∈ orderNerveRealizationOpenStar P v) (q := fun x =>
      x.val ∈ orderNerveRealizationOpenStar Q (f v)) (by
        intro x
        change (0 < orderNerveRealizationCoordinates P x.val v) ↔
          (0 < orderNerveRealizationCoordinates Q
            (hf.vertexStarCarrierHomeomorph v x).val (f v))
        rw [hf.vertexStarCarrierHomeomorph_coe, hf.vertexStarCarrier_coordinate])).trans
      (orderNerveNestedCarrierHomeomorph _ _
        (orderNerveRealizationOpenStar_subset_subcomplex (f v))).symm)

/-- The open-sheet homeomorphism is the actual realized projection. -/
theorem vertexOpenStarHomeomorph_coe (hf : IsPosetCover f) v
    x :
    (hf.vertexOpenStarHomeomorph v x).val = orderNerveRealizationMap f hf.mono x.val :=
  hf.vertexStarCarrierHomeomorph_coe v
    ⟨x.val, orderNerveRealizationOpenStar_subset_subcomplex v x.property⟩

end IsPosetCover
end

section
theorem open_iff_of_sheet {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] (f : C(E, X))
    {U : Set E} {V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (he : ∀ z, (e z).val = f z.val)
    {W : Set X} (hW : W ⊆ V) :
    IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U) := by
  constructor
  · intro h
    exact (h.preimage f.continuous).inter hU
  · intro h
    have hp : IsOpen (e ⁻¹' ((Subtype.val : V → X) ⁻¹' W)) := by
      have hh := h.preimage (continuous_subtype_val : Continuous (Subtype.val : U → E))
      convert hh using 1
      ext z
      change (e z).val ∈ W ↔ f z.val ∈ W ∧ z.val ∈ U
      rw [he z]
      simp
    have hv := e.isOpen_preimage.mp hp
    have hi := hV.isOpenMap_subtype_val _ hv
    have hr : (Subtype.val : V → X) '' (Subtype.val ⁻¹' W) = W := by simp_all
    rwa [hr] at hi

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A sheet over a chosen lifted vertex, with its target identified with the chosen base star. -/
def realizationSheetHomeomorph (hf : IsPosetCover f) q
    (v : {p : P // f p = q}) :
    orderNerveRealizationOpenStar P v.val ≃ₜ orderNerveRealizationOpenStar Q q :=
  (hf.vertexOpenStarHomeomorph v.val).trans
    (Homeomorph.setCongr (congrArg (orderNerveRealizationOpenStar Q) v.property))

theorem realizationSheetHomeomorph_coe (hf : IsPosetCover f) q
    v z :
    (hf.realizationSheetHomeomorph q v z).val = orderNerveRealizationMap f hf.mono z.val :=
  hf.vertexOpenStarHomeomorph_coe v.val z

set_option maxHeartbeats 600000 in
/-- Every actual open vertex star is an evenly covered neighborhood. -/
theorem realizationMap_evenlyCovered (hf : IsPosetCover f) (q : Q)
    (x : orderNerveRealization Q) (hx : x ∈ orderNerveRealizationOpenStar Q q) :
    IsEvenlyCovered (orderNerveRealizationMap f hf.mono) x
      (orderNerveRealizationMap f hf.mono ⁻¹' {x}) := by
  let I := {p : P // f p = q}
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨v, hv⟩ := hf.surj q
  letI : Nonempty I := ⟨⟨v, hv⟩⟩
  letI : Nonempty (orderNerveRealization P) := ⟨orderNerveRealizationVertex v⟩
  let F : C(orderNerveRealization P, orderNerveRealization Q) :=
    ⟨orderNerveRealizationMap f hf.mono, (orderNerveRealizationMap f hf.mono).hom.continuous⟩
  let U : I → Set (orderNerveRealization P) := fun i => orderNerveRealizationOpenStar P i.val
  let V := orderNerveRealizationOpenStar Q q
  let e := hf.realizationSheetHomeomorph q
  have he : ∀ (i : I) (z : U i), (e i z).val = F z.val :=
    hf.realizationSheetHomeomorph_coe q
  let t := IsOpen.trivializationDiscrete (f := F) U V
    (orderNerveRealizationOpenStar_isOpen Q q)
    (fun i {_} hW => open_iff_of_sheet F (orderNerveRealizationOpenStar_isOpen P i.val)
      (orderNerveRealizationOpenStar_isOpen Q q) (e i) (he i) hW)
    (by
      intro i a ha b hb hab
      have hh :=
        Subtype.ext ((he i ⟨a, ha⟩).trans (hab.trans (he i ⟨b, hb⟩).symm))
      exact congrArg Subtype.val ((e i).injective hh))
    (by
      intro i y hy
      refine ⟨((e i).symm ⟨y, hy⟩).val, ((e i).symm ⟨y, hy⟩).property, ?_⟩
      rw [← he i, (e i).apply_symm_apply])
    (by
      intro i j hij
      exact hf.realizationOpenStar_disjoint (fun h => hij (Subtype.ext h))
        (i.property.trans j.property.symm))
    (by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := (orderNerveRealizationMap_mem_openStar_iff f hf.mono y q).mp hy
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hyp⟩)
  exact (IsEvenlyCovered.of_trivialization (t := t) hx).to_isEvenlyCovered_preimage

/-- The realization of every poset covering is a genuine Mathlib covering map. -/
theorem realizationMap_isCoveringMap (hf : IsPosetCover f) :
    IsCoveringMap (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨q, hq⟩ := orderNerveRealizationOpenStar_cover Q x
  exact hf.realizationMap_evenlyCovered q x hq

end IsPosetCover
end

section
open CategoryTheory
namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A genuine poset covering preserves the simplicial dimension bound upstairs. -/
theorem realization_hasDimensionLE (hf : IsPosetCover f) d
    [(nerve Q).HasDimensionLE d] : (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  let t := (nerveMap hf.mono.functor).app _ s
  have ht : t ∈ (nerve Q).nonDegenerate n := by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t).mpr
    exact hf.strictMono.comp
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs)
  have hdim := (nerve Q).dim_le_of_nonDegenerate ⟨t, ht⟩ d
  omega

end IsPosetCover
end

section
namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- The realized projection is injective on each of its open-star sheets. -/
theorem realizationMap_injOn_openStar (hf : IsPosetCover f) v :
    (orderNerveRealizationOpenStar P v).InjOn (orderNerveRealizationMap f hf.mono) := by
  intro x hx y hy hxy
  have hh : hf.vertexOpenStarHomeomorph v ⟨x, hx⟩ =
      hf.vertexOpenStarHomeomorph v ⟨y, hy⟩ := by
    ext
    simpa only [hf.vertexOpenStarHomeomorph_coe] using hxy
  simp_all

/-- An order deck transformation realizes to a genuine topological deck transformation. -/
theorem realization_deck_commutes (hf : IsPosetCover f) e
    (he : ∀ p, f (e p) = f p) x :
    orderNerveRealizationMap f hf.mono (orderNerveRealizationOrderIso e x) =
      orderNerveRealizationMap f hf.mono x := by
  change orderNerveRealizationMap f hf.mono
    (orderNerveRealizationMap e e.monotone x) = _
  rw [orderNerveRealizationMap_comp]
  have h : (f ∘ e : P → Q) = f := funext he
  simp [h]

/-- Transitivity of order deck transformations on vertex fibers implies regularity
of the actual covering, on all points of all topological fibers. -/
theorem realizationMap_regular (hf : IsPosetCover f)
    (hdeck : ∀ v w : P, f v = f w →
      ∃ e : P ≃o P, (∀ p, f (e p) = f p) ∧ e v = w) :
    Whitehead.Regular
      ⟨orderNerveRealizationMap f hf.mono,
        (orderNerveRealizationMap f hf.mono).hom.continuous⟩ := by
  intro x y hxy
  obtain ⟨v, hxv⟩ := orderNerveRealizationOpenStar_cover P x
  have hx :=
    (orderNerveRealizationMap_mem_openStar_iff f hf.mono x (f v)).mpr ⟨v, rfl, hxv⟩
  have hy := hxy ▸ hx
  obtain ⟨w, hw, hyw⟩ :=
    (orderNerveRealizationMap_mem_openStar_iff f hf.mono y (f v)).mp hy
  obtain ⟨e, he, hev⟩ := hdeck v w hw.symm
  refine ⟨orderNerveRealizationOrderIso e, hf.realization_deck_commutes e he, ?_⟩
  have hxe : orderNerveRealizationOrderIso e x ∈ orderNerveRealizationOpenStar P w := by
    rw [← hev]
    change 0 < orderNerveRealizationCoordinates P
      (orderNerveRealizationMap e e.monotone x) (e v)
    rw [orderNerveRealizationCoordinates_map_injective e e.monotone e.injective]
    exact hxv
  exact hf.realizationMap_injOn_openStar w hxe hyw
    ((hf.realization_deck_commutes e he x).trans hxy)

end IsPosetCover
end

section
open CategoryTheory
theorem orderNerveRealization_closedStar_contractible {P : Type} [PartialOrder P] (v : P) :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
      Set (orderNerveRealization P)) := by
  let a : orderNerveVertexStar P v := ⟨v, Or.inl le_rfl⟩
  letI := orderNerveRealization_contractible_of_comparable a (fun p => p.property)
  exact (orderNerveRealizationSubtypeHomeomorph (orderNerveVertexStar P v)).symm.contractibleSpace

open Simplicial
theorem paths_homotopic_of_range_subset {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : IsSimplyConnected A) {a b : X} (p q : Path a b)
    (hp : Set.range p ⊆ A) (hq : Set.range q ⊆ A) : p.Homotopic q := by
  letI : SimplyConnectedSpace A := hA
  have ha := hp p.source_mem_range
  have hb := hp p.target_mem_range
  let p' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- Two vertices of a canonical simplex can be joined inside that simplex. -/
theorem orderNerveRealizationSimplex_exists_path {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n))
    (i j : Fin (n.len + 1)) :
    ∃ p : Path (orderNerveRealizationVertex (s.obj i))
        (orderNerveRealizationVertex (s.obj j)),
      Set.range p ⊆ Set.range (orderNerveRealizationSimplex P s) := by
  obtain ⟨z, hz⟩ := orderNerveRealizationVertex_mem_simplex s i
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s j
  let p := (PathConnectedSpace.joined z w).somePath.map
    (orderNerveRealizationSimplex P s).hom.continuous
  refine ⟨p.cast hz.symm hw.symm, ?_⟩
  rintro x ⟨t, rfl⟩
  aesop

/-- A realized comparable edge, chosen inside its canonical one-simplex. -/
def orderNerveRealizationEdgePath {P : Type} [PartialOrder P]
    {a b : P} (h : a ≤ b) : Path (orderNerveRealizationVertex a)
      (orderNerveRealizationVertex b) :=
  (orderNerveRealizationSimplex_exists_path (n := ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h))
    (0 : Fin 2) (1 : Fin 2)).choose


/-- A comparable edge stays in any closed vertex star containing its endpoints. -/
theorem orderNerveRealizationEdgePath_supported {P : Type} [PartialOrder P]
    {a b} (h : a ≤ b) v (ha : a ≤ v ∨ v ≤ a) (hb : b ≤ v ∨ v ≤ b) :
    Set.range (orderNerveRealizationEdgePath h) ⊆
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  apply ((fun h => (orderNerveRealizationSimplex_exists_path (n := ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h))
        (0 : Fin 2) (1 : Fin 2)).choose_spec) h).trans
  apply orderNerveRealizationSimplex_supported (orderNerveVertexStar P v)
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem orderNerveRealizationVertex_mem_closedStar {P : Type} [PartialOrder P]
    {p v} (hp : p ≤ v ∨ v ≤ p) :
    orderNerveRealizationVertex p ∈
      (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
        Set (orderNerveRealization P)) := by
  intro q hq
  by_cases he : p = q
  · subst q
    exact (hq hp).elim
  · simp [orderNerveRealizationCoordinates_vertex, if_neg he]

/-- The degenerate edge represents the identity path class. -/
theorem orderNerveRealizationEdgePath_refl {P : Type} [PartialOrder P] (a : P) :
    (orderNerveRealizationEdgePath (le_refl a)).Homotopic
      (Path.refl (orderNerveRealizationVertex a)) := by
  letI := orderNerveRealization_closedStar_contractible a
  apply paths_homotopic_of_range_subset
    (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P a) :
      Set (orderNerveRealization P))) (by
        change SimplyConnectedSpace _
        infer_instance)
  · simp [orderNerveRealizationEdgePath_supported]
  · grind [orderNerveRealizationVertex_mem_closedStar, le_rfl]

/-- A chain of three vertices gives the actual topological triangle relation. -/
theorem orderNerveRealizationEdgePath_trans {P : Type} [PartialOrder P]
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    (orderNerveRealizationEdgePath (hab.trans hbc)).Homotopic
      ((orderNerveRealizationEdgePath hab).trans (orderNerveRealizationEdgePath hbc)) := by
  letI := orderNerveRealization_closedStar_contractible b
  apply paths_homotopic_of_range_subset
    (A := (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
      Set (orderNerveRealization P))) (by
        change SimplyConnectedSpace _
        infer_instance)
  · simp_all [orderNerveRealizationEdgePath_supported]
  · simp_all [Path.trans_range, orderNerveRealizationEdgePath_supported]

/-- Comparable vertices and their canonical edge paths form a functor to the
actual topological fundamental groupoid of the realization. -/
def orderNerveRealizationFundamentalFunctor (P : Type) [PartialOrder P] :
    P ⥤ FundamentalGroupoid (orderNerveRealization P) where
  obj p := FundamentalGroupoid.mk (orderNerveRealizationVertex p)
  map h := Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath (leOfHom h))
  map_id a := Quotient.sound (orderNerveRealizationEdgePath_refl a)
  map_comp f g := Quotient.sound (orderNerveRealizationEdgePath_trans (leOfHom f) (leOfHom g))

open AlgebraicTopology TopologicalSingular SingularSubdivision
theorem orderNerveRealization_exists_small_cycle (P : Type) [PartialOrder P]
    (n : ℕ) (c : Chain (orderNerveRealization P) (n + 1)) (hc : boundary n c = 0) :
    ∃ d,
      d ∈ smallChains (orderNerveRealizationOpenStar P) (n + 1) ∧
      boundary n d = 0 ∧ d - c ∈ LinearMap.range (boundary (n + 1)) :=
  exists_small_cycle_representative (orderNerveRealizationOpenStar P)
    (orderNerveRealizationOpenStar_isOpen P) (orderNerveRealizationOpenStar_cover P) n c hc
end

end FiniteChains.Comb

