module

public import RequestProject.PresIdentityCoverChains
public import RequestProject.GenusControlledCoverCap
public import RequestProject.PresCircleWordParametrization
public import RequestProject.ClassicalCWModelSequenceTransfer

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
namespace FiniteChains.PresModel
open Comb RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
open scoped Classical unitInterval Topology
/-! Actual word-reading naturality and the boundary of the added filled
circle. All statements concern the continuous attaching maps themselves.
Pending Lean verification. -/

variable {A B : Type}

theorem classicalRoseRead_map (f : A → B) (l : List (A × Bool)) (t : I) :
    diskRoseMap f (classicalRoseRead l t) =
      classicalRoseRead (l.map (fun p => (f p.1, p.2))) t := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_pos ht]
      cases b
      all_goals exact diskRoseMap_cell f _
    · simp only [List.map_cons, classicalRoseRead, Path.trans_apply, dif_neg ht]
      exact ih _

theorem classicalRoseWordBoundary_map (f : A → B) (l : List (A × Bool)) :
    (diskRoseMap f).comp (classicalRoseWordBoundary l) =
      classicalRoseWordBoundary (l.map (fun p => (f p.1, p.2))) := by
  ext z
  exact classicalRoseRead_map f l _

theorem classicalRoseRead_eq_realize_apply (l : List (A × Bool))
    {a b : PUnit}
    (hl : IsPath (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A)) l a b) (t : I) :
    classicalRoseRead l t = realize (graphSrc (roseAttaching A)) (graphTgt (roseAttaching A))
      (old (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ)))
      (graphEdgePath (roseAttaching A)) l hl t := by
  cases a
  cases b
  exact congrArg (fun p => p t) (classicalRoseRead_eq_realize l hl)

theorem boundaryWords_homotopic_classicalWord (W : BoundaryWords (roseAttaching A)) :
    W.boundaryMap.Homotopic (classicalRoseWordBoundary W.loopWord) := by
  have H := W.boundaryMap_homotopic_word
  grind [squareLoopDesc, classicalRoseWordBoundary, classicalRoseRead_eq_realize_apply]

theorem roseCopyRealization_unit (x : orderNerveRealization (Rose PUnit)) :
    roseCopyRealization PUnit.unit x = x := by
  change orderNerveRealizationMap _ (roseCopy PUnit.unit).monotone x = x
  have hf : (roseCopy PUnit.unit : Rose PUnit → Rose PUnit) = id := by
    funext p
    cases p <;> rfl
  have mapEq g hg (he : g = id) :
      orderNerveRealizationMap g hg x = x := by
    subst g
    exact orderNerveRealizationMap_id _ _
  grind

theorem dummyCircleBoundaryHomeomorph_traversal (t : I) :
    dummyCircleBoundaryHomeomorph
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)) =
        graphEdgePath (roseAttaching PUnit) PUnit.unit t := by
  change orderRoseRealizationHomeomorph PUnit
    (roseFourCycle.boundaryHomeomorph.symm
      _) = _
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
  rw [← (by
    ext z
    obtain ⟨t, ht⟩ := squareBoundaryTraversal_surjective (unitBoundarySquareHomeomorph z)
    rw [← (by
      simp_all : unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) = z)]
    simp [dummyCircleBoundaryHomeomorph_traversal] : dummyCircleBoundaryHomeomorph.toContinuousMap =
      (squareLoopDesc (graphEdgePath (roseAttaching PUnit) PUnit.unit)).comp
        unitBoundarySquareHomeomorph.toContinuousMap)] at H
  exact H

end FiniteChains.PresModel
namespace FiniteChains.Comb
open TopologicalSingular
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The zero-map test on order H2 is exactly finite three-fillability of every
pushed-forward two-cycle. -/
theorem orderNerveH2Map_eq_zero_iff (f : P → Q) (hf : Monotone f) :
    orderNerveH2Map f hf = 0 ↔
      ∀ (c : OrdTri P →₀ ℤ), bdry2 (orderCx P) c = 0 →
        ∃ b : OrdTet Q →₀ ℤ, ordBoundary3 b = chain2 (orderCxMap f hf) c := by
  constructor
  · intro hz c hc
    exact (orderNerveH2Class_eq_zero_iff Q _ _).mp (congrArg (fun g  =>
      g (orderNerveH2Class P c hc)) hz)
  · intro hb
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      exact (orderNerveH2Class_eq_zero_iff Q _ _).mpr (hb c.val c.property)

/-- A cycle-level criterion for the genuine pi2-killing condition in Challenge. -/
theorem killsPi2_orderRealization_iff_universal_cycles_bound
    (f : P → Q) (hf : Monotone f) (a : P)
    (hP : IsConnected (orderCx P)) (hQ : IsConnected (orderCx Q)) :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      ∀ (c : OrdTri (UOrder P a) →₀ ℤ), bdry2 (orderCx (UOrder P a)) c = 0 →
        ∃ b : OrdTet (UOrder Q (f a)) →₀ ℤ, ordBoundary3 b =
          chain2 (orderCxMap (uOrderMap f hf a) (uOrderMap f hf a).monotone) c := by
  erw [(by
    letI := uOrderRealization_simplyConnected a
    letI := uOrderRealization_simplyConnected (f a)
    let F : C(orderNerveRealization P, orderNerveRealization Q) :=
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩
    let G : C(_, _) :=
      ⟨orderNerveRealizationMap _ _,
        (orderNerveRealizationMap _ (uOrderMap f hf a).monotone).hom.continuous⟩
    erw [(by
      erw [← Whitehead.killsPi2_covering_precomp_iff _
        (uOrderRealizationProjection_isCoveringMap a hP)
        (uOrderRealizationProjection_surjective a hP) F, ← (by
      apply ContinuousMap.ext
      exact uOrderMap_realization_projection f hf a : (uOrderRealizationProjection _).comp G =
        F.comp (uOrderRealizationProjection a))]
      exact Whitehead.killsPi2_covering_postcomp_iff G _
        (uOrderRealizationProjection_isCoveringMap _ hQ) : Whitehead.KillsPi2 F ↔ Whitehead.KillsPi2 G), killsPi2_iff_singularH2_map_eq_zero
      (orderNerveRealizationVertex (P := UOrder P a) (UV.base (orderCx P) a)) G]
    exact ⟨orderH2Map_zero_of_orderNerveSingularH2Map_zero _ _,
      orderNerveSingularH2Map_zero_of_orderH2Map_zero _ _⟩ : Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      orderNerveH2Map (uOrderMap f hf a) (uOrderMap f hf a).monotone = 0),
    orderNerveH2Map_eq_zero_iff]

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular
variable (P : Type) [PartialOrder P]

/-- Genuine finite fillings in the order nerve annihilate actual singular H2. -/
theorem orderRealization_homology_two_isZero_of_fillings
    (hfill : ∀ c : OrdTri P →₀ ℤ, bdry2 (orderCx P) c = 0 →
      ∃ b : OrdTet P →₀ ℤ, ordBoundary3 b = c) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  have hz (z : OrderNerveH2 P) : z = 0 := by
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      exact (orderNerveH2Class_eq_zero_iff P c.val c.property).mpr
        (hfill c.val c.property)
  letI : Subsingleton _ := ⟨fun x y => (hz x).trans (hz y).symm⟩
  letI := (orderCellSingularH2Equiv P).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The weak nerve's degenerate chains introduce no extra H2 obstruction. -/
theorem orderRealization_homology_two_isZero_of_strict_cycles_zero
    (hz : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 → c = 0) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  apply orderRealization_homology_two_isZero_of_fillings P
  apply weak_twoCycle_filling_of_strict
  intro c hc
  exact ⟨0, by grind⟩

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Actual strict edge-cycle fillings give genuine singular one-cycle fillings. -/
theorem orderRealization_oneCycle_bounds_of_strict_fillings
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c)
    (c : Chain (orderNerveRealization P) 1) (hc : boundary 0 c = 0) :
    ∃ b : Chain (orderNerveRealization P) 2, boundary 1 b = c := by
  obtain ⟨z, hz, hd, hz0, b, hb⟩ := orderNerveRealization_cycle_nerveRepresentative 0 c hc
  obtain ⟨a, ha, ha0⟩ := nerve_oneCycle_filling_of_strict hfill z hz hd hz0
  refine ⟨b + orderNerveGradedRealize P 2 a, ?_⟩
  rw [map_add, hb, orderNerveGradedRealize_boundary 1 ha, ha0]
  abel

theorem orderRealization_homology_one_isZero_of_strict_fillings
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := (by
    rw [HomologicalComplex.exactAt_iff' (K := _)
      (i := 2) (j := 1) (k := 0) (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro c hc
    exact orderRealization_oneCycle_bounds_of_strict_fillings hfill c hc : (complex _).ExactAt 1).isZero_homology.of_iso (homologyMathlibIso _ 1).symm

/-- Acyclicity of the actual strict cellular complex implies the exact singular
acyclicity of Challenge, for every two-dimensional order realization. -/
theorem orderRealization_acyclic_of_strict_isAcyclic [(nerve P).HasDimensionLE 2]
    (hP : IsAcyclic (strictOrderCx P)) : Whitehead.Acyclic (orderNerveRealization P) := by
  apply (by
    constructor
    · aesop
    · rintro ⟨h1, h2⟩ n hn
      by_cases he1 : n = 1
      · simp_all
      by_cases he2 : n = 2
      · simp_all
      exact orderNerve_singularHomology_isZero_of_dimension P 2 n (by omega) : Whitehead.Acyclic (orderNerveRealization P) ↔
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ∧
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P))).mpr
  refine ⟨orderRealization_homology_one_isZero_of_strict_fillings hP.h1,
    orderRealization_homology_two_isZero_of_strict_cycles_zero P ?_⟩
  intro c hc
  exact hP.h2 (hc.trans (map_zero _).symm)

namespace IsPosetCover

end IsPosetCover
end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

theorem normalizeOrdBoundary3_eq_zero_of_dimension_two [(nerve P).HasDimensionLE 2]
    (b : OrdTet P →₀ ℤ) : normalizeOrdChain2 (ordBoundary3 b) = 0 := by
  letI := (by
    refine ⟨fun t => ?_⟩
    let s := ordTetNerveEquiv P ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩
    have hdim := (nerve P).dim_le_of_nonDegenerate ⟨s, (by
      apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mpr
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact t.2.1
      · exact t.2.2.1
      · exact t.2.2.2)⟩ 2
    omega : IsEmpty (StrictOrdTet P))
  erw [normalizeOrdChain2_ordBoundary3]
  have hz : normalizeOrdChain3 b = 0 := Subsingleton.elim _ _
  grind

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology
variable {P : Type} [PartialOrder P]

/-- The genuine H1-zero condition is equivalent to strict cellular one-cycle
fillability; all maps between weak, normalized and singular chains are proved. -/
theorem orderRealization_homology_one_isZero_iff_strict_fillings :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ↔
      ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
        ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c := by
  constructor
  · intro hH c hc
    obtain ⟨b, hb⟩ := (by
      let K := AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)
      have he  := by
        apply (HomologicalComplex.exactAt_iff_isZero_homology K 1).mpr
        exact hH.of_iso (orderNervePositiveSingularHomologyIso P 0)
      rw [HomologicalComplex.exactAt_iff' (K := K) (i := 2) (j := 1) (k := 0)
        (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)] at he
      have hex := (ShortComplex.moduleCat_exact_iff _).mp he
      let z := ordNerveChain1 ((chain1 (strictOrderIncl P)) c)
      have hz : z ∈ Nerve.Inc P := ordNerveChain1_mem_inc ((chain1 (strictOrderIncl P)) c)
      have hlen : Nerve.lengthProjection 2 z = z := ordNerveChain1_lengthProjection ((chain1 (strictOrderIncl P)) c)
      have hz0 : Nerve.bdry z = 0 := (ordNerveChain1_cycle_iff ((chain1 (strictOrderIncl P)) c)).mpr (by
          erw [bdry1_chain1, hc, map_zero] : bdry1 _ (chain1 (strictOrderIncl P) c) = 0)
      have hd : K.d 1 0 (orderNerveGradedDecode 1 z) = 0 := by
        erw [AlternatingFaceMapComplex.obj_d_eq]
        change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 0).hom
          (orderNerveGradedDecode 1 z) = 0
        apply orderNerveGradedEncode_injective 0
        erw [map_zero, orderNerveGradedEncode_boundary,
          orderNerveGradedEncode_decode 1 hz, hlen, hz0]
      obtain ⟨a, ha⟩ := hex _ hd
      change K.d 2 1 a = orderNerveGradedDecode 1 z at ha
      erw [AlternatingFaceMapComplex.obj_d_eq] at ha
      change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom a =
        orderNerveGradedDecode 1 z at ha
      have haInc : orderNerveGradedEncode 2 a ∈ Nerve.Inc P := by
        clear ha
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simpa only [map_add] using AddSubgroup.add_mem _ hx hy
        | single s r =>
          erw [orderNerveGradedEncode_single]
          exact AddSubgroup.zsmul_mem _ (Nerve.of_mem_inc (orderNerveVertexList_chain s)) r
      refine ⟨decodeOrdNerve2 (orderNerveGradedEncode 2 a), ?_⟩
      apply ordNerveChain1_injective
      erw [ordNerveChain1_bdry2,
        ordNerveChain2_decode haInc,
        orderNerveGradedEncode_length, ← orderNerveGradedEncode_boundary, ha,
        orderNerveGradedEncode_decode 1 hz, hlen] : ∃ b : OrdTri P →₀ ℤ, bdry2 (orderCx P) b = ((chain1 (strictOrderIncl P)) c))
    refine ⟨normalizeOrdChain2 b, ?_⟩
    erw [bdry2_normalizeOrdChain2, hb]
    exact normalizeOrdChain1_inclusion c
  · exact orderRealization_homology_one_isZero_of_strict_fillings

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2]

/-- Exact comparison of actual singular acyclicity and the strict cellular
acyclicity predicate, for every connected two-dimensional order realization. -/
theorem orderRealization_acyclic_iff_strict_isAcyclic (hP : IsConnected (orderCx P)) :
    Whitehead.Acyclic (orderNerveRealization P) ↔ IsAcyclic (strictOrderCx P) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      exact fun c hc => by
        letI := ModuleCat.subsingleton_of_isZero (h 2 (by decide))
        have hi : bdry2 _ (chain2 (strictOrderIncl P) c) = 0 := by
          erw [bdry2_chain2, hc, map_zero]
        obtain ⟨b, hb⟩ := (orderNerveH2Class_eq_zero_iff P _ hi).mp (by
          apply (orderCellSingularH2Equiv P).injective
          exact Subsingleton.elim _ _)
        have hn := congrArg normalizeOrdChain2 hb
        erw [normalizeOrdBoundary3_eq_zero_of_dimension_two] at hn
        have he  :=
          normalizeOrdChain2_inclusion c
        simp_all
    · exact orderRealization_homology_one_isZero_iff_strict_fillings.mp (h 1 (by decide))
    · exact strict_order_zeroCycle_filling_of_connected (P := P)
        (Classical.choice ‹Nonempty P›) hP
  · exact orderRealization_acyclic_of_strict_isAcyclic

end FiniteChains.Comb
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb
section
variable {α β J K : Type}
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length)

variable [DecidableEq α]
  (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hwm : ∀ j, FreeGroup.mk (w j) = ρ j) (hvm : ∀ k, FreeGroup.mk (v k) = σ k)

/-- The actual Fox-kernel equivalence has exactly the lifted-relator group
coordinates used by the naturality theorem. -/
theorem foxCycle_coordinates
    (c : LinearMap.ker (Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))))) :
    groupCellChainEquiv.symm (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw c).val =
      presUniversalRelatorGroupChainEquiv ρ w hwm hw
        (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c.val) := by
  aesop

end
variable {α β J K : Type}
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v)

def realizationMap :
    C(orderNerveRealization (PresPos w), orderNerveRealization (PresPos v)) :=
  ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
    (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩

variable [DecidableEq α]
  (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hv : ∀ k, FreeGroup.mk (v k) = σ k)
  (hwp : ∀ j, 0 < (w j).length) (hvp : ∀ k, 0 < (v k).length)

end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains
open Comb
section
variable {α β J K Q : Type} [DecidableEq α] [Group Q]

namespace PresModel.PresWordEmbedding
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v)
  (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length)
  (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hwm : ∀ j, FreeGroup.mk (w j) = ρ j) (hvm : ∀ k, FreeGroup.mk (v k) = σ k)

include hw hv in
/-- Actual topological pi2 vanishing agrees with the algebraic universal-cover
condition used in the presentation-chain arguments. -/
theorem killsPi2_iff_univCover :
    Whitehead.KillsPi2 h.realizationMap ↔
      ∀ c : PresGroup ρ × J →₀ ℤ, Comb.bdry2 (univCover ρ) c = 0 →
        Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell) c = 0 :=
  ((by
      erw [killsPi2_orderRealization_iff_universal_cycles_bound h.posMap h.posMap.monotone (ptBase w)
        (presPos_isConnected w (fun j => List.length_pos_iff.mp (hw j)))
        (presPos_isConnected v (fun j => List.length_pos_iff.mp (hv j)))]
      constructor
      · intro hz c hc
        obtain ⟨b, hb⟩ := hz _ (by
          erw [bdry2_chain2, hc, map_zero] : Comb.bdry2 _
            (chain2 (strictOrderIncl _) c) = 0)
        have he := congrArg normalizeOrdChain2 hb
        erw [presPos_cover_normalized_three_boundary_zero,
          normalizeOrdChain2_strict_map h.universalMap h.universalMap_strictMono, (normalizeOrdChain2_inclusion c)] at he
        exact he.symm
      · intro hz c hc
        let d := chain2 (orderCxMap h.universalMap h.universalMap.monotone) c
        have he := ordNormalization_cycle_boundary d (by
          erw [bdry2_chain2, hc, map_zero])
        erw [(by
          erw [normalizeOrdChain2_strict_map h.universalMap h.universalMap_strictMono]
          exact hz _ (normalizeOrdChain2_cycle c hc) : normalizeOrdChain2 d = 0), sub_zero] at he
        exact ⟨ordNormalizationHomotopy2 d, he.symm⟩ : Whitehead.KillsPi2
        ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
          (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
        ∀ c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ,
          Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))) c = 0 →
            chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c = 0).trans (by
      constructor
      · intro hz z
        obtain ⟨c, rfl⟩ := (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw).surjective z
        erw [foxCycle_coordinates hw ρ hwm c,
          ← h.universalRelatorChain_group_map ρ σ hwm hvm hw hv,
          hz c.val c.property, map_zero, map_zero]
      · intro hz c hc
        apply presCoverRelatorChain_cycle_injective v uOrderEnd (presUniversalEnd_isPosetCover v hv)
          hv _ 0 (by erw [bdry2_chain2, hc, map_zero]) (map_zero _) _
        apply (presUniversalRelatorGroupChainEquiv σ v hvm hv).injective
        erw [map_zero, h.universalRelatorChain_group_map]
        have he := hz (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw ⟨c, hc⟩)
        rwa [foxCycle_coordinates hw ρ hwm] at he) : Whitehead.KillsPi2
      ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
    ∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell)
        (groupCellChainEquiv.symm z.val) = 0).trans
    (by
      have hb (c : PresGroup ρ × J →₀ ℤ) :
          Comb.bdry2 (univCover ρ) c = 0 ↔
            coverSecondBoundary _ ρ (groupCellChainEquiv c) = 0 := by
        change _ ↔
          coverSecondBoundary _ ρ (fsCoords _ J c) = 0
        rw [fs_coverComplex_bdry2]
        exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
      constructor
      · intro hz c hc
        have he := hz ⟨groupCellChainEquiv c, (hb c).mp hc⟩
        simp_all
      simp_all)

variable [DecidableEq β]

include hw hv in
/-- The previously combinatorial pi2 hypothesis now has a proved comparison
with the actual topological pi2 of these presentation realizations. -/
theorem killsPi2_iff_combPi2 :
    Whitehead.KillsPi2 h.realizationMap ↔
      Comb.ZeroPi2 (presInclHom h.gen h.gen.injective ρ σ h.cell
        (h.relator_compat ρ σ hwm hvm)) :=
  (h.killsPi2_iff_univCover hw hv ρ σ hwm hvm).trans
    (zeroPi2_presInclHom_iff ρ h.gen h.gen.injective h.cell
      _).symm

end PresModel.PresWordEmbedding
end
end FiniteChains
namespace FiniteChains.PresModel
open Comb PresCocycleCover CategoryTheory
/-! Realization of the explicit perfect-subgroup cocycle cover. All covering,
regularity and singular-acyclicity data are constructed, not additional inputs.
 -/
variable {α J : Type} [DecidableEq α] (w : J → List (α × Bool))
  (hpos : ∀ j, 0 < (w j).length)

def coveredPresentationTwoComplex : Whitehead.TwoComplex := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI : (nerve (PresPos w)).HasDimensionLE 2 :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  exact orderNerveTwoComplex (PresPos w)
    (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))

theorem coveredPresentation_hasAcyclicRegularCover_of_perfect
    (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (H : Subgroup (PresGroup ρ)) [H.Normal]
    (hsat : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) := by
  letI : Nonempty _ := ⟨ptBase w⟩
  letI : (nerve (PresPos w)).HasDimensionLE 2 :=
    orderNerve_hasDimensionLE _ (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  let N := subgroupPreimage ρ H
  let hr := subgroupPreimage_contains_relators w ρ hw H
  classical
  obtain ⟨q⟩ := (inferInstance : Nonempty (PresPos w))
  obtain ⟨p, _⟩ := (quotientCovering w N hr).surj q
  letI : Nonempty (Space w (qof N) (quotient_relators_close w N hr)) := ⟨p⟩
  letI := (quotientCovering w N hr).realization_hasDimensionLE 2
  letI := orderNerveRealization_pathConnectedSpace (Space w (qof N) (quotient_relators_close w N hr)) (quotient_isConnected w N hr hpos)
  exact ⟨orderNerveRealization (Space w (qof N) (quotient_relators_close w N hr)), inferInstance,
    ⟨orderNerveRealizationMap (projection w (qof N) (quotient_relators_close w N hr)) (quotientCovering w N hr).mono, _⟩,
    (quotientCovering w N hr).realizationMap_isCoveringMap, (quotientCovering w N hr).realizationMap_surjective,
    inferInstance, (quotientCovering w N hr).realizationMap_regular (OrdCocycle.cover_deck_transitive (subgroupCoc w ρ hw H)),
    orderRealization_acyclic_of_strict_isAcyclic (subgroupCover_isAcyclic w ρ hw hpos H hsat hperf)⟩

theorem coveredPresentation_hasAcyclicRegularCover_of_presChains
    (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (hchains : ∀ n, Nonempty (PresChainFS ρ n)) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) :=
  by
    obtain ⟨H, hn, hs, hp⟩ := fs_exists_perfect_normal_of_cellChains ρ (hasCellChainsLift_of_presChainsFS ρ hchains) <;> grind [coveredPresentation_hasAcyclicRegularCover_of_perfect]

end FiniteChains.PresModel
section
/-! Reverse cover dictionary for the original topological definition.
The total space, projection, and deck action are constructed from the
given actual covering; acyclicity follows from its actual homeomorphism.
Unverified source. -/

noncomputable section
namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory Topology
open scoped Classical
variable {P : Type} [PartialOrder P] {E : Type} [TopologicalSpace E]
  (p : C(E, orderNerveRealization P)) (hp : IsCoveringMap p)
  (hs : Function.Surjective p)

include hs in
theorem realization_connected [ConnectedSpace E] :
    ConnectedSpace (orderNerveRealization (Cover p hp)) :=
  (realizationHomeomorph p hp hs).symm.surjective.connectedSpace
    (realizationHomeomorph p hp hs).symm.continuous

include hs in
theorem orderCover_connected [ConnectedSpace E] : IsConnected (orderCx (Cover p hp)) := by
  letI := realization_connected p hp hs
  exact orderCx_isConnected_of_realization

include hs in
theorem strictCover_acyclic [ConnectedSpace E] [(nerve P).HasDimensionLE 2]
    (hac : Whitehead.Acyclic E) : IsAcyclic (strictOrderCx (Cover p hp)) := by
  letI := realization_connected p hp hs
  obtain ⟨x⟩ := (inferInstance : Nonempty (orderNerveRealization (Cover p hp)))
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective _ x
  letI : Nonempty _ := ⟨s.obj 0⟩
  letI := (projection_isPosetCover p hp hs).realization_hasDimensionLE 2
  apply (orderRealization_acyclic_iff_strict_isAcyclic _
    (orderCover_connected p hp hs)).mp
  exact (Whitehead.acyclic_iff_of_homotopyEquiv
    (realizationHomeomorph p hp hs).toHomotopyEquiv).mpr hac

/-- The returned action has the edge and face compatibility needed by
actual regular-cover chain descent, in addition to ordinary regularity. -/
theorem reconstructed_cover_conclusions [ConnectedSpace E] [(nerve P).HasDimensionLE 2]
    (hr : Whitehead.Regular p) (hac : Whitehead.Acyclic E) :
    IsCovering (strictProjection p hp hs) ∧
    IsRegular (strictProjection p hp hs) (strictDeckAction p hp) ∧
    IsConnected (strictOrderCx (Cover p hp)) ∧
    IsAcyclic (strictOrderCx (Cover p hp)) ∧
    (∀ g e, (strictProjection p hp hs).onE ((strictDeckAction p hp).smulE g e) =
      (strictProjection p hp hs).onE e) ∧
    (∀ g t, (strictProjection p hp hs).onF ((strictDeckAction p hp).smulF g t) =
      (strictProjection p hp hs).onF t) :=
  by grind [strictProjection_isCovering, strictProjection_isRegular, strictOrderCx_isConnected (orderCover_connected p hp hs), strictCover_acyclic, strictDeck_edges, strictDeck_faces]

end TopologicalOrderCover

open CategoryTheory Topology

end FiniteChains.Comb

end
section
/-! Polygon reconstruction yields a boundary supported on actual old cells.
All deck coefficients are retained in the actual quotient group.
 -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb
open Nerve
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem decodeOrdNerve2_cmap_homogeneous (f : P → Q) (hf : Monotone f)
    (c : Ch P) (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c) :
    decodeOrdNerve2 (cmap f c) = chain2 (orderCxMap f hf) (decodeOrdNerve2 c) := by
  have he  := (ordNerveChain2_decode hc).trans hd
  calc
    _ = decodeOrdNerve2 (cmap f (ordNerveChain2 (decodeOrdNerve2 c))) := by grind
    _ = _ := by rw [← ordNerveChain2_chain2 f hf, decodeOrdNerve2_encode]

variable {a : P}

theorem uOrderEdge_deck (g : Pi1 (orderCx P) a) (e : OrdEdge (UOrder P a)) :
    uOrderEdge ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE e) =
      deckE g (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g e.1.1), endV (deckV g e.1.2)) = (endV e.1.1, endV e.1.2)
    simp

theorem uOrderHomInv_deckE (g : Pi1 (orderCx P) a) (e : UE (orderCx P) a) :
    uOrderHomInv.onE (deckE g e) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE
        (uOrderHomInv.onE e) := by
  have hinv (e : UE _ a) : uOrderEdge (uOrderHomInv.onE e) = e :=
    homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  apply uOrderEdge_injective
  grind [uOrderEdge_deck]

theorem uOrderHomInv_deckF (g : Pi1 (orderCx P) a) (t : UF (orderCx P) a) :
    uOrderHomInv.onF (deckF g t) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF
        (uOrderHomInv.onF t) := by
  have hinv (t : UF _ a) : uOrderFace (uOrderHomInv.onF t) = t :=
    homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  apply uOrderFace_injective
  rw [hinv, uOrderFace_deck, hinv]

theorem universalNerveChain1_deck (g : Pi1 (orderCx P) a)
    (c : UE (orderCx P) a →₀ ℤ) :
    universalNerveChain1 (chain1 ((univDeck (orderCx P) a).cellHom g) c) =
      cmap (uOrderDeck g) (universalNerveChain1 c) := by
  change ordNerveChain1 (chain1 uOrderHomInv
    _) = _
  rw [(by
    change Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain (deckE g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onE c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    grind [uOrderHomInv_deckE] : chain1 uOrderHomInv _ =
      chain1 (orderCxMap _ (uOrderDeckOrderIso g).monotone)
        _), ordNerveChain1_chain1]
  rfl

theorem universalNerveChain2_deck (g : Pi1 (orderCx P) a)
    (c : UF (orderCx P) a →₀ ℤ) :
    universalNerveChain2 ((univDeck (orderCx P) a).faceChains g c) =
      cmap (uOrderDeck g) (universalNerveChain2 c) := by
  change ordNerveChain2 (chain2 uOrderHomInv
    _) = _
  rw [(by
    change Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain (deckF g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onF c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    grind [uOrderHomInv_deckF] : chain2 uOrderHomInv _ =
      chain2 (orderCxMap _ (uOrderDeckOrderIso g).monotone)
        _), ordNerveChain2_chain2]
  rfl

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def namedAttachingDeck (g : NamedPolygonDeckGroup ρ q u) :
    namedAttachingCover q ρ u ≃o namedAttachingCover q ρ u where
  toFun p := ⟨uOrderDeck g p.1, by rw [uOrderDeck_end]; exact p.2⟩
  invFun p := ⟨uOrderDeck g⁻¹ p.1, by rw [uOrderDeck_end]; exact p.2⟩
  left_inv p := by
    apply Subtype.ext
    change deckV g⁻¹ (deckV g p.1) = p.1
    rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv p := by
    apply Subtype.ext
    change deckV g (deckV g⁻¹ p.1) = p.1
    rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' := (uOrderDeckOrderIso g).map_rel_iff

theorem namedAttachingIntoUniversal_deck_square (g : NamedPolygonDeckGroup ρ q u) :
    (namedAttachingIntoUniversal q ρ u).comp
      (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
      ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g).comp (namedAttachingIntoUniversal q ρ u) := by
  apply Hom.ext'
  · rfl
  · funext e
    exact uOrderEdge_deck g ((orderCxMap Subtype.val
      _).onE e)
  · funext t
    exact uOrderFace_deck g ((orderCxMap Subtype.val
      _).onF t)

theorem namedAttachingIntoUniversal_chain1_deck (g : NamedPolygonDeckGroup ρ q u)
    (c : OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :
    chain1 (namedAttachingIntoUniversal q ρ u)
      (chain1 (orderCxMap (namedAttachingDeck ρ q u g)
        (namedAttachingDeck ρ q u g).monotone) c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g)
          (chain1 (namedAttachingIntoUniversal q ρ u) c) := by
  rw [← chain1_comp_apply, namedAttachingIntoUniversal_deck_square, chain1_comp_apply]

theorem namedAttachingDeck_projection (g : NamedPolygonDeckGroup ρ q u)
    (p : namedAttachingCover q ρ u) :
    qAttachingCoverEnd (namedQuotientBase ρ q u) (namedAttachingDeck ρ q u g p) =
      qAttachingCoverEnd (namedQuotientBase ρ q u) p := by
  change qPositiveOldOrderIso ⟨_, _⟩ =
    qPositiveOldOrderIso ⟨uOrderEnd p.1, _⟩
  congr 1
  exact Subtype.ext (uOrderDeck_end g p.1)

theorem namedAttachingToSurface_deck (g : NamedPolygonDeckGroup ρ q u)
    (p : namedAttachingCover q ρ u) :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (namedAttachingDeck ρ q u g p) =
      namedSurfaceDeck ρ q u g
        (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
          (namedQuotientPos_isConnected ρ q u) p) := by
  apply Subtype.ext
  exact Prod.ext (by
    have h₁ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
      _ (namedQuotientPos_isConnected ρ q u)
      (namedAttachingDeck ρ q u g p)
    have h₂ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
      _ (namedQuotientPos_isConnected ρ q u) p
    apply (uOrderEnd_isPosetCover (namedQuotientPos_isConnected ρ q u)).down_inj
      h₁.1 ((uOrderDeckOrderIso g).monotone h₂.1)
    change _ =
      uOrderEnd (uOrderDeck g _)
    rw [h₁.2, uOrderDeck_end, h₂.2, namedAttachingDeck_projection])
    (congrArg chainMax (namedAttachingDeck_projection ρ q u g p))

def namedAttachingNerveSurfaceChain :
    Ch (namedAttachingCover q ρ u) →+
      (StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  normalizeOrdChain2.toAddMonoidHom.comp
    ((chain2 (orderCxMap
      (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
        (namedQuotientPos_isConnected ρ q u))
      (attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
        (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)))).toAddMonoidHom.comp
      decodeOrdNerve2)

def namedAttachingNerveMultiple (c : Ch (namedAttachingCover q ρ u)) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (namedAttachingCover q ρ u) :=
  (Finsupp.linearCombination ℤ (fun g => cmap (namedAttachingDeck ρ q u g) c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

def namedQuotientNerveMultiple
    (c : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) :=
  (Finsupp.linearCombination ℤ (fun g => cmap (uOrderDeck g) c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem namedAttachingNerveMultiple_single (c : Ch (namedAttachingCover q ρ u))
    (g : NamedPolygonDeckGroup ρ q u) (n : ℤ) :
    namedAttachingNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (namedAttachingDeck ρ q u g) c := by
  simp [namedAttachingNerveMultiple]

@[simp] theorem namedQuotientNerveMultiple_single
    (c : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (g : NamedPolygonDeckGroup ρ q u) (n : ℤ) :
    namedQuotientNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (uOrderDeck g) c := by
  unfold namedQuotientNerveMultiple
  simp

theorem namedAttachingNerveMultiple_mem_inc (c : Ch (namedAttachingCover q ρ u))
    (hc : c ∈ Inc _) (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedAttachingNerveMultiple ρ q u c w ∈ Inc _ := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => aesop
  | single g n =>
      rw [namedAttachingNerveMultiple_single]
      exact AddSubgroup.zsmul_mem _
        (cmap_mem_inc_of_monotone (namedAttachingDeck ρ q u g).monotone hc) n

theorem namedAttachingNerveMultiple_degree (c : Ch (namedAttachingCover q ρ u))
    (k : ℕ) (hc : lengthProjection k c = c)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    lengthProjection k (namedAttachingNerveMultiple ρ q u c w) =
      namedAttachingNerveMultiple ρ q u c w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp  [lengthProjection_cmap, hc]

theorem namedAttachingNerveSurfaceChain_multiple
    (c : Ch (namedAttachingCover q ρ u)) (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c) (v : NamedPolygonPole ρ q u)
    (hv : namedAttachingNerveSurfaceChain ρ q u c = namedPolygonFillingAt ρ q u v)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedAttachingNerveSurfaceChain ρ q u (namedAttachingNerveMultiple ρ q u c w) =
      namedPolygonMultipleAt ρ q u v w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      rw [namedAttachingNerveMultiple_single, map_zsmul,
        (by
          let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
            attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
            (namedQuotientPos_isConnected ρ q u)
          have hF : Monotone F := attachingToSurfaceCover_monotone _
            _ _
          change normalizeOrdChain2 (chain2 (orderCxMap F hF)
            (decodeOrdNerve2 _)) = _
          rw [decodeOrdNerve2_cmap_homogeneous _ (namedAttachingDeck ρ q u g).monotone c hc hd,
            ← chain2_comp_apply, (by
            apply Hom.ext'
            · funext p; exact namedAttachingToSurface_deck ρ q u g p
            · funext e
              apply Subtype.ext
              exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
                (namedAttachingToSurface_deck ρ q u g _)
            · funext t
              apply Subtype.ext
              exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
                (Prod.ext (namedAttachingToSurface_deck ρ q u g _)
                  (namedAttachingToSurface_deck ρ q u g _)) : (orderCxMap F hF).comp
              (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
              (orderCxMap _ (namedSurfaceDeck ρ q u g).monotone).comp
                (orderCxMap F hF)), chain2_comp_apply, normalizeOrdChain2_strict_map]
          rfl : namedAttachingNerveSurfaceChain ρ q u (cmap (namedAttachingDeck ρ q u g) c) =
      chain2 (strictOrderCxMap (namedSurfaceDeck ρ q u g)
        (namedSurfaceDeck ρ q u g).strictMono) (namedAttachingNerveSurfaceChain ρ q u c)), hv,
        namedPolygonMultipleAt]
      let f := fun g => chain2
        (strictOrderCxMap _ (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      change n • f g = Finsupp.linearCombination ℤ f _
      simp

theorem namedQuotientNerveMultiple_add (c d)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u (c + d) w =
      namedQuotientNerveMultiple ρ q u c w + namedQuotientNerveMultiple ρ q u d w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp  [hw, hz]
                     abel
  | single g n =>
      simp

theorem namedQuotientNerveMultiple_bdry (c)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u (Nerve.bdry c) w =
      Nerve.bdry (namedQuotientNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp  [cmap_bdry]

theorem namedQuotientNerveMultiple_attaching (c : Ch (namedAttachingCover q ρ u))
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u (cmap Subtype.val c) w =
      cmap Subtype.val (namedAttachingNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero =>
      rfl
  | add w z hw hz => simp only [map_add, hw, hz]
  | single g n =>
      simp only [namedQuotientNerveMultiple_single, namedAttachingNerveMultiple_single,
        map_zsmul, cmap_comp]
      rfl

theorem namedQuotientNerveMultiple_old (c)
    (hc : c ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u c w ∈ IncOn (fun p => InQOld (uOrderEnd p)) := by
  obtain ⟨d, hd, hdc⟩ := exists_preimage_of_mem_incOn
    _ hc
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simpa using AddSubgroup.add_mem _ hw hz
  | single g n =>
      rw [namedQuotientNerveMultiple_single]
      apply AddSubgroup.zsmul_mem
      rw [← hdc, cmap_comp]
      exact cmap_mem_incOn_of_maps
        (f := fun p : {p : _ //
          _} => uOrderDeck g p.1)
        ((uOrderDeckOrderIso g).monotone.comp (fun _ _ h => h))
        (fun p => by rw [uOrderDeck_end]
                     exact p.2)
        hd

theorem namedQuotientNerveMultiple_universal1
    (c : (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u (universalNerveChain1 c) w =
      universalNerveChain1 (Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      rw [namedQuotientNerveMultiple_single,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_smul, universalNerveChain1_deck]

theorem namedQuotientNerveMultiple_universal2
    (c : (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    namedQuotientNerveMultiple ρ q u (universalNerveChain2 c) w =
      universalNerveChain2 (Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      rw [namedQuotientNerveMultiple_single,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_smul, universalNerveChain2_deck]

/-- The reverse subdivision comparison supplies the missing old three-chain.
The reference is required to be the actual degree-one polygon filling. -/
theorem namedAttaching_polygon_multiple_old_boundary
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    (C D : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (c d : Ch (namedAttachingCover q ρ u))
    (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    (yC yD : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (hyC : yC ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hyD : yD ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hC : C = cmap Subtype.val c + Nerve.bdry yC)
    (hD : D = cmap Subtype.val d + Nerve.bdry yD)
    (v : NamedPolygonPole ρ q u)
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u))
    (hpolygon : namedAttachingNerveSurfaceChain ρ q u c = namedPolygonMultipleAt ρ q u v w)
    (hboundary : Nerve.bdry C = namedQuotientNerveMultiple ρ q u (Nerve.bdry D) w) :
    ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      Nerve.bdry y = C - namedQuotientNerveMultiple ρ q u D w := by
  let dw := namedAttachingNerveMultiple ρ q u d w
  have hD' : namedQuotientNerveMultiple ρ q u D w =
      cmap Subtype.val dw + Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w) := by
    rw [hD, namedQuotientNerveMultiple_add, namedQuotientNerveMultiple_attaching,
      namedQuotientNerveMultiple_bdry]
  obtain ⟨b, hbi, _, hbcd⟩ := attachingSurface_nerve_relative_comparison
    (namedSurfaceLabel ρ q u) _
    (namedQuotientPos_isConnected ρ q u) c dw hc (namedAttachingNerveMultiple_mem_inc ρ q u d hd w) hcdegree (namedAttachingNerveMultiple_degree ρ q u d 3 hddegree w) (by
    apply cmap_val_injective _
      ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
    have h := hboundary
    rw [namedQuotientNerveMultiple_bdry, hC, hD', map_add, map_add,
      Nerve.bdry_bdry, Nerve.bdry_bdry, add_zero, add_zero, ← cmap_bdry, ← cmap_bdry] at h
    exact h) (by
    rw [hpolygon, namedAttachingNerveSurfaceChain_multiple ρ q u d hd hddegree v hreference w] : namedAttachingNerveSurfaceChain ρ q u c =
      namedAttachingNerveSurfaceChain ρ q u dw)
  refine ⟨(cmap Subtype.val b :
      Ch (UOrder _ (namedQuotientBase ρ q u))) +
      yC - namedQuotientNerveMultiple ρ q u yD w,
    AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (cmap_mem_incOn_of_maps
      (f := (Subtype.val : namedAttachingCover q ρ u →
        _))
      (fun _ _ h => h) (fun p => p.2.1) hbi) hyC)
      (namedQuotientNerveMultiple_old ρ q u yD hyD w), ?_⟩
  rw [map_sub, map_add, ← cmap_bdry, ← hbcd, map_sub, hC, hD']
  let inc : namedAttachingCover q ρ u →
      _ := Subtype.val
  change (cmap inc c - cmap inc dw) + Nerve.bdry yC -
      _ =
    _
  abel

/-- The geometric comparison feeds the full coefficient-rigidity theorem.
Its scalar is the actual polygon coefficient at the specified reference pole. -/
theorem finiteSpine_polygon_reference_principal
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (c d : Ch (namedAttachingCover q ρ u))
    (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    (yC yD : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (hyC : yC ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hyD : yD ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hC : quotientCorrectedRelativeNerveChain q ρ u hrho β =
      cmap Subtype.val c + Nerve.bdry yC)
    (hD : quotientCorrectedRelativeNerveChain q ρ u hrho γ =
      cmap Subtype.val d + Nerve.bdry yD)
    (v : NamedPolygonPole ρ q u)
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    (hrelative : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c))
    (hmark : quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (quotientSurfaceMarkingChains q ρ u hrho
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i)))))
        (namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)).coeff) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  let w := namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)
  obtain ⟨y, hy, hdy⟩ := namedAttaching_polygon_multiple_old_boundary ρ q u hrho
    _
    _
    c d hc hd hcdegree hddegree yC yD hyC hyD hC hD v hreference w (namedPolygon_reconstruct_at_pole ρ q u v _ hrelative) (by
    rw [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho β hβ,
      quotientCorrectedRelativeNerveChain_boundary q ρ u hrho γ hγ,
      namedQuotientNerveMultiple_universal1, hmark])
  apply finiteSpine_relative_class_principal q ρ u hrho β γ hβ hγ w hmark
  refine ⟨y, hy, ?_⟩
  rw [hdy, quotientCorrectedRelativeNerveChain, quotientCorrectedRelativeNerveChain,
    namedQuotientNerveMultiple_universal2, map_sub]

end FiniteChains.Davis.Genus

end
end
section
/-! Transport of the explicit pre-substitution degree-one polygon to the
actual named quotient. All chains retain their actual cover sheets.
 -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem cellularOrderHom_vertex_monotone (f : Hom (orderCx P) (orderCx Q)) :
    Monotone (show P → Q from f.onV) := by
  intro a b hab
  let e : OrdEdge P := ⟨(a, b), hab⟩
  have hs : (f.onE e).1.1 = f.onV a := f.src_onE e
  have ht : (f.onE e).1.2 = f.onV b := f.tgt_onE e
  grind

variable {a : P}

theorem universalNerveChain2_uOrderHom (c : OrdTri (UOrder P a) →₀ ℤ) :
    universalNerveChain2 (chain2 uOrderHom c) = ordNerveChain2 c := by
  change ordNerveChain2
    (Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain uOrderHom.onF c)) = _
  rw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv  (a := a)).onF ∘ uOrderHom.onF = id := by
    funext t
    exact homInv_onF_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  rw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve Cell
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- The source old-cover base is the actual spanning-tree root. The same
cylinder path used by the received comparison transports it to the quotient base. -/
def universalOldToNamedQuotient :
    Hom (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (univLift (orderCx (QOld (cmpRel (GenusVertex q))))
      (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q))

def universalOldToNamedOrder (p : universalOldOrder q) :
    UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) :=
  (universalOldToNamedQuotient ρ q u).onV p

theorem universalOldToNamedOrder_monotone : Monotone (universalOldToNamedOrder ρ q u) := by
  intro p r hpr
  have h := (cellularOrderHom_vertex_monotone
    (uOrderHomInv.comp ((universalOldToNamedQuotient ρ q u).comp uOrderHom))) hpr
  change @LE.le (UOrder _ _) inferInstance
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u p))
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u r)) at h
  simpa  [uOrderHomInv_vertex] using h

theorem universalOldToNamedOrder_end (p : universalOldOrder q) :
    uOrderEnd (universalOldToNamedOrder ρ q u p) =
      qOldIncl (att := namedAtt ρ q u) (uOrderEnd p) := by
  change endV (pathTransportV _
    (univLiftV _ (oldIntoNamedQuotient q ρ u) p)) = _
  aesop

theorem universalOldToNamedOrder_edge (e : OrdEdge (universalOldOrder q)) :
    uOrderEdge ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onE e) =
      (universalOldToNamedQuotient ρ q u).onE (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u e.1.1)
      (universalOldToNamedOrder_end ρ q u e.1.2)

theorem universalOldToNamedOrder_face (t : OrdTri (universalOldOrder q)) :
    uOrderFace ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onF t) =
      (universalOldToNamedQuotient ρ q u).onF (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u t.1.1)
      (Prod.ext (universalOldToNamedOrder_end ρ q u t.1.2.1)
        (universalOldToNamedOrder_end ρ q u t.1.2.2))

theorem universalOldToNamedQuotient_nerve_chain2
    (c : (uCover (orderCx (QOld (cmpRel (GenusVertex q))))
      (universalSpineOldBase q)).F →₀ ℤ) :
    universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
      cmap (universalOldToNamedOrder ρ q u) (universalNerveChain2 c) := by
  have hsource : chain2 uOrderHom (chain2 uOrderHomInv c) = c := by
    change Finsupp.mapDomain uOrderHom.onF (Finsupp.mapDomain uOrderHomInv.onF c) = c
    rw [← Finsupp.mapDomain_comp]
    have hi : uOrderHom.onF ∘ (uOrderHomInv
        (P := QOld _) (a := universalSpineOldBase q)).onF = id := by
      funext t
      exact homInv_onF_apply uOrderHom Function.bijective_id
        ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
        ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
    rw [hi, Finsupp.mapDomain_id]
  calc
    _ = universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 uOrderHom (chain2 uOrderHomInv c))) := by grind
    _ = _ := by
      rw [← chain2_comp_apply, ← (by
        apply Hom.ext'
        · rfl
        · funext e; exact universalOldToNamedOrder_edge ρ q u e
        · funext t; exact universalOldToNamedOrder_face ρ q u t : uOrderHom.comp (orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)) =
      (universalOldToNamedQuotient ρ q u).comp uOrderHom), chain2_comp_apply]
    _ = _ := by
      rw [universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
      rfl

/-- The entire barycentric source cover maps into the genuine attaching
intersection, before applying the last-vertex projection. -/
def universalPolygonAttachingRealization
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) : namedAttachingCover q ρ u :=
  ⟨universalOldToNamedOrder ρ q u (universalPolygonRealization q σ), by
    rw [universalOldToNamedOrder_end, universalPolygonRealization_end]
    exact ⟨trivial, rfl⟩⟩

theorem universalPolygonAttachingRealization_monotone :
    Monotone (universalPolygonAttachingRealization ρ q u) :=
  (universalOldToNamedOrder_monotone ρ q u).comp (universalPolygonRealization_monotone q)

theorem universalPolygonAttachingRealization_projection
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    qAttachingCoverEnd (namedQuotientBase ρ q u)
      (universalPolygonAttachingRealization ρ q u σ) =
      barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ := by
  have h := qAttachingCoverEnd_spec _
    (universalPolygonAttachingRealization ρ q u σ)
  change _ =
    uOrderEnd (universalOldToNamedOrder ρ q u _) at h
  rw [universalOldToNamedOrder_end, universalPolygonRealization_end] at h
  exact Subtype.ext (congrArg (fun t  => t.1.spx)
    (Sum.inl.inj h))

def universalPolygonToNamedSurface (p : UniversalPolygonCover q) : NamedSurfaceCover ρ q u :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization ρ q u (spx1 p))

theorem universalPolygonToNamedSurface_projection (p : UniversalPolygonCover q) :
    namedSurfaceProjection ρ q u (universalPolygonToNamedSurface ρ q u p) =
      universalPolygonProjection q p := by
  change chainMax _ = _
  rw [universalPolygonAttachingRealization_projection, barycentricMap_spx1, chainMax_spx1]

theorem universalPolygonToNamedSurface_monotone :
    Monotone (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  let T := attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hT := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  let s := universalPolygonAttachingRealization ρ q u (spx2 hpr)
  have hp : universalPolygonToNamedSurface ρ q u p ≤ T s :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_left hpr))
  have hr : universalPolygonToNamedSurface ρ q u r ≤ T s :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_right hpr))
  have he  := by
    apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj hr le_rfl
    rw [universalPolygonToNamedSurface_projection]
    change universalPolygonProjection q r =
      chainMax (qAttachingCoverEnd _
        (universalPolygonAttachingRealization ρ q u _))
    rw [universalPolygonAttachingRealization_projection,
      barycentricMap_spx2]
    letI : DecidableEq (GenusVertex q) := Classical.decEq _
    exact (chainMax_spx2 _).symm
  grind

theorem universalPolygonToNamedSurface_strictMono :
    StrictMono (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  apply lt_of_le_of_ne (universalPolygonToNamedSurface_monotone ρ q u hpr.le)
  intro he
  have hp := congrArg (namedSurfaceProjection ρ q u) he
  rw [universalPolygonToNamedSurface_projection, universalPolygonToNamedSurface_projection] at hp
  exact hpr.ne ((universalPolygonProjection_isPosetCover q).up_inj le_rfl hpr.le hp)

/-- Singleton lifts and general simplex lifts give the same surface sheet
at the maximal original cell. This is stronger than equality after projection. -/
theorem universalPolygonAttachingRealization_lastVertex
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (universalPolygonAttachingRealization ρ q u σ) =
      universalPolygonToNamedSurface ρ q u (chainMax σ) := by
  apply Eq.symm
  apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj (attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    _ (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization_monotone ρ q u (by
    intro p hp
    rw [(by simp_all : p = chainMax σ)]
    exact chainMax_mem σ))) le_rfl
  change namedSurfaceProjection ρ q u
    (universalPolygonToNamedSurface ρ q u _) = _
  rw [universalPolygonToNamedSurface_projection]
  change _ =
    chainMax _
  rw [universalPolygonAttachingRealization_projection]
  erw [chainMax_barycentricMap]

def transportedUniversalPolygonPole : NamedPolygonPole ρ q u :=
  ⟨universalPolygonToNamedSurface ρ q u (universalPolygonPole q).1,
    (universalPolygonToNamedSurface_projection ρ q u _).trans (universalPolygonPole q).2⟩

def transportedUniversalPolygonAttachingChain : Ch (namedAttachingCover q ρ u) :=
  ordNerveChain2 (chain2 (orderCxMap (universalPolygonAttachingRealization ρ q u)
    (universalPolygonAttachingRealization_monotone ρ q u))
      (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)))

theorem transportedUniversalPolygonAttachingChain_mem_inc :
    transportedUniversalPolygonAttachingChain ρ q u ∈ Inc _ := ordNerveChain2_mem_inc _

theorem transportedUniversalPolygonAttachingChain_degree :
    lengthProjection 3 (transportedUniversalPolygonAttachingChain ρ q u) =
      transportedUniversalPolygonAttachingChain ρ q u := ordNerveChain2_lengthProjection _

/-- Exact normalization to the actual lifted degree-one filling, at its
transported pole. No arbitrary nullhomotopy enters this identity. -/
theorem transportedUniversalPolygonAttachingChain_normalized :
    namedAttachingNerveSurfaceChain ρ q u (transportedUniversalPolygonAttachingChain ρ q u) =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u) := by
  let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hF : Monotone F := attachingToSurfaceCover_monotone _
    _ _
  change normalizeOrdChain2 (chain2 (orderCxMap F hF)
    (decodeOrdNerve2 (ordNerveChain2 _))) = _
  rw [decodeOrdNerve2_encode, ← chain2_comp_apply, (by
    apply Hom.ext'
    · funext σ; exact universalPolygonAttachingRealization_lastVertex ρ q u σ
    · funext e
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (universalPolygonAttachingRealization_lastVertex ρ q u _)
    · funext t
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
          (universalPolygonAttachingRealization_lastVertex ρ q u _)) : (orderCxMap F hF).comp
      (orderCxMap _
        (universalPolygonAttachingRealization_monotone ρ q u)) =
      (orderCxMap _
        (universalPolygonToNamedSurface_monotone ρ q u)).comp
          (orderCxMap _ chainMax_monotone)), chain2_comp_apply,
    normalizeOrdChain2_strict_map _ _,
    barycentricChain2_lastVertex]
  exact (by
    rw [(CoveredPolygon.cellularFundamental_unique _ _
        (universalPolygonProjection_isPosetCover q) (universalPolygon q) _ : _ =
        polygonCoverFilling _ _
          (universalPolygonProjection_isPosetCover q) _)]
    exact polygonCoverFilling_map _ _
      _ _
      _ _
      _
      (universalPolygonToNamedSurface_projection ρ q u) _ : chain2 (strictOrderCxMap (universalPolygonToNamedSurface ρ q u)
      (universalPolygonToNamedSurface_strictMono ρ q u)) (universalPolygon q).cellularFundamental =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u))

/-- Any source old-cover chain in the selected polygon class is transported
to the explicit degree-one attaching reference, with an actual old correction. -/
theorem universalOldToNamedQuotient_polygon_reference
    (c : (uCover (orderCx (QOld (cmpRel (GenusVertex q))))
      (universalSpineOldBase q)).F →₀ ℤ)
    (hgeometry : ∃ y ∈ Inc (universalOldOrder q),
      universalNerveChain2 c = universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y) :
    ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y := by
  obtain ⟨y, hy, hcy⟩ := hgeometry
  refine ⟨_,
    by
      apply cmap_mem_incOn_of_maps (universalOldToNamedOrder_monotone ρ q u) _ hy
      intro p
      rw [universalOldToNamedOrder_end]
      trivial, ?_⟩
  rw [universalOldToNamedQuotient_nerve_chain2, hcy, map_add, cmap_bdry,
    ← universalOldToNamedQuotient_nerve_chain2, ← (by
      have he (c : OrdTri _ →₀ ℤ) :
          universalNerveChain2 (chain2 (namedAttachingIntoUniversal q ρ u) c) =
            cmap Subtype.val (ordNerveChain2 c) := by
        rw [namedAttachingIntoUniversal, chain2_comp_apply,
          universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
      change cmap Subtype.val (ordNerveChain2 _) = _
      rw [← he, ← chain2_comp_apply, (by
        apply Hom.ext'
        · rfl
        · funext e
          exact universalOldToNamedOrder_edge ρ q u
            ((orderCxMap _ (universalPolygonRealization_monotone q)).onE e)
        · funext t
          exact universalOldToNamedOrder_face ρ q u
            ((orderCxMap _ (universalPolygonRealization_monotone q)).onF t) : (namedAttachingIntoUniversal q ρ u).comp
          (orderCxMap (universalPolygonAttachingRealization ρ q u)
            (universalPolygonAttachingRealization_monotone ρ q u)) =
          (universalOldToNamedQuotient ρ q u).comp (universalPolygonLift q)),
        chain2_comp_apply]
      rfl : cmap (Subtype.val : namedAttachingCover q ρ u → _)
      (transportedUniversalPolygonAttachingChain ρ q u) =
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (universalOldPolygonChain q)))]

end FiniteChains.Davis.Genus

end
end
section
/-!
Finite-support generation for the actual arbitrary family of genus spines.
The surface filling is chosen in the marked spine before substituting any old
words, with the old geometric class of the explicit degree-one polygon.
B1 is proved by Fox naturality. The actual individual factors embed in
the simultaneous group, so principal generation in those factors implies the
family B2 by group-ring base change. The sole remaining geometric input is the
explicit individual B2 for this marked surface filling.

Written proof terms; this source has not been compiled under the current workflow.
-/

noncomputable section
open scoped Classical

namespace FiniteChains

/-- Fox chain rule for a finite source alphabet and an arbitrary target alphabet. -/
theorem fox_wordHom_chainRule {A B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] (φ : FreeGroup A →* FreeGroup B) (b : B) (w : FreeGroup A) :
    fox b (φ w) = ∑ i : A,
      MonoidAlgebra.mapDomainRingHom ℤ φ (fox i w) * fox b (φ (FreeGroup.of i)) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp
  | inv_of j ih =>
      rw [map_inv]
      simp only [fox_inv, map_neg, map_mul, groupRingMap_grp]
      simp
  | mul v w hv hw =>
      rw [map_mul, fox_mul, hv, hw]
      simp only [fox_mul, map_add, map_mul, groupRingMap_grp, add_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      grind

/-- Transport a genuine filling through a word homomorphism and its induced
quotient homomorphism. No injectivity of the word substitution is required. -/
theorem fox_filling_wordHom {A B J : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] [Fintype J] (σ : J → FreeGroup A)
    (N : Subgroup (FreeGroup B)) [N.Normal]
    (φ : FreeGroup A →* FreeGroup B) (ψ : PresGroup σ →* (FreeGroup B ⧸ N))
    (hψ : ∀ w, ψ (QuotientGroup.mk w) = QuotientGroup.mk (φ w))
    (c : J → MonoidAlgebra ℤ (PresGroup σ)) (w : FreeGroup A)
    (hc : ∀ i, ∑ j, c j * foxMatrixPres σ i j =
      quotRingHom ℤ (relSub σ) (fox i w)) (b : B) :
    (∑ j, MonoidAlgebra.mapDomainRingHom ℤ ψ (c j) *
      quotRingHom ℤ N (fox b (φ (σ j)))) = quotRingHom ℤ N (fox b (φ w)) := by
  let C := MonoidAlgebra.mapDomainRingHom ℤ ψ
  have hcoeff (x : FreeGroupRing A) :
      C (quotRingHom ℤ (relSub σ) x) =
        quotRingHom ℤ N (MonoidAlgebra.mapDomainRingHom ℤ φ x) := by
    change MonoidAlgebra.mapDomainRingHom ℤ ψ
        (MonoidAlgebra.mapDomainRingHom ℤ _ x) =
      MonoidAlgebra.mapDomainRingHom ℤ _
        _
    rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply, (MonoidHom.ext hψ : ψ.comp (QuotientGroup.mk' _) =
        (QuotientGroup.mk' N).comp φ)]
  have hfox v : quotRingHom ℤ N (fox b (φ v)) =
      ∑ i : A, C (quotRingHom ℤ _ (fox i v)) *
        quotRingHom ℤ N (fox b (φ (FreeGroup.of i))) := by
    rw [fox_wordHom_chainRule]
    simp_all
  have hcol j := hfox (σ j)
  rw [hfox w]
  simp_rw [hcol, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  congr 1
  simpa  [map_mul, C, foxMatrixPres] using congrArg C (hc i)

end FiniteChains

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily

/-- The genuine marked surface word, prior to any substitution in a core. -/
def markedSpineSurfaceWord (n : ℕ) [NeZero n] : FreeGroup (MarkedSpineGen n) :=
  commWord (fun x : Fin n × Bool => FreeGroup.of (Sum.inl x)) (finitePairs n)

/-- Choose the degree-one geometric surface class once in the genuine marked
spine. This choice is independent of the core and all substituted words. -/
def markedSpineFilling (n : ℕ) [NeZero n] :
    NamedSpineRel n →₀ MonoidAlgebra ℤ (PresGroup (markedSpineBeta n)) :=
  normalizedMarkedSpineFilling n (normalizedSpineReference n)

@[simp] theorem markedSpineFilling_named_coeff (n : ℕ) [NeZero n] (m : NamedSpineRel n) :
    markedSpineFilling n m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom n)
        (normalizedNamedSpineVector n (normalizedSpineReference n) m) :=
  rfl

variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual marked receiver in an individual substituted factor. -/
def finiteSpineIndividualMarkedHom (s : Sx) :
    PresGroup (markedSpineBeta (q s)) →*
      IndividualGroup ρ (familyFiniteSpineWordBlock q u) s :=
  markedBlockHom (oneRel ρ s) (fun _ : PUnit.{1} => u s)
    (fun _ : PUnit.{1} => markedSpineBeta (q s)) PUnit.unit

/-- The actual marked receiver in the simultaneous substituted group. -/
def finiteSpineFamilyMarkedHom (s : Sx) :
    PresGroup (markedSpineBeta (q s)) →*
      PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s

def finiteSpineIndividualFilling (s : Sx) : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s))
    (map_zero _)

def finiteSpineFamilyFilling (s : Sx) : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s))
    (map_zero _)

include hrho in
theorem finiteSpineFamily_surfaceWord (s : Sx) :
    FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
      (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s
        (markedSpineSurfaceWord (q s))) =
    FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) (ρ (Sum.inr s)) := by
  have hm : (FreeGroup.map (genEmb  s)).comp
      (FreeGroup.map (Sum.inl )) =
      FreeGroup.map (Sum.inl (α := α) (β := Σ s, SpinePresentationGen (q s))) := by
    aesop
  rw [markedSpineSurfaceWord, map_commWord, map_commWord]
  simp
  simp_rw [← MonoidHom.comp_apply, hm]
  rw [← map_commWord, hrho s]

/-- Actual B1 for the arbitrary genus family, with no geometric hypothesis left. -/
theorem finiteSpineFamilyFilling_isFilling :
    IsFillingFS ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)
      (finiteSpineFamilyFilling ρ q u) := by
  have hboundary s i :=
    fox_filling_wordHom (markedSpineBeta _)
      _
      ((FreeGroup.map _).comp
        (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s))
      (finiteSpineFamilyMarkedHom ρ q u s) (fun _ => rfl)
      (markedSpineFilling (q s)) (markedSpineSurfaceWord (q s))
      (fun i => normalizedMarkedSpineFilling_boundary (q s) _
          (normalizedSpineReference_boundary (q s)) i) i
  apply isFillingFS_of_finite_blocks
  · intro s i
    have h := hboundary s (Sum.inl i)
    change (∑ m, _ *
      foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        _ (Sum.inr ⟨s, m⟩)) =
      quotRingHom ℤ _ (fox _
        (FreeGroup.map (genEmb s) _)) at h
    rw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map Sum.inl Sum.inl_injective, ← coeffF_quotRingHom ρ
        _ _] at h
    exact h
  · intro s z
    have h := hboundary s (Sum.inr ⟨s, z⟩)
    change (∑ m, _ *
      foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        _ (Sum.inr ⟨s, m⟩)) =
      quotRingHom ℤ _ (fox _
        (FreeGroup.map (genEmb s) _)) at h
    rw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl)] at h
    exact h

theorem finiteSpineFactor_marked (s : Sx) :
    (finiteSpineFactorToFamily ρ q u hrho s).comp
      (finiteSpineIndividualMarkedHom ρ q u s) = finiteSpineFamilyMarkedHom ρ q u s := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w =>
      change QuotientGroup.mk (FreeGroup.map
        _
        (FreeGroup.map _ _)) = _
      rw [individualGenEmb_block]
      rfl

/-- The reference family filling is the coefficient image of the individual one. -/
theorem finiteSpineFamilyFilling_coeff (s : Sx) (m : NamedSpineRel (q s)) :
    finiteSpineFamilyFilling ρ q u s m =
      finiteSpineFactorRingHom ρ q u hrho s (finiteSpineIndividualFilling ρ q u s m) := by
  change MonoidAlgebra.mapDomainRingHom ℤ _
      _ =
    MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _
        _)
  rw [mapDomainRingHom_comp_apply, finiteSpineFactor_marked]

/-- The actual internal Fox matrix commutes with the individual factor inclusion. -/
theorem finiteSpineFactor_internalMatrix (s : Sx) (z : SpinePresentationGen (q s))
    (m : NamedSpineRel (q s)) :
    foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    finiteSpineFactorRingHom ρ q u hrho s
      (foxMatrixPres (substPresF (oneRel ρ s)
        (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) := by
  rw [(by
    convert foxMatrix_markedBlock_internal ρ u (fun t => markedSpineBeta _) s z m using 1 <;> rfl : foxMatrixPres _
      _ _ =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
        _), (by
    convert foxMatrix_markedBlock_internal (oneRel ρ s)
        (fun _  => u s) (fun _  => markedSpineBeta _)
        PUnit.unit z m using 1 <;> rfl : foxMatrixPres _
      (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s)
        (foxMatrixPres (markedSpineBeta (q s)) (Sum.inr z) m))]
  change _ = MonoidAlgebra.mapDomainRingHom ℤ _
    _
  rw [mapDomainRingHom_comp_apply, finiteSpineFactor_marked]

/-- The remaining geometric statement, over each actual individual substituted
group and with the fixed genuine marked-surface coefficients. -/
def FiniteSpineIndividualB2 : Prop :=
  ∀ (s : Sx) (v : NamedSpineRel (q s) →
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s)),
    (∀ z : SpinePresentationGen (q s), ∑ m, v m *
      foxMatrixPres (substPresF (oneRel ρ s)
        (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) = 0) →
    ∃ r, ∀ m, v m = r * finiteSpineIndividualFilling ρ q u s m

/-- Actual arbitrary-family finite-support generation, with B1 and injection
fully discharged. Only the concrete individual B2 remains as an input. -/
theorem finiteSpineFamily_fsGenerates (hB2 : FiniteSpineIndividualB2 ρ q u)
    (x : (Jr ⊕ (Σ s, NamedSpineRel (q s))) →₀
      MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    (hx : coverSecondBoundary (relSub (substPresF ρ (familyFiniteSpineWordBlock q u)))
      (substPresF ρ (familyFiniteSpineWordBlock q u)) x = 0) :
    x ∈ Submodule.span
      (MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
      {v | ∃ y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ),
        coverSecondBoundary (relSub ρ) ρ y = 0 ∧
        v = fsCellsF ρ (familyFiniteSpineWordBlock q u)
          (familyFiniteSpineWordBlock_filled ρ q u hrho)
          (finiteSpineFamilyFilling ρ q u) y} :=
  fsGenerates_familySubst ρ _
    _ _
    (finiteSpineFamilyFilling_isFilling ρ q u hrho)
    (by
      apply blockSurfaceGeneratesFS_of_finite_blocks
      intro s v hv
      obtain ⟨r, hr⟩ := principal_cycles_baseChange
        (finiteSpineFactorToFamily ρ q u hrho s)
        (finiteSpineFactorToFamily_injective ρ q u hrho s)
        (fun z m => foxMatrixPres (substPresF (oneRel ρ s)
          (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s))
          (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩))
        (finiteSpineIndividualFilling ρ q u s) (hB2 s) v (by
          intro z
          simpa  [finiteSpineFactor_internalMatrix ρ q u hrho,
            finiteSpineFactorRingHom] using hv z)
      refine ⟨r, fun m => ?_⟩
      rw [finiteSpineFamilyFilling_coeff ρ q u hrho]
      exact hr m)
    (familyFiniteSpineWordBlock_injective ρ q u hrho) x hx

end FiniteChains.Davis.Genus

end
end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
/-! Sheetwise marking coefficients survive the actual lower-lift / chainMax
map and order normalization. Written proof terms; no Lean run performed. -/
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedSurfaceForward : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

theorem namedSurfaceForward_monotone : Monotone (namedSurfaceForward q ρ u) :=
  attachingToSurfaceCover_monotone _
    _ _

abbrev namedAttachingSurfaceChain1 :=
  attachingSurfaceChain1 (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

abbrev namedAttachingDeckHom (g : QuotientMarkingGroup q ρ u) :=
  orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone

theorem exists_referenceMarkingFirst (i : Fin q × Bool) :
    ∃ e : OrdEdge (namedAttachingCover q ρ u),
      ∃ p : List (OrdEdge (namedAttachingCover q ρ u) × Bool),
        namedAttachingMarkingPath q ρ u hrho 1 i = (e, true) :: p ∧
        e.1.1 = namedAttachingReference q ρ u hrho 1 ∧
        (namedAttachingProjection q ρ u).onE e = markingFirstEdge q i ∧
        mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
  have hm := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).2
  rw [gSig_first_edge] at hm
  cases hp : namedAttachingMarkingPath q ρ u hrho 1 i with
  | nil =>
      simp_all
  | cons a p =>
      have hm' : ((namedAttachingProjection q ρ u).onE a.1, a.2) =
          (markingFirstEdge q i, true) ∧
          mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
        simp_all [mapPath]
      have hs := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).1
      all_goals aesop

def referenceMarkingFirst (i : Fin q × Bool) : OrdEdge (namedAttachingCover q ρ u) :=
  Classical.choose (exists_referenceMarkingFirst q ρ u hrho i)

def referenceMarkingTail (i : Fin q × Bool) :
    List (OrdEdge (namedAttachingCover q ρ u) × Bool) :=
  Classical.choose (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

theorem referenceMarkingFirst_spec (i : Fin q × Bool) :
    namedAttachingMarkingPath q ρ u hrho 1 i =
        (referenceMarkingFirst q ρ u hrho i, true) :: referenceMarkingTail q ρ u hrho i ∧
      (referenceMarkingFirst q ρ u hrho i).1.1 = namedAttachingReference q ρ u hrho 1 ∧
      (namedAttachingProjection q ρ u).onE (referenceMarkingFirst q ρ u hrho i) =
        markingFirstEdge q i ∧
      mapPath (namedAttachingProjection q ρ u) (referenceMarkingTail q ρ u hrho i) =
        markingTail q i :=
  Classical.choose_spec (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

def allNamedAttachingMarkingPath (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  mapPath (namedAttachingDeckHom q ρ u g) (namedAttachingMarkingPath q ρ u hrho 1 i)

def allNamedAttachingFirst (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  (namedAttachingDeckHom q ρ u g).onE (referenceMarkingFirst q ρ u hrho i)

def allNamedAttachingTail (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  mapPath (namedAttachingDeckHom q ρ u g) (referenceMarkingTail q ρ u hrho i)

theorem allNamedAttachingMarkingPath_cons (g : QuotientMarkingGroup q ρ u)
    (i : Fin q × Bool) :
    allNamedAttachingMarkingPath q ρ u hrho g i =
      (allNamedAttachingFirst q ρ u hrho g i, true) :: allNamedAttachingTail q ρ u hrho g i := by
  simp [allNamedAttachingMarkingPath, allNamedAttachingFirst, allNamedAttachingTail, mapPath, referenceMarkingFirst_spec]

theorem allNamedAttachingFirst_lastEndpoints (g : QuotientMarkingGroup q ρ u)
    (i : Fin q × Bool) :
    (namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1),
      namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2)) =
      (markingBaseCell q, markingBedCell q i false) := by
  have he := (referenceMarkingFirst_spec q ρ u hrho i).2.2.1
  have hs := congrArg (fun e : MarkingSurfaceEdge q => e.1.1) he
  have ht := congrArg (fun e : MarkingSurfaceEdge q => e.1.2) he
  change qAttachingCoverEnd _
    _ = _ at hs
  change qAttachingCoverEnd _
    _ = _ at ht
  change (chainMax (qAttachingCoverEnd _
      (namedAttachingDeck ρ q u g _)),
    chainMax (qAttachingCoverEnd _
      (namedAttachingDeck ρ q u g _))) = _
  rw [namedAttachingDeck_projection, namedAttachingDeck_projection, hs, ht]
  simp  [markingFirstEdge, markingBaseFlag]

def allNamedSurfaceFirst (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    StrictOrdEdge (NamedSurfaceCover ρ q u) :=
  ⟨(namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1,
      namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2),
    by
      apply lt_of_le_of_ne ((namedSurfaceForward_monotone q ρ u)
        (allNamedAttachingFirst q ρ u hrho g i).2)
      intro he
      have hp := allNamedAttachingFirst_lastEndpoints q ρ u hrho g i
      have hs := congrArg Prod.fst hp
      have ht := congrArg Prod.snd hp
      have hh := congrArg (namedSurfaceProjection ρ q u) he
      dsimp only at hs ht
      rw [hs, ht] at hh
      cases hh⟩

theorem allNamedSurfaceFirst_source (g : QuotientMarkingGroup q ρ u)
    (i : Fin q × Bool) :
    (allNamedSurfaceFirst q ρ u hrho g i).1.1 =
      namedSurfaceDeck ρ q u g
        (namedSurfaceForward q ρ u (namedAttachingReference q ρ u hrho 1)) := by
  change namedSurfaceForward q ρ u
      (namedAttachingDeck ρ q u g _) = _
  rw [(referenceMarkingFirst_spec q ρ u hrho i).2.1]
  exact namedAttachingToSurface_deck ρ q u g _

theorem allNamedSurfaceFirst_target_projection (g : QuotientMarkingGroup q ρ u)
    (i : Fin q × Bool) :
    namedSurfaceProjection ρ q u (allNamedSurfaceFirst q ρ u hrho g i).1.2 =
      markingBedCell q i false :=
  congrArg Prod.snd (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)

theorem markingTail_lastEndpoints_avoids (i j : Fin q × Bool)
    (a : MarkingSurfaceEdge q × Bool) (ha : a ∈ markingTail q j) :
    (chainMax a.1.1.1, chainMax a.1.1.2) ≠
      (markingBaseCell q, markingBedCell q i false) := by
  simp  [markingTail] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingBedBaseFlag, markingBedMidFlag, markingMidFlag, markingBaseFlag,
      markingBaseCell, markingBedCell, markingMidCell]
  all_goals grind

def allNamedAttachingMarkingChains :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (allNamedAttachingMarkingPath q ρ u hrho x.1 x.2))

def allNamedSurfaceMarkingChains :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  (normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
    (allNamedAttachingMarkingChains q ρ u hrho)

theorem allNamedSurfaceMarkingChains_coefficient
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ)
    (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    allNamedSurfaceMarkingChains q ρ u hrho c (allNamedSurfaceFirst q ρ u hrho g i) = c (g, i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      change normalizedWeakChain1To _ _
        (allNamedAttachingMarkingChains q ρ u hrho (Finsupp.single x n)) _ = _
      rw [allNamedAttachingMarkingChains, Finsupp.linearCombination_single ℤ, map_zsmul,
        Finsupp.smul_apply, allNamedAttachingMarkingPath_cons,
        normalizedWeakChain1To_positive_first_coefficient _ _ _ _
          (allNamedSurfaceFirst q ρ u hrho x.1 x.2) _ rfl
          fun a ha => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
            intro he
            have hp := (congrArg (fun z  =>
              (namedSurfaceProjection ρ q u z.1, namedSurfaceProjection ρ q u z.2)) he).trans
                (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)
            change (chainMax (qAttachingCoverEnd _
                (namedAttachingDeck ρ q u x.1 b.1.1.1)),
              chainMax (qAttachingCoverEnd _
                (namedAttachingDeck ρ q u x.1 b.1.1.2))) = _ at hp
            rw [namedAttachingDeck_projection, namedAttachingDeck_projection] at hp
            exact markingTail_lastEndpoints_avoids q i x.2 _ (by
              rw [← (referenceMarkingFirst_spec q ρ u hrho x.2).2.2.2]
              exact List.mem_map.mpr ⟨b, hb, rfl⟩) hp]
      have hinj := (by
        intro x y h
        have hs := congrArg (fun e  => e.1.1) h
        rw [allNamedSurfaceFirst_source, allNamedSurfaceFirst_source] at hs
        have hg' : x.1 = y.1 := deckV_injective_in_group _
          _ (congrArg (fun v  => v.1.1) hs)
        have ht := congrArg (fun e  =>
          namedSurfaceProjection ρ q u e.1.2) h
        rw [allNamedSurfaceFirst_target_projection, allNamedSurfaceFirst_target_projection] at ht
        have hi := congrArg (fun z  => (z.1, z.2.1)) (Cell.bed.inj ht)
        grind : Function.Injective (fun x : QuotientMarkingGroup q ρ u × (Fin q × Bool) =>
      allNamedSurfaceFirst q ρ u hrho x.1 x.2))
      have heq : allNamedSurfaceFirst q ρ u hrho x.1 x.2 =
          allNamedSurfaceFirst q ρ u hrho g i ↔ x = (g, i) := by
        constructor
        · exact @hinj x (g, i)
        grind
      aesop

theorem allNamedSurfaceMarkingChains_injective :
    Function.Injective (allNamedSurfaceMarkingChains q ρ u hrho) := by
  intro c d he
  ext x
  simpa  [allNamedSurfaceMarkingChains_coefficient] using (congrArg (fun z  =>
    z (allNamedSurfaceFirst q ρ u hrho x.1 x.2)) he)

theorem namedAttachingIntoUniversal_chain1_injective :
    Function.Injective (chain1 (namedAttachingIntoUniversal q ρ u)) := by
  apply Finsupp.mapDomain_injective
  intro e f h
  have he := uOrderEdge_injective h
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg (fun d => d.1.1) he))
    (Subtype.ext (congrArg (fun d => d.1.2) he))

theorem allNamedAttachingMarkingChains_image
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    chain1 (namedAttachingIntoUniversal q ρ u) (allNamedAttachingMarkingChains q ρ u hrho c) =
      allQuotientSurfaceMarkingChains q ρ u c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      simp  [allNamedAttachingMarkingChains, allQuotientSurfaceMarkingChains,
        liftedMarkingChainMap]
      erw [Finsupp.linearCombination_single ℤ]
      apply congrArg _
      unfold allNamedAttachingMarkingPath
      rw [mapPath, pathChain_map]
      change chain1 _
        (chain1 _
          _) = _
      rw [namedAttachingIntoUniversal_chain1_deck, (by
        change Finsupp.mapDomain _ _ = _
        rw [← pathChain_map]
        change pathChain (mapPath _
          _) = _
        rw [namedAttachingMarkingPath_image]
        rfl : chain1 _
          (pathChain _) =
          pathChain (uLiftPath
            _
            (quotientCylinderVertex q ρ u)))]
      simpa  [quotientSurfaceMarking_first_edge, allQuotientMarkingVertex] using
        univDeck_pathChain 
          _ x.1 _ (by
        exact isPath_mapPath _ (surfaceOldMarking_isPath q x.2) : IsPath _
          _
          (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
          _
          _)

theorem namedSurfaceMarkingChains_factor
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
        (namedAttachingMarkingChains q ρ u hrho c) =
      allNamedSurfaceMarkingChains q ρ u hrho
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := congrArg
    _
    (by
      apply namedAttachingIntoUniversal_chain1_injective q ρ u
      rw [namedAttachingMarkingChains_image, allNamedAttachingMarkingChains_image,
        quotientSurfaceMarkingChains_factor])

theorem allNamedAttachingMarkingChains_translate (g : QuotientMarkingGroup q ρ u)
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allNamedAttachingMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (namedAttachingDeckHom q ρ u g) (allNamedAttachingMarkingChains q ρ u hrho c) := by
  apply namedAttachingIntoUniversal_chain1_injective q ρ u
  rw [allNamedAttachingMarkingChains_image, namedAttachingIntoUniversal_chain1_deck,
    allNamedAttachingMarkingChains_image, allQuotientSurfaceMarkingChains_translate]

theorem namedSurfaceForward_deck_square (g : QuotientMarkingGroup q ρ u) :
    (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
        (namedAttachingDeckHom q ρ u g) =
      (orderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).monotone).comp
        (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)) := by
  apply Hom.ext'
  · funext p
    exact namedAttachingToSurface_deck ρ q u g p
  · funext e
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g e.1.1)
      (namedAttachingToSurface_deck ρ q u g e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.1)
      (Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.2.1)
        (namedAttachingToSurface_deck ρ q u g t.1.2.2))

theorem allNamedSurfaceMarkingChains_translate (g : QuotientMarkingGroup q ρ u)
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (allNamedSurfaceMarkingChains q ρ u hrho c) := by
  change normalizeOrdChain1
    (chain1 (orderCxMap _ _)
      _) = _
  rw [allNamedAttachingMarkingChains_translate, ← chain1_comp_apply,
    namedSurfaceForward_deck_square, chain1_comp_apply,
    normalizeOrdChain1_strict_map _
      _]
  rfl

theorem allNamedSurfaceMarkingChains_multiply
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (allNamedSurfaceMarkingChains q ρ u hrho c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      rw [(by
        simp [ReceivedTree.multiplyCellChain] : ReceivedTree.multiplyCellChain c _ =
          n • ReceivedTree.translateCellChain g c), map_zsmul, allNamedSurfaceMarkingChains_translate]
      simp

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Comparison of the controlled and chosen cap fillings modulo actual three-boundaries. -/
variable (q : ℕ) [NeZero q]

theorem rootedBaseCapFilling_hurewicz_eq (x : Fin q × Bool) :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x) =
    hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) := by
  have haux (a : QCube _)
      (ha : _ =
        fullCubeMarkBase q) :
      hurewicz _ a (fullCubeCoverCapChain q x (UV.base (orderCx _) a) ha) =
        hurewicz _ _ (fullCubeBaseCapChain q x) := by
    have he : a = fullCubeMarkBase q := ha
    subst a
    rfl
  unfold rootedBaseCapFilling SpanningTree.mappedTreeReference
  simp  [← markedSpineTree_root q]
  grind

def controlledAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)

def controlledAugmentedChain2 :
    ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
      ((orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (controlledAugmentedFace q)

/-- Replacing all chosen cap fillings by controlled fillings changes the comparison
only by an ordinary three-boundary. -/
theorem augmentedComparison_difference_boundary3 (c : (cappedSpineCx q).F →₀ ℤ) :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedChain2 q c - controlledAugmentedChain2 q c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add c d hc hd =>
      obtain ⟨y, hy⟩ := hc
      obtain ⟨z, hz⟩ := hd
      refine ⟨y + z, ?_⟩
      erw [map_add, hy, hz, map_add, map_add]
      abel
  | single f n =>
      obtain f | x := f
      · refine ⟨0, ?_⟩
        simp [rootedAugmentedChain2, controlledAugmentedChain2,
          rootedAugmentedFace, controlledAugmentedFace]
      · obtain ⟨y, hy⟩ := (by
        change ∃ y, ordBoundary3 y =
          hurewicz _ _
            _ - _
        erw [rootedBaseCapFilling_hurewicz_eq]
        apply projected_fillings_difference_boundary3
        erw [fullCubeCoverCapChain_boundary, controlledCoverCap_boundary] : ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedFace q (.inr x) -
        hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x))
        refine ⟨n • y, ?_⟩
        erw [map_smul, hy, Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_sub]
        rfl

/-- The controlled comparison of every actual capped-cover cycle is a three-boundary. -/
theorem controlledAugmentedCycle_boundary3 (c : (cappedTreeCover q).F →₀ ℤ)
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = controlledAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨y, hy⟩ := rootedAugmentedCycle_boundary3 q c hc
  obtain ⟨z, hz⟩ := augmentedComparison_difference_boundary3 q
    (Finsupp.mapDomain Prod.snd c)
  refine ⟨y - z, ?_⟩
  simp_all

/-! Cap coefficients of actual capped-cover cycles bound on the actual genus surface. -/
theorem cornerSurfaceChain2_oldToFullCube
    (c : (orderCx (QOld (cmpRel (GenusVertex q)))).F →₀ ℤ) :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (chain2 (oldToFullCube q) c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single f n =>
      change chain1 _ (cornerChain2 _
        (Finsupp.mapDomain _ _)) = 0
      erw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
      simp [cornerTriangleEdge, (oldToFullCube_face_ne_corner q f)]

def capSurfaceFace : (cappedSpineCx q).F →
    (orderCx (NeSpx (cmpRel (GenusVertex q)))).E →₀ ℤ
  | .inl _ => 0
  | .inr x => pathChain (gSig q (x.1.val, x.2))

def capSurfaceChain2 : ((cappedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    ((orderCx (NeSpx (cmpRel (GenusVertex q)))).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (capSurfaceFace q)

theorem cornerSurfaceChain2_controlledAugmentedChain2 (c : (cappedSpineCx q).F →₀ ℤ) :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (controlledAugmentedChain2 q c) =
      capSurfaceChain2 q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single f n =>
      erw [Finsupp.linearCombination_single, map_smul,
        Finsupp.linearCombination_single]
      apply congrArg _
      obtain f | x := f
      · have h := cornerSurfaceChain2_oldToFullCube q
          (Finsupp.single (((genusSpineToOld q).comp (componentIncl _ _)).onF f) 1)
        aesop
      · exact (by
        erw [controlledCoverCap_hurewicz, map_add, cornerSurfaceChain2_oldToFullCube,
          cornerSurfaceChain2_surfaceCornerFan, zero_add] : cornerSurfaceChain2 (cmpRel (GenusVertex q))
      (hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)) =
        pathChain (gSig q (x.1.val, x.2)))

open PresModel
/-! Explicit integral characters separating the actual genus marking loops. -/
def characterRel : Empty ⊕ PUnit → FreeGroup (ℕ × Bool) := fun _ => 1
def characterA (h : ℕ) : ℕ × Bool := (h, false)
def characterB (h : ℕ) : ℕ × Bool := (h, true)
def characterGen (x : ℕ × Bool) : Multiplicative ((ℕ × Bool) →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.single x 1)

omit [NeZero q] in
theorem characterRel_read (j : Empty ⊕ PUnit) :
    wordVal characterGen (genusNonemptyW characterRel characterA characterB q j) = 1 := by
  obtain j | j := j
  · exact j.elim
  · erw [show genusNonemptyW _ _ _ q (.inr _) = surfWord _ _ q from rfl, wordVal, mk_surfWord, map_commWord]
    simp [commWord, mul_comm]

def surfaceCharacterCocycle :
    OrdCocycle (NeSpx (cmpRel (GenusVertex q))) (Multiplicative ((ℕ × Bool) →₀ ℤ)) :=
  (presCoc (genusNonemptyW characterRel characterA characterB q) characterGen
    (characterRel_read q)).comap
      (genusNonemptyAtt characterRel characterA characterB q)
      (genusNonemptyAtt characterRel characterA characterB q).monotone

/-- This explicit surface cocycle evaluates each actual marking to its distinct basis vector. -/
theorem surfaceCharacterCocycle_gSig (x : Fin q × Bool) :
    (surfaceCharacterCocycle q).readPath (gSig q (x.1.val, x.2)) =
      Multiplicative.ofAdd (Finsupp.single (x.1.val, x.2) (1 : ℤ)) := by
  erw [surfaceCharacterCocycle, OrdCocycle.comap_readPath]
  have h := (presCoc (genusNonemptyW characterRel characterA characterB q) characterGen
    (characterRel_read q)).readPath_htpy
      (genusNonempty_hread characterRel characterA characterB q PUnit.unit.{1} (x.1.val, x.2))
  simp only [List.nil_append, revPath_nil, List.append_nil] at h
  erw [h]
  have hl : genusLw characterA characterB q PUnit.unit.{1} (x.1.val, x.2) =
      [((x.1.val, x.2), true)] := by
    obtain ⟨i, b⟩ := x
    cases b <;>
      simp [genusLw, sLet, Nat.mod_eq_of_lt i.isLt, characterA, characterB,
        show (4 * i.val + 1) / 4 = i.val from by omega]
  erw [hl]
  change reading _ characterGen (characterRel_read q) (genClass _ (x.1.val, x.2)) = _
  exact reading_genClass _ _ _ _

/-- Evaluating this character extracts precisely the coefficient of each actual cap face. -/
theorem surfaceCharacter_capSurfaceChain2 (c : (cappedSpineCx q).F →₀ ℤ)
    (x : Fin q × Bool) :
    (surfaceCharacterCocycle q).chain1 (capSurfaceChain2 q c) (x.1.val, x.2) =
      c (.inr x) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, Finsupp.add_apply, hc, hd, Finsupp.add_apply]
  | single f n =>
      erw [capSurfaceChain2, Finsupp.linearCombination_single, LinearMap.map_smul]
      obtain f | z := f
      · simp [capSurfaceFace]
      · change (n • (surfaceCharacterCocycle q).chain1
          (pathChain (gSig q (z.1.val, z.2)))) (x.1.val, x.2) = _
        erw [OrdCocycle.chain1_pathChain, surfaceCharacterCocycle_gSig]
        change (n • Finsupp.single (z.1.val, z.2) (1 : ℤ)) (x.1.val, x.2) =
          (Finsupp.single (Sum.inr z) n :
            ((markedSpineCx q).F ⊕ (Fin q × Bool)) →₀ ℤ) (Sum.inr x)
        simp [Finsupp.single_apply, Prod.ext_iff, Fin.ext_iff]

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Reduction of capped-cover augmentation to actual old spine faces. -/
variable (q : ℕ) [NeZero q]

theorem controlledAugmentedChain2_old (d : (markedSpineCx q).F →₀ ℤ) :
    controlledAugmentedChain2 q (Finsupp.mapDomain Sum.inl d) =
      chain2 (markedSpineToFullCube q) d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => erw [Finsupp.mapDomain_add, map_add, hc, hd, map_add]
  | single f n =>
      erw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
      change n • Finsupp.single _ 1 =
        _
      simp

open Nerve
/-! Actual old-spine and total capped-cover augmentation vanishing, with all dependencies proved. -/

/-- The complete augmentation of every actual capped-cover two-cycle is zero. This
includes all old spine faces as well as the previously proved cap coefficients. -/
theorem cappedCoverCycle_total_augmentation_zero
    (c : (cappedTreeCover q).F →₀ ℤ) (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    Finsupp.mapDomain Prod.snd c = 0 := by
  obtain ⟨d, hd, h, hy⟩ := (by
    obtain ⟨d, hd, y, hy⟩ := (by
      obtain ⟨d, hd⟩ := (by
        refine ⟨(Finsupp.mapDomain Prod.snd c).comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
        apply Finsupp.mapDomain_comapDomain _ Sum.inl_injective
        intro f hf
        obtain f | x := f
        · simp
        · exact False.elim ((Finsupp.mem_support_iff.mp hf) (by
          obtain ⟨d, hd⟩ := (by
            obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
            refine ⟨-cornerSurfaceChain3 _ y, ?_⟩
            erw [map_neg, ← cornerSurfaceChain2_ordBoundary3, hy,
              cornerSurfaceChain2_controlledAugmentedChain2] : ∃ d : (orderCx (NeSpx (cmpRel (GenusVertex q)))).F →₀ ℤ,
              Comb.bdry2 _ d = capSurfaceChain2 q (Finsupp.mapDomain Prod.snd c))
          have h := (surfaceCharacterCocycle q).chain1_bdry2 d
          erw [hd] at h
          have he := congrArg (fun z : (ℕ × Bool) →₀ ℤ => z (x.1.val, x.2)) h
          simpa only [surfaceCharacter_capSurfaceChain2, Finsupp.zero_apply] using he : Finsupp.mapDomain Prod.snd c (.inr x) = 0)) : ∃ d : (markedSpineCx q).F →₀ ℤ, Finsupp.mapDomain Sum.inl d = (Finsupp.mapDomain Prod.snd c))
      obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
      refine ⟨d, hd, y, ?_⟩
      erw [← hd, controlledAugmentedChain2_old] at hy
      exact hy : ∃ d : (markedSpineCx q).F →₀ ℤ,
        Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
        ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
          ordBoundary3 y = chain2 (markedSpineToFullCube q) d)
    have hp : Comb.bdry2 (cappedSpineCx q) (Finsupp.mapDomain Prod.snd c) = 0 := by
      let f : Hom (cappedTreeCover q) _ :=
        SpanningTree.treeCoverProj (cappedSpineTree q) _ _
      change Comb.bdry2 _ (chain2 f c) = 0
      erw [bdry2_chain2, hc, map_zero]
    erw [← hd] at hp
    change Comb.bdry2 _ (chain2 (cappedSpineIncl q) d) = 0 at hp
    erw [bdry2_chain2] at hp
    have hzero : Comb.bdry2 _ d = 0 := by
      convert hp using 1 <;>
        simp only [chain1, cappedSpineIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id]
    grind : ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
        ordBoundary3 y = chain2 (markedSpineToFullCube q) d)
  rw [← hd, (by
    let c : StrictOrdTri (GenusSpineCell q) →₀ ℤ := chain2 (componentIncl (genusSpineCx q) (spineBase q)) d
    have hc : Comb.bdry2 (genusSpineCx q) c = 0 :=
      (bdry2_chain2 _ _).trans ((congrArg _ h).trans (map_zero _))
    suffices c = 0 from Finsupp.mapDomain_injective (componentIncl_injective_onF _)
      (this.trans Finsupp.mapDomain_zero.symm)
    have : Nonempty (GenusVertex q) := ⟨cV _ (cyc _ 0)⟩
    obtain ⟨y, hy⟩ := hy
    let z := ordNerveChain2 (ordStrictInclusion2 c)
    have hz : z ∈ Inc _ := ordNerveChain2_mem_inc _
    have h1 : Nerve.bdry (ordNerveChain3 y) = cmap Subtype.val (cmap (genusSpineCellToOld q) z) := by
      rw [← ordNerveChain2_ordBoundary3, hy, markedSpineToFullCube, chain2_comp_apply,
        chain2_comp_apply, genusSpineToOld, chain2_comp_apply, oldToFullCube, ordNerveChain2_chain2,
        ordNerveChain2_chain2]
      rfl
    have hb : Nerve.bdry z = 0 := (ordNerveChain2_cycle_iff _).2
      ((bdry2_chain2 (strictOrderIncl _) _).trans ((congrArg _ hc).trans (map_zero _)))
    refine genus_covered_spine_chain_zero_of_boundary q (f := id) ⟨monotone_id, Function.surjective_id,
      fun _ b hy => ⟨b, ⟨hy, rfl⟩, fun _ hz => hz.2⟩, fun _ b hy => ⟨b, ⟨hy, rfl⟩, fun _ hz => hz.2⟩⟩ c
      (boundary_reflection_of_upper_section truncatedCellRetraction oldCellIncl
        truncatedCellRetraction_monotone oldCellIncl_monotone truncatedCell_le_retraction _
        (cmap_mem_inc_of_monotone monotone_subtypeVal hz) ((cmap_bdry _ _).symm.trans ((congrArg _ hb).trans (map_zero _))) ?_)
    rw [cmap_comp]
    exact qOld_bounds (cmap_mem_inc_of_monotone (genusSpineCellToOld_monotone q) hz)
      ⟨_, ordNerveChain3_mem_inc y, h1⟩ : d = 0), Finsupp.mapDomain_zero]

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
/-! Cockcroftness of the actual capped spine, with no geometric input premise. -/
variable (q : ℕ) [NeZero q]

/-- The genuine capped presentation is Cockcroft. -/
theorem cappedSpinePresentation_isCockcroft :
    _root_.FiniteChains.IsCockcroft (cappedSpinePresentation q) := by
  apply (coverCycles_cockcroft_iff _).mp
  intro c hc
  exact cappedCoverCycle_total_augmentation_zero q c
    (by
      let T := cappedSpineTree q
      let N := relSub (cappedSpinePresentation q)
      have hN : ∀ f, SpanningTree.treeRel T f ∈ N := by
        intro f
        erw [cappedSpineTree_rel]
        exact rel_mem_relSub _ f
      exact SpanningTree.treeChain_eq_zero (T := T) (N := N) (hN := hN)
        (SpanningTree.support_isTree_of_piE_eq_zero  (N := N) (by
        erw [SpanningTree.piE_bdry2 (hN := hN)]
        have hrel  :=
          cappedSpineTree_rel q
        change Finsupp.linearCombination ℤ
          _ c = 0
        aesop))
        (Comb.bdry1_bdry2 (X := cappedTreeCover q) c))

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open BlockFamily
open scoped Classical
/-! B3 for the actual terminal presentation.  The stable generators are capped,
the original core is retained, and every extra relation is replaced by its actual
named-spine block.  The quotient by the capped core is the wedge of the genuine
capped spines, with the marking cells carrying the opposite orientation.
No collapse map, Hurewicz injection or block Cockcroftness is assumed.
Written proof terms; not compiled in the current proof-first workflow. -/

variable {A K M S : Type} [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S]
  (core : M → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-- The original core together with one disk on each stable generator. -/
def terminalSpineCore : M ⊕ K → FreeGroup (A ⊕ K) :=
  corePres core (fun k => FreeGroup.of (Sum.inr k))

/-- Each new internal generator belongs to exactly one spine. -/
def terminalSpineGen (s : S) (z : SpinePresentationGen (q s)) :
    (A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)) := Sum.inr ⟨s, z⟩

/-- Actual substituted relators, written out to retain their orientation. -/
def terminalSpineExtra : (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)))
  | ⟨s, .inl f⟩ => FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
      (spinePresentation (q s) f)
  | ⟨s, .inr x⟩ => FreeGroup.map Sum.inl (u s x) *
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
        (spinePresentationMarkedWord (q s) x))⁻¹

/-- Q after capping the stable generators, with caps placed next to the core. -/
def terminalSpinePres : (M ⊕ K) ⊕ (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  corePres (terminalSpineCore (K := K) core) (terminalSpineExtra q u)

def terminalNamedWordMap (s : S) : FreeGroup (NamedSpineGen (q s)) →*
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
    ((blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
      (fun _ => u s) PUnit.unit).comp (FreeGroup.map Sum.swap))

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalNamedWordMap_old (s : S)
    (w : FreeGroup (SpinePresentationGen (q s))) :
    terminalNamedWordMap q u s (FreeGroup.map Sum.inl w) =
      FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) w := by
  have h : (terminalNamedWordMap q u s).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (terminalSpineGen   q s) := by
    aesop
  exact DFunLike.congr_fun h w

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalNamedWordMap_mark (s : S) (x : Fin (q s) × Bool) :
    terminalNamedWordMap q u s (FreeGroup.of (Sum.inr x)) =
      FreeGroup.map Sum.inl (u s x) := by
  change FreeGroup.map _
    (blockSubst (Zt := fun _  => _)
      (fun _ => u s) PUnit.unit (FreeGroup.map Sum.swap (FreeGroup.of _))) = _
  simp  
  have h : (FreeGroup.map (genEmb  s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl : A ⊕ K → _ ⊕ (Σ s, SpinePresentationGen (q s))) := by
    aesop
  exact DFunLike.congr_fun h _

/-- The target is the actual wedge of genuine capped-spine presentations. -/
def terminalSpineWedge : (Σ s, NamedSpineRel (q s)) →
    FreeGroup (Σ s, SpinePresentationGen (q s)) :=
  sigmaWedgeRel (fun s => cappedSpinePresentation (q s))

def terminalSpineReverse : (Σ s, NamedSpineRel (q s)) → Bool
  | ⟨_, .inl _⟩ => false
  | ⟨_, .inr _⟩ => true

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpineGen_drop (s : S)
    (w : FreeGroup (SpinePresentationGen (q s))) :
    CoreSignedCollapse.dropCore
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) w) =
      FreeGroup.map (Sigma.mk s) w := by
  have h : (CoreSignedCollapse.dropCore ).comp
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)) =
      FreeGroup.map (Sigma.mk (β := fun s => SpinePresentationGen _) s) := by
    aesop
  exact DFunLike.congr_fun h w

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpine_collapse_word (p : Σ s, NamedSpineRel (q s)) :
    CoreSignedCollapse.dropCore (terminalSpineExtra q u p) =
      if terminalSpineReverse q p then (terminalSpineWedge q p)⁻¹
        else terminalSpineWedge q p := by
  obtain ⟨s, f | x⟩ := p
  · exact terminalSpineGen_drop q s _
  · change CoreSignedCollapse.dropCore
      (_ *
        _) =
      (FreeGroup.map _ (spinePresentationMarkedWord _ x))⁻¹
    rw [map_mul, map_inv, CoreSignedCollapse.dropCore_map_inl,
      terminalSpineGen_drop, one_mul]

/-- The presentation just before rule 3: retain the core and replace the
specified products of commutators. -/
def terminalSpineSource : M ⊕ S → FreeGroup (A ⊕ K) :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m))
    (fun s => commWord (u s) (finitePairs (q s)))

/-- The actual simultaneous rule-3 target, before the stable generators are capped. -/
def terminalSpineStructural : M ⊕ (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  substPresF (terminalSpineSource core q u) (familyFiniteSpineWordBlock q u)

/-- The stable loops capped at the terminal step. -/
def terminalSpineCaps (k : K) :
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  FreeGroup.of (Sum.inl (Sum.inr k))

/-- The terminal step in the literal `addRels` indexing. -/
def terminalSpineQ : (M ⊕ (Σ s, NamedSpineRel (q s))) ⊕ K →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  addRels (terminalSpineStructural core q u) (terminalSpineCaps (A := A) (K := K) q)

/-- Move the stable cap labels next to the core labels, retaining every label. -/
def terminalCapReindex {J : Type} : (M ⊕ J) ⊕ K ≃ (M ⊕ K) ⊕ J where
  toFun
    | .inl (.inl m) => .inl (.inl m)
    | .inl (.inr j) => .inr j
    | .inr k => .inl (.inr k)
  invFun
    | .inl (.inl m) => .inl (.inl m)
    | .inl (.inr k) => .inr k
    | .inr j => .inl (.inr j)
  left_inv := by rintro ((m | j) | k) <;> rfl
  right_inv := by rintro ((m | k) | j) <;> rfl

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpineQ_reindex
    (j : (M ⊕ (Σ s, NamedSpineRel (q s))) ⊕ K) :
    terminalSpinePres core q u (terminalCapReindex j) = terminalSpineQ core q u j := by
  rcases j with (m | ⟨s, f⟩) | k
  · rfl
  · cases f with
    | inl f =>
        exact (terminalNamedWordMap_old q u s _).symm
    | inr x =>
        change _ *
          _ =
          terminalNamedWordMap q u s (_ *
            _)
        simp [terminalNamedWordMap_mark, terminalNamedWordMap_old]
  rfl

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
/-- The terminal presentation depends only on retained core relators: the
replaced source entries no longer occur in the result of rule 3. -/
theorem terminalSpineQ_eq_actual
    (ρ : M ⊕ S → FreeGroup (A ⊕ K))
    (hcore : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m)) :
    terminalSpineQ core q u =
      addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q) := by
  all_goals aesop

end FiniteChains.Davis.Genus
section
/-! The boundary of the actual polygon reconstruction recovers the complete
marked boundary before old-chain comparison. No independent marking-scalar
hypothesis remains.  -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb
open Nerve
variable {P : Type u} [PartialOrder P]

theorem decodeOrdNerve2_boundary_of_encoded_boundary
    (c : Ch P) (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c)
    (b : OrdEdge P →₀ ℤ) (hb : Nerve.bdry c = ordNerveChain1 b) :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 c) = b := by
  apply ordNerveChain1_injective
  rw [ordNerveChain1_bdry2, ordNerveChain2_decode hc, hd, hb]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- Decode and normalize the genuine marked boundary of the attaching chain.
All coefficients and cover sheets are retained. -/
theorem namedAttachingNerveSurfaceChain_marked_boundary
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    (c : Ch (namedAttachingCover q ρ u)) (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c)
    (b : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ)
    (hb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b) :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedAttachingNerveSurfaceChain ρ q u c) =
      namedAttachingSurfaceChain1 q ρ u
        (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho b)) := by
  change Comb.bdry2 (strictOrderCx _)
      (normalizeOrdChain2 (chain2
        (orderCxMap _ _)
        (decodeOrdNerve2 c))) = _
  rw [bdry2_normalizeOrdChain2, bdry2_chain2, (decodeOrdNerve2_boundary_of_encoded_boundary c hc hd
      _ hb)]
  exact normalizedWeakChain1To_normalize
    _ _
    _

/-- The old three-chain in the relative comparison does not alter the
actual attaching boundary. This proves the input of the preceding lemma. -/
theorem namedAttaching_marked_boundary_of_relative_class
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (c : Ch (namedAttachingCover q ρ u))
    (y : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (hC : quotientCorrectedRelativeNerveChain q ρ u hrho β =
      cmap Subtype.val c + Nerve.bdry y) :
    Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho
      ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) := by
  apply cmap_val_injective _
    ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
  have h := congrArg Nerve.bdry hC
  rw [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho β hβ,
    map_add, Nerve.bdry_bdry, add_zero, ← cmap_bdry,
    namedAttachingNerveBoundary_image] at h
  exact h.symm

theorem namedPolygonMultipleAt_boundary (v : NamedPolygonPole ρ q u)
    (w : MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u)) :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedPolygonMultipleAt ρ q u v w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u)) (namedPolygonFillingAt ρ q u v))) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      let f := fun g => chain2
        (strictOrderCxMap _ (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      rw [(by
        change Finsupp.linearCombination ℤ f _ = n • f g
        simp : namedPolygonMultipleAt ρ q u v _ = n • f g), map_zsmul, bdry2_chain2]
      simp

end FiniteChains.Davis.Genus

end
end
section
/-! The actual marking boundary supplies polygon relativity automatically.
Consequently a fixed degree-one geometric reference generates every vector
satisfying the internal B2 equations. Written, unverified proof terms. -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb
variable {P Q I : Type u} [PartialOrder P] [PartialOrder Q]

theorem normalizedWeakChain1To_paths_boundary_support
    (f : P → Q) (hf : Monotone f) (S : Q → Prop)
    (p : I → List (OrdEdge P × Bool))
    (hp : ∀ i a, a ∈ p i → S (f a.1.1.1) ∧ S (f a.1.1.2))
    (c : I →₀ ℤ) :
    ∀ e ∈ (normalizedWeakChain1To f hf (Finsupp.linearCombination ℤ
      (fun i => pathChain (p i)) c)).support, S e.1.1 ∧ S e.1.2 := by
  intro e he
  by_contra hnot
  have hz i : normalizedWeakChain1To f hf (pathChain (p i)) e = 0 := by
    apply normalizedWeakChain1To_path_apply_zero
    grind
  have hzero : normalizedWeakChain1To f hf
      (Finsupp.linearCombination ℤ (fun i => pathChain (p i)) c) e = 0 := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp_all
    | single i n =>
        simp_all
  grind

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q]

/-- Every edge of the original marking has both last vertices on the
identified polygon boundary, including the flags that normalize to zero. -/
theorem gSig_lastEndpoints_boundary (i : Fin q × Bool)
    (a : MarkingSurfaceEdge q × Bool) (ha : a ∈ gSig q (i.1.val, i.2)) :
    InPolygonBoundary (gc q) (chainMax a.1.1.1) ∧
      InPolygonBoundary (gc q) (chainMax a.1.1.2) := by
  rw [gSig_first_edge] at ha
  simp  [markingTail] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingFirstEdge, markingBaseFlag, markingBedBaseFlag, markingBedMidFlag,
      markingMidFlag, markingBaseCell, markingMidCell, markingBedCell, InPolygonBoundary]

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedSurfaceMarkingChains_boundary_support
    (b : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    ∀ e ∈ (normalizedWeakChain1To (namedSurfaceForward q ρ u)
        (namedSurfaceForward_monotone q ρ u) (namedAttachingMarkingChains q ρ u hrho b)).support,
      InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.1) ∧
        InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.2) := normalizedWeakChain1To_paths_boundary_support
    _ _
    (fun p  =>
      InPolygonBoundary _ _)
    _
    (fun x a ha => by
      exact gSig_lastEndpoints_boundary q x.2 _ (by
        rw [← (namedAttachingMarkingPath_spec q ρ u hrho x.1 x.2).2]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩)) b

/-- Once the actual geometric reference is fixed, the only assumptions on
an arbitrary coefficient vector are the original internal B2 equations.
Its attaching filling and old correction are provided by the proved cover
filling theorem, and polygon relativity is derived from its marked boundary. -/
theorem finiteSpine_polygon_reference_generates
    (γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (d : Ch (namedAttachingCover q ρ u)) (hd : d ∈ Inc _)
    (hddegree : lengthProjection 3 d = d)
    (yD : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (hyD : yD ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hD : quotientCorrectedRelativeNerveChain q ρ u hrho γ =
      cmap Subtype.val d + Nerve.bdry yD)
    (v : NamedPolygonPole ρ q u)
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v) :
    ∀ (β : NamedSpineRel q → MonoidAlgebra ℤ
        (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))),
      (∀ z : SpinePresentationGen q,
        (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
          (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) →
      ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
        ∀ m, β m = a * γ m := by
  intro β hβ
  obtain ⟨c, hc, hcdegree, hcb, yC, hyC, _hyCdegree, hC⟩ :=
    quotientCorrectedRelative_attaching_filling q ρ u hrho β hβ
  exact finiteSpine_polygon_reference_principal ρ q u hrho β γ hβ hγ
      c d hc hd hcdegree hddegree yC yD hyC hyD hC hD v hreference (by
        intro e he
        rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hcdegree ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) hcb] at he
        change e ∈ (normalizedChain1To _ _
          _).support at he
        rw [← normalizedWeakChain1To_normalize] at he
        exact namedSurfaceMarkingChains_boundary_support q ρ u hrho ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) e he) (by
        let w := namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)
        have hb := congrArg (Comb.bdry2 (strictOrderCx _)) (namedPolygon_reconstruct_at_pole ρ q u v _ (by
        intro e he
        rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hcdegree ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) hcb] at he
        change e ∈ (normalizedChain1To _ _
          _).support at he
        rw [← normalizedWeakChain1To_normalize] at he
        exact namedSurfaceMarkingChains_boundary_support q ρ u hrho ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) e he))
        rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hcdegree ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) (namedAttaching_marked_boundary_of_relative_class ρ q u hrho β hβ c yC hC),
          namedPolygonMultipleAt_boundary, ← hreference,
          namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho d hd hddegree ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => γ (Sum.inr i)) (namedAttaching_marked_boundary_of_relative_class ρ q u hrho γ hγ d yD hD)] at hb
        change normalizedChain1To _ (namedSurfaceForward_monotone q ρ u)
            (normalizeOrdChain1 _) =
          Finsupp.linearCombination ℤ (fun g =>
            chain1 (strictOrderCxMap _ (namedSurfaceDeck ρ q u g).strictMono)
              (normalizedChain1To _ (namedSurfaceForward_monotone q ρ u)
                (normalizeOrdChain1 _))) w.coeff at hb
        simp  [← normalizedWeakChain1To_normalize, namedSurfaceMarkingChains_factor] at hb
        rw [← allNamedSurfaceMarkingChains_multiply] at hb
        simp  [quotientSurfaceMarkingChains_factor]
        rw [(allNamedSurfaceMarkingChains_injective q ρ u hrho hb), allQuotientSurfaceMarkingChains_multiply])

end FiniteChains.Davis.Genus

end
end
section
end
namespace FiniteChains.PresModel
open Comb
variable {α J : ℕ → Type}

/-- Carry the chosen padding generator along the given generator inclusions. -/
def presentationMarkedGenerator (f : ∀ i, α i ↪ α (i + 1)) (a : α 0) : ∀ i, α i
  | 0 => a
  | i + 1 => f i (presentationMarkedGenerator f a i)

variable [∀ i, DecidableEq (α i)]
  (ρ : ∀ i, J i → FreeGroup (α i))
  (f : ∀ i, α i ↪ α (i + 1)) (g : ∀ i, J i ↪ J (i + 1))
  (hr : ∀ i j, ρ (i + 1) (g i j) = FreeGroup.map (f i) (ρ i j)) (a : α 0)

/-- All nonempty word representatives and their literal compatibility are
derived from the labelled group presentations, simultaneously at every stage. -/
def canonicalPresentationStep (i : ℕ) :
    PresWordEmbedding (presCanonicalWords (ρ i) (presentationMarkedGenerator f a i))
      (presCanonicalWords (ρ (i + 1)) (presentationMarkedGenerator f a (i + 1))) :=
  canonicalPresWordEmbedding (ρ i) (ρ (i + 1)) (f i) (g i) (hr i)
    (presentationMarkedGenerator f a i)

end FiniteChains.PresModel
section
/-! Actual singular acyclicity of a presentation realization forces its
finitely supported exponent matrix to be bijective. The alphabets and relator
sets are arbitrary; finiteness is used only in individual chain supports. -/
namespace FiniteChains.PresModel.IdentityChains
open Comb Comb.StrictNormalized
variable {α J : Type u} (w : J → List (α × Bool))

theorem roseProjection_relatorBoundary (p : PresCoverRelator w id) :
    roseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w p.1.2))) := by
  change mapOne (cylRetr _) _ (baseProjection w _) = _
  erw [baseProjection_relatorBoundary]
  erw [mapOne_comp]
  exact relatorCircleFundamentalChain_exponent w p.1.2

/-- With the actual identity-cover labels, the actual attaching differential
is the original exponent matrix, realized by genuine rose cycles. -/
theorem roseProjection_relatorBoundaryChain (c : PresCoverRelator w id →₀ ℤ) :
    roseProjection w (presCoverCylinderRelatorBoundaryChain w id (cover w) c) =
      roseIntegerRealize (expMatrix (fun j => FreeGroup.mk (w j))
        (Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2) c)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero =>
      rfl
  | add c d hc hd => simp only [map_add, Finsupp.mapDomain_add, hc, hd]
  | single p n =>
    erw [Finsupp.linearCombination_single,
      map_smul, roseProjection_relatorBoundary, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul]

/-- Vanishing actual H₂ rules out every exponent-matrix kernel vector.
The proof realizes the vector by actual cone fans and an actual cylinder
prism before applying H₂. -/
theorem expMatrix_injective_of_strict_h2 (hpos : ∀ j, 0 < (w j).length)
    (h2 : Function.Injective (Comb.bdry2 (strictOrderCx (PresPos w)))) :
    Function.Injective (expMatrix (fun j => FreeGroup.mk (w j))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let d : PresCoverRelator w id →₀ ℤ := Finsupp.mapDomain (relatorEquiv w) c
  have hd : Finsupp.mapDomain (fun p : PresCoverRelator w id => p.1.2) d = c := by
    erw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  obtain ⟨z, hz, hcoord⟩ := exists_presCover_cycle_of_collapsed_relator_boundary
    w id _ hpos d
    (collapsed_eq_zero_of_roseProjection_eq_zero w _ (by
    grind [roseProjection_relatorBoundaryChain]))
  have hz0 : z = 0 := h2 (hz.trans (map_zero _).symm)
  have hd0 : d = 0 := by grind
  simp_all

/-- Vanishing actual H₁ supplies every exponent vector: realize it on the
rose, fill it in the original strict complex, and extract the actual apex
coefficients of that filling. -/
theorem expMatrix_surjective_of_strict_h1 (hpos : ∀ j, 0 < (w j).length)
    (h1 : ∀ c : StrictOrdEdge (PresPos w) →₀ ℤ,
      Comb.bdry1 (strictOrderCx (PresPos w)) c = 0 →
        ∃ d : StrictOrdTri (PresPos w) →₀ ℤ,
          Comb.bdry2 (strictOrderCx (PresPos w)) d = c) :
    Function.Surjective (expMatrix (fun j => FreeGroup.mk (w j))) := by
  intro v
  let b := roseInclusion w (roseIntegerRealize v)
  let I := strictSubposetIncl (coneAdjBaseSet (S := circSet w))
  obtain ⟨d, hd⟩ := h1 _ (by
    erw [bdry1_chain1 I b, (by
    erw [bdry1_chain1, roseIntegerRealize_cycle, map_zero] : Comb.bdry1 (strictOrderCx _) b = 0), map_zero])
  refine ⟨Finsupp.mapDomain (fun p  => p.1.2)
    (presCoverRelatorChain w id (cover w) hpos d), ?_⟩
  apply roseIntegerRealize_injective
  have h := by
    have h := congrArg (roseProjection w)
      (presCover_relative_collapsed_boundary w id (cover w) hpos d b hd)
    rw [roseProjection_collapse, roseProjection_collapse,
      roseProjection_relatorBoundaryChain] at h
    exact h
  erw [roseProjection_inclusion] at h
  exact h.symm

end FiniteChains.PresModel.IdentityChains

namespace FiniteChains.PresModel
open Comb
variable {α J : Type u}

end FiniteChains.PresModel

namespace FiniteChains.PresModel
open Comb CategoryTheory
variable {α J : Type}

/-- The actual singular acyclicity hypothesis discharges the algebraic matrix
hypothesis used by the arbitrary-cell initial construction. -/
theorem expMatrix_bijective_of_presRealization_acyclic
    (ρ : J → FreeGroup α) (w : J → List (α × Bool))
    (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
    (h : Whitehead.Acyclic (orderNerveRealization (PresPos w))) :
    Function.Bijective (expMatrix ρ) := by
  letI : Nonempty _ := ⟨ptBase w⟩
  letI  :=
    orderNerve_hasDimensionLE _ (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  erw [← (funext hw)]
  exact ⟨IdentityChains.expMatrix_injective_of_strict_h2 w hpos ((orderRealization_acyclic_iff_strict_isAcyclic _
      (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))).mp h).h2,
    IdentityChains.expMatrix_surjective_of_strict_h1 w hpos ((orderRealization_acyclic_iff_strict_isAcyclic _
      (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))).mp h).h1⟩

end FiniteChains.PresModel

end
