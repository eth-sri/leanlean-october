module

public import RequestProject.Bundle24
public import RequestProject.Bundle06
public import RequestProject.Bundle15
public import RequestProject.Bundle13
public import RequestProject.Bundle12
public import RequestProject.Bundle23
public import Mathlib.Topology.Homotopy.Lifting
public import RequestProject.Bundle11
public import RequestProject.Bundle20
public import RequestProject.Bundle03
public import RequestProject.Bundle16
public import RequestProject.Bundle07
public import RequestProject.Bundle14
public import RequestProject.Bundle04
public import RequestProject.Bundle09
public import Mathlib.LinearAlgebra.Quotient.Basic
public import RequestProject.Bundle00
public import RequestProject.Bundle19
public import RequestProject.Bundle08
public import RequestProject.Bundle01
public import RequestProject.Bundle05
public import RequestProject.Bundle02
public import RequestProject.Bundle18
public import RequestProject.Bundle17
public import RequestProject.Bundle10
public import RequestProject.Statement
public import RequestProject.Bundle22
public import Mathlib.Order.Fin.Basic

@[expose] public section
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains.TopologicalSingular.PointedSingularTriangle
section
variable {X : Type} [TopologicalSpace X] {x : X}
theorem last_face_constant_relation (a b c : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i,
      face i tau = ![a.map, b.map, c.map, (constant x).map] i) :
    a.pi2 + c.pi2 = b.pi2 := by
  obtain ⟨W, h0, h1, h2, h3⟩ := singular_four_horn_missing_one
    (singularDegeneracy 2 a.map) (singularDegeneracy 1 c.map)
    tau (singularDegeneracy 0 a.map)
    (by simp [degeneracy_two_faces, degeneracy_one_faces])
    (by simp [degeneracy_two_faces, hfaces])
    (by simp [degeneracy_two_faces, degeneracy_zero_faces])
    (by simp [degeneracy_one_faces, hfaces])
    (by simp [degeneracy_one_faces, degeneracy_zero_faces])
    (by simp [hfaces, degeneracy_zero_faces])
  have hW : ∀ i,
      face i W = ![(constant x).map, c.map, b.map, a.map] i := by
    intro i
    fin_cases i <;> simp_all [degeneracy_two_faces, degeneracy_one_faces,
      degeneracy_zero_faces]
  have h := first_face_constant_relation c b a W hW
  grind
end

end FiniteChains.TopologicalSingular.PointedSingularTriangle

namespace FiniteChains.TopologicalSingular
section
variable {X : Type} [TopologicalSpace X] {x : X}
namespace PointedSingularTriangle

/-- The four actual pi2 classes on the boundary of a based-edge tetrahedron
satisfy the alternating relation, without any assumption that a face is constant. -/
theorem tetrahedron_relation (a b c d : PointedSingularTriangle X x)
    tau
    (hfaces : ∀ i, face i tau = ![a.map, b.map, c.map, d.map] i) :
    a.pi2 + c.pi2 = b.pi2 + d.pi2 := by
  obtain ⟨U, hU, hedgeU⟩ := pointed_triangle_horn_exists 1
    ![constant x, constant x, c, d]
  let e : PointedSingularTriangle X x := ⟨face 1 U, hedgeU 1⟩
  have hUfaces : ∀ i,
      face i U = ![(constant x).map, e.map, c.map, d.map] i := by
    intro i
    fin_cases i
    · simp_all
    · rfl
    · simp_all
    · simp_all
  have he := first_face_constant_relation e c d U hUfaces
  obtain ⟨W, h0, h1, h2, h3⟩ := singular_four_horn_missing_one
    (singularDegeneracy 0 a.map) tau U (singularDegeneracy 2 d.map)
    (by simp [degeneracy_zero_faces, hfaces])
    (by simp [degeneracy_zero_faces, hUfaces])
    (by simp [degeneracy_zero_faces, degeneracy_two_faces])
    (by simp [hfaces, hUfaces])
    (by simp [hfaces, degeneracy_two_faces])
    (by simp [hUfaces, degeneracy_two_faces])
  have hWfaces : ∀ i,
      face i W = ![a.map, b.map, e.map, (constant x).map] i := by
    intro i
    fin_cases i <;> simp_all [degeneracy_zero_faces, degeneracy_two_faces]
  have hab := last_face_constant_relation a b e W hWfaces
  grind

end PointedSingularTriangle

theorem tetrahedron_pi2_general_face_relation tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    tetrahedronFacePi2Class tau hedge 0 + tetrahedronFacePi2Class tau hedge 2 =
      tetrahedronFacePi2Class tau hedge 1 + tetrahedronFacePi2Class tau hedge 3 := by
  let a : Fin 4 → PointedSingularTriangle X x := fun i => ⟨face i tau, hedge i⟩
  exact PointedSingularTriangle.tetrahedron_relation (a 0) (a 1) (a 2) (a 3) tau
    (by intro i; fin_cases i <;> rfl)

/-- The alternating boundary of every singular tetrahedron with constant edges
vanishes in the genuine second homotopy group. -/
theorem tetrahedron_pi2_alternating_sum_eq_zero tau
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • tetrahedronFacePi2Class tau hedge i = 0 := by
  have hsum {A : Type} [AddCommGroup A] (f : Fin 4 → A) :
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • f i = (f 0 + f 2) - (f 1 + f 3) := by
    norm_num [Fin.sum_univ_four]
    abel
  simp_all [tetrahedron_pi2_general_face_relation, sub_self]
end

section
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
def stationaryPointedTriangle x (tau : Simplex X 2) :
    PointedSingularTriangle X x :=
  ⟨stationaryTriangle x tau, stationaryTriangle_face x tau⟩

def stationaryPi2Chain x :
    Chain X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  Finsupp.linearCombination ℤ (fun tau => (stationaryPointedTriangle x tau).pi2)

theorem stationaryPi2Chain_single_of_based x (a : PointedSingularTriangle X x) r :
    stationaryPi2Chain x (Finsupp.single a.map r) = r • a.pi2 := by
  rw [stationaryPi2Chain, Finsupp.linearCombination_single]
  apply congrArg (fun v => r • v)
  apply PointedSingularTriangle.pi2_congr
  exact stationaryTriangle_eq_of_based x a.map a.based

theorem stationaryPi2Chain_basedTriangleCycle x (a : PointedSingularTriangle X x) :
    stationaryPi2Chain x (basedTriangleCycle a.map x) = a.pi2 := by
  rw [basedTriangleCycle, map_sub, stationaryPi2Chain_single_of_based x a 1]
  have hc := stationaryPi2Chain_single_of_based x (PointedSingularTriangle.constant x) 1
  aesop

theorem stationaryPi2Chain_boundary_single (x : X) (tau : Simplex X 3) :
    stationaryPi2Chain x (boundary 2 (Finsupp.single tau 1)) = 0 := by
  obtain ⟨T, hT⟩ := stationaryTetrahedron_exists x tau
  have hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i T) = ContinuousMap.const (Domain 1) x := by
    intro i j
    rw [hT, stationaryTriangle_face]
  have h := tetrahedron_pi2_alternating_sum_eq_zero T hedge
  convert h using 1
  rw [boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  simp [stationaryPi2Chain, Finsupp.linearCombination_single, one_smul]
  apply congrArg (fun v => (-1 : ℤ) ^ (i : ℕ) • v)
  exact (PointedSingularTriangle.tetrahedron_face_pi2 T hedge i
    (stationaryPointedTriangle x (face i tau)) (hT i)).symm

theorem stationaryPi2Chain_comp_boundary (x : X) :
    (stationaryPi2Chain x).comp (boundary 2) = 0 := by
  apply Finsupp.lhom_ext
  intro tau r
  change stationaryPi2Chain x (boundary 2 (Finsupp.single tau r)) = 0
  have hs : Finsupp.single tau r = r • Finsupp.single tau (1 : ℤ) := by simp
  grind [map_smul, stationaryPi2Chain_boundary_single, smul_zero]

theorem stationaryPi2Chain_boundary (x : X) (b : Chain X 3) :
    stationaryPi2Chain x (boundary 2 b) = 0 :=
  DFunLike.congr_fun (stationaryPi2Chain_comp_boundary x) b
theorem singularHurewicz2_eq_zero_iff (x : X) (q : HomotopyGroup (Fin 2) X x) :
    singularHurewicz2 x q = 0 ↔ q = 1 := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := pointed_triangle_pi2_surjective (Additive.ofMul q)
    have hrep : (Quotient.mk _ (basedTriangleSquare a.map a.based) :
        HomotopyGroup (Fin 2) X x) = q := congrArg Additive.toMul ha
    rw [← hrep] at hq
    obtain ⟨b, hb⟩ := (singularHurewicz2_mk_eq_zero_iff
      (basedTriangleSquare a.map a.based)).mp hq
    have hzero := stationaryPi2Chain_boundary x b
    rw [hb, squareCycle_basedTriangleSquare, stationaryPi2Chain_basedTriangleCycle] at hzero
    exact congrArg Additive.toMul (ha.symm.trans hzero)
  · rintro rfl
    exact singularHurewicz2_one x

end

section
open AlgebraicTopology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem killsPi2_of_singularH2_map_eq_zero [SimplyConnectedSpace Y]
    (f : C(X, Y))
    (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)) = 0) : Whitehead.KillsPi2 f := by
  apply (Whitehead.killsPi2_iff f).mpr
  intro x q
  apply (singularHurewicz2_eq_zero_iff (f x) _).mp
  rw [← singularHurewicz2_natural f x q, hf]
  rfl

theorem killsPi2_iff_singularH2_map_eq_zero [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (x : X) (f : C(X, Y)) :
    Whitehead.KillsPi2 f ↔
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)) = 0 :=
  ⟨singularH2_map_eq_zero_of_killsPi2 x f, killsPi2_of_singularH2_map_eq_zero f⟩
end

end FiniteChains.TopologicalSingular

namespace FiniteChains.Comb
section
open CategoryTheory AlgebraicTopology TopologicalSingular
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem orderRealization_oneCycle_bounds_of_strict_fillings
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c)
    c (hc : boundary 0 c = 0) :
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
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  have he : (complex (orderNerveRealization P)).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' (K := complex (orderNerveRealization P))
      (i := 2) (j := 1) (k := 0) (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro c hc
    change (complex (orderNerveRealization P)).d 1 0 c = 0 at hc
    rw [complex_d] at hc
    change ∃ b : Chain (orderNerveRealization P) 2,
      (complex (orderNerveRealization P)).d 2 1 b = c
    rw [complex_d]
    exact orderRealization_oneCycle_bounds_of_strict_fillings hfill c hc
  exact he.isZero_homology.of_iso (homologyMathlibIso (orderNerveRealization P) 1).symm

/-- Acyclicity of the actual strict cellular complex implies the exact singular
acyclicity of Challenge, for every two-dimensional order realization. -/
theorem orderRealization_acyclic_of_strict_isAcyclic [(nerve P).HasDimensionLE 2]
    (hP : IsAcyclic (strictOrderCx P)) : Whitehead.Acyclic (orderNerveRealization P) := by
  apply (orderRealization_acyclic_iff_homology_one_two P).mpr
  refine ⟨orderRealization_homology_one_isZero_of_strict_fillings hP.h1,
    orderRealization_homology_two_isZero_of_strict_cycles_zero P ?_⟩
  intro c hc
  exact hP.h2 (hc.trans (map_zero _).symm)

namespace IsPosetCover

/-- A connected acyclic strict cellular cover with transitive order deck maps
realizes to a genuine acyclic regular cover. The cover need not be universal. -/
theorem hasAcyclicRegularCover [Nonempty Q] [(nerve Q).HasDimensionLE 2]
    {f : P → Q} (hf : IsPosetCover f)
    (hP : IsConnected (orderCx P)) hQ
    (hdeck : ∀ v w : P, f v = f w →
      ∃ e : P ≃o P, (∀ p, f (e p) = f p) ∧ e v = w)
    (hacyc : IsAcyclic (strictOrderCx P)) :
    Whitehead.HasAcyclicRegularCover (orderNerveTwoComplex Q hQ) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty Q)
  obtain ⟨p, _⟩ := hf.surj q
  letI : Nonempty P := ⟨p⟩
  letI := hf.realization_hasDimensionLE 2
  letI := orderNerveRealization_pathConnectedSpace P hP
  exact ⟨orderNerveRealization P, inferInstance,
    ⟨orderNerveRealizationMap f hf.mono, (orderNerveRealizationMap f hf.mono).hom.continuous⟩,
    hf.realizationMap_isCoveringMap, hf.realizationMap_surjective,
    inferInstance, hf.realizationMap_regular hdeck,
    orderRealization_acyclic_of_strict_isAcyclic hacyc⟩

end IsPosetCover
end

section
open AlgebraicTopology
theorem orderH2Map_zero_of_orderNerveSingularH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0) : orderNerveH2Map f hf = 0 := by
  apply LinearMap.ext
  intro z
  apply (orderCellSingularH2Equiv Q).injective
  rw [← orderCellSingularH2Equiv_natural f hf, hz]
  exact (orderCellSingularH2Equiv Q).map_zero.symm
end

section
open TopologicalSingular
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem orderNerveH2Map_eq_zero_iff (f : P → Q) hf :
    orderNerveH2Map f hf = 0 ↔
      ∀ c, bdry2 (orderCx P) c = 0 →
        ∃ b, ordBoundary3 b = chain2 (orderCxMap f hf) c := by
  constructor
  · intro hz c hc
    have h := congrArg (fun g =>
      g (orderNerveH2Class P c hc)) hz
    rw [orderNerveH2Map_class] at h
    exact (orderNerveH2Class_eq_zero_iff Q _ _).mp h
  · intro hb
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      erw [orderNerveH2Map_class]
      exact (orderNerveH2Class_eq_zero_iff Q _ _).mpr (hb c.val c.property)

/-- Exact bridge between actual topological pi2 and actual order homology on
the constructed universal covers. The lifting and Hurewicz comparisons are proved. -/
theorem killsPi2_orderRealization_iff_universalH2_zero
    (f : P → Q) (hf : Monotone f) (a : P)
    (hP : IsConnected (orderCx P)) (hQ : IsConnected (orderCx Q)) :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      orderNerveH2Map (uOrderMap f hf a) (uOrderMap f hf a).monotone = 0 := by
  letI := uOrderRealization_simplyConnected a
  letI := uOrderRealization_simplyConnected (f a)
  let F : C(orderNerveRealization P, orderNerveRealization Q) :=
    ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩
  let G : C(orderNerveRealization (UOrder P a), orderNerveRealization (UOrder Q (f a))) :=
    ⟨orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone,
      (orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone).hom.continuous⟩
  have he : (uOrderRealizationProjection (f a)).comp G =
      F.comp (uOrderRealizationProjection a) := by
    apply ContinuousMap.ext
    exact uOrderMap_realization_projection f hf a
  have hk : Whitehead.KillsPi2 F ↔ Whitehead.KillsPi2 G := by grind [Whitehead.killsPi2_covering_precomp_iff, uOrderRealizationProjection_isCoveringMap, uOrderRealizationProjection_surjective, Whitehead.killsPi2_covering_postcomp_iff]
  rw [hk, killsPi2_iff_singularH2_map_eq_zero
    (orderNerveRealizationVertex (P := UOrder P a) (UV.base (orderCx P) a)) G]
  exact ⟨orderH2Map_zero_of_orderNerveSingularH2Map_zero _ _,
    orderNerveSingularH2Map_zero_of_orderH2Map_zero _ _⟩

/-- A cycle-level criterion for the genuine pi2-killing condition in Challenge. -/
theorem killsPi2_orderRealization_iff_universal_cycles_bound
    (f : P → Q) hf a
    (hP : IsConnected (orderCx P)) (hQ : IsConnected (orderCx Q)) :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      ∀ c, bdry2 (orderCx (UOrder P a)) c = 0 →
        ∃ b, ordBoundary3 b =
          chain2 (orderCxMap (uOrderMap f hf a) (uOrderMap f hf a).monotone) c := by
  rw [killsPi2_orderRealization_iff_universalH2_zero f hf a hP hQ,
    orderNerveH2Map_eq_zero_iff]
end

section
open CategoryTheory
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem strictOrdTet_isEmpty_of_dimension_two [(nerve P).HasDimensionLE 2] :
    IsEmpty (StrictOrdTet P) := by
  refine ⟨fun t => ?_⟩
  let s := ordTetNerveEquiv P ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩
  have hs : s ∈ (nerve P).nonDegenerate 3 := by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mpr
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact t.2.1
    · exact t.2.2.1
    · exact t.2.2.2
  have hdim := (nerve P).dim_le_of_nonDegenerate ⟨s, hs⟩ 2
  omega

theorem normalizeOrdBoundary3_eq_zero_of_dimension_two [(nerve P).HasDimensionLE 2]
    (b : OrdTet P →₀ ℤ) : normalizeOrdChain2 (ordBoundary3 b) = 0 := by
  letI := strictOrdTet_isEmpty_of_dimension_two (P := P)
  rw [normalizeOrdChain2_ordBoundary3]
  have hz : normalizeOrdChain3 b = 0 := Subsingleton.elim _ _
  rw [hz, map_zero]
end

section
open CategoryTheory AlgebraicTopology
variable {P : Type} [PartialOrder P]
theorem weak_oneCycle_filling_of_singular_homology_zero
    (hH : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)))
    c (hc : bdry1 (orderCx P) c = 0) :
    ∃ b, bdry2 (orderCx P) b = c := by
  let K := AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)
  have he : K.ExactAt 1 := by
    apply (HomologicalComplex.exactAt_iff_isZero_homology K 1).mpr
    exact hH.of_iso (orderNervePositiveSingularHomologyIso P 0)
  rw [HomologicalComplex.exactAt_iff' (K := K) (i := 2) (j := 1) (k := 0)
    (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)] at he
  have hex := (ShortComplex.moduleCat_exact_iff _).mp he
  let z := ordNerveChain1 c
  have hz := ordNerveChain1_mem_inc c
  have hlen := ordNerveChain1_lengthProjection c
  have hz0 := (ordNerveChain1_cycle_iff c).mpr hc
  have hd : K.d 1 0 (orderNerveGradedDecode 1 z) = 0 := by
    rw [AlternatingFaceMapComplex.obj_d_eq]
    apply orderNerveGradedEncode_injective 0
    erw [map_zero, orderNerveGradedEncode_boundary,
      orderNerveGradedEncode_decode 1 hz, hlen, hz0]
  obtain ⟨a, ha⟩ := hex (orderNerveGradedDecode 1 z) hd
  change K.d 2 1 a = orderNerveGradedDecode 1 z at ha
  rw [AlternatingFaceMapComplex.obj_d_eq] at ha
  have haInc : orderNerveGradedEncode 2 a ∈ Nerve.Inc P := by
    clear ha
    induction a using Finsupp.induction_linear with
    | single s r => simp [orderNerveGradedEncode_single, AddSubgroup.zsmul_mem, Nerve.of_mem_inc, orderNerveVertexList_chain]
    | _ => aesop
  refine ⟨decodeOrdNerve2 (orderNerveGradedEncode 2 a), ?_⟩
  apply ordNerveChain1_injective
  erw [ordNerveChain1_bdry2,
    ordNerveChain2_decode haInc,
    orderNerveGradedEncode_length, ← orderNerveGradedEncode_boundary, ha,
    orderNerveGradedEncode_decode 1 hz, hlen]

/-- The genuine H1-zero condition is equivalent to strict cellular one-cycle
fillability; all maps between weak, normalized and singular chains are proved. -/
theorem orderRealization_homology_one_isZero_iff_strict_fillings :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ↔
      ∀ c, bdry1 (strictOrderCx P) c = 0 →
        ∃ b, bdry2 (strictOrderCx P) b = c := by
  constructor
  · intro hH c hc
    have hd : bdry1 (orderCx P) (chain1 (strictOrderIncl P) c) = 0 := by
      rw [bdry1_chain1, hc, map_zero]
    obtain ⟨b, hb⟩ := weak_oneCycle_filling_of_singular_homology_zero hH _ hd
    refine ⟨normalizeOrdChain2 b, ?_⟩
    rw [bdry2_normalizeOrdChain2, hb]
    exact normalizeOrdChain1_inclusion c
  · exact orderRealization_homology_one_isZero_of_strict_fillings

/-- In dimension two a strict two-cycle can be zero in actual singular
homology only if every coefficient is zero. -/
theorem strict_twoCycle_eq_zero_of_singular_homology_zero [(nerve P).HasDimensionLE 2]
    (hH : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)))
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) : c = 0 := by
  letI := ModuleCat.subsingleton_of_isZero hH
  have hi : bdry2 (orderCx P) (chain2 (strictOrderIncl P) c) = 0 := by
    rw [bdry2_chain2, hc, map_zero]
  have hz : orderNerveH2Class P (chain2 (strictOrderIncl P) c) hi = 0 := by
    apply (orderCellSingularH2Equiv P).injective
    exact Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (orderNerveH2Class_eq_zero_iff P _ hi).mp hz
  have hn := congrArg normalizeOrdChain2 hb
  rw [normalizeOrdBoundary3_eq_zero_of_dimension_two] at hn
  have he :=
    normalizeOrdChain2_inclusion c
  exact (hn.trans he).symm
end

section
open CategoryTheory
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2]
theorem orderRealization_acyclic_iff_strict_isAcyclic (hP : IsConnected (orderCx P)) :
    Whitehead.Acyclic (orderNerveRealization P) ↔ IsAcyclic (strictOrderCx P) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply (injective_iff_map_eq_zero (bdry2 (strictOrderCx P))).mpr
      exact strict_twoCycle_eq_zero_of_singular_homology_zero (h 2 (by decide))
    · exact orderRealization_homology_one_isZero_iff_strict_fillings.mp (h 1 (by decide))
    · exact strict_order_zeroCycle_filling_of_connected (P := P)
        (Classical.choice ‹Nonempty P›) hP
  · exact orderRealization_acyclic_of_strict_isAcyclic
end

end FiniteChains.Comb

/-! Actual singular acyclicity of a presentation realization forces its
finitely supported exponent matrix to be bijective. The alphabets and relator
sets are arbitrary; finiteness is used only in individual chain supports. -/

namespace FiniteChains.PresModel.IdentityChains
open Comb Comb.StrictNormalized
variable {α J : Type u} (w : J → List (α × Bool))

theorem roseProjection_relatorBoundary p :
    roseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w p.1.2))) := by
  change mapOne (cylRetr (aHom w)) _ (baseProjection w _) = _
  rw [baseProjection_relatorBoundary]
  unfold cylinderBoundary
  rw [mapOne_comp]
  exact relatorCircleFundamentalChain_exponent w p.1.2

/-- With the actual identity-cover labels, the actual attaching differential
is the original exponent matrix, realized by genuine rose cycles. -/
theorem roseProjection_relatorBoundaryChain c :
    roseProjection w (presCoverCylinderRelatorBoundaryChain w id (cover w) c) =
      roseIntegerRealize (expMatrix (fun j => FreeGroup.mk (w j))
        (Finsupp.mapDomain (fun p => p.1.2) c)) := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => simp only [map_add, Finsupp.mapDomain_add, hc, hd]
  | single p n =>
    rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single,
      map_smul, roseProjection_relatorBoundary, Finsupp.mapDomain_single,
      expMatrix, Finsupp.linearCombination_single, map_smul]

theorem roseProjection_relative_boundary hpos
    c b
    (hb : Comb.bdry2 (strictOrderCx (PresPos w)) c =
      chain1 (strictSubposetIncl (coneAdjBaseSet (S := circSet w))) b) :
    roseProjection w b =
      roseIntegerRealize (expMatrix (fun j => FreeGroup.mk (w j))
        (Finsupp.mapDomain (fun p => p.1.2)
          (presCoverRelatorChain w id (cover w) hpos c))) := by
  have h := congrArg (roseProjection w)
    (presCover_relative_collapsed_boundary w id (cover w) hpos c b hb)
  grind [roseProjection_collapse, roseProjection_relatorBoundaryChain]

/-- Vanishing actual H₂ rules out every exponent-matrix kernel vector.
The proof realizes the vector by actual cone fans and an actual cylinder
prism before applying H₂. -/
theorem expMatrix_injective_of_strict_h2 (hpos : ∀ j, 0 < (w j).length)
    (h2 : Function.Injective (Comb.bdry2 (strictOrderCx (PresPos w)))) :
    Function.Injective (expMatrix (fun j => FreeGroup.mk (w j))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let d := Finsupp.mapDomain (relatorEquiv w) c
  have hd : Finsupp.mapDomain (fun p => p.1.2) d = c := by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  have hb : roseProjection w (presCoverCylinderRelatorBoundaryChain w id (cover w) d) = 0 := by grind [roseProjection_relatorBoundaryChain]
  obtain ⟨z, hz, hcoord⟩ := exists_presCover_cycle_of_collapsed_relator_boundary
    w id (cover w) hpos d
    (collapsed_eq_zero_of_roseProjection_eq_zero w _ hb)
  have hz0 := h2 (hz.trans (map_zero _).symm)
  have hd0 : d = 0 := by simpa only [hz0, map_zero] using hcoord.symm
  simp_all

/-- Vanishing actual H₁ supplies every exponent vector: realize it on the
rose, fill it in the original strict complex, and extract the actual apex
coefficients of that filling. -/
theorem expMatrix_surjective_of_strict_h1 (hpos : ∀ j, 0 < (w j).length)
    (h1 : ∀ c,
      Comb.bdry1 (strictOrderCx (PresPos w)) c = 0 →
        ∃ d,
          Comb.bdry2 (strictOrderCx (PresPos w)) d = c) :
    Function.Surjective (expMatrix (fun j => FreeGroup.mk (w j))) := by
  intro v
  let b := roseInclusion w (roseIntegerRealize v)
  let I := strictSubposetIncl (coneAdjBaseSet (S := circSet w))
  have hb : Comb.bdry1 (strictOrderCx (Base w)) b = 0 := by
    erw [bdry1_chain1, roseIntegerRealize_cycle, map_zero]
  have hz : Comb.bdry1 (strictOrderCx (PresPos w)) (chain1 I b) = 0 := by
    erw [bdry1_chain1 I b, hb, map_zero]
  obtain ⟨d, hd⟩ := h1 (chain1 I b) hz
  refine ⟨Finsupp.mapDomain (fun p => p.1.2)
    (presCoverRelatorChain w id (cover w) hpos d), ?_⟩
  apply roseIntegerRealize_injective
  have h := roseProjection_relative_boundary w hpos d b hd
  grind [roseProjection_inclusion]

end FiniteChains.PresModel.IdentityChains

namespace FiniteChains.PresModel
open Comb
variable {α J : Type u}

/-- An acyclic actual strict presentation complex has a bijective exponent
matrix, without finiteness assumptions on either cell-index type. -/
theorem expMatrix_bijective_of_strict_pres_acyclic
    (ρ : J → FreeGroup α) w
    (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
    (h : IsAcyclic (strictOrderCx (PresPos w))) : Function.Bijective (expMatrix ρ) := by
  rw [← funext hw]
  exact ⟨IdentityChains.expMatrix_injective_of_strict_h2 w hpos h.h2,
    IdentityChains.expMatrix_surjective_of_strict_h1 w hpos h.h1⟩

end FiniteChains.PresModel

namespace FiniteChains.PresModel
open Comb CategoryTheory
variable {α J : Type}

/-- The actual singular acyclicity hypothesis discharges the algebraic matrix
hypothesis used by the arbitrary-cell initial construction. -/
theorem expMatrix_bijective_of_presRealization_acyclic
    (ρ : J → FreeGroup α) w
    (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
    (h : Whitehead.Acyclic (orderNerveRealization (PresPos w))) :
    Function.Bijective (expMatrix ρ) := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI : (nerve (PresPos w)).HasDimensionLE 2 :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  exact expMatrix_bijective_of_strict_pres_acyclic ρ w hw hpos
    ((orderRealization_acyclic_iff_strict_isAcyclic (PresPos w)
      (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))).mp h)

end FiniteChains.PresModel

section
/-! Reverse cover dictionary for the original topological definition.
The total space, projection, and deck action are constructed from the
given actual covering; acyclicity follows from its actual homeomorphism.
Unverified source. -/

namespace FiniteChains.Comb.TopologicalOrderCover
open CategoryTheory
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
theorem strictCover_connected [ConnectedSpace E] : IsConnected (strictOrderCx (Cover p hp)) :=
  strictOrderCx_isConnected (orderCover_connected p hp hs)

include hs in
theorem strictCover_acyclic [ConnectedSpace E] [(nerve P).HasDimensionLE 2]
    (hac : Whitehead.Acyclic E) : IsAcyclic (strictOrderCx (Cover p hp)) := by
  letI := realization_connected p hp hs
  obtain ⟨x⟩ := (inferInstance : Nonempty (orderNerveRealization (Cover p hp)))
  obtain ⟨n, s, z, hz⟩ := orderNerveRealizationSimplex_jointly_surjective (Cover p hp) x
  letI : Nonempty (Cover p hp) := ⟨s.obj 0⟩
  letI := (projection_isPosetCover p hp hs).realization_hasDimensionLE 2
  apply (orderRealization_acyclic_iff_strict_isAcyclic (Cover p hp)
    (orderCover_connected p hp hs)).mp
  exact (Whitehead.acyclic_iff_of_homotopyEquiv
    (realizationHomeomorph p hp hs).toHomotopyEquiv).mpr hac

end TopologicalOrderCover


end FiniteChains.Comb
end

namespace FiniteChains.PresModel
section
open Comb PresCocycleCover CategoryTheory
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
    (hsat : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ), FoxSat (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) := by
  letI : Nonempty (PresPos w) := ⟨ptBase w⟩
  letI : (nerve (PresPos w)).HasDimensionLE 2 :=
    orderNerve_hasDimensionLE (presPosDimension w) (presPosDimension_strictMono w) 2
      (presPosDimension_le_two w)
  let N := subgroupPreimage ρ H
  let hr := subgroupPreimage_contains_relators w ρ hw H
  exact (quotientCovering w N hr).hasAcyclicRegularCover
    (quotient_isConnected w N hr hpos)
    (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))
    ((subgroupCoc w ρ hw H).cover_deck_transitive)
    (subgroupCover_isAcyclic w ρ hw hpos H hsat hperf)

/-- The compactness necessity argument produces an actual connected regular
topological cover with vanishing genuine singular homology. -/
theorem coveredPresentation_hasAcyclicRegularCover_of_cellChains
    (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (hchains : HasCellChainsLift (foxMatrixPres ρ)) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) := by grind [fs_exists_perfect_normal_of_cellChains, coveredPresentation_hasAcyclicRegularCover_of_perfect]

theorem coveredPresentation_hasAcyclicRegularCover_of_presChains
    (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
    (hchains : ∀ n, Nonempty (PresChainFS ρ n)) :
    Whitehead.HasAcyclicRegularCover (coveredPresentationTwoComplex w hpos) :=
  coveredPresentation_hasAcyclicRegularCover_of_cellChains w hpos ρ hw
    (hasCellChainsLift_of_presChainsFS ρ hchains)
end

end FiniteChains.PresModel

namespace FiniteChains.PresModel.PresWordEmbedding
section
open Comb
variable {α β J K : Type}
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length)
include hw hv in
/-- Dimension two removes all genuine three-boundaries in the universal
presentation model. Thus its actual pi2 map is zero exactly when the strict
universal two-cycle map is zero. -/
theorem killsPi2_iff_strict_cycles_zero :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
      ∀ c,
        Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))) c = 0 →
          chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c = 0 := by
  rw [killsPi2_orderRealization_iff_universal_cycles_bound h.posMap h.posMap.monotone (ptBase w)
    (presPos_isConnected w (fun j => List.length_pos_iff.mp (hw j)))
    (presPos_isConnected v (fun j => List.length_pos_iff.mp (hv j)))]
  constructor
  · intro hz c hc
    have hi : Comb.bdry2 (orderCx (UOrder (PresPos w) (ptBase w)))
        (chain2 (strictOrderIncl _) c) = 0 := by
      rw [bdry2_chain2, hc, map_zero]
    obtain ⟨b, hb⟩ := hz (chain2 (strictOrderIncl _) c) hi
    have he := congrArg normalizeOrdChain2 hb
    have hn :=
      normalizeOrdChain2_inclusion c
    erw [presPos_cover_normalized_three_boundary_zero,
      normalizeOrdChain2_strict_map h.universalMap h.universalMap_strictMono, hn] at he
    exact he.symm
  · intro hz c hc
    let d := chain2 (orderCxMap h.universalMap h.universalMap.monotone) c
    have hd : Comb.bdry2 (orderCx (UOrder (PresPos v) (ptBase v))) d = 0 := by
      rw [bdry2_chain2, hc, map_zero]
    have hn : normalizeOrdChain2 d = 0 := by
      rw [normalizeOrdChain2_strict_map h.universalMap h.universalMap_strictMono]
      exact hz _ (normalizeOrdChain2_cycle c hc)
    have he := ordNormalization_cycle_boundary d hd
    rw [hn, map_zero, sub_zero] at he
    exact ⟨ordNormalizationHomotopy2 d, he.symm⟩

variable [DecidableEq α]
  (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hwm : ∀ j, FreeGroup.mk (w j) = ρ j) (hvm : ∀ k, FreeGroup.mk (v k) = σ k)

/-- The actual Fox-kernel equivalence has exactly the lifted-relator group
coordinates used by the naturality theorem. -/
theorem foxCycle_coordinates
    c :
    groupCellChainEquiv.symm (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw c).val =
      presUniversalRelatorGroupChainEquiv ρ w hwm hw
        (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c.val) := by aesop

include hw hv in
/-- Exact naturality with the Fox boundary kernel. -/
theorem strict_cycles_zero_iff_fox :
    (∀ c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))) c = 0 →
        chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c = 0) ↔
    ∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell)
        (groupCellChainEquiv.symm z.val) = 0 := by
  constructor
  · intro hz z
    obtain ⟨c, rfl⟩ := (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw).surjective z
    rw [foxCycle_coordinates hw ρ hwm c,
      ← h.universalRelatorChain_group_map ρ σ hwm hvm hw hv,
      hz c.val c.property, map_zero, map_zero]
  · intro hz c hc
    apply presCoverRelatorChain_cycle_injective v uOrderEnd (presUniversalEnd_isPosetCover v hv)
      hv _ 0 (by rw [bdry2_chain2, hc, map_zero]) (map_zero _) _
    apply (presUniversalRelatorGroupChainEquiv σ v hvm hv).injective
    rw [map_zero, map_zero, h.universalRelatorChain_group_map]
    have he := hz (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw ⟨c, hc⟩)
    rwa [foxCycle_coordinates hw ρ hwm] at he

include hw hv in
/-- The genuine topological pi2-killing condition is precisely the algebraic
Fox-cycle condition for this labelled presentation inclusion. All comparison
maps and naturality statements in this equivalence have been proved. -/
theorem killsPi2_iff_fox :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
    ∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell)
        (groupCellChainEquiv.symm z.val) = 0 :=
  (h.killsPi2_iff_strict_cycles_zero hw hv).trans (h.strict_cycles_zero_iff_fox hw hv ρ σ hwm hvm)
end

section
open Comb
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
end

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains
section
open Comb
variable {α β J K Q : Type} [DecidableEq α] [Group Q]
theorem fox_kernel_vanish_iff_univCover (ρ : J → FreeGroup α)
    (φ : PresGroup ρ →* Q) (g : J → K) :
    (∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map φ g) (groupCellChainEquiv.symm z.val) = 0) ↔
    ∀ c : PresGroup ρ × J →₀ ℤ, Comb.bdry2 (univCover ρ) c = 0 →
      Finsupp.mapDomain (Prod.map φ g) c = 0 := by
  have hb (c : PresGroup ρ × J →₀ ℤ) :
      Comb.bdry2 (univCover ρ) c = 0 ↔
        coverSecondBoundary (relSub ρ) ρ (groupCellChainEquiv c) = 0 := by
    erw [fs_coverComplex_bdry2]
    exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
  constructor
  · intro hz c hc
    simpa [LinearEquiv.symm_apply_apply] using hz ⟨groupCellChainEquiv c, (hb c).mp hc⟩
  · simp_all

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
  (h.killsPi2_iff_fox hw hv ρ σ hwm hvm).trans
    (fox_kernel_vanish_iff_univCover ρ (h.groupHom ρ σ hwm hvm) h.cell)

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
      (h.relator_compat ρ σ hwm hvm)).symm

end PresModel.PresWordEmbedding
end

end FiniteChains

namespace FiniteChains.PresModel
section
variable {α J : ℕ → Type}
def presentationMarkedGenerator (f : ∀ i, α i ↪ α (i + 1)) (a : α 0) : ∀ i, α i
  | 0 => a
  | i + 1 => f i (presentationMarkedGenerator f a i)

variable [∀ i, DecidableEq (α i)]
  (ρ : ∀ i, J i → FreeGroup (α i))
  (f : ∀ i, α i ↪ α (i + 1)) (g : ∀ i, J i ↪ J (i + 1))
  (hr : ∀ i j, ρ (i + 1) (g i j) = FreeGroup.map (f i) (ρ i j)) (a : α 0)

/-- All nonempty word representatives and their literal compatibility are
derived from the labelled group presentations, simultaneously at every stage. -/
def canonicalPresentationStep i :
    PresWordEmbedding (presCanonicalWords (ρ i) (presentationMarkedGenerator f a i))
      (presCanonicalWords (ρ (i + 1)) (presentationMarkedGenerator f a (i + 1))) :=
  canonicalPresWordEmbedding (ρ i) (ρ (i + 1)) (f i) (g i) (hr i)
    (presentationMarkedGenerator f a i)
end

end FiniteChains.PresModel

/-! The concrete relative induction as `PresChainFS` and hence as actual
topological presentation chains. The zeroth presentation is the original
core itself, not a larger presentation merely containing it. Unverified. -/


namespace FiniteChains.PresInclusionFS
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

theorem zero_universal_chains
    (hz : ∀ x, FSIsFoxCycle ρ x → (mor ρ τ g f hg hf hrel).cells x = 0)
    u (hu : Comb.bdry2 (Comb.univCover ρ) u = 0) :
    Finsupp.mapDomain (Prod.map (groupHom ρ τ g f hrel) f) u = 0 := by
  apply (Comb.fs_univCover_zero_pi2_iff ρ (groupHom ρ τ g f hrel) f hf).2 ?_ u hu
  intro v hv
  apply hz v
  ext i : 1
  simpa [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hv i
end FiniteChains.PresInclusionFS

namespace FiniteChains.RelativeNormalForm.AmbientChain
variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : AmbientChain core n)

def chainGen : ℕ → Type
  | 0 => A
  | _ + 1 => A ⊕ c.extraGen

instance chainGenDecidableEq : (i : ℕ) → DecidableEq (c.chainGen i)
  | 0 => Classical.decEq _
  | _ + 1 => @instDecidableEqSum A c.extraGen (Classical.decEq _) (Classical.decEq _)

def chainCell : ℕ → Type
  | 0 => C
  | i + 1 => C ⊕ {s // c.stage i s}

def chainRel : ∀ i, c.chainCell i → FreeGroup (c.chainGen i)
  | 0 => core
  | i + 1 => rawPresentation core (restrictedExtra c.rel (c.stage i))

def chainGenIncl : ∀ i, c.chainGen i → c.chainGen (i + 1)
  | 0 => Sum.inl
  | _ + 1 => id

def chainCellIncl : ∀ i, c.chainCell i → c.chainCell (i + 1)
  | 0 => Sum.inl
  | i + 1 => oldCellIncl (c.mono i)

theorem chainGenIncl_injective i : Function.Injective (c.chainGenIncl i) := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem chainCellIncl_injective i : Function.Injective (c.chainCellIncl i) := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i => exact oldCellIncl_injective (c.mono i)

theorem chainRel_incl i j :
    c.chainRel (i + 1) (c.chainCellIncl i j) = FreeGroup.map (c.chainGenIncl i) (c.chainRel i j) := by
  cases i with
  | zero => rfl
  | succ i =>
      cases j with
      | inl j => exact (FreeGroup.map.id (FreeGroup.map Sum.inl (core j))).symm
      | inr j => exact (FreeGroup.map.id (c.rel j.val)).symm

theorem chainMor_zero (hinj : Function.Injective (expMatrix core)) i (hi : i < n + 1)
    x
    (hx : FSIsFoxCycle (c.chainRel i) x) :
    (PresInclusionFS.mor (c.chainRel i) (c.chainRel (i + 1))
      (c.chainGenIncl i) (c.chainCellIncl i) (c.chainGenIncl_injective i)
      (c.chainCellIncl_injective i) (c.chainRel_incl i)).cells x = 0 := by
  cases i with
  | zero =>
      exact coreIntoRaw_zero core (restrictedExtra c.rel (c.stage 0)) hinj
        (c.core_trivial 0) x hx
  | succ i => exact c.zero i (by omega) x hx

/-- Every hypothesis in the presentation-chain zero field is supplied by
the actual finite-support construction. -/
def toPresChainFS (hinj : Function.Injective (expMatrix core)) : PresChainFS core (n + 1) where
  gen := c.chainGen
  cell := c.chainCell
  decGen := c.chainGenDecidableEq
  rel := c.chainRel
  genIncl := c.chainGenIncl
  genIncl_injective := c.chainGenIncl_injective
  cellIncl := c.chainCellIncl
  cellIncl_injective := c.chainCellIncl_injective
  rel_incl := c.chainRel_incl
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base := by intro j; exact (FreeGroup.map.id (core j)).symm
  zero_pi2 := by
    intro i hi u hu
    exact PresInclusionFS.zero_universal_chains (c.chainRel i) (c.chainRel (i + 1))
      (c.chainGenIncl i) (c.chainCellIncl i) (c.chainGenIncl_injective i)
      (c.chainCellIncl_injective i) (c.chainRel_incl i) (c.chainMor_zero hinj i hi) u hu

theorem chain_proper i (hi : i < n + 1) :
    (∃ a, a ∉ Set.range (c.chainGenIncl i)) ∨
      ∃ j, j ∉ Set.range (c.chainCellIncl i) := by
  cases i with
  | zero =>
      left
      exact ⟨Sum.inr c.fresh, by rintro ⟨a, h⟩; exact Sum.inl_ne_inr h⟩
  | succ i =>
      obtain ⟨s, hs, hsp⟩ := c.strict i (by omega)
      right
      refine ⟨Sum.inr ⟨s, hs⟩, ?_⟩
      rintro ⟨j, hj⟩
      cases j with
      | inl j => exact Sum.inl_ne_inr hj
      | inr j =>
          have he : j.val = s := congrArg Subtype.val (Sum.inr.inj hj)
          exact hsp (he ▸ j.property)

end FiniteChains.RelativeNormalForm.AmbientChain

/-! The acyclic-core sufficiency construction with its explicit initial
pair, actual genus replacement, actual terminal extension, and actual
topological presentation realization all supplied. Unverified source. -/


namespace FiniteChains

theorem FSIsCockcroft.redecide {A J : Type} [dA : DecidableEq A]
    {ρ : J → FreeGroup A} (h : FSIsCockcroft ρ) dA' :
    @FSIsCockcroft A J dA' ρ := by
  have hd : dA' = dA := Subsingleton.elim _ _
  grind

end FiniteChains

namespace FiniteChains.RelativeNormalForm
variable {A C : Type} (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

def actualInitial : AmbientChain core 0 := by
  refine AmbientChain.initial (core := core) (InitialFS.fresh A) (InitialFS.extra core)
    ?_ (InitialFS.core_trivial core hcore.2)
  exact @FSIsCockcroft.redecide _ _ _ _ (InitialFS.isCockcroft core hcore) _

def actualAmbientChain n : AmbientChain core n :=
  ambientChains core hcore (actualInitial core hcore) n

theorem actualAmbientChain_finite [Finite A] n :
    Finite (actualAmbientChain core hcore n).extraGen ∧
      Finite (actualAmbientChain core hcore n).extraCell := by
  induction n with
  | zero =>
      change Finite (InitialFS.ExtraGen A) ∧ Finite (InitialFS.ExtraCell A)
      constructor
      · infer_instance
      · unfold InitialFS.ExtraCell
        infer_instance
  | succ n ih =>
      letI := ih.1
      letI := ih.2
      change Finite (NextExtraGen core hcore.2 (actualAmbientChain core hcore n).rel) ∧
        Finite (NextExtraCell core hcore.2 (actualAmbientChain core hcore n).rel)
      constructor <;> infer_instance

end FiniteChains.RelativeNormalForm

/-! Retain the actual maps and the triviality on fundamental groups in
the acyclic presentation construction. These data are needed by regular
cover descent and are lost if one retains only the existence of HasChain.
 -/


namespace FiniteChains.RelativeNormalForm.AmbientChain
open Comb

variable {A C : Type} {core : C → FreeGroup A} {n : ℕ}
  (c : AmbientChain core n)

def cellComplex (i : ℕ) : Complex2 := presComplex (c.chainRel i)

def cellInclusion i : Hom (c.cellComplex i) (c.cellComplex (i + 1)) :=
  presInclHom (c.chainGenIncl i) (c.chainGenIncl_injective i)
    (c.chainRel i) (c.chainRel (i + 1)) (c.chainCellIncl i) (c.chainRel_incl i)

theorem cellInclusion_zero (hinj : Function.Injective (expMatrix core))
    i (hi : i < n + 1) : ZeroPi2 (c.cellInclusion i) := by
  apply (zeroPi2_presInclHom_iff (ρ := c.chainRel i) (σ := c.chainRel (i + 1))
    (c.chainGenIncl i) (c.chainGenIncl_injective i)
    (c.chainCellIncl i) (c.chainRel_incl i)).mpr
  exact (c.toPresChainFS hinj).zero_pi2 i hi

theorem first_cellInclusion_pi1Trivial : Pi1Trivial (c.cellInclusion 0) := by
  apply (pi1Trivial_presInclHom_iff (ρ := c.chainRel 0) (σ := c.chainRel 1)
    (c.chainGenIncl 0) (c.chainGenIncl_injective 0)
    (c.chainCellIncl 0) (c.chainRel_incl 0)).mpr
  intro w
  induction w using QuotientGroup.induction_on with
  | H w =>
      let f :=
        (QuotientGroup.mk' (relSub (c.chainRel 1))).comp (FreeGroup.map Sum.inl)
      have hf : f = 1 := by
        apply FreeGroup.ext_hom
        intro a
        exact c.core_trivial 0 a
      exact DFunLike.congr_fun hf w

end FiniteChains.RelativeNormalForm.AmbientChain

namespace FiniteChains.RelativeNormalForm
variable {A C : Type} (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

end FiniteChains.RelativeNormalForm

/-! The actual acyclic-core ambient construction lifted back from its
spanning-tree presentation to the original combinatorial complex. All
original vertices, edges, and faces remain literal old cells. Pending
final Lean verification. -/

namespace FiniteChains.Comb.RelativeTreeAmbientChain
open SpanningTree RelativeNormalForm RelativeTreeExtension

variable {D : Complex2} (T : SpanningTree D) {n : ℕ}
  (c : AmbientChain (treeRel T) n)

def stageEdges : ℕ → Type
  | 0 => D.E
  | _ + 1 => D.E ⊕ c.extraGen

def stageSource : ∀ i, stageEdges T c i → D.V
  | 0 => D.src
  | _ + 1 => source T

def stageTarget : ∀ i, stageEdges T c i → D.V
  | 0 => D.tgt
  | _ + 1 => target T

def stageBase : ∀ i, c.chainCell i → D.V
  | 0 => D.base
  | _ + 1 => Sum.elim D.base (fun _ => T.root)

def stageAttaching : ∀ i, c.chainCell i → List (stageEdges T c i × Bool)
  | 0 => D.att
  | i + 1 => Sum.elim (fun f => oldPath (D.att f))
      (fun s => readWord T (restrictedExtra c.rel (c.stage i) s).toWord)

/-- Keep the face family definitionally equal to the ambient chain's
family also at a variable index; this avoids transporting face labels. -/
def stages (i : ℕ) : Complex2 where
  V := D.V
  E := stageEdges T c i
  F := c.chainCell i
  src := stageSource T c i
  tgt := stageTarget T c i
  base := stageBase T c i
  att := stageAttaching T c i
  att_isLoop := by
    cases i with
    | zero => exact D.att_isLoop
    | succ i => exact (complex T (restrictedExtra c.rel (c.stage i))).att_isLoop

def trees : ∀ i, SpanningTree (stages T c i)
  | 0 => T
  | i + 1 => tree T (restrictedExtra c.rel (c.stage i))

def inclusions : ∀ i, Hom (stages T c i) (stages T c (i + 1))
  | 0 => oldInclusion T (restrictedExtra c.rel (c.stage 0))
  | i + 1 => inclusion T (restrictedExtra c.rel (c.stage i))
      (restrictedExtra c.rel (c.stage (i + 1))) (labelIncl (c.mono i)) (fun _ => rfl)

theorem inclusions_V i : Function.Injective (inclusions T c i).onV := by
  cases i <;> exact Function.injective_id

theorem inclusions_E i : Function.Injective (inclusions T c i).onE := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem inclusions_F i : Function.Injective (inclusions T c i).onF := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i =>
      exact c.chainCellIncl_injective (i + 1)

theorem trees_inclusions i e :
    (trees T c (i + 1)).isTree ((inclusions T c i).onE e) ↔
      (trees T c i).isTree e := by
  cases i <;> exact Iff.rfl

def generatorCoordinates : ∀ i, NonTree (trees T c i) ≃ c.chainGen i
  | 0 => Equiv.refl _
  | i + 1 => generatorEquiv T (restrictedExtra c.rel (c.stage i))

theorem relatorCoordinates i f :
    c.chainRel i f = FreeGroup.map (generatorCoordinates T c i)
      (treeRel (trees T c i) f) := by
  cases i with
  | zero => exact (FreeGroup.map.id (treeRel T f)).symm
  | succ i =>
      exact (treeRel_equation T (restrictedExtra c.rel (c.stage i)) f).symm

def presentationCoordinates i :
    Hom (presComplex (treeRel (trees T c i))) (c.cellComplex i) :=
  PresGeneratorRelabel.forward (generatorCoordinates T c i) _ _ (relatorCoordinates T c i)

def inversePresentationCoordinates i :
    Hom (c.cellComplex i) (presComplex (treeRel (trees T c i))) :=
  PresGeneratorRelabel.backward (generatorCoordinates T c i) _ _ (relatorCoordinates T c i)

def collapsedInclusion i :
    Hom (presComplex (treeRel (trees T c i)))
      (presComplex (treeRel (trees T c (i + 1)))) :=
  presInclHom (nonTreeIncl (trees_inclusions T c i))
    (nonTreeIncl_injective (trees_inclusions T c i) (inclusions_E T c i))
    _ _ (inclusions T c i).onF (treeRel_onF (trees_inclusions T c i))

theorem generatorCoordinates_natural i a :
    generatorCoordinates T c (i + 1) (nonTreeIncl (trees_inclusions T c i) a) =
      c.chainGenIncl i (generatorCoordinates T c i a) := by
  cases i with
  | zero => rfl
  | succ i => rcases a with ⟨a | z, ha⟩ <;> rfl

theorem presentationCoordinates_square i :
    (presentationCoordinates T c (i + 1)).comp (collapsedInclusion T c i) =
      (c.cellInclusion i).comp (presentationCoordinates T c i) := by
  apply Hom.ext'
  · rfl
  · exact funext (generatorCoordinates_natural T c i)
  · cases i <;> rfl

theorem zeroPi2_inclusions (hinj : Function.Injective (expMatrix (treeRel T)))
    i (hi : i < n + 1) : ZeroPi2 (inclusions T c i) := by
  apply zeroPi2_of_zeroPi2_presInclHom (trees_inclusions T c i) (inclusions_E T c i)
  exact zeroPi2_of_retraction_square (collapsedInclusion T c i) (c.cellInclusion i)
    (presentationCoordinates T c i) (presentationCoordinates T c (i + 1))
    (inversePresentationCoordinates T c (i + 1))
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c i) (c.cellInclusion_zero hinj i hi)

theorem first_inclusion_pi1Trivial : Pi1Trivial (inclusions T c 0) := by
  apply pi1Trivial_of_pi1Trivial_presInclHom (trees_inclusions T c 0) (inclusions_E T c 0)
  exact pi1Trivial_of_retraction_square (collapsedInclusion T c 0) (c.cellInclusion 0)
    (presentationCoordinates T c 0) (presentationCoordinates T c 1)
    (inversePresentationCoordinates T c 1)
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c 0) c.first_cellInclusion_pi1Trivial

theorem inclFrom_pi1Trivial : ∀ i, 1 ≤ i →
    Pi1Trivial (inclFrom (stages T c) (inclusions T c) i)
  | 0, hi => by omega
  | 1, _ => fun a p hp => first_inclusion_pi1Trivial T c a p hp
  | i + 2, _ => Pi1Trivial.comp_left (inclusions T c (i + 1))
      (inclFrom_pi1Trivial (i + 1) (by omega))

def relativeChain (hinj : Function.Injective (expMatrix (treeRel T))) :
    RelativeCellChain (stages T c) (n + 1) where
  inc := inclusions T c
  incV := inclusions_V T c
  incE := inclusions_E T c
  incF := inclusions_F T c
  conn := by
    intro i
    cases i with
    | zero =>
        intro a b
        exact ⟨revPath (T.treePath a) ++ T.treePath b,
          (isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b)⟩
    | succ i => exact connected T (restrictedExtra c.rel (c.stage i))
  zero := zeroPi2_inclusions T c hinj
  pi1 := fun i hi _ => inclFrom_pi1Trivial T c i hi

/-- An explicit relative chain over D itself, from the bijective
exponent boundary of its tree presentation. No cells of D are collapsed
in the resulting chain. -/
def actualRelativeChain h n :
    RelativeCellChain (stages T (actualAmbientChain (treeRel T) h n)) (n + 1) :=
  relativeChain T (actualAmbientChain (treeRel T) h n) h.1

end FiniteChains.Comb.RelativeTreeAmbientChain

/-! Unconditional relative chains over any acyclic combinatorial
two-complex with a spanning tree. All original cells and the full
fundamental-group data are retained. Pending final Lean verification. -/

namespace FiniteChains.Comb
open SpanningTree RelativeNormalForm RelativeTreeAmbientChain

variable {D : Complex2.{0}} (T : SpanningTree D) (hD : IsAcyclic D)

def acyclicRelativeStages (n : ℕ) : ℕ → Complex2 :=
  stages T (actualAmbientChain (treeRel T) (expMatrix_bijective_of_acyclic T hD) n)

def acyclicRelativeCellChain n :
    RelativeCellChain (acyclicRelativeStages T hD n) (n + 1) :=
  actualRelativeChain T (expMatrix_bijective_of_acyclic T hD) n


end FiniteChains.Comb

/-! The actual regular-cover sufficiency construction in the cellular
category: build relative chains upstairs and descend their particular
maps. No finite-cell or spherical-generation premise remains. The
topological realization of this result is a separate bridge. Pending
final Lean verification. -/

namespace FiniteChains.Comb
variable {D K : Complex2} (T : SpanningTree D) (hD : IsAcyclic D)
  (p : Hom D K)

def regularCoverChainStages (n : ℕ) : ℕ → Complex2 :=
  (acyclicRelativeCellChain T hD n).desc p

def regularCoverChainInclusion n i :
    Hom (regularCoverChainStages T hD p n i) (regularCoverChainStages T hD p n (i + 1)) :=
  (acyclicRelativeCellChain T hD n).descInc p i


theorem regularCoverChainInclusion_V n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onV :=
  (acyclicRelativeCellChain T hD n).descInc_injective_V p i

theorem regularCoverChainInclusion_E n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onE :=
  (acyclicRelativeCellChain T hD n).descInc_injective_E p i

theorem regularCoverChainInclusion_F n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onF :=
  (acyclicRelativeCellChain T hD n).descInc_injective_F p i

theorem regularCoverChain_connected (hp : IsCovering p) n i :
    IsConnected (regularCoverChainStages T hD p n i) :=
  (acyclicRelativeCellChain T hD n).desc_connected p hp T.root i

variable (hp : IsCovering p) {Q : Type v} [Group Q]
  (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)


/-- The actual descended inclusions form an arbitrary-length cellular
chain beginning literally at K. Strictness is regularCoverChain_proper. -/
def regularCoverTopChain n : TopChainFS K (n + 1) where
  X := regularCoverChainStages T hD p n
  inc := regularCoverChainInclusion T hD p n
  incV := regularCoverChainInclusion_V T hD p n
  incE := regularCoverChainInclusion_E T hD p n
  incF := regularCoverChainInclusion_F T hD p n
  conn := regularCoverChain_connected T hD p hp n
  zero_pi2 := (fun n i hi => (acyclicRelativeCellChain T hD n).descInc_zeroPi2 p hp a hr he hf hD T.root i hi) n

end FiniteChains.Comb

/-! The actual descended chains have stronger strictness than a generic
cellular chain: a fresh loop or a fresh face at every step. Thus tree
collapse cannot erase their strict inclusions. Pending final Lean check. -/

namespace FiniteChains.Comb

namespace RelativeCellChain
variable {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelativeCellChain c n)
  {K : Complex2.{u}} (p : Hom (c 0) K)

theorem descInc_freshLoopOrFace i (h : FreshLoopOrFace (R.inc i)) :
    FreshLoopOrFace (R.descInc p i) := by
  rcases h with ⟨e, hloop, he⟩ | ⟨f, hf⟩
  · left
    cases i with
    | zero =>
        have hoff : ∀ d, (inclFrom c R.inc 1).onE d ≠ e := by tauto
        let w : OffE (inclFrom c R.inc 1) := ⟨e, hoff⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · change pushV p (inclFrom c R.inc 1) ((c 1).src e) =
            pushV p (inclFrom c R.inc 1) ((c 1).tgt e)
          exact congrArg (pushV p (inclFrom c R.inc 1)) hloop
        · rintro ⟨d, hd⟩
          exact Sum.inl_ne_inr hd
    | succ i =>
        have hoff : ∀ d, (inclFrom c R.inc (i + 2)).onE d ≠ e := by
          intro d hd
          exact he ⟨(inclFrom c R.inc (i + 1)).onE d, hd⟩
        let w : OffE (inclFrom c R.inc (i + 2)) := ⟨e, hoff⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · change pushV p (inclFrom c R.inc (i + 2)) ((c (i + 2)).src e) =
            pushV p (inclFrom c R.inc (i + 2)) ((c (i + 2)).tgt e)
          exact congrArg (pushV p (inclFrom c R.inc (i + 2))) hloop
        · rintro ⟨d, hd⟩
          cases d with
          | inl d => exact Sum.inl_ne_inr hd
          | inr d =>
              exact he ⟨d.val, pushE_eq_inr_imp p _ (R.inclE (i + 2))
                ((R.inc (i + 1)).onE d.val) w hd⟩
  · right
    cases i with
    | zero =>
        have hoff : ∀ d, (inclFrom c R.inc 1).onF d ≠ f := by tauto
        refine ⟨Sum.inr (⟨f, hoff⟩ : OffF (inclFrom c R.inc 1)), ?_⟩
        rintro ⟨d, hd⟩
        exact Sum.inl_ne_inr hd
    | succ i =>
        have hoff : ∀ d, (inclFrom c R.inc (i + 2)).onF d ≠ f := by
          intro d hd
          exact hf ⟨(inclFrom c R.inc (i + 1)).onF d, hd⟩
        let w : OffF (inclFrom c R.inc (i + 2)) := ⟨f, hoff⟩
        refine ⟨Sum.inr w, ?_⟩
        rintro ⟨d, hd⟩
        cases d with
        | inl d => exact Sum.inl_ne_inr hd
        | inr d =>
            exact hf ⟨d.val, pushF_eq_inr_imp p _ (R.inclF (i + 2))
              ((R.inc (i + 1)).onF d.val) w hd⟩

end RelativeCellChain

namespace RelativeTreeAmbientChain
open SpanningTree RelativeNormalForm
variable {D : Complex2} (T : SpanningTree D) {n : ℕ}
  (c : AmbientChain (treeRel T) n)

theorem inclusions_freshLoopOrFace i (hi : i < n + 1) :
    FreshLoopOrFace (inclusions T c i) := by
  cases i with
  | zero =>
      left
      refine ⟨Sum.inr c.fresh, rfl, ?_⟩
      rintro ⟨d, hd⟩
      exact Sum.inl_ne_inr hd
  | succ i =>
      rcases c.chain_proper (i + 1) hi with ⟨a, ha⟩ | ⟨f, hf⟩
      · tauto
      · tauto

end RelativeTreeAmbientChain

theorem regularCoverChain_freshLoopOrFace {D K : Complex2}
    (T : SpanningTree D) (hD : IsAcyclic D) (p : Hom D K)
    (n i : ℕ) (hi : i < n + 1) :
    FreshLoopOrFace (regularCoverChainInclusion T hD p n i) :=
  (acyclicRelativeCellChain T hD n).descInc_freshLoopOrFace p i
    (RelativeTreeAmbientChain.inclusions_freshLoopOrFace T
      (RelativeNormalForm.actualAmbientChain (SpanningTree.treeRel T)
        (SpanningTree.expMatrix_bijective_of_acyclic T hD) n) i hi)

end FiniteChains.Comb

namespace Whitehead
section
open scoped Topology
open FiniteChains.RelativeAttachment
variable (K : TwoComplex) {P J : Type} [TopologicalSpace P]
  (e : ContinuousMap.HomotopyEquiv P K) (n : ℕ)
  (r : C(BoundaryFamily J (Fin n → ℝ), P))
structure CellularDiskTransfer where
  target : TwoComplex
  oldEmbedding : CWCellEmbedding K target
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment r) target
  square : comparison.toFun.comp
      (⟨old r (boundaryFamilyInclusion J (Fin n → ℝ)), old_continuous _ _⟩ :
        C(P, DiskAttachment r)) = oldEmbedding.map.comp e.toFun
  finite : FiniteCells K → Finite J → FiniteCells target
  proper : Nonempty J → ∃ z : target, z ∉ Set.range oldEmbedding.map

def cellularDiskTransferOfRepresentative (hn : 0 < n) (hn₂ : n ≤ 2)
    q
    (H : (e.toFun.comp r).Homotopy q) (hq : FiniteLowerBoundary n q) :
    CellularDiskTransfer K e n r := by
  let x₀ : K := Classical.choice inferInstance
  let L := diskAttachmentTwoComplex K n hn hn₂ q x₀ hq
  let E := diskAttachmentCellEmbedding K n hn hn₂ q x₀ hq
  let D := (diskAttachmentBaseChangeHomotopyEquiv r e).trans
    (diskAttachingHomotopyEquiv (e.toFun.comp r) q H)
  refine {
    target := L
    oldEmbedding := E
    comparison := D
    square := ?_
    finite := ?_
    proper := ?_ }
  · apply ContinuousMap.ext
    intro p
    exact (congrArg (diskAttachingHomotopyEquiv (e.toFun.comp r) q H)
      (diskAttachmentBaseChangeHomotopyEquiv_old r e p)).trans
        (diskAttachingHomotopyEquiv_old (e.toFun.comp r) q H (e p))
  · intro hK hJ
    letI := hJ
    exact diskAttachment_finiteCells K n hn hn₂ q x₀ hq hK
  · intro hJ
    letI := hJ
    have hnrange : Set.range E.map ≠ Set.univ :=
      diskAttachment_old_ne_univ K n hn hn₂ q x₀ hq
    by_contra! hall
    exact hnrange (Set.eq_univ_of_forall hall)

/-- Every actual disk extension in one of the two permitted dimensions
has a transfer. All cellularity and finite boundary-support conditions
are supplied by the original-CW cellularization constructions. -/
def cellularDiskTransfer (hn : n = 1 ∨ n = 2) : CellularDiskTransfer K e n r := by
  by_cases h₁ : n = 1
  · subst n
    let a := e.toFun.comp r
    exact cellularDiskTransferOfRepresentative K e 1 r zero_lt_one (by omega)
      (vertexBoundaryMap a) (vertexBoundaryHomotopy a)
      (vertexBoundaryMap_finiteLowerBoundary a)
  · have h₂ : n = 2 := hn.resolve_left h₁
    subst n
    let a := e.toFun.comp r
    let h := FiniteChains.ClassicalCW.boundaryFamily_into_oneSkeleton K a
    let q := Classical.choose h
    have hq := Classical.choose_spec h
    exact cellularDiskTransferOfRepresentative K e 2 r (by omega) le_rfl q
      (Classical.choice hq.1) hq.2

namespace CellularDiskTransfer

end CellularDiskTransfer
end

section
open scoped Topology
open FiniteChains.RelativeAttachment
variable (K : TwoComplex) {P J₁ J₂ : Type} [TopologicalSpace P]
  (e : ContinuousMap.HomotopyEquiv P K)
  (r₁ : C(BoundaryFamily J₁ (Fin 1 → ℝ), P))
  (r₂ : C(BoundaryFamily J₂ (Fin 2 → ℝ), DiskAttachment r₁))
def oneTwoAttachmentMap : C(P, DiskAttachment r₂) :=
  (⟨old r₂ (boundaryFamilyInclusion J₂ (Fin 2 → ℝ)), old_continuous _ _⟩ :
    C(DiskAttachment r₁, DiskAttachment r₂)).comp
      ⟨old r₁ (boundaryFamilyInclusion J₁ (Fin 1 → ℝ)), old_continuous _ _⟩

structure OneTwoDiskTransfer where
  target : TwoComplex
  oldEmbedding : CWCellEmbedding K target
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment r₂) target
  square : comparison.toFun.comp (oneTwoAttachmentMap r₁ r₂) =
    oldEmbedding.map.comp e.toFun
  finite : FiniteCells K → Finite J₁ → Finite J₂ → FiniteCells target
  proper : Nonempty J₁ ∨ Nonempty J₂ → ∃ z : target, z ∉ Set.range oldEmbedding.map

def oneTwoDiskTransfer : OneTwoDiskTransfer K e r₁ r₂ := by
  let T₁ := cellularDiskTransfer K e 1 r₁ (Or.inl rfl)
  let T₂ := cellularDiskTransfer T₁.target T₁.comparison 2 r₂ (Or.inr rfl)
  refine {
    target := T₂.target
    oldEmbedding := T₂.oldEmbedding.comp T₁.oldEmbedding
    comparison := T₂.comparison
    square := ?_
    finite := fun hK hJ₁ hJ₂ => T₂.finite (T₁.finite hK hJ₁) hJ₂
    proper := ?_ }
  · apply ContinuousMap.ext
    intro p
    have h₂ := congrArg (fun f =>
      f (old r₁ (boundaryFamilyInclusion J₁ (Fin 1 → ℝ)) p)) T₂.square
    have h₁ := congrArg (fun f => f p) T₁.square
    exact h₂.trans (congrArg T₂.oldEmbedding.map h₁)
  · intro hJ
    rcases hJ with hJ | hJ
    · obtain ⟨z, hz⟩ := T₁.proper hJ
      refine ⟨T₂.oldEmbedding.map z, ?_⟩
      rintro ⟨x, hx⟩
      exact hz ⟨x, T₂.oldEmbedding.closedEmbedding.injective hx⟩
    · obtain ⟨z, hz⟩ := T₂.proper hJ
      refine ⟨z, ?_⟩
      rintro ⟨x, hx⟩
      exact hz ⟨T₁.oldEmbedding.map x, hx⟩

namespace OneTwoDiskTransfer

theorem killsPi2_iff (T : OneTwoDiskTransfer K e r₁ r₂) :
    KillsPi2 T.oldEmbedding.map ↔ KillsPi2 (oneTwoAttachmentMap r₁ r₂) := by
  apply killsPi2_homotopyEquiv_square_iff e T.comparison
  rw [T.square]

end OneTwoDiskTransfer
end

section
open FiniteChains.RelativeAttachment
open scoped Topology
structure DiskExtensionModel (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] where
  oneCells : Type
  twoCells : Type
  oneAttaching : C(BoundaryFamily oneCells (Fin 1 → ℝ), P)
  twoAttaching : C(BoundaryFamily twoCells (Fin 2 → ℝ), DiskAttachment oneAttaching)
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment twoAttaching) Q

namespace DiskExtensionModel

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (M : DiskExtensionModel P Q)

def map : C(P, Q) := M.comparison.toFun.comp (oneTwoAttachmentMap M.oneAttaching M.twoAttaching)

theorem killsPi2_iff : KillsPi2 M.map ↔ KillsPi2 (oneTwoAttachmentMap M.oneAttaching M.twoAttaching) :=
  killsPi2_homotopyEquiv_postcomp_iff M.comparison _

end DiskExtensionModel

structure TransferredModelStage (P : Type) [TopologicalSpace P] where
  complex : TwoComplex
  comparison : ContinuousMap.HomotopyEquiv P complex

variable {P : ℕ → Type} [∀ i, TopologicalSpace (P i)]
  (M : ∀ i, DiskExtensionModel (P i) (P (i + 1)))
  (K : TwoComplex) (e₀ : ContinuousMap.HomotopyEquiv (P 0) K)

def transferredModelStage : (i : ℕ) → TransferredModelStage (P i)
  | 0 => ⟨K, e₀⟩
  | i + 1 =>
    let R := transferredModelStage i
    let T := oneTwoDiskTransfer R.complex R.comparison (M i).oneAttaching (M i).twoAttaching
    ⟨T.target, (M i).comparison.symm.trans T.comparison⟩

def transferredModelStep i :
    CWCellEmbedding (transferredModelStage M K e₀ i).complex
      (transferredModelStage M K e₀ (i + 1)).complex :=
  (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
    (transferredModelStage M K e₀ i).comparison (M i).oneAttaching (M i).twoAttaching).oldEmbedding

theorem transferredModelStep_killsPi2 i (h : KillsPi2 (M i).map) :
    KillsPi2 (transferredModelStep M K e₀ i).map := by
  apply (OneTwoDiskTransfer.killsPi2_iff _ _ _ _
    (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
      (transferredModelStage M K e₀ i).comparison (M i).oneAttaching (M i).twoAttaching)).mpr
  exact ((M i).killsPi2_iff).mp h


theorem transferredModelStage_finite n (hK : FiniteCells K)
    (hfin : ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    FiniteCells (transferredModelStage M K e₀ n).complex := by
  have h : ∀ m, m ≤ n → FiniteCells (transferredModelStage M K e₀ m).complex := by
    intro m
    induction m with
    | zero => exact fun _ => hK
    | succ m ih =>
        intro hm
        have hc := hfin m (by omega)
        exact (oneTwoDiskTransfer (transferredModelStage M K e₀ m).complex
          (transferredModelStage M K e₀ m).comparison
          (M m).oneAttaching (M m).twoAttaching).finite
            (ih (by omega)) hc.1 hc.2
  exact h n le_rfl

include e₀ in
/-- All topological transfer and common-ambient construction steps are
discharged here. Applications supply the concrete relative models and
their already-derived zero-on-pi2 and strictness conclusions. -/
theorem hasChain_of_diskExtensionModels n
    (hp : ∀ i, i < n → Nonempty (M i).oneCells ∨ Nonempty (M i).twoCells)
    (hz : ∀ i, i < n → KillsPi2 (M i).map)
    finite
    (hfin : finite = true → FiniteCells K ∧
      ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    HasChain K n finite := by
  apply hasChain_of_successive_cellEmbeddings (transferredModelStep M K e₀) n
    (fun i hi => (fun M K e₀ i h => (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
          (transferredModelStage M K e₀ i).comparison
          (M i).oneAttaching (M i).twoAttaching).proper h) M K e₀ i (hp i hi))
    (fun i hi => transferredModelStep_killsPi2 M K e₀ i (hz i hi)) finite
  intro hf
  simp_all [transferredModelStage_finite]
end

end Whitehead

namespace FiniteChains.RelativeAttachment.DiskPresentationExtension
section
open ClassicalGraphModel
variable {A B J K : Type} (f : A ↪ B) (c : J ↪ K)
    (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
    (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B))
    (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)
abbrev NewGenerators := {b : B // b ∉ Set.range f}
abbrev NewRelators := {k : K // k ∉ Set.range c}

def sourceMap : C(DiskAttachment r, DiskAttachment s) :=
  desc r (boundaryFamilyInclusion J _)
    ((⟨old s (boundaryFamilyInclusion K _), old_continuous _ _⟩ : C(Rose B, _)).comp
      (diskRoseMap f))
    ⟨fun d => cell s (boundaryFamilyInclusion K _) ⟨c d.1, d.2⟩,
      continuous_sigma (fun j => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ => ClosedUnitBall (Fin 2 → ℝ)) (i := c j)))⟩
    (fun z => by
      change old s (boundaryFamilyInclusion K (Fin 2 → ℝ)) (diskRoseMap f (r z)) =
        cell s (boundaryFamilyInclusion K (Fin 2 → ℝ)) ⟨c z.1, unitBoundaryInclusion _ z.2⟩
      rw [h z]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨c z.1, z.2⟩).symm)

@[simp] theorem sourceMap_old x :
    sourceMap f c r s h (old r (boundaryFamilyInclusion J _) x) =
      old s (boundaryFamilyInclusion K _) (diskRoseMap f x) := rfl

@[simp] theorem sourceMap_cell d :
    sourceMap f c r s h (cell r (boundaryFamilyInclusion J _) d) =
      cell s (boundaryFamilyInclusion K _) ⟨c d.1, d.2⟩ := desc_cell ..

def oneAttaching : C(BoundaryFamily (NewGenerators f) (Fin 1 → ℝ), DiskAttachment r) :=
  ContinuousMap.const _ (old r (boundaryFamilyInclusion J _) (roseVertex A))

def roseDiskIntoOne : C(DiskFamily B (Fin 1 → ℝ), DiskAttachment (oneAttaching f r)) where
  toFun d := if hb : d.1 ∈ Set.range f then
    old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _)
        (cell (roseAttaching A) (boundaryFamilyInclusion A _) ⟨Classical.choose hb, d.2⟩))
    else cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) ⟨⟨d.1, hb⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro b
    by_cases hb : b ∈ Set.range f
    · simp only [dif_pos hb]
      exact (old_continuous _ _).comp ((old_continuous _ _).comp
        ((cell_continuous _ _).comp
          (continuous_sigmaMk (σ := fun _ : A => ClosedUnitBall (Fin 1 → ℝ))
            (i := Classical.choose hb))))
    · simp only [dif_neg hb]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : NewGenerators f => ClosedUnitBall (Fin 1 → ℝ))
          (i := ⟨b, hb⟩))

def roseIntoOne : C(Rose B, DiskAttachment (oneAttaching f r)) :=
  desc (roseAttaching B) (boundaryFamilyInclusion B _)
    (ContinuousMap.const _ (old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _) (roseVertex A))))
    (roseDiskIntoOne f r) (by
      rintro ⟨b, x⟩
      change _ = if hb : b ∈ Set.range f then _ else _
      split_ifs with hb
      · exact congrArg (fun y => old (oneAttaching f r) _ (old r _ y))
          (cell_boundary (roseAttaching A) _
            (boundaryFamilyInclusion_isClosedEmbedding A _).injective
            ⟨Classical.choose hb, x⟩).symm
      · exact (cell_boundary (oneAttaching f r) _
          (boundaryFamilyInclusion_isClosedEmbedding (NewGenerators f) _).injective
          ⟨⟨b, hb⟩, x⟩).symm)


theorem roseIntoOne_cell_image a d :
    roseIntoOne f r (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f a, d⟩) =
      old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
        (old r (boundaryFamilyInclusion J _)
          (cell (roseAttaching A) (boundaryFamilyInclusion A _) ⟨a, d⟩)) := by
  erw [desc_cell]
  have hb : f a ∈ Set.range f := ⟨a, rfl⟩
  simp [roseDiskIntoOne, ContinuousMap.coe_mk]

theorem roseIntoOne_cell_new b d :
    roseIntoOne f r (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨b.val, d⟩) =
      cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) ⟨b, d⟩ := by
  erw [desc_cell]
  simp only [roseDiskIntoOne, ContinuousMap.coe_mk, dif_neg b.property]

theorem roseIntoOne_map x : roseIntoOne f r (diskRoseMap f x) =
    old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _) x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching A) (boundaryFamilyInclusion A _) x
  cases z with
  | inl a => rfl
  | inr d =>
      erw [diskRoseMap_cell, roseIntoOne_cell_image]
      rfl

def twoAttaching : C(BoundaryFamily (NewRelators c) (Fin 2 → ℝ),
    DiskAttachment (oneAttaching f r)) :=
  (roseIntoOne f r).comp ⟨fun z => s ⟨z.1.val, z.2⟩,
    continuous_sigma (fun k => s.continuous.comp
      (continuous_sigmaMk (σ := fun _ => UnitBoundary (Fin 2 → ℝ)) (i := k.val)))⟩

def oneToTarget : C(DiskAttachment (oneAttaching f r), DiskAttachment s) :=
  desc (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
    (sourceMap f c r s h)
    ⟨fun d => old s (boundaryFamilyInclusion K _)
      (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨d.1.val, d.2⟩),
      continuous_sigma (fun b => (old_continuous s _).comp
        ((cell_continuous _ _).comp
          (continuous_sigmaMk (σ := fun _ => ClosedUnitBall (Fin 1 → ℝ)) (i := b.val))))⟩
    (fun z => by
      change old s _ (diskRoseMap f (roseVertex A)) = old s _ (cell _ _ _)
      rw [diskRoseMap_vertex]
      exact congrArg (old s _) (cell_boundary (roseAttaching B) _
        (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨z.1.val, z.2⟩).symm)

@[simp] theorem oneToTarget_old x :
    oneToTarget f c r s h (old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) x) =
      sourceMap f c r s h x := rfl

@[simp] theorem oneToTarget_cell d :
    oneToTarget f c r s h (cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) d) =
      old s (boundaryFamilyInclusion K _)
        (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨d.1.val, d.2⟩) := desc_cell ..

theorem oneToTarget_rose x :
    oneToTarget f c r s h (roseIntoOne f r x) = old s (boundaryFamilyInclusion K _) x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching B) (boundaryFamilyInclusion B _) x
  cases z with
  | inl a => rfl
  | inr d =>
      rcases d with ⟨b, d⟩
      by_cases hb : b ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hb
        erw [roseIntoOne_cell_image, oneToTarget_old, sourceMap_old, diskRoseMap_cell]
        rfl
      · change oneToTarget f c r s h (roseIntoOne f r (cell _ _ ⟨b, d⟩)) = _
        rw [roseIntoOne_cell_new f r ⟨b, hb⟩ d, oneToTarget_cell]
        rfl

def extensionToTarget : C(DiskAttachment (twoAttaching f c r s), DiskAttachment s) :=
  desc (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _)
    (oneToTarget f c r s h)
    ⟨fun d => cell s (boundaryFamilyInclusion K _) ⟨d.1.val, d.2⟩,
      continuous_sigma (fun k => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ => ClosedUnitBall (Fin 2 → ℝ)) (i := k.val)))⟩
    (fun z => (oneToTarget_rose f c r s h (s ⟨z.1.val, z.2⟩)).trans
      (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨z.1.val, z.2⟩).symm)

@[simp] theorem extensionToTarget_old x :
    extensionToTarget f c r s h (old (twoAttaching f c r s)
      (boundaryFamilyInclusion (NewRelators c) _) x) = oneToTarget f c r s h x := rfl

@[simp] theorem extensionToTarget_cell d :
    extensionToTarget f c r s h (cell (twoAttaching f c r s)
      (boundaryFamilyInclusion (NewRelators c) _) d) =
      cell s (boundaryFamilyInclusion K _) ⟨d.1.val, d.2⟩ := desc_cell ..
def sourceIntoExtension : C(DiskAttachment r, DiskAttachment (twoAttaching f c r s)) :=
  (⟨old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _),
    old_continuous _ _⟩ : C(DiskAttachment (oneAttaching f r), _)).comp
      ⟨old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _), old_continuous _ _⟩

def relatorDiskIntoExtension :
    C(DiskFamily K (Fin 2 → ℝ), DiskAttachment (twoAttaching f c r s)) where
  toFun d := if hk : d.1 ∈ Set.range c then
    sourceIntoExtension f c r s (cell r (boundaryFamilyInclusion J _) ⟨Classical.choose hk, d.2⟩)
    else cell (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _) ⟨⟨d.1, hk⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro k
    by_cases hk : k ∈ Set.range c
    · simp only [dif_pos hk]
      exact (sourceIntoExtension f c r s).continuous.comp
        ((cell_continuous r _).comp
          (continuous_sigmaMk (σ := fun _ : J => ClosedUnitBall (Fin 2 → ℝ))
            (i := Classical.choose hk)))
    · simp only [dif_neg hk]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : NewRelators c => ClosedUnitBall (Fin 2 → ℝ))
          (i := ⟨k, hk⟩))

def targetToExtension : C(DiskAttachment s, DiskAttachment (twoAttaching f c r s)) :=
  desc s (boundaryFamilyInclusion K _)
    ((⟨old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _),
      old_continuous _ _⟩ : C(DiskAttachment (oneAttaching f r), _)).comp (roseIntoOne f r))
    (relatorDiskIntoExtension f c r s) (by
      rintro ⟨k, a⟩
      change old (twoAttaching f c r s) _ (roseIntoOne f r (s ⟨k, a⟩)) =
        if hk : k ∈ Set.range c then _ else _
      split_ifs with hk
      · have hj : c (Classical.choose hk) = k := Classical.choose_spec hk
        have hs : s ⟨k, a⟩ = diskRoseMap f (r ⟨Classical.choose hk, a⟩) := by simp_all
        rw [hs, roseIntoOne_map]
        exact congrArg (sourceIntoExtension f c r s)
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨Classical.choose hk, a⟩).symm
      · exact (cell_boundary (twoAttaching f c r s) _
          (boundaryFamilyInclusion_isClosedEmbedding (NewRelators c) _).injective
          ⟨⟨k, hk⟩, a⟩).symm)

@[simp] theorem targetToExtension_old x :
    targetToExtension f c r s h (old s (boundaryFamilyInclusion K _) x) =
      old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _)
        (roseIntoOne f r x) := rfl

theorem targetToExtension_cell_image j d :
    targetToExtension f c r s h (cell s (boundaryFamilyInclusion K _) ⟨c j, d⟩) =
      sourceIntoExtension f c r s (cell r (boundaryFamilyInclusion J _) ⟨j, d⟩) := by
  erw [desc_cell]
  have hk : c j ∈ Set.range c := ⟨j, rfl⟩
  simp [relatorDiskIntoExtension, ContinuousMap.coe_mk]

theorem targetToExtension_cell_new k d :
    targetToExtension f c r s h (cell s (boundaryFamilyInclusion K _) ⟨k.val, d⟩) =
      cell (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _) ⟨k, d⟩ := by
  erw [desc_cell]
  simp only [relatorDiskIntoExtension, ContinuousMap.coe_mk, dif_neg k.property]

theorem targetToExtension_source x :
    targetToExtension f c r s h (sourceMap f c r s h x) = sourceIntoExtension f c r s x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) x
  cases z with
  | inl x =>
      erw [sourceMap_old, targetToExtension_old, roseIntoOne_map]
      rfl
  | inr d =>
      erw [sourceMap_cell, targetToExtension_cell_image]
      rfl

theorem extensionToTarget_source x :
    extensionToTarget f c r s h (sourceIntoExtension f c r s x) = sourceMap f c r s h x := rfl

theorem extensionToTarget_inverse x :
    extensionToTarget f c r s h (targetToExtension f c r s h x) = x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective s (boundaryFamilyInclusion K _) x
  cases z with
  | inl x =>
      erw [targetToExtension_old, extensionToTarget_old, oneToTarget_rose]
      rfl
  | inr d =>
      rcases d with ⟨k, d⟩
      by_cases hk : k ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hk
        erw [targetToExtension_cell_image, extensionToTarget_source, sourceMap_cell]
        rfl
      · change extensionToTarget f c r s h (targetToExtension f c r s h (cell s _ ⟨k, d⟩)) = _
        rw [targetToExtension_cell_new f c r s h ⟨k, hk⟩ d, extensionToTarget_cell]
        rfl

theorem targetToExtension_inverse x :
    targetToExtension f c r s h (extensionToTarget f c r s h x) = x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (twoAttaching f c r s)
    (boundaryFamilyInclusion (NewRelators c) _) x
  cases z with
  | inl x =>
      obtain ⟨z, rfl⟩ := quotientMap_surjective (oneAttaching f r)
        (boundaryFamilyInclusion (NewGenerators f) _) x
      cases z with
      | inl x =>
          erw [extensionToTarget_source, targetToExtension_source]
          rfl
      | inr d =>
          erw [extensionToTarget_old, oneToTarget_cell, targetToExtension_old,
            roseIntoOne_cell_new]
          rfl
  | inr d =>
      erw [extensionToTarget_cell, targetToExtension_cell_new]
      rfl

def extensionHomeomorph : DiskAttachment (twoAttaching f c r s) ≃ₜ DiskAttachment s where
  toFun := extensionToTarget f c r s h
  invFun := targetToExtension f c r s h
  left_inv := targetToExtension_inverse f c r s h
  right_inv := extensionToTarget_inverse f c r s h
  continuous_toFun := (extensionToTarget f c r s h).continuous
  continuous_invFun := (targetToExtension f c r s h).continuous


def extensionModel : Whitehead.DiskExtensionModel (DiskAttachment r) (DiskAttachment s) where
  oneCells := NewGenerators f
  twoCells := NewRelators c
  oneAttaching := oneAttaching f r
  twoAttaching := twoAttaching f c r s
  comparison := (extensionHomeomorph f c r s h).toHomotopyEquiv


end

end FiniteChains.RelativeAttachment.DiskPresentationExtension

namespace FiniteChains.PresModel.PresWordEmbedding
section
open RelativeAttachment
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
    (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])
def classicalDiskExtension :
    Whitehead.DiskExtensionModel (ClassicalPresWordDisks w hw) (ClassicalPresWordDisks v hv) :=
  DiskPresentationExtension.extensionModel h.gen h.cell
    (classicalPresWordAttaching w hw) (classicalPresWordAttaching v hv)
    (h.classicalPresWordAttaching_natural hw hv)

theorem classicalDiskExtension_map : (h.classicalDiskExtension hw hv).map =
    h.classicalWordDiskMap hw hv := by rfl



theorem classicalDiskExtension_finite [Finite B] [Finite K] :
    Finite (h.classicalDiskExtension hw hv).oneCells ∧
      Finite (h.classicalDiskExtension hw hv).twoCells :=
  ⟨inferInstanceAs (Finite {b : B // b ∉ Set.range h.gen}),
    inferInstanceAs (Finite {k : K // k ∉ Set.range h.cell})⟩
end

end FiniteChains.PresModel.PresWordEmbedding

/-! The actual relative disk models turn an algebraic presentation chain
into a chain retaining the original CW cells. The only initial comparison
input is a homotopy equivalence of spaces; no homeomorphism of the original
CW structure with a canonical presentation model is required. -/



namespace FiniteChains.PresModel
open Comb

variable {α J : ℕ → Type}

def successiveEmbedding (f : ∀ i, α i ↪ α (i + 1)) i j (hij : i ≤ j) : α i ↪ α j :=
  Nat.leRecOn (C := fun k => α i ↪ α k) hij
    (fun {k} e => e.trans (f k)) (Function.Embedding.refl _)

variable [∀ i, DecidableEq (α i)]
  (w : ∀ i, J i → List (α i × Bool))
  (e : ∀ i, PresWordEmbedding (w i) (w (i + 1)))
  (ρ : ∀ i, J i → FreeGroup (α i))
  (hw : ∀ i j, FreeGroup.mk (w i j) = ρ i j)
  (hpos : ∀ i j, 0 < (w i j).length)

end FiniteChains.PresModel

namespace FiniteChains.PresChainFS
open PresModel

variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : PresChainFS core n)

def stageWordDisks i (a : c.gen i) : Type :=
  letI := c.decGen i
  ClassicalPresWordDisks (presCanonicalWords (c.rel i) a) (presCanonicalWords_ne_nil (c.rel i) a)

instance stageWordDisks_topology (i : ℕ) (a : c.gen i) : TopologicalSpace (c.stageWordDisks i a) := by
  unfold stageWordDisks
  infer_instance

theorem hasOriginalTopologicalChain (K : Whitehead.TwoComplex) (a : c.gen 0)
    (e₀ : ContinuousMap.HomotopyEquiv (c.stageWordDisks 0 a) K)
    (hp : ∀ i, i < n → (∃ b, b ∉ Set.range (c.genIncl i)) ∨
      ∃ j, j ∉ Set.range (c.cellIncl i))
    (finite : Bool)
    (hfin : finite = true → Whitehead.FiniteCells K ∧ Finite (c.gen n) ∧ Finite (c.cell n)) :
    Whitehead.HasChain K n finite := by
  letI : ∀ i, DecidableEq (c.gen i) := c.decGen
  let f (i : ℕ) : c.gen i ↪ c.gen (i + 1) := ⟨c.genIncl i, c.genIncl_injective i⟩
  let g (i : ℕ) : c.cell i ↪ c.cell (i + 1) := ⟨c.cellIncl i, c.cellIncl_injective i⟩
  let w i := presCanonicalWords (c.rel i) (presentationMarkedGenerator f a i)
  let e := canonicalPresentationStep c.rel f g c.rel_incl a
  let hw i := mk_presCanonicalWords (c.rel i) (presentationMarkedGenerator f a i)
  let hpos i := presCanonicalWords_positive (c.rel i) (presentationMarkedGenerator f a i)
  let hne i j := List.length_pos_iff.mp (hpos i j)
  refine Whitehead.hasChain_of_diskExtensionModels (fun i => (e i).classicalDiskExtension (hne i) (hne (i + 1)))
    K e₀ n (fun i hi => by rcases hp i hi with ⟨b, hb⟩ | ⟨j, hj⟩ <;> tauto) (fun i hi => ?_) finite fun hf => ?_
  · rw [(e i).classicalDiskExtension_map]
    exact ((e i).classicalWordDiskMap_killsPi2_iff (hne i) (hne (i + 1))).mpr
      (((e i).killsPi2_iff_univCover (hpos i) (hpos (i + 1)) (c.rel i) (c.rel (i + 1)) (hw i) (hw (i + 1))).mpr
        (c.zero_pi2 i hi))
  · obtain ⟨hK, hA, hJ⟩ := hfin hf
    refine ⟨hK, fun i hi => ?_⟩
    haveI : Finite (c.gen n) := hA; haveI : Finite (c.cell n) := hJ
    haveI : Finite (c.gen (i + 1)) := Finite.of_injective _ (successiveEmbedding (fun i => (e i).gen) (i + 1) n hi).injective
    haveI : Finite (c.cell (i + 1)) := Finite.of_injective _ (successiveEmbedding (fun i => (e i).cell) (i + 1) n hi).injective
    exact (e i).classicalDiskExtension_finite (hne i) (hne (i + 1))

end FiniteChains.PresChainFS

/-! Collapse a chain along compatible spanning trees, preserving the
initial tree literally and retaining strictness from fresh loops/faces.
The final topology comparison is displayed as an explicit input here;
it is not claimed to be constructed by this file. Pending Lean check. -/

namespace FiniteChains.Comb.TopChainFS
open SpanningTree
variable {K : Complex2} {n : ℕ} (c : TopChainFS K n)
  (T₀ : SpanningTree (c.X 0))

def stageTree i : SpanningTree (c.X i) :=
  Nat.rec T₀ (fun i U =>
    (exists_extension (c.inc i) (c.conn (i + 1)) U.root U
      (c.incV i) (c.incE i)).choose) i

theorem stageTree_compatible i e :
    (c.stageTree T₀ (i + 1)).isTree ((c.inc i).onE e) ↔
      (c.stageTree T₀ i).isTree e :=
  (exists_extension (c.inc i) (c.conn (i + 1)) (c.stageTree T₀ i).root
    (c.stageTree T₀ i) (c.incV i) (c.incE i)).choose_spec.2 e

def treePresentationTopChain : PresChainTopFS (treeRel T₀) n where
  gen i := NonTree (c.stageTree T₀ i)
  cell i := (c.X i).F
  decGen _ := inferInstance
  rel i := treeRel (c.stageTree T₀ i)
  genIncl i := nonTreeIncl (c.stageTree_compatible T₀ i)
  genIncl_injective i := nonTreeIncl_injective (c.stageTree_compatible T₀ i) (c.incE i)
  cellIncl i := (c.inc i).onF
  cellIncl_injective := c.incF
  rel_incl i := treeRel_onF (c.stageTree_compatible T₀ i)
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := by
    change treeRel T₀ j = FreeGroup.map id (treeRel T₀ j)
    rw [FreeGroup.map.id]
  zero_pi2 i hi := zeroPi2_presInclHom_of_zeroPi2
    (c.stageTree_compatible T₀ i) (c.incE i) (c.zero_pi2 i hi)

def treePresentationChain : PresChainFS (treeRel T₀) n :=
  (c.treePresentationTopChain T₀).toPresChainFS

theorem treePresentationChain_proper
    (hp : ∀ i, i < n → FreshLoopOrFace (c.inc i)) i (hi : i < n) :
    (∃ a,
      a ∉ Set.range ((c.treePresentationChain T₀).genIncl i)) ∨
    ∃ f,
      f ∉ Set.range ((c.treePresentationChain T₀).cellIncl i) :=
  nonTree_or_face_fresh (c.stageTree_compatible T₀ i) (hp i hi)

/-- All stages and their vanishing maps are now actual relative word-disk
extensions. Only the initial topological comparison remains to instantiate. -/
theorem hasOriginalChain_of_initial_tree_comparison (X : Whitehead.TwoComplex)
    (a : NonTree T₀)
    (e₀ : ContinuousMap.HomotopyEquiv
      (PresModel.ClassicalPresWordDisks (PresModel.presCanonicalWords (treeRel T₀) a)
        (PresModel.presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (hp : ∀ i, i < n → FreshLoopOrFace (c.inc i)) :
    Whitehead.HasChain X n false :=
  (c.treePresentationChain T₀).hasOriginalTopologicalChain X a e₀
    (c.treePresentationChain_proper T₀ hp) false (by simp)

end FiniteChains.Comb.TopChainFS

namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation
section
open ClassicalGraphModel DiskPresentationExtension
open scoped Topology
variable {A J : Type}
def oldGenerator : A ↪ A ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩
def oldRelator : J ↪ J ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩

def freshLabelEquiv (A : Type) : {a : A ⊕ PUnit // a ∉ Set.range (Sum.inl : A → A ⊕ PUnit)} ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr PUnit.unit, by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha⟩
  left_inv a := by continuity
  right_inv _ := Subsingleton.elim _ _

variable (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))

def attaching : C(BoundaryFamily (J ⊕ PUnit) (Fin 2 → ℝ), Rose (A ⊕ PUnit)) where
  toFun z := match z.1 with
    | Sum.inl j => diskRoseMap Sum.inl (r ⟨j, z.2⟩)
    | Sum.inr _ => diskRoseMap Sum.inr (dummyCircleBoundaryHomeomorph z.2)
  continuous_toFun := by
    apply continuous_sigma
    intro j
    cases j with
    | inl j => exact (diskRoseMap Sum.inl).continuous.comp (r.continuous.comp
        (continuous_sigmaMk (σ := fun _ => UnitBoundary (Fin 2 → ℝ)) (i := j)))
    | inr u => exact (diskRoseMap Sum.inr).continuous.comp dummyCircleBoundaryHomeomorph.continuous

abbrev Model := DiskAttachment (attaching r)

theorem attaching_old z :
    diskRoseMap (oldGenerator (A := A)) (r z) = attaching r ⟨oldRelator z.1, z.2⟩ := rfl

def extension := DiskPresentationExtension.extensionModel oldGenerator oldRelator r (attaching r)
  (attaching_old r)

def basepoint : DiskAttachment r := old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) (roseVertex A)

def oneHomeomorph :
    DiskAttachment (extension r).oneAttaching ≃ₜ DiskAttachment (dummyOneAttaching (basepoint r)) :=
  diskAttachmentReindexHomeomorph
    (DiskPresentationExtension.oneAttaching oldGenerator r) (freshLabelEquiv A)


@[simp] theorem oneHomeomorph_cell d :
    oneHomeomorph r
      (cell (extension r).oneAttaching (boundaryFamilyInclusion (extension r).oneCells (Fin 1 → ℝ)) d) =
        cell (dummyOneAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
          ⟨PUnit.unit, d.2⟩ := diskAttachmentReindexHomeomorph_cell ..

theorem oneHomeomorph_dummyCircle y :
    oneHomeomorph r
      (DiskPresentationExtension.roseIntoOne oldGenerator r (diskRoseMap Sum.inr y)) =
        dummyLoopMap (basepoint r) y := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching PUnit)
    (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)) y
  cases z with
  | inl u => rfl
  | inr d =>
      rcases d with ⟨u, d⟩
      cases u
      erw [diskRoseMap_cell]
      let a : NewGenerators (oldGenerator (A := A)) :=
        ⟨Sum.inr PUnit.unit, by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha⟩
      rw [DiskPresentationExtension.roseIntoOne_cell_new oldGenerator r a d]
      exact (oneHomeomorph_cell r ⟨a, d⟩).trans (singletonAttachmentInto_cell (basepoint r)
        (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
        (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective
        ⟨PUnit.unit, d⟩).symm

theorem twoAttaching_reindexed z :
    oneHomeomorph r ((extension r).twoAttaching z) =
      dummyTwoAttaching (basepoint r) ⟨PUnit.unit, z.2⟩ := by
  rcases z with ⟨⟨j | u, hj⟩, z⟩
  · tauto
  · cases u
    exact oneHomeomorph_dummyCircle r (dummyCircleBoundaryHomeomorph z)

def twoHomeomorph : DiskAttachment (extension r).twoAttaching ≃ₜ DummyLoopFilled (basepoint r) :=
  attachmentDiagramHomeomorph (extension r).twoAttaching
    (boundaryFamilyInclusion (extension r).twoCells (Fin 2 → ℝ))
    (dummyTwoAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 2 → ℝ))
    (sigmaLabelHomeomorph (Y := UnitBoundary (Fin 2 → ℝ)) (freshLabelEquiv J)).toEquiv
    (oneHomeomorph r)
    (sigmaLabelHomeomorph (Y := ClosedUnitBall (Fin 2 → ℝ)) (freshLabelEquiv J))
    (twoAttaching_reindexed r) (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 2 → ℝ)).injective
    (boundaryFamilyInclusion_isClosedEmbedding (extension r).twoCells (Fin 2 → ℝ)).injective


def homotopyEquiv : ContinuousMap.HomotopyEquiv (DiskAttachment r) (Model r) :=
  ((dummyLoopFillingHomotopyEquiv (basepoint r)).trans (twoHomeomorph r).symm.toHomotopyEquiv).trans
    (DiskPresentationExtension.extensionHomeomorph oldGenerator oldRelator r (attaching r)
      (attaching_old r)).toHomotopyEquiv

theorem homotopyEquiv_toFun :
    (homotopyEquiv r).toFun =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator r (attaching r) (attaching_old r) := rfl
end

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation

section
/-! Every original connected two-dimensional CW complex has an actual
homotopy equivalence to the canonical nonempty-word presentation model.
The generators are its non-tree edges plus one fresh filled circle; the
relators are its original two-cells plus the filling of that circle.
No finite-cell or acyclicity assumption is used. Pending verification. -/

open scoped unitInterval Topology ContinuousMap
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel PresModel Comb Set Topology

variable (K : Whitehead.TwoComplex) (T : SpanningTree (originalGraph K))

abbrev FixedGen := SpanningTree.NonTree T ⊕ PUnit.{1}
abbrev FixedRel := RelCWComplex.cell (Set.univ : Set K) 2 ⊕ PUnit.{1}

def fixedRelators : FixedRel K → FreeGroup (FixedGen K T)
  | .inl j => FreeGroup.map Sum.inl (SpanningTree.pathWord T (fixedGraphWord K j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

def fixedGraphAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      DiskAttachment (originalGraphAttaching K)) :=
  (skeletonAsDiskAttachment (Set.univ : Set K) 1).toContinuousMap.comp
    (skeletonAttachingMap (Set.univ : Set K) 2)

def fixedGraphWordAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      DiskAttachment (originalGraphAttaching K)) :=
  ⟨fun a => (fixedGraphWord K a.1).boundaryMap a.2,
    continuous_sigma (fun j => (fixedGraphWord K j).boundaryMap.continuous)⟩

def fixedGraphAttachingHomotopy : (fixedGraphAttaching K).Homotopy (fixedGraphWordAttaching K) :=
  sigmaHomotopyOf (fixedGraphWord_spec K)

def fixedGraphWordDiskEquiv : K ≃ₕ DiskAttachment (fixedGraphWordAttaching K) :=
  (((originalAsDiskAttachment K).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (Set.univ : Set K) 2)
      (skeletonAsDiskAttachment (Set.univ : Set K) 1).toHomotopyEquiv)).trans
        (diskAttachingHomotopyEquiv _ _ (fixedGraphAttachingHomotopy K)))

def fixedGraphCollapse : DiskAttachment (originalGraphAttaching K) ≃ₕ
    ClassicalGraphModel.Rose (SpanningTree.NonTree T) := by
  letI := zeroSkeleton_discrete (X := K)
  exact graphRoseHomotopyEquiv (originalGraphAttaching K) (originalGraphAttaching K).continuous T

def fixedRoseAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      ClassicalGraphModel.Rose (SpanningTree.NonTree T)) :=
  (fixedGraphCollapse K T).toFun.comp (fixedGraphWordAttaching K)

def fixedRoseDiskEquiv : K ≃ₕ DiskAttachment (fixedRoseAttaching K T) :=
  (fixedGraphWordDiskEquiv K).trans
    (diskAttachmentBaseChangeHomotopyEquiv (fixedGraphWordAttaching K) (fixedGraphCollapse K T))

def fixedCanonicalWords : FixedRel K → List (FixedGen K T × Bool) :=
  presCanonicalWords (fixedRelators K T) (Sum.inr PUnit.unit)

theorem fixedCanonicalWords_ne_nil j : fixedCanonicalWords K T j ≠ [] :=
  presCanonicalWords_ne_nil _ _ _

theorem fixedCanonicalWords_mk j :
    FreeGroup.mk (fixedCanonicalWords K T j) = fixedRelators K T j := mk_presCanonicalWords _ _ _

theorem fixedStabilizedBoundary_homotopic j :
    ((StabilizedDiskPresentation.attaching (fixedRoseAttaching K T)).comp
      ⟨Sigma.mk j, continuous_sigmaMk⟩).Homotopic
      (classicalPresCellBoundary (fixedCanonicalWords K T) j (fixedCanonicalWords_ne_nil K T)) := by
  cases j with
  | inl j =>
      letI := zeroSkeleton_discrete (X := K)
      let W := (fixedGraphWord K j).eraseTree (originalGraphAttaching K) T
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inl : SpanningTree.NonTree T → FixedGen K T))).comp
        (((fixedGraphWord K j).collapse_homotopic_eraseTree
          (originalGraphAttaching K) (originalGraphAttaching K).continuous T).trans
          (boundaryWords_homotopic_classicalWord W))
      rw [classicalRoseWordBoundary_map] at H
      have he : FreeGroup.mk (W.loopWord.map (fun p => ((Sum.inl p.1 : FixedGen K T), p.2))) =
          FreeGroup.mk (fixedCanonicalWords K T (Sum.inl j)) := by
        rw [fixedCanonicalWords_mk]
        change FreeGroup.map Sum.inl (FreeGroup.mk W.loopWord) = _
        rw [BoundaryWords.eraseTree_mk]; rfl
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inl j)
          (fixedCanonicalWords_ne_nil K T)).symm)
  | inr u =>
      cases u
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inr : PUnit → FixedGen K T))).comp dummyCircleBoundaryHomeomorph_homotopic_word
      rw [classicalRoseWordBoundary_map] at H
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq
        (fixedCanonicalWords_mk K T (Sum.inr PUnit.unit)).symm).trans
        (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inr PUnit.unit)
          (fixedCanonicalWords_ne_nil K T)).symm)

def fixedClassicalPresWordDiskEquiv : K ≃ₕ
    ClassicalPresWordDisks (fixedCanonicalWords K T) (fixedCanonicalWords_ne_nil K T) :=
  ((fixedRoseDiskEquiv K T).trans (StabilizedDiskPresentation.homotopyEquiv (fixedRoseAttaching K T))).trans
    (diskAttachingHomotopyEquiv _ _ (sigmaHomotopyOf (fixedStabilizedBoundary_homotopic K T)))

def fixedCanonicalRealizationEquiv : K ≃ₕ orderNerveRealization (PresPos (fixedCanonicalWords K T)) :=
  (fixedClassicalPresWordDiskEquiv K T).trans
    (presClassicalDiskComparison (fixedCanonicalWords K T) (fixedCanonicalWords_ne_nil K T)).symm

abbrev CanonicalGen := FixedGen K (originalGraphTree K)
abbrev CanonicalRel := FixedRel K
def canonicalDummy : CanonicalGen K := Sum.inr PUnit.unit
def canonicalRelators := fixedRelators K (originalGraphTree K)
def canonicalWords := fixedCanonicalWords K (originalGraphTree K)
theorem canonicalWords_ne_nil j : canonicalWords K j ≠ [] :=
  fixedCanonicalWords_ne_nil K (originalGraphTree K) j
def originalClassicalPresWordDiskEquiv :
    K ≃ₕ ClassicalPresWordDisks (presCanonicalWords (canonicalRelators K) (canonicalDummy K))
      (presCanonicalWords_ne_nil (canonicalRelators K) (canonicalDummy K)) :=
  fixedClassicalPresWordDiskEquiv K (originalGraphTree K)
def originalCanonicalRealizationEquiv :
    K ≃ₕ orderNerveRealization (PresPos (canonicalWords K)) :=
  fixedCanonicalRealizationEquiv K (originalGraphTree K)

theorem canonicalGen_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalGen K) := by
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  have h1 : Finite (RelCWComplex.cell (Set.univ : Set K) 1) :=
    Finite.of_injective (Sigma.mk 1) fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have : Finite (originalGraph K).E := h1
  infer_instance

theorem canonicalRel_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalRel K) := by
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  have : Finite (RelCWComplex.cell (Set.univ : Set K) 2) :=
    Finite.of_injective (Sigma.mk 2) fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  infer_instance

end FiniteChains.ClassicalCW
end

/-! Feed an acyclic regular covering of the original CW complex into
the actual cellular chain construction, through its constructed canonical
model. The remaining realization bridge must retain the original CW
cells when it turns these chains into Whitehead.HasChain. Pending final
Lean verification. -/

namespace FiniteChains.ClassicalCW
open Comb PresModel CategoryTheory

abbrev CanonicalPos (K : Whitehead.TwoComplex) := PresPos (canonicalWords K)

instance canonicalPos_nonempty (K : Whitehead.TwoComplex) : Nonempty (CanonicalPos K) :=
  ⟨Sum.inl (Sum.inl Rose.base)⟩

instance canonicalPos_dimension (K : Whitehead.TwoComplex) :
    (nerve (CanonicalPos K)).HasDimensionLE 2 :=
  orderNerve_hasDimensionLE (presPosDimension (canonicalWords K))
    (presPosDimension_strictMono (canonicalWords K)) 2
    (presPosDimension_le_two (canonicalWords K))

def canonicalTwoComplex (K : Whitehead.TwoComplex) : Whitehead.TwoComplex :=
  orderNerveTwoComplex (CanonicalPos K) (presPos_isConnected _ (canonicalWords_ne_nil K))

def originalCanonicalTwoComplexEquiv (K : Whitehead.TwoComplex) :
    ContinuousMap.HomotopyEquiv K (canonicalTwoComplex K) :=
  originalCanonicalRealizationEquiv K

theorem canonicalTwoComplex_hasCover K
    (h : Whitehead.HasAcyclicRegularCover K) :
    Whitehead.HasAcyclicRegularCover (canonicalTwoComplex K) :=
  Whitehead.hasAcyclicRegularCover_of_homotopyEquiv (canonicalTwoComplex K) K
    (originalCanonicalTwoComplexEquiv K).symm h

end FiniteChains.ClassicalCW

/-! The filled-circle stabilization is natural for literal disk
inclusions. This includes its actual forward homotopy equivalence,
so stabilization preserves a chain's zero-on-pi2 maps. Unverified. -/

namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
variable {A B D : Type}

theorem diskRoseMap_comp (f : A → B) (g : B → D) :
    (diskRoseMap g).comp (diskRoseMap f) = diskRoseMap (g ∘ f) := by
  apply hom_ext (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ))
  · aesop
  · simp

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation
open ClassicalGraphModel
variable {A B J K : Type}

def withDummy (f : A ↪ B) : A ⊕ PUnit ↪ B ⊕ PUnit where
  toFun := Sum.map f id
  inj' := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f.injective.eq_iff]

variable (f : A ↪ B) (c : J ↪ K)
  (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
  (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B))
  (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)

include h in
theorem attaching_natural (z : BoundaryFamily (J ⊕ PUnit) (Fin 2 → ℝ)) :
    diskRoseMap (withDummy f) (attaching r z) =
      attaching s ⟨withDummy c z.1, z.2⟩ := by
  rcases z with ⟨j | u, a⟩
  · change diskRoseMap (withDummy f) (diskRoseMap Sum.inl (r ⟨j, a⟩)) =
      diskRoseMap Sum.inl (s ⟨c j, a⟩)
    rw [← h ⟨j, a⟩]
    exact congrArg (fun m => m (r ⟨j, a⟩))
      ((diskRoseMap_comp Sum.inl (withDummy f)).trans
        (diskRoseMap_comp f Sum.inl).symm)
  · change diskRoseMap (withDummy f) (diskRoseMap Sum.inr (dummyCircleBoundaryHomeomorph a)) =
      diskRoseMap Sum.inr (dummyCircleBoundaryHomeomorph a)
    exact congrArg (fun m => m (dummyCircleBoundaryHomeomorph a))
      (diskRoseMap_comp Sum.inr (withDummy f))

def map : C(Model r, Model s) :=
  diskFamilyMap (attaching r) (attaching s) (diskRoseMap (withDummy f))
    (withDummy c) (fun j a => attaching_natural f c r s h ⟨j, a⟩)

theorem homotopyEquiv_natural :
    (map f c r s h).comp (homotopyEquiv r).toFun =
      (homotopyEquiv s).toFun.comp
        (DiskPresentationExtension.sourceMap f c r s h) := by
  rw [homotopyEquiv_toFun, homotopyEquiv_toFun]
  apply hom_ext r (boundaryFamilyInclusion J (Fin 2 → ℝ))
  · intro x
    change map f c r s h (DiskPresentationExtension.sourceMap oldGenerator oldRelator
      r (attaching r) (attaching_old r) (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) x)) =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator s (attaching s) (attaching_old s)
        (DiskPresentationExtension.sourceMap f c r s h (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) x))
    rw [DiskPresentationExtension.sourceMap_old]
    change diskFamilyMap (attaching r) (attaching s) (diskRoseMap (withDummy f))
      (withDummy c) (fun j a => attaching_natural f c r s h ⟨j, a⟩)
        (old (attaching r) (boundaryFamilyInclusion (J ⊕ PUnit) (Fin 2 → ℝ))
          (diskRoseMap oldGenerator x)) = _
    rw [diskFamilyMap_old, DiskPresentationExtension.sourceMap_old,
      DiskPresentationExtension.sourceMap_old]
    exact congrArg (old (attaching s) (boundaryFamilyInclusion (K ⊕ PUnit) (Fin 2 → ℝ)))
      (congrArg (fun m => m x)
      ((diskRoseMap_comp Sum.inl (withDummy f)).trans
        (diskRoseMap_comp f Sum.inl).symm))
  · rintro ⟨j, x⟩
    change map f c r s h (DiskPresentationExtension.sourceMap oldGenerator oldRelator
      r (attaching r) (attaching_old r) (cell r (boundaryFamilyInclusion J (Fin 2 → ℝ)) ⟨j, x⟩)) =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator s (attaching s) (attaching_old s)
        (DiskPresentationExtension.sourceMap f c r s h
          (cell r (boundaryFamilyInclusion J (Fin 2 → ℝ)) ⟨j, x⟩))
    rw [DiskPresentationExtension.sourceMap_cell]
    change diskFamilyMap (attaching r) (attaching s) (diskRoseMap (withDummy f))
      (withDummy c) (fun j a => attaching_natural f c r s h ⟨j, a⟩)
        (cell (attaching r) (boundaryFamilyInclusion (J ⊕ PUnit) (Fin 2 → ℝ))
          ⟨oldRelator j, x⟩) = _
    rw [diskFamilyMap_cell, DiskPresentationExtension.sourceMap_cell,
      DiskPresentationExtension.sourceMap_cell]
    rfl

theorem map_killsPi2_iff : Whitehead.KillsPi2 (map f c r s h) ↔
    Whitehead.KillsPi2 (DiskPresentationExtension.sourceMap f c r s h) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff (homotopyEquiv r) (homotopyEquiv s)
  rw [homotopyEquiv_natural]

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation

/-! A triangle forces a non-tree edge, independently of the chosen
spanning tree. The canonical model always has such a triangle from its
dummy relator. This supplies a marked generator without another
stabilization of the descended chain. Awaiting final Lean verification. -/

namespace FiniteChains.Comb.SpanningTree
variable {P : Type u} [PartialOrder P]

theorem nonempty_nonTree_of_strictTriangle (T : SpanningTree (strictOrderCx P))
    (t : StrictOrdTri P) : Nonempty (NonTree T) := by
  let e₀₁ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩
  let e₁₂ : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
  let e₀₂ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩
  by_cases h₀₁ : T.isTree e₀₁
  · by_cases h₁₂ : T.isTree e₁₂
    · by_cases h₀₂ : T.isTree e₀₂
      · have h₁ := T.height_step_of_isTree h₀₁
        have h₂ := T.height_step_of_isTree h₁₂
        have h₃ := T.height_step_of_isTree h₀₂
        change (T.ht t.val.1 + 1 = T.ht t.val.2.1 ∨
          T.ht t.val.2.1 + 1 = T.ht t.val.1) at h₁
        change (T.ht t.val.2.1 + 1 = T.ht t.val.2.2 ∨
          T.ht t.val.2.2 + 1 = T.ht t.val.2.1) at h₂
        change (T.ht t.val.1 + 1 = T.ht t.val.2.2 ∨
          T.ht t.val.2.2 + 1 = T.ht t.val.1) at h₃
        omega
      · tauto
    · tauto
  · tauto

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.ClassicalCW
open Comb PresModel

def canonicalStrictTriangle K : StrictOrdTri (CanonicalPos K) :=
  presCoverRelatorTriangle (canonicalWords K) id (IdentityChains.cover (canonicalWords K))
    (presCanonicalWords_positive (canonicalRelators K) (canonicalDummy K))
    ⟨(apexOf (canonicalWords K) (Sum.inr PUnit.unit), Sum.inr PUnit.unit), rfl⟩

def canonicalTreeGenerator (K : Whitehead.TwoComplex)
    (T : SpanningTree (strictOrderCx (CanonicalPos K))) : SpanningTree.NonTree T :=
  Classical.choice (T.nonempty_nonTree_of_strictTriangle (canonicalStrictTriangle K))

end FiniteChains.ClassicalCW

/-! Assemble all sufficiency steps after a specified initial tree-model
comparison. The displayed comparison is the outstanding geometric input;
no covering, matrix, strictness, or spherical-generation premise is hidden.
This is an intermediate theorem, not Whitehead.MainClaim. Pending Lean check. -/

namespace FiniteChains.Comb
open CategoryTheory PresModel SpanningTree
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2]
  (hP : IsConnected (orderCx P))

theorem hasChain_of_topological_cover_tree_comparison (X : Whitehead.TwoComplex)
    (T₀ : SpanningTree (strictOrderCx P)) (a : NonTree T₀)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords (treeRel T₀) a)
        (presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (h : Whitehead.HasAcyclicRegularCover (orderNerveTwoComplex P hP)) (n : ℕ) :
    Whitehead.HasChain X (n + 1) false := by
  obtain ⟨E, tE, p, hp, hs, hconn, hr, hac⟩ := h
  letI := tE
  letI := hconn
  let proj := TopologicalOrderCover.strictProjection p hp hs
  let action := TopologicalOrderCover.strictDeckAction p hp
  have hcover := TopologicalOrderCover.strictProjection_isCovering p hp hs
  have hacyclic := TopologicalOrderCover.strictCover_acyclic p hp hs hac
  obtain ⟨d, -⟩ := hcover.surjV (Classical.choice (inferInstance : Nonempty P))
  obtain ⟨T, -⟩ := SpanningTree.exists_of_isConnected (TopologicalOrderCover.strictCover_connected p hp hs) d
  let c := regularCoverTopChain T hacyclic proj hcover action
    (TopologicalOrderCover.strictProjection_isRegular p hp hs hr)
    (TopologicalOrderCover.strictDeck_edges p hp hs)
    (TopologicalOrderCover.strictDeck_faces p hp hs) n
  exact c.hasOriginalChain_of_initial_tree_comparison T₀ X a e₀
    (fun i hi => regularCoverChain_freshLoopOrFace T hacyclic proj n i hi)

end FiniteChains.Comb

namespace FiniteChains.ClassicalCW
open Comb PresModel SpanningTree

/-- Reduction of the original sufficiency direction to one actual
homotopy equivalence for the initial strict order-complex tree model. -/
theorem hasChain_of_original_cover_tree_comparison K
    T₀
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords (treeRel T₀) (canonicalTreeGenerator K T₀))
        (presCanonicalWords_ne_nil (treeRel T₀) (canonicalTreeGenerator K T₀)))
      (orderNerveRealization (CanonicalPos K)))
    (h : Whitehead.HasAcyclicRegularCover K) n :
    Whitehead.HasChain K (n + 1) false :=
  hasChain_of_topological_cover_tree_comparison (CanonicalPos K)
    (presPos_isConnected _ (canonicalWords_ne_nil K)) K T₀ (canonicalTreeGenerator K T₀)
    (e₀.trans (originalCanonicalTwoComplexEquiv K).symm)
    (canonicalTwoComplex_hasCover K h) n

end FiniteChains.ClassicalCW

/-! The unrestricted sufficiency direction of the original theorem:
an actual connected acyclic regular covering gives strict chains of
arbitrary positive length starting with the original CW cells.
Source assembled; final Lean verification remains outstanding. -/

namespace Whitehead
open FiniteChains.Comb FiniteChains.ClassicalCW FiniteChains.PresModel

theorem hasChain_of_acyclicRegularCover K
    (h : HasAcyclicRegularCover K) n (hn : 1 ≤ n) : HasChain K n false := by
  let hP := presPos_isConnected (canonicalWords K) (canonicalWords_ne_nil K)
  obtain ⟨T, -⟩ := SpanningTree.exists_of_isConnected
    (strictOrderCx_isConnected hP)
    (Classical.choice (inferInstance : Nonempty (CanonicalPos K)))
  let e₀ := OrderTriangleWords.canonicalTreeDiskRealizationEquiv
    (CanonicalPos K) T (canonicalTreeGenerator K T) hP
  cases n with
  | zero => omega
  | succ n => exact hasChain_of_original_cover_tree_comparison K T e₀ h n

end Whitehead

namespace FiniteChains.ClassicalCW.ChainWords
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]
def roseWord i (j : RelCWComplex.cell (C i : Set K) 2) :
    BoundaryWords (roseAttaching (RoseGen K C hC hconn i)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  exact (word C hC i j).eraseTree (skeletonAttachingMap (C i : Set K) 1)
    (chainTree K C hC hconn i)

theorem roseWord_loop_natural {i k} hik
    j :
    (roseWord K C hC hconn k (subcomplexCellInclusion (hC hik) 2 j)).loopWord =
      ((roseWord K C hC hconn i j).loopWord).map
        (fun p => (roseGenInclusion K C hC hconn hik p.1, p.2)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  letI := subcomplexZeroSkeleton_discrete (C k)
  unfold roseWord
  rw [word_natural C hC hik j]
  exact BoundaryWords.eraseTree_loop_natural _ _ _ _
    (subcomplexGraphInclusion (hC hik)) (chainTree_compatible K C hC hconn hik) _

abbrev CanonicalGen (i : Fin (n + 1)) := RoseGen K C hC hconn i ⊕ PUnit.{1}
abbrev CanonicalRel (i : Fin (n + 1)) := RelCWComplex.cell (C i : Set K) 2 ⊕ PUnit.{1}

def canonicalGenInclusion {i k} (hik : i ≤ k) :
    CanonicalGen K C hC hconn i ↪ CanonicalGen K C hC hconn k :=
  StabilizedDiskPresentation.withDummy (roseGenInclusion K C hC hconn hik)

def canonicalCellInclusion {i k} (hik : i ≤ k) :
    CanonicalRel K C i ↪ CanonicalRel K C k :=
  StabilizedDiskPresentation.withDummy (subcomplexCellInclusion (hC hik) 2)

theorem canonicalGenInclusion_comp {i k l} (hik : i ≤ k) (hkl : k ≤ l)
    a :
    canonicalGenInclusion K C hC hconn hkl (canonicalGenInclusion K C hC hconn hik a) =
      canonicalGenInclusion K C hC hconn (hik.trans hkl) a := by
  cases a <;> rfl

def canonicalRelators (i : Fin (n + 1)) :
    CanonicalRel K C i → FreeGroup (CanonicalGen K C hC hconn i)
  | .inl j => FreeGroup.map Sum.inl (FreeGroup.mk (roseWord K C hC hconn i j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

theorem canonicalRelators_natural {i k} hik
    j :
    canonicalRelators K C hC hconn k (canonicalCellInclusion K C hC hik j) =
      FreeGroup.map (canonicalGenInclusion K C hC hconn hik) (canonicalRelators K C hC hconn i j) := by
  cases j with
  | inl j =>
      simp only [canonicalRelators, canonicalCellInclusion, StabilizedDiskPresentation.withDummy,
        Function.Embedding.coeFn_mk, Sum.map_inl]
      rw [roseWord_loop_natural K C hC hconn hik j]
      simp
      rfl
  | inr u => rfl

def canonicalWords i :
    CanonicalRel K C i → List (CanonicalGen K C hC hconn i × Bool) :=
  presCanonicalWords (canonicalRelators K C hC hconn i) (Sum.inr PUnit.unit)

theorem canonicalWords_ne_nil i j :
    canonicalWords K C hC hconn i j ≠ [] := presCanonicalWords_ne_nil _ _ _

theorem canonicalWords_mk i j :
    FreeGroup.mk (canonicalWords K C hC hconn i j) = canonicalRelators K C hC hconn i j :=
  mk_presCanonicalWords _ _ _

def canonicalWordEmbedding {i k} (hik : i ≤ k) :
    PresWordEmbedding (canonicalWords K C hC hconn i) (canonicalWords K C hC hconn k) :=
  canonicalPresWordEmbedding _ _ (canonicalGenInclusion K C hC hconn hik)
    (canonicalCellInclusion K C hC hik) (canonicalRelators_natural K C hC hconn hik)
    (Sum.inr PUnit.unit)

def stabilizedAttaching (i : Fin (n + 1)) :=
  StabilizedDiskPresentation.attaching (collapsedAttaching K C hC hconn i)

def stabilizedCellBoundary (i : Fin (n + 1)) (j : CanonicalRel K C i) :=
  (stabilizedAttaching K C hC hconn i).comp
    (⟨fun a => ⟨j, a⟩, by
        exact continuous_sigmaMk (σ := fun _ => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩ : C(UnitBoundary (Fin 2 → ℝ),
      BoundaryFamily (CanonicalRel K C i) (Fin 2 → ℝ)))

theorem stabilizedCellBoundary_natural {i k} hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (stabilizedCellBoundary K C hC hconn i j) =
      stabilizedCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact StabilizedDiskPresentation.attaching_natural
    (roseGenInclusion K C hC hconn hik) (subcomplexCellInclusion (hC hik) 2)
    (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) ⟨j, a⟩

theorem stabilizedCellBoundary_homotopic i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopic
      (classicalPresCellBoundary (canonicalWords K C hC hconn i) j
        (canonicalWords_ne_nil K C hC hconn i)) := by
  cases j with
  | inl j =>
      letI := subcomplexZeroSkeleton_discrete (C i)
      have H₀ := (word C hC i j).collapse_homotopic_eraseTree
        (skeletonAttachingMap (C i : Set K) 1) (skeletonAttachingMap (C i : Set K) 1).continuous
        (chainTree K C hC hconn i)
      have H₁ := H₀.trans (boundaryWords_homotopic_classicalWord (roseWord K C hC hconn i j))
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inl : RoseGen K C hC hconn i → CanonicalGen K C hC hconn i))).comp H₁
      rw [classicalRoseWordBoundary_map] at H
      have he : FreeGroup.mk (((roseWord K C hC hconn i j).loopWord).map
          (fun p => (Sum.inl p.1, p.2))) =
          FreeGroup.mk (canonicalWords K C hC hconn i (Sum.inl j)) := by
        rw [canonicalWords_mk]
        rfl
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (canonicalWords K C hC hconn i)
          (Sum.inl j) (canonicalWords_ne_nil K C hC hconn i)).symm)
  | inr u =>
      cases u
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inr : PUnit → CanonicalGen K C hC hconn i))).comp
          dummyCircleBoundaryHomeomorph_homotopic_word
      rw [classicalRoseWordBoundary_map] at H
      have he :=
        (canonicalWords_mk K C hC hconn i (Sum.inr PUnit.unit)).symm
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
        (classicalPresWordAttaching_homotopic_read (canonicalWords K C hC hconn i)
          (Sum.inr PUnit.unit) (canonicalWords_ne_nil K C hC hconn i)).symm)
end

section
open ClassicalGraphModel RelativeAttachment PresModel
open Topology
open scoped unitInterval ContinuousMap
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]
def canonicalCellBoundary (i : Fin (n + 1)) (j : CanonicalRel K C i) :=
  classicalPresCellBoundary (canonicalWords K C hC hconn i) j
    (canonicalWords_ne_nil K C hC hconn i)

theorem canonicalCellBoundary_natural {i k} hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (canonicalCellBoundary K C hC hconn i j) =
      canonicalCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact (canonicalWordEmbedding K C hC hconn hik).classicalPresWordAttaching_natural
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k) ⟨j, a⟩

abbrev CanonicalTopCell := TopCell C ⊕ PUnit.{1}

def canonicalTopCell (i : Fin (n + 1)) : CanonicalRel K C i → CanonicalTopCell K C
  | .inl j => .inl (topCell C hC i j)
  | .inr u => .inr u

def canonicalBirth : CanonicalTopCell K C → Fin (n + 1)
  | .inl j => birth C j
  | .inr _ => 0

def canonicalBirthCell j : CanonicalRel K C (canonicalBirth K C j) :=
  match j with
  | .inl j => .inl (birthCell C j)
  | .inr u => .inr u

theorem canonicalBirth_le i j :
    canonicalBirth K C (canonicalTopCell K C hC i j) ≤ i := by
  cases j with
  | inl j => exact birth_le C (topCell C hC i j) i j.property
  | inr u => exact Fin.zero_le _

theorem canonicalBirthCell_image i j :
    canonicalCellInclusion K C hC (canonicalBirth_le K C hC i j)
      (canonicalBirthCell K C (canonicalTopCell K C hC i j)) = j := by
  cases j <;> rfl

def canonicalBirthHomotopy j :
    (stabilizedCellBoundary K C hC hconn (canonicalBirth K C j) (canonicalBirthCell K C j)).Homotopy
      (canonicalCellBoundary K C hC hconn (canonicalBirth K C j) (canonicalBirthCell K C j)) :=
  Classical.choice (stabilizedCellBoundary_homotopic K C hC hconn
    (canonicalBirth K C j) (canonicalBirthCell K C j))

def canonicalCellHomotopy i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopy
      (canonicalCellBoundary K C hC hconn i j) where
  toContinuousMap := (diskRoseMap
    (canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j))).comp
      (canonicalBirthHomotopy K C hC hconn (canonicalTopCell K C hC i j)).toContinuousMap
  map_zero_left a := by
    change diskRoseMap _ (canonicalBirthHomotopy K C hC hconn _ (0, a)) = _
    rw [(canonicalBirthHomotopy K C hC hconn _).apply_zero]
    have H := congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C (canonicalTopCell K C hC i j)))
    rwa [canonicalBirthCell_image] at H
  map_one_left a := by
    change diskRoseMap _ (canonicalBirthHomotopy K C hC hconn _ (1, a)) = _
    rw [(canonicalBirthHomotopy K C hC hconn _).apply_one]
    have H := congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C (canonicalTopCell K C hC i j)))
    rwa [canonicalBirthCell_image] at H

theorem canonicalCellHomotopy_natural {i k} (hik : i ≤ k)
    j t (a : UnitBoundary (Fin 2 → ℝ)) :
    diskRoseMap (canonicalGenInclusion K C hC hconn hik)
        (canonicalCellHomotopy K C hC hconn i j (t, a)) =
      canonicalCellHomotopy K C hC hconn k (canonicalCellInclusion K C hC hik j) (t, a) := by
  have he : (canonicalGenInclusion K C hC hconn hik ∘
      canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j)) =
      canonicalGenInclusion K C hC hconn ((canonicalBirth_le K C hC i j).trans hik) := by
    funext b
    exact canonicalGenInclusion_comp K C hC hconn _ _ b
  have H := congrArg (fun f => f (canonicalBirthHomotopy K C hC hconn
    (canonicalTopCell K C hC i j) (t, a)))
      ((diskRoseMap_comp _ _).trans (congrArg diskRoseMap he))
  cases j with
  | inl j => exact H
  | inr u => exact H

def canonicalAttaching (i : Fin (n + 1)) :=
  classicalPresWordAttaching (canonicalWords K C hC hconn i) (canonicalWords_ne_nil K C hC hconn i)

def canonicalAttachingHomotopy i :
    (stabilizedAttaching K C hC hconn i).Homotopy (canonicalAttaching K C hC hconn i) :=
  sigmaHomotopy (canonicalCellHomotopy K C hC hconn i)

def canonicalDiskChange i :
    DiskAttachment (stabilizedAttaching K C hC hconn i) ≃ₕ
      ClassicalPresWordDisks (canonicalWords K C hC hconn i) (canonicalWords_ne_nil K C hC hconn i) :=
  naturalDiskAttachingEquiv _ _ (canonicalAttachingHomotopy K C hC hconn i)

def stabilizedDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :=
  StabilizedDiskPresentation.map (roseGenInclusion K C hC hconn hik)
    (subcomplexCellInclusion (hC hik) 2)
    (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2)

def canonicalDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :=
  (canonicalWordEmbedding K C hC hconn hik).classicalWordDiskMap
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k)

theorem canonicalDiskChange_natural {i k} hik :
    (canonicalDiskInclusion K C hC hconn hik).comp (canonicalDiskChange K C hC hconn i).toFun =
      (canonicalDiskChange K C hC hconn k).toFun.comp (stabilizedDiskInclusion K C hC hconn hik) := by
  have H := naturalDiskAttachingEquiv_natural
    (stabilizedAttaching K C hC hconn i) (canonicalAttaching K C hC hconn i)
    (canonicalAttachingHomotopy K C hC hconn i)
    (stabilizedAttaching K C hC hconn k) (canonicalAttaching K C hC hconn k)
    (canonicalAttachingHomotopy K C hC hconn k)
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik))
    (canonicalCellInclusion K C hC hik)
    (fun j a => congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn hik j))
    (fun j a => congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn hik j))
    (fun t j a => canonicalCellHomotopy_natural K C hC hconn hik j t a)
  tauto

theorem canonicalDiskInclusion_killsPi2_iff {i k} hik :
    Whitehead.KillsPi2 (canonicalDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  have h₁ : Whitehead.KillsPi2 (canonicalDiskInclusion K C hC hconn hik) ↔
      Whitehead.KillsPi2 (stabilizedDiskInclusion K C hC hconn hik) := by
    apply Whitehead.killsPi2_homotopyEquiv_square_iff
      (canonicalDiskChange K C hC hconn i) (canonicalDiskChange K C hC hconn k)
    rw [canonicalDiskChange_natural]
  have he : DiskPresentationExtension.sourceMap (roseGenInclusion K C hC hconn hik)
      (subcomplexCellInclusion (hC hik) 2) (collapsedAttaching K C hC hconn i)
      (collapsedAttaching K C hC hconn k)
      (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) =
      collapsedDiskInclusion K C hC hconn hik := by
    apply hom_ext _ (boundaryFamilyInclusion (RelCWComplex.cell (C i : Set K) 2) (Fin 2 → ℝ))
    · aesop
    · tauto
  exact h₁.trans ((StabilizedDiskPresentation.map_killsPi2_iff _ _ _ _ _).trans
    (he ▸ collapsedDiskInclusion_killsPi2_iff K C hC hconn hik))
end

section
open ClassicalGraphModel PresModel
open Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]
theorem canonicalInclusion_zeroPi2_iff {i k} hik :
    Comb.ZeroPi2 (Comb.presInclHom (canonicalGenInclusion K C hC hconn hik)
      (canonicalGenInclusion K C hC hconn hik).injective
      (canonicalRelators K C hC hconn i) (canonicalRelators K C hC hconn k)
      (canonicalCellInclusion K C hC hik) (canonicalRelators_natural K C hC hconn hik)) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  let e := canonicalWordEmbedding K C hC hconn hik
  have h₁ := e.killsPi2_iff_combPi2
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn i j))
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn k j))
    (canonicalRelators K C hC hconn i) (canonicalRelators K C hC hconn k)
    (canonicalWords_mk K C hC hconn i) (canonicalWords_mk K C hC hconn k)
  have h₂ := e.classicalWordDiskMap_killsPi2_iff
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k)
  exact h₁.symm.trans (h₂.symm.trans (canonicalDiskInclusion_killsPi2_iff K C hC hconn hik))

def canonicalPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainTopFS (canonicalRelators K C hC hconn 0) n where
  gen r := CanonicalGen K C hC hconn (boundedStage n r)
  cell r := CanonicalRel K C (boundedStage n r)
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn (boundedStage n r)
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    (boundedStage_monotone n (Nat.le_succ r))).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    (boundedStage_monotone n (Nat.le_succ r))).injective
  rel_incl r := canonicalRelators_natural K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := (FreeGroup.map.id _).symm
  zero_pi2 := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    have H := (canonicalInclusion_zeroPi2_iff K C hC hconn
      (show i.castSucc ≤ i.succ from Nat.le_succ r)).mpr (hkill i)
    have hleft : boundedStage n r = i.castSucc := Fin.ext (Nat.min_eq_left (Nat.le_of_lt hr))
    have hright : boundedStage n (r + 1) = i.succ := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hr))
    have hh (a b : Fin (n + 1)) (hab : a ≤ b)
        (ha : a = i.castSucc) (hb : b = i.succ) :
        Comb.ZeroPi2 (Comb.presInclHom (canonicalGenInclusion K C hC hconn hab)
          (canonicalGenInclusion K C hC hconn hab).injective
          (canonicalRelators K C hC hconn a) (canonicalRelators K C hC hconn b)
          (canonicalCellInclusion K C hC hab) (canonicalRelators_natural K C hC hconn hab)) := by
      subst a
      subst b
      exact H
    exact hh _ _ _ hleft hright
end

end FiniteChains.ClassicalCW.ChainWords

/-! Prescribed original graph words are retained at stage zero. The
remaining cells still obtain actual words and homotopies from the graph
approximation theorem. Unverified source. -/


namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel PresModel
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)

def seededChoices
    (W : ∀ _j : RelCWComplex.cell (C 0 : Set K) 2,
      BoundaryWords (skeletonAttachingMap (C 0 : Set K) 1))
    (hW : ∀ j, (subcomplexCellBoundary (C 0) j).Homotopic (W j).boundaryMap) : Choices C where
  cellWord i j := if hi : i = 0 then by subst i; exact W j
    else Classical.choose (subcomplexCellBoundary_word_exists (C i) j)
  cellWord_spec i j := by
    split_ifs with hi
    · subst i
      exact hW j
    · exact Classical.choose_spec (subcomplexCellBoundary_word_exists (C i) j)

theorem seededChoices_zero
    W
    hW
    j :
    Choices.cellWord (self := seededChoices K C W hW) 0 j = W j := by
  rfl

theorem word_zero [Choices C] j :
    word C hC 0 j = Choices.cellWord 0 j := by
  have hh (a : Fin (n + 1)) (ha : a ≤ 0) (hj : j.val ∈ (C a).I 2) :
      (Choices.cellWord a ⟨j.val, hj⟩).map (subcomplexGraphInclusion (hC ha)) =
        Choices.cellWord 0 j := by
    have hz := le_antisymm ha (Fin.zero_le _)
    subst a
    have he : subcomplexGraphInclusion (hC ha) = Comb.Hom.id (subcomplexGraph (C 0)) := by
      apply Comb.Hom.ext'
      · rfl
      · rfl
      · funext f
        exact Empty.elim f
    rw [he]
    cases Choices.cellWord 0 j
    simp [BoundaryWords.map, Comb.Hom.id, Comb.mapPath]
  exact hh (birth C (topCell C hC 0 j))
    (birth_le C (topCell C hC 0 j) 0 j.property) (birth_mem C (topCell C hC 0 j))

def seededTreeChoice (T : Comb.SpanningTree (subcomplexGraph (C 0))) : TreeChoice K C := ⟨some T⟩

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW.ChainWords
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Comb
open Set Topology
variable (D K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C] [TreeChoice K C]
  (T : SpanningTree (originalGraph D))
  (g : Hom (originalGraph D) (subcomplexGraph (C 0)))
  (hg : Function.Injective g.onE)
  (c : RelCWComplex.cell (Set.univ : Set D) 2 ↪ RelCWComplex.cell (C 0 : Set K) 2)
  (hw : ∀ j, Choices.cellWord 0 (c j) = (fixedGraphWord D j).map g)
  (ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a)
def fixedBaseGen : FixedGen D T ↪ CanonicalGen K C hC hconn 0 :=
  StabilizedDiskPresentation.withDummy
    ⟨SpanningTree.nonTreeIncl ht, SpanningTree.nonTreeIncl_injective ht hg⟩

def fixedBaseCell : FixedRel D ↪ CanonicalRel K C 0 :=
  StabilizedDiskPresentation.withDummy c

include hw in
theorem fixedBase_relators j :
    canonicalRelators K C hC hconn 0 (fixedBaseCell D K C c j) =
      FreeGroup.map (fixedBaseGen D K C hC hconn T g hg ht) (fixedRelators D T j) := by
  cases j with
  | inl j =>
      letI := subcomplexZeroSkeleton_discrete (C 0)
      change FreeGroup.map Sum.inl (FreeGroup.mk
        (((word C hC 0 (c j)).eraseTree (skeletonAttachingMap (C 0 : Set K) 1)
          (chainTree K C hC hconn 0)).loopWord)) = _
      rw [BoundaryWords.eraseTree_mk, word_zero, hw, BoundaryWords.loopWord_map,
        SpanningTree.pathWord_mapPath ht]
      erw [FreeGroup.map.comp, FreeGroup.map.comp]
      rfl
  | inr u => aesop

def fixedPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainTopFS (fixedRelators D T) n where
  gen r := CanonicalGen K C hC hconn (boundedStage n r)
  cell r := CanonicalRel K C (boundedStage n r)
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn (boundedStage n r)
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    (boundedStage_monotone n (Nat.le_succ r))).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    (boundedStage_monotone n (Nat.le_succ r))).injective
  rel_incl r := canonicalRelators_natural K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  baseGen := fixedBaseGen D K C hC hconn T g hg ht
  baseGen_injective := (fixedBaseGen D K C hC hconn T g hg ht).injective
  baseCell := fixedBaseCell D K C c
  baseCell_injective := (fixedBaseCell D K C c).injective
  rel_base := fixedBase_relators D K C hC hconn T g hg c hw ht
  zero_pi2 := (canonicalPresChainTopFS K C hC hconn hkill).zero_pi2

def fixedPresChainFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainFS (fixedRelators D T) n :=
  (fixedPresChainTopFS D K C hC hconn T g hg c hw ht hkill).toPresChainFS
end

end FiniteChains.ClassicalCW.ChainWords

/-! A fixed initial presentation for every ambient CW chain of the given
original complex. The original cellwise homeomorphism is upgraded by
recharacterization, and all stage-zero choices are transported from K.
There is no remaining fixed-C0 or characteristic-map premise. Unverified. -/

namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Comb
open Set Topology
variable (D K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  (T : SpanningTree (originalGraph D))
  (e : Whitehead.CWCellEmbedding D K)
  (hchart : ∀ m (j : RelCWComplex.cell (Set.univ : Set D) m) (x : Fin m → ℝ),
    RelCWComplex.map (C := (Set.univ : Set K)) m (e.cellIndex m j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set D)) m j x))
  (h₀ : C 0 = e.imageSubcomplex)

def chartedGraphAt S
    (hS : S = e.imageSubcomplex) : Hom (originalGraph D) (subcomplexGraph S) :=
  hS.symm ▸ e.graphHom hchart

def chartedCellsAt S
    (hS : S = e.imageSubcomplex) m :
    RelCWComplex.cell (Set.univ : Set D) m ≃ RelCWComplex.cell (S : Set K) m :=
  hS.symm ▸ e.imageCellEquiv m

theorem chartedGraphAt_injective_V S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onV := by
  subst S
  exact e.graphHom_injective_V hchart

theorem chartedGraphAt_injective_E S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onE := by
  subst S
  exact e.graphHom_injective_E hchart

theorem chartedWordAt_spec S
    hS j :
    (subcomplexCellBoundary S (chartedCellsAt D K e S hS 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedGraphAt D K e hchart S hS)).boundaryMap := by
  subst S
  exact e.fixedGraphWord_transport hchart j

def chartedInitialGraph : Hom (originalGraph D) (subcomplexGraph (C 0)) :=
  chartedGraphAt D K e hchart (C 0) h₀

def chartedInitialCells (m : ℕ) :
    RelCWComplex.cell (Set.univ : Set D) m ≃ RelCWComplex.cell (C 0 : Set K) m :=
  chartedCellsAt D K e (C 0) h₀ m

theorem chartedInitialGraph_injective_V : Function.Injective (chartedInitialGraph D K C e hchart h₀).onV :=
  chartedGraphAt_injective_V D K e hchart (C 0) h₀

theorem chartedInitialGraph_injective_E : Function.Injective (chartedInitialGraph D K C e hchart h₀).onE :=
  chartedGraphAt_injective_E D K e hchart (C 0) h₀

theorem chartedInitialWord_spec j :
    (subcomplexCellBoundary (C 0) (chartedInitialCells D K C e h₀ 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀)).boundaryMap :=
  chartedWordAt_spec D K e hchart (C 0) h₀ j

def chartedInitialChoices : Choices C :=
  seededChoices K C
    (fun j => (fixedGraphWord D ((chartedInitialCells D K C e h₀ 2).symm j)).map
      (chartedInitialGraph D K C e hchart h₀))
    (fun j => by simpa only [Equiv.apply_symm_apply] using
      chartedInitialWord_spec D K C e hchart h₀ ((chartedInitialCells D K C e h₀ 2).symm j))

theorem chartedInitialChoices_old j :
    (chartedInitialChoices D K C e hchart h₀).cellWord 0 (chartedInitialCells D K C e h₀ 2 j) =
      (fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀) := by
  rw [chartedInitialChoices, seededChoices_zero, Equiv.symm_apply_apply]

def chartedFixedPresChainFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainFS (fixedRelators D T) n := by
  letI : Choices C := chartedInitialChoices D K C e hchart h₀
  let g := chartedInitialGraph D K C e hchart h₀
  let htree := SpanningTree.exists_extension g
    (graph_connected K C hC hconn 0) T.root T
    (chartedInitialGraph_injective_V D K C e hchart h₀)
    (chartedInitialGraph_injective_E D K C e hchart h₀)
  let U := Classical.choose htree
  have hU := (Classical.choose_spec htree).2
  letI : TreeChoice K C := seededTreeChoice K C U
  have ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a := by
    rw [chainTree_zero K C hC hconn U rfl]
    exact hU
  exact fixedPresChainFS D K C hC hconn T g
    (chartedInitialGraph_injective_E D K C e hchart h₀)
    (chartedInitialCells D K C e h₀ 2).toEmbedding
    (chartedInitialChoices_old D K C e hchart h₀) ht hkill

end FiniteChains.ClassicalCW.ChainWords

namespace Whitehead
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalCW.ChainWords
open Set Topology
variable (K : TwoComplex) (T : Comb.SpanningTree (originalGraph K))

theorem fixedPresChainFS_of_hasChain {n} {finite} (h : HasChain K n finite) :
    Nonempty (PresChainFS (fixedRelators K T) n) := by
  obtain ⟨L, C, e, he, _hfin, hconn, hstep⟩ := h
  have hC : Monotone C := Fin.monotone_iff_le_succ.mpr (fun i => (hstep i).choose)
  let f := initialCellEmbedding (C 0) e he
  let L' := f.recharacterizedComplex
  let C' (i : Fin (n + 1)) := f.recharacterizedSubcomplex (C i)
  have hC' := hC
  have hconn' := hconn
  let f' := f.recharacterizedEmbedding
  have h₀ : C' 0 = f'.imageSubcomplex := by
    apply SetLike.coe_injective
    exact (initialCellEmbedding_range (C 0) e he).symm
  have hchart :=
    f.recharacterizedEmbedding_characteristic
  have hz : ∀ i : Fin n, KillsPi2
      (⟨Set.inclusion (hC' (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C' i.castSucc : Set L'), (C' i.succ : Set L'))) := by
    intro i
    exact (hstep i).choose_spec.2
  exact ⟨chartedFixedPresChainFS K L' C' hC' hconn' T f' hchart h₀ hz⟩

/-- The base is fixed before any ambient chain is chosen. -/
theorem fixedPresChainsFS_of_original_chains
    (h : ∀ n, 1 ≤ n → HasChain K n false) :
    ∀ n, Nonempty (PresChainFS (fixedRelators K T) n) := by
  intro n
  cases n with
  | zero =>
      obtain ⟨L, C, e, he, hf, hc, _hs⟩ := h 1 le_rfl
      apply fixedPresChainFS_of_hasChain K T (finite := false)
      refine ⟨L, (fun _ => C 0), e, he, hf, (fun _ => hc 0), ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n => exact fixedPresChainFS_of_hasChain K T (h (n + 1) (Nat.succ_pos n))

end Whitehead

