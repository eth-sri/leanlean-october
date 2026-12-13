module

public import RequestProject.Normalization
public import RequestProject.OrderCW

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Classical

namespace FiniteChains.Comb

section

open TopologicalSingular SingularSubdivision

/-- Singular simplices whose whole image is contained in an open vertex star. -/
abbrev OrderSmallSimplex P [PartialOrder P] n :=
  {σ : TopologicalSingular.Simplex (orderNerveRealization P) n //
    (orderNerveSingularStarIndices σ).Nonempty}

/-- The small-chain submodule is genuinely free on the small singular simplices. -/
def orderSmallChainEquiv P [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n ≃ₗ[ℤ] (OrderSmallSimplex P n →₀ ℤ) :=
  Finsupp.supportedEquivFinsupp _

def orderSmallSimplexFace {P : Type} [PartialOrder P] {n : ℕ}
    (i : Fin (n + 2)) (σ : OrderSmallSimplex P (n + 1)) : OrderSmallSimplex P n :=
  ⟨TopologicalSingular.face i σ.val, by
    obtain ⟨v, hv⟩ := σ.property
    tauto⟩

def orderSmallSingle {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) (r : ℤ) : smallChains (orderNerveRealizationOpenStar P) n :=
  ⟨Finsupp.single σ.val r, Finsupp.single_mem_supported ℤ r σ.property⟩

theorem orderSmallChainEquiv_symm_single {P : Type} [PartialOrder P] {n : ℕ}
    σ r :
    (orderSmallChainEquiv P n).symm (Finsupp.single σ r) = orderSmallSingle σ r := by
  apply Subtype.ext
  exact Finsupp.supportedEquivFinsupp_symm_single _ σ r

/-- The free small-chain basis has the actual alternating singular differential. -/
theorem orderSmallSingle_boundary {P : Type} [PartialOrder P] {n : ℕ}
    σ r :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ r) =
      ∑ i : Fin (n + 2), (-1) ^ i.val • orderSmallSingle (orderSmallSimplexFace i σ) r := by
  apply Subtype.ext
  change TopologicalSingular.boundary n (Finsupp.single σ.val r) = _
  simp only [TopologicalSingular.boundary_single, Submodule.coe_sum, Submodule.coe_smul]
  rfl

theorem orderSmallSingle_spans {P : Type} [PartialOrder P] {n : ℕ}
    {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (f g : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] M)
    (h : ∀ σ : OrderSmallSimplex P n, f (orderSmallSingle σ 1) = g (orderSmallSingle σ 1)) :
    f = g := by
  apply LinearMap.ext
  intro c
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have he : f.comp (orderSmallChainEquiv P n).symm.toLinearMap =
      g.comp (orderSmallChainEquiv P n).symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro σ r
    have hs : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hs, map_smul, map_smul]
    congr 1
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, orderSmallChainEquiv_symm_single] using h σ
  exact DFunLike.congr_fun he d

/-- The basis carriers decrease along every face. -/
theorem orderSmallSimplexFace_carrier {P : Type} [PartialOrder P] {n : ℕ}
    i (σ : OrderSmallSimplex P (n + 1)) :
    orderNerveSingularCarrier (orderSmallSimplexFace i σ).val ⊆ orderNerveSingularCarrier σ.val :=
  orderNerveSingularCarrier_face σ.val i

def orderSmallChosenVertex {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) := σ.property.choose

theorem orderSmallChosenVertex_mem {P : Type} [PartialOrder P] {n : ℕ}
    (σ : OrderSmallSimplex P n) :
    orderSmallChosenVertex σ ∈ orderNerveSingularCarrier σ.val :=
  orderNerveSingularStarIndices_subset_carrier σ.val σ.property.choose_spec

/-- The comparison begins by choosing a vertex of a star containing each point. -/
def orderSmallToNerve0 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ fun σ : OrderSmallSimplex P 0 =>
    FreeAbelianGroup.of [orderSmallChosenVertex σ]).comp (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallToNerve0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) r :
    orderSmallToNerve0 (orderSmallSingle σ r) = r • FreeAbelianGroup.of [orderSmallChosenVertex σ] := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve0, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem orderSmallToNerve0_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallToNerve0 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve0_single, one_smul]
  apply Nerve.of_mem_incOn (by simp)
  intro p hp
  have hp' : p = orderSmallChosenVertex σ := by simpa using hp
  rw [hp']
  exact orderSmallChosenVertex_mem σ

theorem orderSmallToNerve0_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    Nerve.lengthProjection 1 (orderSmallToNerve0 c) = orderSmallToNerve0 c := by
  have he : (Nerve.lengthProjection 1).toIntLinearMap.comp orderSmallToNerve0 =
      (orderSmallToNerve0 : smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    simp [orderSmallToNerve0_single]
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve0_boundary {P : Type} [PartialOrder P]
    c :
    Nerve.bdry (orderSmallToNerve0 c) = augmentation c.val • FreeAbelianGroup.of ([] : List P) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve0 =
      (augmentation.comp (smallChains (orderNerveRealizationOpenStar P) 0).subtype).smulRight
        (FreeAbelianGroup.of []) := by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry (orderSmallToNerve0 (orderSmallSingle σ 1)) =
      augmentation (Finsupp.single σ.val 1) • FreeAbelianGroup.of []
    rw [orderSmallToNerve0_single, one_smul, augmentation_single, one_smul, Nerve.bdry_of]
    simp [Nerve.bdryOn]
  exact DFunLike.congr_fun he c

/-- Each small one-simplex has an actual nerve filling of its already assigned
endpoint boundary, supported in its own carrier. -/
theorem orderSmallOneFill_exists {P : Type} [PartialOrder P]
    σ :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection 2 b = b ∧ Nerve.bdry b =
        orderSmallToNerve0 (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1)) := by
  let c := orderSmallToNerve0
    (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1))
  have hc : c ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
    dsimp only [c]
    rw [orderSmallSingle_boundary, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
      (orderSmallToNerve0_single_carrier (orderSmallSimplexFace i σ))
  have hcycle : Nerve.bdry c = 0 := by
    rw [orderSmallToNerve0_boundary]
    erw [augmentation_boundary, zero_smul]
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property c hc hcycle
  refine ⟨Nerve.lengthProjection 2 b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent .., ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact orderSmallToNerve0_length _

def orderSmallOneFill {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) := (orderSmallOneFill_exists σ).choose

def orderSmallToNerve1 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ orderSmallOneFill).comp (orderSmallChainEquiv P 1).toLinearMap

theorem orderSmallToNerve1_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) r :
    orderSmallToNerve1 (orderSmallSingle σ r) = r • orderSmallOneFill σ := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve1, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- The constructed low-degree map commutes with the actual singular differential. -/
theorem orderSmallToNerve1_boundary {P : Type} [PartialOrder P]
    c :
    Nerve.bdry (orderSmallToNerve1 c) =
      orderSmallToNerve0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve1 =
      orderSmallToNerve0.comp (smallBoundary (orderNerveRealizationOpenStar P) 0) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve1_single, one_smul]
    exact (orderSmallOneFill_exists σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve1_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallToNerve1 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve1_single, one_smul]
  exact (orderSmallOneFill_exists σ).choose_spec.1

theorem orderSmallToNerve1_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 1) :
    Nerve.lengthProjection 2 (orderSmallToNerve1 c) = orderSmallToNerve1 c := by
  have he : (Nerve.lengthProjection 2).toIntLinearMap.comp orderSmallToNerve1 =
      (orderSmallToNerve1 : smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve1_single, one_smul]
    exact (orderSmallOneFill_exists σ).choose_spec.2.1
  exact DFunLike.congr_fun he c

/-- The boundary assigned to a small two-simplex has an actual triangle
filling in its own carrier. -/
theorem orderSmallTwoFill_exists {P : Type} [PartialOrder P]
    σ :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection 3 b = b ∧ Nerve.bdry b =
        orderSmallToNerve1 (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) := by
  let c := orderSmallToNerve1
    (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1))
  have hc : c ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
    dsimp only [c]
    rw [orderSmallSingle_boundary, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
      (orderSmallToNerve1_single_carrier (orderSmallSimplexFace i σ))
  have hcycle : Nerve.bdry c = 0 := by
    rw [orderSmallToNerve1_boundary]
    have he : smallBoundary (orderNerveRealizationOpenStar P) 0
        (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) = 0 :=
      DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) 0)
        (orderSmallSingle σ 1)
    rw [he, map_zero]
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property c hc hcycle
  refine ⟨Nerve.lengthProjection 3 b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent .., ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact orderSmallToNerve1_length _

def orderSmallTwoFill {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) := (orderSmallTwoFill_exists σ).choose

def orderSmallToNerve2 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ orderSmallTwoFill).comp (orderSmallChainEquiv P 2).toLinearMap

theorem orderSmallToNerve2_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) r :
    orderSmallToNerve2 (orderSmallSingle σ r) = r • orderSmallTwoFill σ := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve2, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem orderSmallToNerve2_boundary {P : Type} [PartialOrder P]
    c :
    Nerve.bdry (orderSmallToNerve2 c) =
      orderSmallToNerve1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve2 =
      orderSmallToNerve1.comp (smallBoundary (orderNerveRealizationOpenStar P) 1) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve2_single, one_smul]
    exact (orderSmallTwoFill_exists σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve2_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 2) :
    Nerve.lengthProjection 3 (orderSmallToNerve2 c) = orderSmallToNerve2 c := by
  have he : (Nerve.lengthProjection 3).toIntLinearMap.comp orderSmallToNerve2 =
      (orderSmallToNerve2 : smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve2_single, one_smul]
    exact (orderSmallTwoFill_exists σ).choose_spec.2.1
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve2_mem_inc {P : Type} [PartialOrder P]
    c : orderSmallToNerve2 c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P 2).symm.surjective c
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simpa using (Nerve.Inc P).add_mem hd he
  | single σ r =>
    rw [orderSmallChainEquiv_symm_single, orderSmallToNerve2_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallTwoFill_exists σ).choose_spec.1) r

/-- A concrete order-cell two-chain assigned to each star-small singular chain. -/
def orderSmallCellularApproximation2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] (OrdTri P →₀ ℤ) :=
  decodeOrdNerve2.toIntLinearMap.comp orderSmallToNerve2

/-- The assigned order-cell chain is a cycle whenever the original small
singular chain is a cycle. Homological comparison still requires a homotopy. -/
theorem orderSmallCellularApproximation2_cycle {P : Type} [PartialOrder P]
    c
    (hc : smallBoundary (orderNerveRealizationOpenStar P) 1 c = 0) :
    bdry2 (orderCx P) (orderSmallCellularApproximation2 c) = 0 := by
  apply (ordNerveChain2_cycle_iff _).mp
  erw [ordNerveChain2_decode (orderSmallToNerve2_mem_inc c), orderSmallToNerve2_length,
    orderSmallToNerve2_boundary, hc, map_zero]

def orderSmallCellularApproximation0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] (P →₀ ℤ) :=
  decodeOrdNerve0.toIntLinearMap.comp orderSmallToNerve0

def orderSmallCellularApproximation1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] (OrdEdge P →₀ ℤ) :=
  decodeOrdNerve1.toIntLinearMap.comp orderSmallToNerve1

theorem orderSmallCellularApproximation0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) r :
    orderSmallCellularApproximation0 (orderSmallSingle σ r) =
      Finsupp.single (orderSmallChosenVertex σ) r := by
  change decodeOrdNerve0 (orderSmallToNerve0 (orderSmallSingle σ r)) = _
  rw [orderSmallToNerve0_single, map_zsmul, decodeOrdNerve0_of]
  simp [decodeOrdVertexList]

theorem orderSmallToNerve1_mem_inc {P : Type} [PartialOrder P]
    c : orderSmallToNerve1 c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P 1).symm.surjective c
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simpa using (Nerve.Inc P).add_mem hd he
  | single σ r =>
    rw [orderSmallChainEquiv_symm_single, orderSmallToNerve1_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallOneFill_exists σ).choose_spec.1) r

theorem orderSmallCellularApproximation1_boundary {P : Type} [PartialOrder P]
    c :
    bdry1 (orderCx P) (orderSmallCellularApproximation1 c) =
      orderSmallCellularApproximation0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  apply ordNerveChain0_injective
  rw [ordNerveChain0_bdry1]
  change Nerve.bdry (ordNerveChain1 (decodeOrdNerve1 (orderSmallToNerve1 c))) =
    ordNerveChain0 (decodeOrdNerve0 (orderSmallToNerve0 _))
  rw [ordNerveChain1_decode (orderSmallToNerve1_mem_inc c), orderSmallToNerve1_length,
    orderSmallToNerve1_boundary, ordNerveChain0_decode, orderSmallToNerve0_length]

theorem orderSmallCellularApproximation2_boundary {P : Type} [PartialOrder P]
    c :
    bdry2 (orderCx P) (orderSmallCellularApproximation2 c) =
      orderSmallCellularApproximation1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  apply ordNerveChain1_injective
  rw [ordNerveChain1_bdry2]
  erw [ordNerveChain2_decode (orderSmallToNerve2_mem_inc c), orderSmallToNerve2_length,
    orderSmallToNerve2_boundary, ordNerveChain1_decode (orderSmallToNerve1_mem_inc _),
    orderSmallToNerve1_length]

theorem orderSmallToNerve2_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallToNerve2 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve2_single, one_smul]
  exact (orderSmallTwoFill_exists σ).choose_spec.1

variable {P : Type} [PartialOrder P]

/-- The data needed to extend a carried approximation by one degree. -/
structure OrderSmallNerveStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 1) (map c) = map c
  closed_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    Nerve.bdry (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) = 0

def orderSmallNerveStageZero : OrderSmallNerveStage P 0 where
  map := orderSmallToNerve0
  carrier := orderSmallToNerve0_single_carrier
  homogeneous := orderSmallToNerve0_length
  closed_boundary c := by
    rw [orderSmallToNerve0_boundary]
    erw [augmentation_boundary, zero_smul]

theorem orderSmallNerveBoundary_carrier {n : ℕ}
    (f : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ τ : OrderSmallSimplex P n,
      f (orderSmallSingle τ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier τ.val))
    σ :
    f (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallSingle_boundary, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
    (hf (orderSmallSimplexFace i σ))

/-- Every new simplex can be filled in its own acyclic order carrier. -/
theorem orderSmallNerveStage_fill {n : ℕ} (s : OrderSmallNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b =
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property _
    (orderSmallNerveBoundary_carrier s.map s.carrier σ) (s.closed_boundary _)
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact s.homogeneous _

def orderSmallNerveStageNextMap {n : ℕ} s :=
  (Finsupp.linearCombination ℤ fun σ => (orderSmallNerveStage_fill s σ).choose).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderSmallNerveStageNextMap_single {n : ℕ} (s : OrderSmallNerveStage P n)
    σ :
    orderSmallNerveStageNextMap s (orderSmallSingle σ 1) =
      (orderSmallNerveStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ fun τ : OrderSmallSimplex P (n + 1) =>
    (orderSmallNerveStage_fill s τ).choose)
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallNerveStageNextMap_boundary {n : ℕ} s
    c :
    Nerve.bdry (orderSmallNerveStageNextMap s c) =
      s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : Nerve.bdry.toIntLinearMap.comp (orderSmallNerveStageNextMap s) =
      s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    simpa [orderSmallNerveStageNextMap_single] using (orderSmallNerveStage_fill s σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderSmallNerveStageNext {n : ℕ} (s : OrderSmallNerveStage P n) :
    OrderSmallNerveStage P (n + 1) where
  map := orderSmallNerveStageNextMap s
  carrier σ := by
    rw [orderSmallNerveStageNextMap_single]
    exact (orderSmallNerveStage_fill s σ).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 2)).toIntLinearMap.comp
        (orderSmallNerveStageNextMap s) = orderSmallNerveStageNextMap s := by
      apply orderSmallSingle_spans
      intro σ
      change Nerve.lengthProjection (n + 2)
        (orderSmallNerveStageNextMap s (orderSmallSingle σ 1)) = _
      rw [orderSmallNerveStageNextMap_single]
      exact (orderSmallNerveStage_fill s σ).choose_spec.2.1
    exact DFunLike.congr_fun he c
  closed_boundary c := by
    rw [orderSmallNerveStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    erw [hd, map_zero]

/-- A carried approximation exists simultaneously in all dimensions. -/
def orderSmallNerveStage P [PartialOrder P] :
    (n : ℕ) → OrderSmallNerveStage P n
  | 0 => orderSmallNerveStageZero
  | n + 1 => orderSmallNerveStageNext (orderSmallNerveStage P n)

def orderSmallToNerve P [PartialOrder P] n :=
  (orderSmallNerveStage P n).map

theorem orderSmallToNerve_carrier n σ :
    orderSmallToNerve P n (orderSmallSingle σ 1) ∈
      Nerve.IncOn (orderNerveSingularCarrier σ.val) :=
  (orderSmallNerveStage P n).carrier σ

theorem orderSmallToNerve_length n
    c :
    Nerve.lengthProjection (n + 1) (orderSmallToNerve P n c) = orderSmallToNerve P n c :=
  (orderSmallNerveStage P n).homogeneous c

theorem orderSmallToNerve_boundary n
    c :
    Nerve.bdry (orderSmallToNerve P (n + 1) c) =
      orderSmallToNerve P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderSmallNerveStageNextMap_boundary (orderSmallNerveStage P n) c

theorem orderSmallToNerve_mem_inc n
    c :
    orderSmallToNerve P n c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simpa only [map_add] using (Nerve.Inc P).add_mem hd he
  | single σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hr, map_smul, map_smul, orderSmallChainEquiv_symm_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallToNerve_carrier n σ)) r

/-- Restrict the comparable-vertex carrier to vertices that actually occur
at some point of the singular simplex. This restriction preserves acyclicity
and makes the carrier respect every vertex subcomplex. -/
def orderNerveTightCarrier {n : ℕ} (σ : Simplex (orderNerveRealization P) n) :=
  {p | (∃ z, σ z ∈ orderNerveRealizationOpenStar P p) ∧ p ∈ orderNerveSingularCarrier σ}

theorem orderNerveTightCarrier_face {n : ℕ} (σ : Simplex (orderNerveRealization P) (n + 1))
    i : orderNerveTightCarrier (face i σ) ⊆ orderNerveTightCarrier σ := by
  rintro p ⟨⟨z, hz⟩, hp⟩
  exact ⟨⟨_, hz⟩, orderNerveSingularCarrier_face σ i hp⟩

theorem orderNerveStarIndices_subset_tight {n : ℕ} (σ : Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveTightCarrier σ := fun p hp => ⟨⟨stdSimplex.vertex 0, hp _⟩, orderNerveSingularStarIndices_subset_carrier σ hp⟩

theorem orderNerveTightCarrier_acyclic {n : ℕ} (σ : OrderSmallSimplex P n) :
    Nerve.AcyclicIn (orderNerveTightCarrier σ.val) := by
  obtain ⟨v, hv⟩ := σ.property
  have hv' := orderNerveStarIndices_subset_tight σ.val hv
  apply Nerve.acyclicIn_of_subtype _ ⟨v, hv'⟩
  intro c hc hz
  exact orderNerve_cycle_bounds_of_comparable
    ⟨v, hv'⟩ (fun p => p.property.2 v hv) hc hz

theorem orderNerveTightCarrier_subset {n : ℕ} (σ : Simplex (orderNerveRealization P) n)
    A (hσ : ∀ z, σ z ∈ orderNerveRealizationSubcomplex P A) :
    orderNerveTightCarrier σ ⊆ A := by
  rintro p ⟨⟨z, hz⟩, _⟩
  by_contra hp
  have he := hσ z p hp
  change 0 < orderNerveRealizationCoordinates P (σ z) p at hz
  rw [he] at hz
  exact lt_irrefl _ hz

theorem orderSmallToNerve0_tight (σ : OrderSmallSimplex P 0) :
    orderSmallToNerve0 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveTightCarrier σ.val) := by
  rw [orderSmallToNerve0_single, one_smul]
  apply Nerve.of_mem_incOn (by simp)
  intro p hp
  have hp' : p = orderSmallChosenVertex σ := by simpa using hp
  rw [hp']
  exact orderNerveStarIndices_subset_tight σ.val σ.property.choose_spec

/-- The data needed to extend a carried approximation by one degree. -/
structure OrderTightNerveStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveTightCarrier σ.val)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 1) (map c) = map c
  closed_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    Nerve.bdry (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) = 0

def orderTightNerveStageZero : OrderTightNerveStage P 0 where
  map := orderSmallToNerve0
  carrier := orderSmallToNerve0_tight
  homogeneous := orderSmallToNerve0_length
  closed_boundary c := by
    rw [orderSmallToNerve0_boundary]
    erw [augmentation_boundary, zero_smul]

theorem orderTightNerveBoundary_carrier {n : ℕ}
    (f : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ τ : OrderSmallSimplex P n,
      f (orderSmallSingle τ 1) ∈ Nerve.IncOn (orderNerveTightCarrier τ.val))
    σ :
    f (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      Nerve.IncOn (orderNerveTightCarrier σ.val) := by
  rw [orderSmallSingle_boundary, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_face σ.val i hp)
    (hf (orderSmallSimplexFace i σ))

/-- Every new simplex can be filled in its own acyclic order carrier. -/
theorem orderTightNerveStage_fill {n : ℕ} (s : OrderTightNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (orderNerveTightCarrier σ.val) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b =
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  obtain ⟨b, hb, he⟩ := orderNerveTightCarrier_acyclic σ _
    (orderTightNerveBoundary_carrier s.map s.carrier σ) (s.closed_boundary _)
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact s.homogeneous _

def orderTightNerveStageNextMap {n : ℕ} s :=
  (Finsupp.linearCombination ℤ fun σ => (orderTightNerveStage_fill s σ).choose).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderTightNerveStageNextMap_single {n : ℕ} (s : OrderTightNerveStage P n)
    σ :
    orderTightNerveStageNextMap s (orderSmallSingle σ 1) =
      (orderTightNerveStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ fun τ : OrderSmallSimplex P (n + 1) =>
    (orderTightNerveStage_fill s τ).choose)
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderTightNerveStageNextMap_boundary {n : ℕ} s
    c :
    Nerve.bdry (orderTightNerveStageNextMap s c) =
      s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : Nerve.bdry.toIntLinearMap.comp (orderTightNerveStageNextMap s) =
      s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    simpa [orderTightNerveStageNextMap_single] using (orderTightNerveStage_fill s σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderTightNerveStageNext {n : ℕ} (s : OrderTightNerveStage P n) :
    OrderTightNerveStage P (n + 1) where
  map := orderTightNerveStageNextMap s
  carrier σ := by
    rw [orderTightNerveStageNextMap_single]
    exact (orderTightNerveStage_fill s σ).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 2)).toIntLinearMap.comp
        (orderTightNerveStageNextMap s) = orderTightNerveStageNextMap s := by
      apply orderSmallSingle_spans
      intro σ
      change Nerve.lengthProjection (n + 2)
        (orderTightNerveStageNextMap s (orderSmallSingle σ 1)) = _
      rw [orderTightNerveStageNextMap_single]
      exact (orderTightNerveStage_fill s σ).choose_spec.2.1
    exact DFunLike.congr_fun he c
  closed_boundary c := by
    rw [orderTightNerveStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    erw [hd, map_zero]

/-- A carried approximation exists simultaneously in all dimensions. -/
def orderTightNerveStage P [PartialOrder P] :
    (n : ℕ) → OrderTightNerveStage P n
  | 0 => orderTightNerveStageZero
  | n + 1 => orderTightNerveStageNext (orderTightNerveStage P n)

def orderTightToNerve P [PartialOrder P] n :=
  (orderTightNerveStage P n).map

theorem orderTightToNerve_carrier n σ :
    orderTightToNerve P n (orderSmallSingle σ 1) ∈
      Nerve.IncOn (orderNerveTightCarrier σ.val) :=
  (orderTightNerveStage P n).carrier σ

theorem orderTightToNerve_length n
    c :
    Nerve.lengthProjection (n + 1) (orderTightToNerve P n c) = orderTightToNerve P n c :=
  (orderTightNerveStage P n).homogeneous c

theorem orderTightToNerve_boundary n
    c :
    Nerve.bdry (orderTightToNerve P (n + 1) c) =
      orderTightToNerve P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderTightNerveStageNextMap_boundary (orderTightNerveStage P n) c

theorem orderTightToNerve_mem_inc n
    c :
    orderTightToNerve P n c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simpa only [map_add] using (Nerve.Inc P).add_mem hd he
  | single σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hr, map_smul, map_smul, orderSmallChainEquiv_symm_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderTightToNerve_carrier n σ)) r

/-- The tightened approximation respects every induced vertex subcomplex. -/
theorem orderTightToNerve_supported n A
    c
    (hc : c.val ∈ subChains (orderNerveRealizationSubcomplex P A) n) :
    orderTightToNerve P n c ∈ Nerve.IncOn A := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have hd : d ∈ Finsupp.supported ℤ ℤ {σ : OrderSmallSimplex P n |
      ∀ z, σ.val z ∈ orderNerveRealizationSubcomplex P A} := by
    rw [subChains_eq_supported, Finsupp.mem_supported] at hc
    rw [Finsupp.mem_supported]
    intro σ hσ
    apply hc
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hσ ⊢
    have he := congrArg (fun e : OrderSmallSimplex P n →₀ ℤ => e σ)
      ((orderSmallChainEquiv P n).apply_symm_apply d)
    change ((orderSmallChainEquiv P n).symm d).val σ.val = d σ at he
    rwa [he]
  exact VertexChains.map_mem_of_supported _ (Nerve.IncOn A).toIntSubmodule
    ((orderTightToNerve P n).comp (orderSmallChainEquiv P n).symm.toLinearMap)
    (by
      intro σ hσ
      change orderTightToNerve P n ((orderSmallChainEquiv P n).symm (Finsupp.single σ 1)) ∈ _
      rw [orderSmallChainEquiv_symm_single]
      exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_subset σ.val A hσ hp)
        (orderTightToNerve_carrier n σ)) hd

end

open CategoryTheory AlgebraicTopology TopologicalSingular SingularSubdivision in
/-- Every positive-dimensional singular cycle is homologous to one whose
individual simplices each lie in an open vertex star. -/
theorem orderNerveRealization_exists_small_cycle P [PartialOrder P]
    n c (hc : boundary n c = 0) :
    ∃ d : Chain (orderNerveRealization P) (n + 1),
      d ∈ smallChains (orderNerveRealizationOpenStar P) (n + 1) ∧
      boundary n d = 0 ∧ d - c ∈ LinearMap.range (boundary (n + 1)) :=
  exists_small_cycle_representative (orderNerveRealizationOpenStar P)
    (orderNerveRealizationOpenStar_isOpen P) (orderNerveRealizationOpenStar_cover P) n c hc

section

open CategoryTheory Opposite AlgebraicTopology
open TopologicalSingular
open scoped Simplicial

/-- The realization adjunction unit is the canonical realized simplex. -/
theorem orderNerveRealizationUnit_simplex {P : Type} [PartialOrder P]
    {n : SimplexCategory} s :
    ((orderNerveRealizationUnit P).app (op n) s).down =
      orderNerveRealizationSimplex P s := rfl

/-- The actual continuous singular simplex associated with an order simplex. -/
def orderNerveSingularSimplex {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).obj (op ⦋n⦌)) :
    Simplex (orderNerveRealization P) n :=
  (simplicesMathlibIso (orderNerveRealization P)).inv.app (op ⦋n⦌)
    ((orderNerveRealizationUnit P).app (op ⦋n⦌) s)

theorem orderNerveSingularSimplex_apply {P : Type} [PartialOrder P]
    {n : ℕ} s z :
    orderNerveSingularSimplex s z = orderNerveRealizationSimplex P s (ULift.up ((simplexCoordinates n).symm z)) := rfl

theorem orderNerveSingularSimplex_face {P : Type} [PartialOrder P]
    {n : ℕ} (s : (nerve P).obj (op ⦋n + 1⦌)) (i : Fin (n + 2)) :
    face i (orderNerveSingularSimplex s) = orderNerveSingularSimplex ((nerve P).δ i s) := by
  apply ContinuousMap.ext
  intro z
  erw [face_apply, orderNerveSingularSimplex_apply, orderNerveSingularSimplex_apply]
  have h := congrArg (fun f => f (ULift.up ((simplexCoordinates n).symm z)))
    (orderNerveRealizationSimplex_operator P (SimplexCategory.δ i) s)
  change orderNerveRealizationSimplex P s
    (ULift.up (Convexity.StdSimplex.map (SimplexCategory.δ i) ((simplexCoordinates n).symm z))) = _ at h
  have he : Convexity.StdSimplex.map (SimplexCategory.δ i) ((simplexCoordinates n).symm z) =
      (simplexCoordinates (n + 1)).symm (stdSimplex.map (SimplexCategory.δ i) z) := by
    apply (simplexCoordinates (n + 1)).injective
    simp [simplexCoordinates_map]
  rw [he] at h
  exact h

theorem orderNerveSingularSimplex_supported {P : Type} [PartialOrder P]
    {n : ℕ} A s
    (hs : ∀ i, s.obj i ∈ A) (z : Domain n) :
    orderNerveSingularSimplex s z ∈ (orderNerveRealizationSubcomplex P A) := orderNerveRealizationSimplex_supported A s hs ⟨ULift.up ((simplexCoordinates n).symm z), rfl⟩

/-- The canonical chain comparison, with explicit continuous simplices as basis. -/
def orderNerveExplicitSingularMap P [PartialOrder P] :
    AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶ complex (orderNerveRealization P) :=
  orderNerveRealizationChainComparison P ≫ (freeComplexMathlibIso (orderNerveRealization P)).inv

theorem orderNerveExplicitSingularMap_single {P : Type} [PartialOrder P]
    n s r :
    (orderNerveExplicitSingularMap P).f n (Finsupp.single s r) =
      Finsupp.single (orderNerveSingularSimplex s) r := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single s r)) = _
  simp only [Finsupp.mapDomain_single]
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
  simpa using orderNerveExplicitSingularMap_single _ _ _

theorem orderCellSingularChain2_single {P : Type} [PartialOrder P] t r :
    orderCellSingularChain2 (Finsupp.single t r) =
      Finsupp.single (orderNerveSingularSimplex (ordTriNerveEquiv P t)) r := by
  change (orderNerveExplicitSingularMap P).f 2
    (Finsupp.mapDomain (ordTriNerveEquiv P) (Finsupp.single t r)) = _
  simpa using orderNerveExplicitSingularMap_single _ _ _

/-- The canonical realized cellular two-chain has exactly its singular boundary. -/
theorem orderCellSingularChain2_boundary {P : Type} [PartialOrder P] c :
    boundary 1 (orderCellSingularChain2 c) = orderCellSingularChain1 (bdry2 (orderCx P) c) := by
  have h := congrArg (fun f => f (Finsupp.mapDomain (ordTriNerveEquiv P) c))
    ((orderNerveExplicitSingularMap P).comm 2 1).symm
  erw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at h
  change (orderNerveExplicitSingularMap P).f 1
      ((AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
        (Finsupp.mapDomain (ordTriNerveEquiv P) c)) =
    boundary 1 (orderCellSingularChain2 c) at h
  erw [mathlibOrderNerve_d2] at h
  exact h.symm

end

section

open CategoryTheory TopologicalSingular

theorem orderCellSingularDecode1List_supported {P : Type} [PartialOrder P]
    A l (hl : l.IsChain (· ≤ ·)) (hv : ∀ p ∈ l, p ∈ A) :
    orderCellSingularChain1 (decodeOrdEdgeList l) ∈
      subChains (orderNerveRealizationSubcomplex P A) 1 := by
  cases l with
  | nil => simp [decodeOrdEdgeList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdEdgeList]
    | cons b l =>
      cases l with
      | cons c l => simp [decodeOrdEdgeList]
      | nil =>
        have hab : a ≤ b := by simpa [List.isChain_cons] using hl
        erw [decodeOrdEdgeList, dif_pos hab, orderCellSingularChain1_single]
        apply single_mem_subChains
        intro z
        apply orderNerveSingularSimplex_supported
        intro i
        fin_cases i
        · exact hv a (by simp)
        · exact hv b (by simp)

/-- Realizing an increasing one-chain preserves every vertex carrier. -/
theorem orderCellSingularDecode1_supported {P : Type} [PartialOrder P]
    A {c : Nerve.Ch P} (hc : c ∈ Nerve.IncOn A) :
    orderCellSingularChain1 (decodeOrdNerve1 c) ∈
      subChains (orderNerveRealizationSubcomplex P A) 1 := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    simpa using orderCellSingularDecode1List_supported A l hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | neg x _ hx => simpa only [map_neg] using Submodule.neg_mem _ hx

theorem orderCellSingularDecode2List_supported {P : Type} [PartialOrder P]
    A l (hl : l.IsChain (· ≤ ·)) (hv : ∀ p ∈ l, p ∈ A) :
    orderCellSingularChain2 (decodeOrdTriList l) ∈
      subChains (orderNerveRealizationSubcomplex P A) 2 := by
  cases l with
  | nil => simp [decodeOrdTriList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTriList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTriList]
      | cons c l =>
        cases l with
        | cons d l => simp [decodeOrdTriList]
        | nil =>
          have habc : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
          erw [decodeOrdTriList, dif_pos habc, orderCellSingularChain2_single]
          apply single_mem_subChains
          intro z
          apply orderNerveSingularSimplex_supported
          intro i
          fin_cases i
          · exact hv a (by simp)
          · exact hv b (by simp)
          · exact hv c (by simp)

/-- Realizing an increasing two-chain preserves every vertex carrier. -/
theorem orderCellSingularDecode2_supported {P : Type} [PartialOrder P]
    A {c : Nerve.Ch P} (hc : c ∈ Nerve.IncOn A) :
    orderCellSingularChain2 (decodeOrdNerve2 c) ∈
      subChains (orderNerveRealizationSubcomplex P A) 2 := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    simpa using orderCellSingularDecode2List_supported A l hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | neg x _ hx => simpa only [map_neg] using Submodule.neg_mem _ hx

end

section

open CategoryTheory AlgebraicTopology TopologicalSingular
open scoped Simplicial
variable {P : Type} [PartialOrder P]

/-- The free simplicial-module boundary, with its exact integer coefficients. -/
theorem mathlibOrderNerve_d_single n s r :
    (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1) ^ i.val • Finsupp.single ((nerve P).δ i s) r := by
  simp [AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
    SimplicialObject.δ, ModuleCat.free]

/-- Mathlib's differential and the augmented list boundary coincide in every positive degree. -/
theorem orderNerveGradedEncode_boundary n c :
    orderNerveGradedEncode n ((AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) n).hom c) =
      Nerve.bdry (orderNerveGradedEncode (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    erw [mathlibOrderNerve_d_single, map_sum, orderNerveGradedEncode_single,
      map_zsmul, Nerve.bdry_of]
    unfold orderNerveVertexList
    erw [Nerve.bdryOn_ofFn, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    erw [map_smul, orderNerveGradedEncode_single, smul_comm]
    rfl

/-- Realize a homogeneous part of the augmented nerve by the canonical unit. -/
def orderNerveGradedRealize P [PartialOrder P] n :
    Nerve.Ch P →ₗ[ℤ] Chain (orderNerveRealization P) n :=
  ((orderNerveExplicitSingularMap P).f n).hom.comp (orderNerveGradedDecode n)

theorem orderNerveGradedRealize_boundary n {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    boundary n (orderNerveGradedRealize P (n + 1) c) =
      orderNerveGradedRealize P n (Nerve.bdry c) := by
  have hd : (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom
      (orderNerveGradedDecode (n + 1) c) = orderNerveGradedDecode n (Nerve.bdry c) := by
    apply orderNerveGradedEncode_injective n
    erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hc,
      orderNerveGradedEncode_decode _ (Nerve.bdry_mem_inc hc), Nerve.lengthProjection_bdry]
  have he := congrArg (fun f => f (orderNerveGradedDecode (n + 1) c))
    ((orderNerveExplicitSingularMap P).comm (n + 1) n)
  erw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  change (boundary n) ((orderNerveExplicitSingularMap P).f (n + 1)
      (orderNerveGradedDecode (n + 1) c)) =
    (orderNerveExplicitSingularMap P).f n (orderNerveGradedDecode n (Nerve.bdry c))
  erw [← hd]
  exact he

theorem orderNerveGradedRealize_supported n A
    {c : Nerve.Ch P} (hc : c ∈ Nerve.IncOn A) :
    orderNerveGradedRealize P n c ∈
      subChains (orderNerveRealizationSubcomplex P A) n := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    change (orderNerveExplicitSingularMap P).f n (orderNerveGradedDecode n
      (FreeAbelianGroup.of l)) ∈ _
    erw [orderNerveGradedDecode_of]
    by_cases h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    · erw [orderNerveGradedDecodeList, dif_pos, orderNerveExplicitSingularMap_single]
      apply single_mem_subChains
      intro z
      apply orderNerveSingularSimplex_supported
      intro i
      apply hl.2
      have hs : h.choose.obj i ∈ orderNerveVertexList h.choose := List.mem_ofFn.mpr ⟨i, rfl⟩
      exact (congrArg (fun L => h.choose.obj i ∈ L) h.choose_spec).mp hs
    · erw [orderNerveGradedDecodeList, dif_neg h, map_zero]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | neg x _ hx => simpa only [map_neg] using Submodule.neg_mem _ hx

abbrev orderSimplicialBoundary P [PartialOrder P] n :=
  (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom

theorem orderSimplicialBoundary_squared n c :
    orderSimplicialBoundary P n (orderSimplicialBoundary P (n + 1) c) = 0 := by
  apply orderNerveGradedEncode_injective n <;> simp_all [orderNerveGradedEncode_boundary, Nerve.bdry_bdry]

theorem orderNerveGradedEncode_length n (c : ComposableArrows P n →₀ ℤ) :
    Nerve.lengthProjection (n + 1) (orderNerveGradedEncode n c) = orderNerveGradedEncode n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single s r =>
    erw [orderNerveGradedEncode_single, map_zsmul, Nerve.lengthProjection_of,
      if_pos (orderNerveVertexList_length s)]

theorem orderNerveGradedEncode_single_supported n (s : ComposableArrows P n) :
    orderNerveGradedEncode n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  erw [orderNerveGradedEncode_single, one_smul]
  apply Nerve.of_mem_incOn (orderNerveVertexList_chain s)
  intro p hp
  exact List.mem_ofFn.mp hp

theorem orderNerveSimplexCarrier_acyclic {n : ℕ} (s : ComposableArrows P n) :
    Nerve.AcyclicIn (Set.range s.obj) := by
  apply Nerve.acyclicIn_of_subtype _ ⟨s.obj 0, ⟨0, rfl⟩⟩
  intro c hc hz
  apply orderNerve_cycle_bounds_of_comparable ⟨s.obj 0, ⟨0, rfl⟩⟩ ?_ hc hz
  rintro ⟨p, ⟨i, rfl⟩⟩
  exact Or.inr (s.monotone (Fin.zero_le i))

theorem orderNerveSimplexCarrier_face {n : ℕ} s
    (i : Fin (n + 2)) : Set.range ((nerve P).δ i s).obj ⊆ Set.range s.obj := by
  rintro p ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem orderSimplicialBoundary_map_carrier {n : ℕ}
    (f : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ s : ComposableArrows P n, f (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj))
    s :
    f (orderSimplicialBoundary P n (Finsupp.single s 1)) ∈ Nerve.IncOn (Set.range s.obj) := by
  erw [mathlibOrderNerve_d_single, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  erw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderNerveSimplexCarrier_face s i hp) (hf _)

theorem orderSimplicialMap_mem_inc {n : ℕ}
    (f : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ s : ComposableArrows P n, f (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj))
    c : f c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa using (Nerve.Inc P).add_mem hc hd
  | single s r =>
    erw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul]
    exact (Nerve.Inc P).zsmul_mem (Nerve.incOn_le_inc _ (hf s)) r

end

section

open CategoryTheory AlgebraicTopology TopologicalSingular SingularSubdivision
variable {P : Type} [PartialOrder P]

def orderRefinementSmall P [PartialOrder P] n :=
  (smallRefinement (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
    (orderNerveRealizationOpenStar_cover P) n).codRestrict _
      (smallRefinement_mem_small _ _ _ n)

theorem orderRefinementSmall_boundary n c :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderRefinementSmall P (n + 1) c) =
      orderRefinementSmall P n (boundary n c) := by
  apply Subtype.ext
  exact smallRefinement_boundary _ _ _ n c

def orderSingularToNerve P [PartialOrder P] n :
    Chain (orderNerveRealization P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderTightToNerve P n).comp (orderRefinementSmall P n)

theorem orderSingularToNerve_boundary n c :
    Nerve.bdry (orderSingularToNerve P (n + 1) c) =
      orderSingularToNerve P n (boundary n c) := by
  change Nerve.bdry (orderTightToNerve P (n + 1) (orderRefinementSmall P (n + 1) c)) = _
  erw [orderTightToNerve_boundary, orderRefinementSmall_boundary]
  rfl

theorem orderSingularToNerve_zero_boundary c :
    Nerve.bdry (orderSingularToNerve P 0 c) =
      augmentation c • FreeAbelianGroup.of [] := by
  change Nerve.bdry (orderSmallToNerve0 (orderRefinementSmall P 0 c)) = _
  erw [orderSmallToNerve0_boundary]
  rfl

theorem orderSingularToNerve_length n c :
    Nerve.lengthProjection (n + 1) (orderSingularToNerve P n c) = orderSingularToNerve P n c :=
  orderTightToNerve_length n _

theorem orderSingularToNerve_mem_inc n c :
    orderSingularToNerve P n c ∈ Nerve.Inc P := orderTightToNerve_mem_inc n _

theorem orderSingularToNerve_supported n A
    {c : Chain (orderNerveRealization P) n}
    (hc : c ∈ subChains (orderNerveRealizationSubcomplex P A) n) :
    orderSingularToNerve P n c ∈ Nerve.IncOn A :=
  orderTightToNerve_supported n A _ (smallRefinement_support _ _ _ n _ hc)

/-- The return map on the original simplicial chains. -/
def orderNerveRoundTrip P [PartialOrder P] n :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  (orderSingularToNerve P n).comp ((orderNerveExplicitSingularMap P).f n).hom

theorem orderNerveRoundTrip_boundary n c :
    Nerve.bdry (orderNerveRoundTrip P (n + 1) c) =
      orderNerveRoundTrip P n
        ((AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom c) := by
  have he := congrArg (fun f => f c) ((orderNerveExplicitSingularMap P).comm (n + 1) n)
  erw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  change Nerve.bdry (orderSingularToNerve P (n + 1) _) = orderSingularToNerve P n _
  erw [orderSingularToNerve_boundary]
  exact congrArg (orderSingularToNerve P n) he

theorem orderNerveRoundTrip_supported n s :
    orderNerveRoundTrip P n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  apply orderSingularToNerve_supported
  change (orderNerveExplicitSingularMap P).f n (Finsupp.single s 1) ∈ _
  erw [orderNerveExplicitSingularMap_single]
  exact single_mem_subChains _ n _ 1 (orderNerveSingularSimplex_supported (Set.range s.obj) s fun i => ⟨i, rfl⟩)

theorem orderNerveRoundTrip_zero_boundary c :
    Nerve.bdry (orderNerveRoundTrip P 0 c) = Nerve.bdry (orderNerveGradedEncode 0 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    change Nerve.bdry (orderSingularToNerve P 0 ((orderNerveExplicitSingularMap P).f 0 _)) = _
    erw [orderNerveExplicitSingularMap_single, orderSingularToNerve_zero_boundary,
      augmentation_single, orderNerveGradedEncode_single, map_zsmul, Nerve.bdry_of]
    simp [orderNerveVertexList, List.ofFn_succ, Nerve.bdryOn]

end

section

open CategoryTheory AlgebraicTopology TopologicalSingular
variable {P : Type} [PartialOrder P]

structure OrderReturnHomotopyStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ s, map (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 2) (map c) = map c
  on_boundary : ∀ c : ComposableArrows P (n + 1) →₀ ℤ,
    Nerve.bdry (map (orderSimplicialBoundary P n c)) =
      orderNerveGradedEncode n (orderSimplicialBoundary P n c) -
        orderNerveRoundTrip P n (orderSimplicialBoundary P n c)

theorem orderNerveCarriedFill {n : ℕ} (s : ComposableArrows P n) (c : Nerve.Ch P)
    (hc : c ∈ Nerve.IncOn (Set.range s.obj)) (hlen : Nerve.lengthProjection (n + 1) c = c)
    (hz : Nerve.bdry c = 0) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, he⟩ := orderNerveSimplexCarrier_acyclic s c hc hz
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he, hlen]

theorem orderReturnHomotopyZero_fill s :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection 2 b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode 0 (Finsupp.single s 1) - orderNerveRoundTrip P 0 (Finsupp.single s 1) := by
  apply orderNerveCarriedFill s
  · exact AddSubgroup.sub_mem _ (orderNerveGradedEncode_single_supported 0 s)
      (orderNerveRoundTrip_supported 0 s)
  · rw [map_sub, orderNerveGradedEncode_length]
    congr 1
    exact orderSingularToNerve_length 0 _
  · simp [orderNerveRoundTrip_zero_boundary]

def orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun s => (orderReturnHomotopyZero_fill s).choose

theorem orderReturnHomotopyZero_single (s : ComposableArrows P 0) :
    orderReturnHomotopyZero (Finsupp.single s 1) = (orderReturnHomotopyZero_fill s).choose := by
  simp [orderReturnHomotopyZero]

theorem orderReturnHomotopyZero_identity c :
    Nerve.bdry (orderReturnHomotopyZero c) = orderNerveGradedEncode 0 c - orderNerveRoundTrip P 0 c := by
  have he : Nerve.bdry.toIntLinearMap.comp orderReturnHomotopyZero =
      orderNerveGradedEncode 0 - orderNerveRoundTrip P 0 := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply]
    erw [orderReturnHomotopyZero_single]
    exact (orderReturnHomotopyZero_fill s).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderReturnHomotopyStageZero : OrderReturnHomotopyStage P 0 where
  map := orderReturnHomotopyZero
  carrier s := by
    rw [orderReturnHomotopyZero_single]
    grind
  homogeneous c := by
    have he : (Nerve.lengthProjection 2).toIntLinearMap.comp orderReturnHomotopyZero =
        (orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P) := by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simpa [Finsupp.lsingle_apply, orderReturnHomotopyZero_single] using (orderReturnHomotopyZero_fill s).choose_spec.2.1
    exact DFunLike.congr_fun he c
  on_boundary c := orderReturnHomotopyZero_identity _

theorem orderReturnHomotopyNext_fill {n : ℕ} (H : OrderReturnHomotopyStage P n)
    s :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 3) b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode (n + 1) (Finsupp.single s 1) -
          orderNerveRoundTrip P (n + 1) (Finsupp.single s 1) -
            H.map (orderSimplicialBoundary P n (Finsupp.single s 1)) := by
  apply orderNerveCarriedFill s
  · exact AddSubgroup.sub_mem _
      (AddSubgroup.sub_mem _ (orderNerveGradedEncode_single_supported (n + 1) s)
        (orderNerveRoundTrip_supported (n + 1) s))
      (orderSimplicialBoundary_map_carrier H.map H.carrier s)
  · erw [map_sub, map_sub, orderNerveGradedEncode_length, H.homogeneous]
    congr 2
    exact orderSingularToNerve_length (n + 1) _
  · erw [map_sub, map_sub, ← orderNerveGradedEncode_boundary,
      orderNerveRoundTrip_boundary, H.on_boundary, sub_self]

def orderReturnHomotopyNextMap {n : ℕ} (H : OrderReturnHomotopyStage P n) :=
  Finsupp.linearCombination ℤ fun s => (orderReturnHomotopyNext_fill H s).choose

theorem orderReturnHomotopyNextMap_single {n : ℕ} (H : OrderReturnHomotopyStage P n)
    s :
    orderReturnHomotopyNextMap H (Finsupp.single s 1) = (orderReturnHomotopyNext_fill H s).choose := by
  simp [orderReturnHomotopyNextMap]

theorem orderReturnHomotopyNextMap_identity {n : ℕ} H
    c :
    Nerve.bdry (orderReturnHomotopyNextMap H c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        H.map (orderSimplicialBoundary P n c) := by
  let D : (ComposableArrows P (n + 1) →₀ ℤ) →ₗ[ℤ] (ComposableArrows P n →₀ ℤ) :=
    orderSimplicialBoundary P n
  have he : Nerve.bdry.toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
      orderNerveGradedEncode (n + 1) - orderNerveRoundTrip P (n + 1) -
        H.map.comp D := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply]
    change Nerve.bdry (orderReturnHomotopyNextMap H (Finsupp.single s 1)) = _
    erw [orderReturnHomotopyNextMap_single]
    exact (orderReturnHomotopyNext_fill H s).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderReturnHomotopyStageNext {n : ℕ} (H : OrderReturnHomotopyStage P n) :
    OrderReturnHomotopyStage P (n + 1) where
  map := orderReturnHomotopyNextMap H
  carrier s := by
    grind [orderReturnHomotopyNextMap_single]
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 3)).toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
        orderReturnHomotopyNextMap H := by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simpa [Finsupp.lsingle_apply, orderReturnHomotopyNextMap_single] using (orderReturnHomotopyNext_fill H s).choose_spec.2.1
    exact DFunLike.congr_fun he c
  on_boundary c := by
    simp [orderReturnHomotopyNextMap_identity, orderSimplicialBoundary_squared]

def orderReturnHomotopyStage P [PartialOrder P] :
    (n : ℕ) → OrderReturnHomotopyStage P n
  | 0 => orderReturnHomotopyStageZero
  | n + 1 => orderReturnHomotopyStageNext (orderReturnHomotopyStage P n)

def orderReturnHomotopy P [PartialOrder P] n :=
  (orderReturnHomotopyStage P n).map

/-- Going through actual singular chains and returning to the nerve is
chain homotopic to the original simplicial chain map. -/
theorem orderReturnHomotopy_identity n c :
    Nerve.bdry (orderReturnHomotopy P (n + 1) c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        orderReturnHomotopy P n (orderSimplicialBoundary P n c) :=
  orderReturnHomotopyNextMap_identity (orderReturnHomotopyStage P n) c

theorem orderReturnHomotopy_mem_inc n c :
    orderReturnHomotopy P n c ∈ Nerve.Inc P :=
  orderSimplicialMap_mem_inc _ (orderReturnHomotopyStage P n).carrier c

/-- A genuine singular filling of a realized simplicial cycle produces an
actual simplicial filling, in every positive dimension. -/
theorem orderNerveExplicitSingular_reflects_boundaries n
    c (hc : orderSimplicialBoundary P n c = 0)
    b
    (hb : boundary (n + 1) b = (orderNerveExplicitSingularMap P).f (n + 1) c) :
    ∃ a : ComposableArrows P (n + 2) →₀ ℤ, orderSimplicialBoundary P (n + 1) a = c := by
  let w := orderSingularToNerve P (n + 2) b + orderReturnHomotopy P (n + 1) c
  have hw : w ∈ Nerve.Inc P := AddSubgroup.add_mem _
    (orderSingularToNerve_mem_inc _ _) (orderReturnHomotopy_mem_inc _ _)
  have hd : Nerve.bdry w = orderNerveGradedEncode (n + 1) c := by
    dsimp only [w]
    erw [map_add, orderSingularToNerve_boundary, hb, orderReturnHomotopy_identity,
      hc, map_zero, sub_zero]
    change orderNerveRoundTrip P (n + 1) c +
      (orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c) = _
    abel
  refine ⟨orderNerveGradedDecode (n + 2) w, ?_⟩
  apply orderNerveGradedEncode_injective (n + 1)
  erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hw,
    ← Nerve.lengthProjection_bdry, hd, orderNerveGradedEncode_length]

end

section

open TopologicalSingular

def orderSingularCarrierChains {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n) k :=
  subChains (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
    Set (orderNerveRealization P)) k

theorem orderSingularCarrierChains_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) (n + 1)) i k :
    orderSingularCarrierChains (face i σ) k ≤ orderSingularCarrierChains σ k :=
  subChains_mono (orderNerveRealizationSubcomplex_mono (orderNerveSingularCarrier_face σ i)) k

theorem orderSingularCarrierChains_single {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n) r :
    Finsupp.single σ r ∈ orderSingularCarrierChains σ n :=
  single_mem_subChains _ n σ r (orderNerveSingularSimplex_mem_carrier σ)

theorem orderSingularCarrierChains_cycle_bounds {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) k
    c
    (hc : c ∈ orderSingularCarrierChains σ (k + 1)) (hz : boundary k c = 0) :
    ∃ b : Chain (orderNerveRealization P) (k + 2),
      b ∈ orderSingularCarrierChains σ (k + 2) ∧ boundary (k + 1) b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact contractible_supported_cycle_bounds _ k c hc hz

theorem orderSingularCarrierChains_zero_bounds {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty)
    c
    (hc : c ∈ orderSingularCarrierChains σ 0) (hz : augmentation c = 0) :
    ∃ b : Chain (orderNerveRealization P) 1,
      b ∈ orderSingularCarrierChains σ 1 ∧ boundary 0 b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact connected_supported_zero_bounds _ c hc hz

end

open CategoryTheory TopologicalSingular SingularSubdivision

def orderSmallVertexSimplex {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :=
  orderNerveSingularSimplex (ComposableArrows.mk₀ (orderSmallChosenVertex σ))

theorem orderSmallVertexSimplex_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) r :
    Finsupp.single (orderSmallVertexSimplex σ) r ∈ orderSingularCarrierChains σ.val 0 := by
  apply single_mem_subChains
  intro z
  apply orderNerveSingularSimplex_supported
  simpa using orderSmallChosenVertex_mem σ

def orderSmallSingularApproximation0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Chain (orderNerveRealization P) 0 :=
  (Finsupp.linearCombination ℤ fun σ => Finsupp.single (orderSmallVertexSimplex σ) 1).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallSingularApproximation0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallSingularApproximation0 (orderSmallSingle σ 1) =
      Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallSingularApproximation0]

/-- The first comparison homotopy stays inside the simplex's actual CW carrier. -/
theorem orderSmallHomotopyZeroFill_exists {P : Type} [PartialOrder P]
    σ :
    ∃ b : Chain (orderNerveRealization P) 1, b ∈ orderSingularCarrierChains σ.val 1 ∧
      boundary 0 b = Finsupp.single σ.val 1 - Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  apply orderSingularCarrierChains_zero_bounds σ.val σ.property
  · exact Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
      (orderSmallVertexSimplex_carrier σ 1)
  · simp

def orderSmallHomotopy0 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ fun σ => (orderSmallHomotopyZeroFill_exists σ).choose).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallHomotopy0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallHomotopy0 (orderSmallSingle σ 1) = (orderSmallHomotopyZeroFill_exists σ).choose := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallHomotopy0]

theorem orderSmallHomotopy0_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallHomotopy0 (orderSmallSingle σ 1) ∈ orderSingularCarrierChains σ.val 1 := by
  rw [orderSmallHomotopy0_single]
  grind

theorem orderSmallHomotopy0_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    boundary 0 (orderSmallHomotopy0 c) = c.val - orderSmallSingularApproximation0 c := by
  have he : (boundary 0).comp orderSmallHomotopy0 =
      (smallChains (orderNerveRealizationOpenStar P) 0).subtype - orderSmallSingularApproximation0 := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy0_single,
      orderSmallSingularApproximation0_single]
    exact (orderSmallHomotopyZeroFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c

section
variable {P : Type} [PartialOrder P]

/-- Realization of the carried small-chain approximation in every degree. -/
def orderSmallSingularApproximation P [PartialOrder P] n :=
  (orderNerveGradedRealize P n).comp (orderSmallToNerve P n)

theorem orderSmallSingularApproximation_boundary n
    c :
    boundary n (orderSmallSingularApproximation P (n + 1) c) =
      orderSmallSingularApproximation P n (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  change boundary n (orderNerveGradedRealize P (n + 1) (orderSmallToNerve P (n + 1) c)) = _
  erw [orderNerveGradedRealize_boundary n (orderSmallToNerve_mem_inc (n + 1) c),
    orderSmallToNerve_boundary]
  rfl

theorem orderSmallSingularApproximation_carrier n σ :
    orderSmallSingularApproximation P n (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val n :=
  orderNerveGradedRealize_supported n _ (orderSmallToNerve_carrier n σ)

theorem orderSmallSingularApproximation_zero :
    orderSmallSingularApproximation P 0 = orderSmallSingularApproximation0 := by
  apply orderSmallSingle_spans
  intro σ
  change orderNerveGradedRealize P 0 (orderSmallToNerve0 (orderSmallSingle σ 1)) = _
  erw [orderSmallToNerve0_single, one_smul, orderSmallSingularApproximation0_single]
  have hl : orderNerveVertexList (ComposableArrows.mk₀ (orderSmallChosenVertex σ)) =
      [orderSmallChosenVertex σ] := by simp [orderNerveVertexList, List.ofFn_succ]
  change (orderNerveExplicitSingularMap P).f 0
    (orderNerveGradedDecode 0 (FreeAbelianGroup.of [orderSmallChosenVertex σ])) = _
  erw [orderNerveGradedDecode_of, ← hl, orderNerveGradedDecodeList_vertexList,
    orderNerveExplicitSingularMap_single]
  rfl

end

def orderCellSingularChain0 {P : Type} [PartialOrder P] :
    (P →₀ ℤ) →ₗ[ℤ] Chain (orderNerveRealization P) 0 :=
  Finsupp.lmapDomain ℤ ℤ fun p => orderNerveSingularSimplex (ComposableArrows.mk₀ p)

theorem orderCellSingularChain0_single {P : Type} [PartialOrder P] (p : P) r :
    orderCellSingularChain0 (Finsupp.single p r) =
      Finsupp.single (orderNerveSingularSimplex (ComposableArrows.mk₀ p)) r :=
  Finsupp.mapDomain_single

/-- The realized oriented edge has its target minus its source as boundary. -/
theorem orderCellSingularChain1_boundary {P : Type} [PartialOrder P] c :
    boundary 0 (orderCellSingularChain1 c) = orderCellSingularChain0 (P := P) (bdry1 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e r =>
    have h0 : (nerve P).δ 0 (ordEdgeNerveEquiv P e) =
        ComposableArrows.mk₀ e.val.2 := by
      apply CategoryTheory.Functor.ext fun i => by fin_cases i; rfl
    have h1 : (nerve P).δ 1 (ordEdgeNerveEquiv P e) =
        ComposableArrows.mk₀ e.val.1 := by
      apply CategoryTheory.Functor.ext fun i => by fin_cases i; rfl
    erw [orderCellSingularChain1_single, boundary_single, Fin.sum_univ_two]
    simp only [orderNerveSingularSimplex_face, h0, h1, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_smul, neg_smul]
    erw [bdry1_single, map_smul, map_sub,
      orderCellSingularChain0_single, orderCellSingularChain0_single]
    simp [orderCx, sub_eq_add_neg]

theorem orderSmallSingularApproximation0_realization {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    orderCellSingularChain0 (orderSmallCellularApproximation0 c) =
      orderSmallSingularApproximation0 c := by
  have he : orderCellSingularChain0.comp orderSmallCellularApproximation0 =
      (orderSmallSingularApproximation0 : smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] _) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, orderSmallCellularApproximation0_single,
      orderCellSingularChain0_single, orderSmallSingularApproximation0_single]
    rfl
  exact DFunLike.congr_fun he c

end FiniteChains.Comb
