module

public import Erdos821.P3Restore.Restoration
public import Erdos821.P3Edge.Proof
public import Erdos821.P3Clean.Proof
public import Erdos821.P3LowRank.LowRank
public import Erdos821.S2Contr.Contraction
public import Erdos821.S2Gpar.GhostAnalyticParameters
public import Erdos821.S2Tail.TailAbsorption
public import Erdos821.S2.ComplexAssembly
public import Erdos821.S2.ResidueFactorizationTask
public import Erdos821.P3Span.LifespanClassification
public import Erdos821.P3Birth.SpanBirthTask
public import Erdos821.P3GW.SpanGhostWeight
public import Erdos821.P3Mark.SpanMarkWeight
public import Erdos821.P3Sum.SpanSumTask
public import Erdos821.S2.FourierClosure
public import Erdos821.P3Pair.PairingFromMoment

/-! Sum independent finite prime lifespans and restore their baseline factors. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

namespace ResiduePath
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def spanProduct (S : LifespanAssignment P n) : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)

def bigResidueExpectation : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    onePrimeExpectation p.val (n + 1) (eta F n)
      (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p)

theorem spanWeight_zero_of_invalid (g : P.BigGroup) (p : P.Prime g.val)
    (span : PrimeSpan n) (hn : ¬ Q.spanValid g p span) : Q.spanWeight g p span = 0 := by
  cases span with
  | none => exact ite_eq_right hn
  | some be =>
    exact ite_eq_right hn

theorem spanProduct_zero_of_invalid (S : LifespanAssignment P n)
    (hn : ¬ Q.lifespanValid S) : Q.spanProduct S = 0 := by
  change ¬ ∀ g p, Q.spanValid g p <| S g p at hn
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨p, hp⟩ := not_forall.mp hg
  apply Finset.prod_eq_zero <| Finset.mem_univ g
  apply Finset.prod_eq_zero <| Finset.mem_univ p
  exact Q.spanWeight_zero_of_invalid g p (S g p) hp

theorem spanProduct_sum :
    (∑ S : LifespanAssignment P n, Q.spanProduct S) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  unfold spanProduct
  rw [← Fintype.prod_sum fun (g : P.BigGroup) (s : P.Prime g.val → PrimeSpan n) =>
    ∏ p : P.Prime g.val, Q.spanWeight g p (s p)]
  apply Finset.prod_congr rfl
  intro g _
  exact Fintype.prod_sum (fun (p : P.Prime g.val) (span : PrimeSpan n) =>
    Q.spanWeight g p span) |>.symm

theorem valid_spanProduct_sum :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val, ∑ span : PrimeSpan n, Q.spanWeight g p span := by
  have hz : (∑ S : {S : LifespanAssignment P n // ¬ Q.lifespanValid S},
      Q.spanProduct S.val) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    exact Q.spanProduct_zero_of_invalid S.val S.property
  have he := Fintype.sum_subtype_add_sum_subtype Q.lifespanValid
    Q.spanProduct
  rw [hz, add_zero] at he
  exact he.trans Q.spanProduct_sum

theorem valid_spanProduct_sum_normalized (hSpan : SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) *
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum]
  calc
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        (baselinePrime F n p.val)⁻¹ *
          onePrimeExpectation p.val (n + 1) (eta F n)
            (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
      apply Finset.prod_congr rfl
      intro g _
      apply Finset.prod_congr rfl
      intro p _
      exact hSpan F P J m n A Q g p <| hbp g p
    _ = _ := by simp only [bigResidueExpectation, Finset.prod_mul_distrib]

end ResiduePath

theorem bigBaseline_eq_subtypes (F : FixedData) (P : PrimeGroups) (n : ℕ) :
    bigBaseline F P n = ∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val := by
  unfold bigBaseline
  rw [Finset.prod_subtype (p := fun g : P.Group => P.big g = true)
    P.bigGroups <| by simp [PrimeGroups.bigGroups]]
  apply Finset.prod_congr rfl
  intro g _
  exact Finset.prod_subtype (P.primes g.val) (fun _ => Iff.rfl) <| baselinePrime F n

namespace ResiduePath
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem baseline_mul_valid_spanProduct_sum (hSpan : SpanSumTask)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0) :
    bigBaseline F P n *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) =
        Q.bigResidueExpectation := by
  rw [Q.valid_spanProduct_sum_normalized hSpan hbp, bigBaseline_eq_subtypes]
  rw [← mul_assoc, show (∏ g : P.BigGroup, ∏ p : P.Prime g.val, baselinePrime F n p.val) *
      (∏ g : P.BigGroup, ∏ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹) = 1 by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro g _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p _
    exact mul_inv_cancel₀ <| hbp g p, one_mul]

end ResiduePath

end

/-! Use all completed memory norm leaves while retaining the remaining proof inputs. -/

section
open Erdos821.Blueprint.Graph

variable (F : FixedData) (r : MemoryParameters F) (hBoundary : EmptyBoundaryMassTask)
  (hRare : MemoryRareTask F r) (hHigh : HighRankMemoryTask F r)
include hBoundary hRare hHigh

theorem concrete_truncated_memory_estimate : UniformTruncatedMemoryEstimate F r :=
  RestoredMemoryNormTask_proof F r
    (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) hRare (MemoryCleanTask_proof F r)
    (Erdos821.S2Contr.WholeEdgeContractionTask_proof F r) LowRankMemoryTask_proof hHigh

theorem concrete_full_memory_estimate (hFull : FullMemoryNormTask F r) :
    UniformFullMemoryEstimate F r :=
  hFull (Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r) hBoundary
    (MemoryEdgeAbsoluteTask_proof F r) (concrete_truncated_memory_estimate F r hBoundary hRare hHigh)
    Erdos821.S2Tail.TailAbsorptionTask_proof

end

/-! Assemble the exact memory identity from explicit structural and local inputs. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem sum_pair_factor {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (f : α → ℂ) (g : β → ℂ) :
    (∑ a : α, ∑ b : β, c * f a * g b) = c * (∑ a : α, f a) * ∑ b : β, g b := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

namespace ResiduePath
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def coefficientPrefactor (theta : ℝ) : ℂ :=
  (P.markMass <| J + F.ell : ℂ) * ∏ i : Fin n, Q.edgeCoefficient theta i

theorem smallResidueExpression_eq_subtype :
    Q.smallResidueExpression = (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      ∑ y : {y : P.SmallResidues // Q.SmallCompatible y}, ∏ i : Fin n, Q.smallEdgeDamping y.val i := by
  change (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∑ y : P.SmallResidues, if Q.SmallCompatible y then ∏ i : Fin n, Q.smallEdgeDamping y i else 0) = _
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter Q.SmallCompatible) (by simp)
    (∏ i : Fin n, Q.smallEdgeDamping · i)

variable (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
include hGhost hMark

theorem factorial_weight_separated
    (S : LifespanAssignment P n) (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) *
        (Q.reconstructedHistory S hS y).Weight rho theta =
      Q.coefficientPrefactor theta * (Q.spanProduct S : ℂ) *
        (Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
          (∏ i : Fin n, Q.smallEdgeDamping y i : ℝ)) := by
  rw [← Q.ghostFactorial_cast]
  exact Eq.trans (mul_comm _ _) <| by
      rw [Q.reconstructed_weight_factorial hGhost hMark S hQ hS hk hV y hy rho theta hrho]
      simp only [coefficientPrefactor, spanProduct, Complex.ofReal_mul]
      ac_rfl

theorem memory_fiber_sum
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (hn : 0 < n) (hQ : Q.Valid)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (bigBaseline F P n : ℂ) *
      (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S},
        ∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
          ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
            (Q.reconstructedHistory S.val S.property y.val).Weight rho theta) = Q.Weight theta := by
  have hY : (∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
      Complex.ofReal ((Fintype.card P.SmallResidues : ℝ)⁻¹) *
        (∏ i : Fin n, Q.smallEdgeDamping y.val i : ℝ)) = (Q.smallResidueExpression : ℂ) := by
    rw [Q.smallResidueExpression_eq_subtype]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  have hB : (bigBaseline F P n : ℂ) *
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) =
        (Q.bigResidueExpectation : ℂ) := by
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal
      <| Q.baseline_mul_valid_spanProduct_sum hSpan hbp
  have hR := hRes F P J m n A Q hn hQ
  change P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
    Q.smallResidueExpression * Q.bigResidueExpectation at hR
  have hSep (S : {S : LifespanAssignment P n // Q.lifespanValid S})
      (y : {y : P.SmallResidues // Q.SmallCompatible y}) :=
    Q.factorial_weight_separated hGhost hMark S.val hQ S.property hk hV y.val y.property
      rho theta hrho
  simp_rw [hSep]
  rw [sum_pair_factor, hY]
  have hC : (∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, (Q.spanProduct S.val : ℂ)) =
      ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ) :=
    Complex.ofReal_sum _ _ |>.symm
  rw [hC]
  calc
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression : ℂ) *
        ((bigBaseline F P n : ℂ) *
          ((∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val : ℝ) : ℂ)) := by
      ac_rfl
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression * Q.bigResidueExpectation : ℝ) := by
      rw [hB, Complex.ofReal_mul, mul_assoc]
    _ = _ := by
      rw [← hR]
      rfl

end ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (hStructure : HistoryStructureProofs)
  (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask) (hSpan : SpanSumTask)
  (hRes : ResidueFactorizationTask) (A : Model F P J m) (n : ℕ)

theorem residueExpression_eq_valid_sum (theta : ℝ) :
    residueExpression A n theta = ∑ Q : {Q : ResiduePath A n // Q.Valid}, Q.val.Weight theta := by
  unfold residueExpression
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun Q : ResiduePath A n => Q.Valid) (by simp)
    fun Q => Q.Weight theta

include hStructure hGhost hMark hSpan hRes in
theorem memory_identity_of_tasks (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    residueExpression A n theta = (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta := by
  rw [residueExpression_eq_valid_sum,
    distinctMemoryExpression_eq_lifespans hStructure A n hn hk rho theta, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  exact Q.val.memory_fiber_sum hGhost hMark hSpan hRes hn Q.property hk hV hbp rho theta hrho |>.symm

end

/-! Absolute closed paths from the same finite history fibers and absolute rows. -/

section
open Erdos821.Blueprint.Graph

def AbsoluteClosedRootTask : Prop :=
  HistoryStructureProofs → SpanGhostWeightTask → SpanMarkWeightTask → SpanSumTask →
  ResidueFactorizationTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m), 0 < n →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    (∀ g, P.V g ≠ 0) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    ∀ rho v CG CE : ℝ, rho ≠ 0 → 1 ≤ v → 0 ≤ CG → 0 ≤ CE →
    (∀ (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s) →
    (∀ (i : Fin n) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho 0 i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) →
      closedAbsoluteResidueExpression A n ≤
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n

end

/-! Instantiate all completed structural and local-weight leaves of the memory identity. -/

section

theorem historyStructure_of_reconstruction (hRec : HistoryReconstructionTask) : HistoryStructureProofs :=
  ⟨SpanEdgeMemoryTask_proof, SpanBirthTask_proof, LifespanClassificationTask_proof,
    HistoryAnchorTask_proof, hRec⟩

end

/-! The baseline and Fourier closure transfer a uniform memory bound to closed paths. -/

section
open Erdos821.Blueprint.Graph

theorem baselinePrime_le_one (F : FixedData) (n p : ℕ) : baselinePrime F n p ≤ 1 := by
  have hs : 0 ≤ ∑ i : Fin (n + 1), eta F n i :=
    Finset.sum_nonneg fun i _ => Erdos821.P3Adj.eta_pos F n i |>.le
  exact sub_le_self _ <| mul_nonneg (inv_nonneg.mpr <| Nat.cast_nonneg p) hs

theorem bigBaseline_norm_le_one (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ baselinePrime F n p.val) :
    ‖(bigBaseline F P n : ℂ)‖ ≤ 1 := by
  have h0 : 0 ≤ bigBaseline F P n := by
    rw [bigBaseline_eq_subtypes]
    apply Finset.prod_nonneg
    intro g _
    exact Finset.prod_nonneg fun p _ => hb g p
  have h1 : bigBaseline F P n ≤ 1 := by
    rw [bigBaseline_eq_subtypes]
    apply Finset.prod_le_one₀
    · intro g _
      exact Finset.prod_nonneg fun p _ => hb g p
    · intro g _
      apply Finset.prod_le_one₀
      · intro p _
        exact hb g p
      · intro p _
        exact baselinePrime_le_one F n p.val
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1

theorem closedResidueExpression_norm_le_memory_bound
    {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)
    (n : ℕ) (rho C : ℝ)
    (hId : ∀ theta : ℝ, residueExpression A n theta =
      (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ baselinePrime F n p.val)
    (hMem : ∀ theta : ℝ, ‖distinctMemoryExpression A n rho theta‖ ≤ C) :
    ‖closedResidueExpression A n‖ ≤ C := by
  rw [← integral_residueExpression A n]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C) (f := residueExpression A n)
    fun theta _ => by
      rw [hId theta, norm_mul]
      exact mul_le_mul (bigBaseline_norm_le_one F P n hb) (hMem theta)
        (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul C
  simpa using h

end

/-! Exact final §2 theorem from explicit memory, physical and CRT proof inputs. -/

section
open Erdos821.Blueprint.Graph

structure MemoryTransferenceProofs : Prop where
  ghostParameters : ∀ (F : FixedData) (r : MemoryParameters F), GhostAnalyticParametersTask F r
  emptyBoundary : EmptyBoundaryMassTask
  nondiv : BigPrimeNondivTask
  absoluteEdge : ∀ (F : FixedData) (r : MemoryParameters F), MemoryEdgeAbsoluteTask F r
  fullMemory : ∀ (F : FixedData) (r : MemoryParameters F), UniformFullMemoryEstimate F r
  structureProofs : HistoryStructureProofs
  ghostWeights : SpanGhostWeightTask
  markWeights : SpanMarkWeightTask
  spanSum : SpanSumTask
  residues : ResidueFactorizationTask
  physicalPaths : PhysicalPathExpansionTask
  absoluteRoot : AbsoluteClosedRootTask
  crt : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement

def LocalTransferenceAssemblyTask : Prop :=
  MemoryTransferenceProofs → Erdos821.Blueprint.Graph.local_transference_statement

def AbsolutePhysicalPacketTask : Prop := AbsolutePhysicalBounds

end

/-! The exact local moment theorem supplies the transference package interfaces. -/

open Filter Erdos821.Blueprint.Graph

theorem transferenceEstimate_of_local
    (hLocal : Erdos821.Blueprint.Graph.local_transference_statement) : TransferenceEstimate := by
  intro F E hE
  obtain ⟨Eid, hEid, h⟩ := hLocal F E hE
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, hJ⟩ := h m C₁
  refine ⟨J₀, ?_⟩
  intro J hJJ gamma C₂ hgamma _
  obtain ⟨x₀, hx⟩ := hJ J hJJ C₂ gamma hgamma
  filter_upwards [eventually_ge_atTop x₀] with x hxx
  intro P A hP hmass hk hkBound hIdeal X hXlo hXhi
  have hb := hx x hxx P hP A hmass (abs_pos.mpr hk) (by
    simpa only [Int.cast_abs] using hkBound) hIdeal X hXlo hXhi
  simpa [Model.averageMoment, Model.averagedMoment, R, N, dyad, show (52 : ℝ) / 100 = (0.52 : ℝ) by norm_num,
    div_eq_mul_inv, mul_comm] using hb

end Erdos821.S2Core
