module

public import Erdos821.S2.HistoryReconstructionTask
public import Erdos821.S2.MassDecomposition
public import Erdos821.P3Live.Anchors
public import Erdos821.P3Live.SpanMemory
public import Erdos821.S2.HistoryDamping

/-! Finite configurations parameterize the full ordered lifespan construction. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

theorem ghostBatchLabels_injective {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin <| n + 1) (g : P.BigGroup) :
    Function.Injective <| Q.ghostBatchLabels S i g := by
  apply List.nodup_ofFn.mp
  rw [Q.ghostBatchLabels_enumeration]
  exact Finset.nodup_toList _

end ResiduePath

abbrev SpanConfiguration (A : Model F P J m) (n : ℕ) :=
  (Q : {Q : ResiduePath A n // Q.Valid}) ×
    (S : {S : LifespanAssignment P n // Q.val.lifespanValid S}) ×
      (y : {y : P.SmallResidues // Q.val.SmallCompatible y}) ×
        (Q.val.reconstructedHistory S.val S.property y.val).BatchOrders

instance (A : Model F P J m) (n : ℕ) : Fintype <| SpanConfiguration A n := inferInstance

namespace SpanConfiguration
variable {A : Model F P J m} {n : ℕ} (c : SpanConfiguration A n)

def history : MemoryHistory A n :=
  c.1.val.reconstructedHistory c.2.1.val c.2.1.property c.2.2.1.val |>.reorderBatches c.2.2.2

section
variable (hMem : SpanEdgeMemoryTask) (hBirth : SpanBirthTask)
  (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
include hk

include hMem in
theorem history_valid :
    c.history.Valid := by
  apply MemoryHistory.reorderBatches_valid _ _ |>.mpr
  exact c.1.val.reconstructedHistory_valid hMem c.2.1.val c.1.property c.2.1.property
    hk c.2.2.1.val c.2.2.1.property

include hBirth in
theorem history_distinct :
    c.history.DistinctBirths := by
  apply MemoryHistory.reorderBatches_distinct _ _ |>.mpr
  exact hBirth F P J m n A c.1.val c.2.1.val c.1.property c.2.1.property hk c.2.2.1.val

end

theorem history_projection : c.history.toResiduePath = c.1.val := rfl

theorem history_injective : Function.Injective <| history (A := A) (n := n) := by
  intro c d he
  have hq : c.1 = d.1 := Subtype.ext <| by
    rw [← c.history_projection, ← d.history_projection, he]
  rcases c with ⟨q, s, y, sigma⟩
  rcases d with ⟨q', s', y', tau⟩
  dsimp only at hq
  cases hq
  cases (Subtype.ext <| q.val.lifespan_eq_of_memories s.val s'.val
    s.property s'.property
    (fun i g => congrArg (fun H : MemoryHistory A n => H.before i |>.2.2 g) he)
    fun i g => congrArg (fun H : MemoryHistory A n => H.after i |>.2.2 g) he)
  cases (Subtype.ext <| by
    have hv := congrArg (fun H : MemoryHistory A n => H.before 0 |>.1) he
    change translateSmallResidues (q.val.offset 0) y.val =
      translateSmallResidues (q.val.offset 0) y'.val at hv
    simpa only [ResiduePath.offset_zero, translateSmallResidues_zero] using hv)
  have ho :=
    MemoryHistory.reorderBatches_injective _
      (q.val.ghostBatchLabels_injective s.val) he
  cases ho
  rfl

end SpanConfiguration

end

/-! Assemble per-prime lifespan costs across all big groups and operations. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem group_operation_product {G I K R : Type*} [Fintype G] [Fintype I] [Fintype K]
    [CommMonoid R] (f0 : G → R) (f1 : I → G → R) (f2 : K → G → R) :
    (∏ g, f0 g) * (∏ i, ∏ g, f1 i g) * (∏ i, ∏ g, f2 i g) =
      ∏ g, f0 g * (∏ i, f1 i g) * (∏ i, f2 i g) := by
  have h1 : (∏ i, ∏ g, f1 i g) = ∏ g, ∏ i, f1 i g := Finset.prod_comm
  have h2 : (∏ i, ∏ g, f2 i g) = ∏ g, ∏ i, f2 i g := Finset.prod_comm
  rw [h1, h2]
  simp only [Finset.prod_mul_distrib]

namespace ResiduePath
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def initialBigGroupFactor (g : P.BigGroup) : ℝ :=
  ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)

def freshBigGroupFactor (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup) : ℝ :=
  ∏ j : Fin (J + F.ell),
    if (A.pattern <| Q.pattern i).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
    else tiltedMu F P n g.val <| Q.target i g.val j

theorem all_big_group_weights (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) :
    (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          P.V g.val ^ (-(Q.promotionSlots S i g |>.card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      (∏ g : P.BigGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, ∏ g : P.BigGroup,
          P.V g.val ^ (-(A.pattern (Q.pattern i) |>.t g.val : ℤ))) *
        (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) := by
  rw [group_operation_product]
  calc
    _ = ∏ g : P.BigGroup,
        P.V g.val ^ (-(J + F.ell : ℕ) : ℤ) *
          (∏ i : Fin n, P.V g.val ^ (-(A.pattern (Q.pattern i) |>.t g.val : ℤ))) *
          ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
      apply Finset.prod_congr rfl
      intro g _
      exact hMark F P J m n A Q S hQ hS hk g <| hV g
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      rw [Finset.prod_comm]

end ResiduePath

end

/-! The finite lifespan/history equivalence and its ordered factorial fibers. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

/-- The structural tasks are explicit proof inputs, never blueprint stubs. -/
structure HistoryStructureProofs : Prop where
  edgeMemory : SpanEdgeMemoryTask
  births : SpanBirthTask
  classification : LifespanClassificationTask
  anchors : HistoryAnchorTask
  reconstruction : HistoryReconstructionTask

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace SpanConfiguration
variable {A : Model F P J m} {n : ℕ}

variable (h : HistoryStructureProofs)

section
variable (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)

def toValidHistory (c : SpanConfiguration A n) : ValidDistinctHistory A n :=
  ⟨c.history, c.history_valid h.edgeMemory hk, c.history_distinct h.births hk⟩

theorem toValidHistory_injective :
    Function.Injective <| toValidHistory (n := n) h hk := fun c d he => history_injective (A := A) (n := n)
    <| congrArg (fun H => H.val) he

end

variable (hn : 0 < n) (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
include hn

theorem toValidHistory_surjective :
    Function.Surjective <| toValidHistory (n := n) h hk := by
  intro H
  obtain ⟨S, hS, hy, sigma, he⟩ := h.reconstruction h.classification h.anchors
    F P J m n A H.val hn H.property.1 H.property.2 hk
  let c : SpanConfiguration A n :=
    ⟨⟨H.val.toResiduePath, (H.val.toResiduePath_valid_of_distinct hn H.property.1 H.property.2)⟩, ⟨S, hS⟩, ⟨H.val.before 0 |>.1, hy⟩, sigma⟩
  refine ⟨c, Subtype.ext ?_⟩
  exact he.symm

def historyEquiv :
    SpanConfiguration A n ≃ ValidDistinctHistory A n :=
  Equiv.ofBijective (toValidHistory h hk)
    ⟨toValidHistory_injective h hk, toValidHistory_surjective h hn hk⟩

end SpanConfiguration

variable (h : HistoryStructureProofs) (A : Model F P J m) (n : ℕ) (hn : 0 < n)
  (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) (rho theta : ℝ)
include h hn hk

theorem distinctMemoryExpression_eq_configurations :
    distinctMemoryExpression A n rho theta =
      ∑ c : SpanConfiguration A n, c.history.Weight rho theta := by
  rw [distinctMemoryExpression_eq_finite_sum]
  exact (Fintype.sum_equiv (SpanConfiguration.historyEquiv h hn hk)
    (·.history.Weight rho theta) (·.val.Weight rho theta)
    fun _ => rfl).symm

theorem distinctMemoryExpression_eq_lifespans :
    distinctMemoryExpression A n rho theta =
      ∑ Q : {Q : ResiduePath A n // Q.Valid},
        ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
          ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
            ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
              (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
              (Q.val.reconstructedHistory S.val S.property y.val).Weight rho theta := by
  rw [distinctMemoryExpression_eq_configurations h A n hn hk rho theta]
  simp only [SpanConfiguration, Fintype.sum_sigma, SpanConfiguration.history]
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro y _
  exact Q.val.reconstructedHistory S.val S.property y.val |>.reorderBatches_weight_sum rho theta

end Erdos821.S2Core

namespace Erdos821.S2Core.ResiduePath

/-! Literal inverse-edge factors and factorial-normalized ghost factors. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def ghostFactorial (S : LifespanAssignment P n) : ℝ :=
  ∏ i : Fin (n + 1), ∏ g : P.BigGroup, (Q.ghostBirthPrimes S i g |>.card.factorial : ℝ)

def smallEdgeDamping (y : P.SmallResidues) (i : Fin n) : ℝ :=
  smallDamping (P := P) F J (translateSmallResidues (Q.offset i.castSucc) y) *
    smallDamping (P := P) F J (translateSmallResidues (Q.offset i.succ) y)

def scalarPathPrefactor (y : P.SmallResidues) : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
      (A.pattern <| Q.pattern i).auxMass (Q.free i) *
      (A.pattern <| Q.pattern i).physicalTargetMass) *
    ∏ i : Fin n, Q.smallEdgeDamping y i

theorem reconstructedRawWeight_one (S : LifespanAssignment P n)
    (y : P.SmallResidues) (i : Fin n) :
    Q.reconstructedRawWeight S y 1 i =
      (A.pattern <| Q.pattern i).auxMass (Q.free i) *
        (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          P.V g.val ^ (-(Q.promotionSlots S i g |>.card : ℤ))) *
        smallTargetFactor (P := P) F * Q.smallEdgeDamping y i := by
  dsimp only [reconstructedRawWeight, rawEdgeWeight, Erdos821.S2Core.permuteActive, stateAfter,
    stateBefore, reconstructedTransferChoice, freshBigFactor, freshBigGroupFactor,
    target, smallEdgeDamping]
  simp only [one_pow, mul_one, Finset.prod_mul_distrib]
  ring

variable (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
  (hQ : Q.Valid) (hS : Q.lifespanValid S)
  (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) (hV : ∀ g, P.V g ≠ 0)
  (y : P.SmallResidues)
include hGhost hV

theorem ghost_weight_factorial_product :
    (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        Q.ghostFactorial S =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  unfold ghostFactorial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply hGhost <;> assumption

include hMark hQ hk in
theorem reconstructedScalarWeight_factorial (hy : Q.SmallCompatible y) :
    Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S =
      Q.scalarPathPrefactor y *
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
  have hG := Q.ghost_weight_factorial_product hGhost S hS hV y
  have hM := Q.all_big_group_weights hMark S hQ hS hk fun g => hV g.val
  have hStart := Q.reconstructed_initial_mass S y hy
  unfold reconstructedScalarWeight
  rw [hStart]
  simp_rw [Q.reconstructedRawWeight_one S y]
  have he :
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          ((A.pattern <| Q.pattern i).auxMass (Q.free i) *
            (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
              P.V g.val ^ (-(Q.promotionSlots S i g |>.card : ℤ))) *
            smallTargetFactor (P := P) F * Q.smallEdgeDamping y i)) * Q.ghostFactorial S =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          (A.pattern <| Q.pattern i).auxMass (Q.free i) * smallTargetFactor (P := P) F *
          Q.smallEdgeDamping y i) *
        ((∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
          (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
            P.V g.val ^ (-(Q.promotionSlots S i g |>.card : ℤ))) *
          ((∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
            Q.ghostFactorial S)) := by
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  dsimp only [initialBigGroupFactor] at he hM
  rw [he, hG, hM]
  unfold scalarPathPrefactor
  rw [markMass_split]
  simp_rw [physicalTargetMass_split]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end

/-! Instantiate the accepted anchor and inverse edge-memory proofs. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem reconstructedHistory_valid_of_lifespans (S : LifespanAssignment P n)
    (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    Q.reconstructedHistory S hS y |>.Valid :=
  Q.reconstructedHistory_valid SpanEdgeMemoryTask_proof S hq hS hk y hy

end

/-! Exact complex history coefficients retain every signed factor and phase. -/

open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem ghostFactorial_cast (S : LifespanAssignment P n) :
    (Q.ghostFactorial S : ℂ) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial : ℕ) : ℂ) := by
  simp [ghostFactorial]

theorem reconstructed_weight_factorial (hGhost : SpanGhostWeightTask)
    (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y)
    (rho theta : ℝ) (hrho : rho ≠ 0) :
    (Q.reconstructedHistory S hS y).Weight rho theta * (Q.ghostFactorial S : ℂ) =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
          (∏ i : Fin n, Q.smallEdgeDamping y i) *
          (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) : ℝ) *
        ∏ i : Fin n, Q.edgeCoefficient theta i := by
  rw [Q.reconstructedHistory S hS y |>.weight_rho_independent rho theta hrho <| Q.reconstructedHistory_valid_of_lifespans S hQ hS hk y hy,
    Q.reconstructed_weight_split S hS y 1 theta]
  have he : (Q.reconstructedScalarWeight S hS y 1 : ℂ) *
      (∏ i : Fin n, Q.edgeOscillation theta i) * (Q.ghostFactorial S : ℂ) =
      (Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S : ℝ) *
        ∏ i : Fin n, Q.edgeOscillation theta i := by
    simp only [Complex.ofReal_mul]
    ac_rfl
  rw [he, Q.reconstructedScalarWeight_factorial hGhost hMark S hQ hS hk hV y hy]
  simp_rw [Q.edgeCoefficient_split theta]
  simp only [scalarPathPrefactor, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.prod_mul_distrib]
  ac_rfl

end Erdos821.S2Core.ResiduePath
