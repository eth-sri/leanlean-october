module

public import Erdos821.S2.ComplexAssembly
public import Erdos821.S2.LifespanSums
public import Erdos821.S2.ResidueFactorizationTask

/-! Assemble the exact memory identity from explicit structural and local inputs. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem sum_pair_factor {α β } [Fintype α] [Fintype β]
    (c) (f : α → ℂ) (g : β → ℂ) :
    ∑ a : α, ∑ b : β, c * f a * g b = c * (∑ a : α, f a) * ∑ b : β, g b := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

def coefficientPrefactor (theta)  :=
  P.markMass (J + F.ell) * ∏ i : Fin n, Q.edgeCoefficient theta i

theorem smallResidueExpression_eq_subtype :
    Q.smallResidueExpression = (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      ∑ y : {y : P.SmallResidues // Q.SmallCompatible y}, ∏ i : Fin n, Q.smallEdgeDamping y.val i := by
  change (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∑ y : P.SmallResidues, if Q.SmallCompatible y then ∏ i : Fin n, Q.smallEdgeDamping y i else 0) = _
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter Q.SmallCompatible) (by simp)
    (fun y => ∏ i : Fin n, Q.smallEdgeDamping y i)

variable (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
include hGhost hMark

theorem factorial_weight_separated
    (S) (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y) (hy : Q.SmallCompatible y)
    (rho theta) (hrho : rho ≠ 0) :
    (∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        (Q.ghostBirthPrimes S i g).card.factorial) *
        (Q.reconstructedHistory S hS y).Weight rho theta =
      Q.coefficientPrefactor theta * Q.spanProduct S *
        (Complex.ofReal ((Fintype.card P.SmallResidues)⁻¹) *
          ∏ i : Fin n, Q.smallEdgeDamping y i) := by
  rw [← Q.ghostFactorial_cast]
  calc
    _ = _ := mul_comm _ _
    _ = _ := by
      rw [Q.reconstructed_weight_factorial hGhost hMark S hQ hS hk hV y hy rho theta hrho]
      simp only [coefficientPrefactor, spanProduct, Complex.ofReal_mul]
      ac_rfl

theorem memory_fiber_sum
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (hn : 0 < n) (hQ : Q.Valid)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta) (hrho : rho ≠ 0) :
    bigBaseline F P n *
      ∑ S : {S : LifespanAssignment P n // Q.lifespanValid S},
        ∑ y : {y : P.SmallResidues // Q.SmallCompatible y},
          (∏ i : Fin (n + 1), ∏ g : P.BigGroup,
            (Q.ghostBirthPrimes S.val i g).card.factorial) *
            (Q.reconstructedHistory S.val S.property y.val).Weight rho theta = Q.Weight theta := by
  have hB : bigBaseline F P n *
      ∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val =
        (Q.bigResidueExpectation : ℂ) := by
    simpa  using congrArg Complex.ofReal
      (Q.baseline_mul_valid_spanProduct_sum hSpan hbp)
  have hR := hRes F P J m n A Q hn hQ
  change P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
    Q.smallResidueExpression * Q.bigResidueExpectation at hR
  have hSep (S : {S : LifespanAssignment P n // Q.lifespanValid S})
      (y : {y : P.SmallResidues // Q.SmallCompatible y}) :=
    Q.factorial_weight_separated hGhost hMark S.val hQ S.property hk hV y.val y.property
      rho theta hrho
  simp_rw [hSep]
  rw [sum_pair_factor, show ∑ y : {y : P.SmallResidues // Q.SmallCompatible y}, Complex.ofReal ((Fintype.card P.SmallResidues)⁻¹) * ∏ i : Fin n, Q.smallEdgeDamping y.val i = Q.smallResidueExpression by
      rw [Q.smallResidueExpression_eq_subtype]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum], show ∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, (Q.spanProduct S.val : ℂ) = ∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val by simp]
  calc
    _ = Q.coefficientPrefactor theta * Q.smallResidueExpression *
        (bigBaseline F P n *
          ∑ S : {S : LifespanAssignment P n // Q.lifespanValid S}, Q.spanProduct S.val) := by
      ac_rfl
    _ = Q.coefficientPrefactor theta * (Q.smallResidueExpression * Q.bigResidueExpectation : ℝ) := by
      rw [hB, Complex.ofReal_mul, mul_assoc]
    _ = Q.Weight theta := by
      rw [← hR]
      rfl

end ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem residueExpression_eq_valid_sum
    (A : Model F P J m) (n : ℕ) (theta : ℝ) :
    residueExpression A n theta = ∑ Q : {Q : ResiduePath A n // Q.Valid}, Q.val.Weight theta := by
  unfold residueExpression
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun Q : ResiduePath A n => Q.Valid)) (by simp)
    (fun Q => Q.Weight theta)

theorem memory_identity_of_tasks
    (hStructure : HistoryStructureProofs) (hGhost : SpanGhostWeightTask) (hMark : SpanMarkWeightTask)
    (hSpan : SpanSumTask) (hRes : ResidueFactorizationTask) (A : Model F P J m)
    (n) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0)
    (hbp : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, baselinePrime F n p.val ≠ 0)
    (rho theta) (hrho : rho ≠ 0) :
    residueExpression A n theta = (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta := by
  rw [residueExpression_eq_valid_sum,
    show distinctMemoryExpression A n rho theta = ∑ Q : {Q : ResiduePath A n // Q.Valid}, ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S}, ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y}, ((∏ i : Fin (n + 1), ∏ g : P.BigGroup, (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) * (Q.val.reconstructedHistory S.val S.property y.val).Weight rho theta by
        rw [show distinctMemoryExpression A n rho theta = ∑ c : SpanConfiguration A n, c.history.Weight rho theta by
            rw [distinctMemoryExpression_eq_finite_sum]
            exact (Fintype.sum_equiv (SpanConfiguration.historyEquiv hStructure hn hk)
              (fun c => c.history.Weight rho theta) (fun H => H.val.Weight rho theta)
              (fun _ => rfl)).symm]
        simp only [SpanConfiguration, Fintype.sum_sigma, SpanConfiguration.history]
        apply Finset.sum_congr rfl
        intro Q _
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro y _
        simpa only [ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice] using
          (Q.val.reconstructedHistory S.val S.property y.val).reorderBatches_weight_sum rho theta, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  exact (Q.val.memory_fiber_sum hGhost hMark hSpan hRes hn Q.property hk hV hbp rho theta hrho).symm
