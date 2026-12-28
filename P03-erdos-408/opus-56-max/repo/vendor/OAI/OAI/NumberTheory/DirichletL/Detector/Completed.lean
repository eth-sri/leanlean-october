module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Detector.Phase

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeCompleted

open CompletedGauss RayFourExpansion QuadraticGaussRay SecondPassArithmetic

local notation "O" => ActualEisensteinCubic.O

def completedIndex (I J : Ideal O) : O := primaryGenerator I * primaryGenerator J ^ 3

def completedMask (S : Finset (Ideal O)) (D I J : Ideal O) : ℂ :=
  if D ∣ I * J ^ 3 ∧ ∀ p ∈ S, ¬p ∣ I * J ^ 3 then 1 else 0

section
variable (I J : Ideal O)

def completedCorrection  :=
  rayMask (completedIndex I J) *
    star (fixedGQuotientValue
      (Ideal.Quotient.mk (Ideal.span {(4 : O)}) (completedIndex I J)))

theorem completedCorrection_eq_phase :
    completedCorrection I J = rayMask (completedIndex I J) *
      star (ProbePhase.G (completedIndex I J)) := rfl

end

theorem completedMask_norm_le_one (S) (D I J) :
    ‖completedMask S D I J‖ ≤ 1 := by
  unfold completedMask
  split_ifs <;> norm_num

theorem completedCorrection_norm_le_two (I J) :
    ‖completedCorrection I J‖ ≤ 2 := by
  unfold completedCorrection
  rw [norm_mul, norm_star]
  exact (mul_le_mul (show ‖rayMask (completedIndex I J)‖ ≤ 1 by
      unfold rayMask
      split_ifs <;> norm_num) (fixedGQuotientValue_norm_le_two _) (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

section
variable (S : Finset (Ideal O)) (D : Ideal O) (Ψ : O →* ℂ) (W : ℝ → ℂ) (X : ℝ)

section
variable (I J : Ideal O)

def markedSummand  :=
  completedMask S D I J * summand Ψ W X I J

def correctedSummand  :=
  completedCorrection I J * markedSummand S D Ψ W X I J

end

def markedCompletedT  :=
  ∑' p : Ideal O × Ideal O, markedSummand S D Ψ W X p.1 p.2

def correctedCompletedT  :=
  ∑' p : Ideal O × Ideal O, correctedSummand S D Ψ W X p.1 p.2

end

def correctionCoeff (χ)  :=
  phaseCoeff (fun r => star (fixedGQuotientValue r)) χ

section
variable (I J : Ideal O)

theorem completedIndex_eq_primaryGenerator :
    completedIndex I J = primaryGenerator (I * J ^ 3) := by
  simp only [completedIndex, primaryGenerator_mul, CubicEisenstein.primaryGenerator_pow]

theorem completedCorrection_expansion :
    completedCorrection I J =
      ∑ χ : RayCharacter, correctionCoeff χ * rayCharacter χ (completedIndex I J) := phase_expansion (fun r => star (fixedGQuotientValue r)) (completedIndex I J)

end

theorem correctedSummand_ray_expansion (S) (D I J)
    (Ψ) (W) (X) :
    correctedSummand S D Ψ W X I J =
      ∑ χ : RayCharacter, correctionCoeff χ *
        markedSummand S D (rayMonoid χ * Ψ) W X I J := by
  unfold correctedSummand
  rw [completedCorrection_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ _
  unfold markedSummand
  rw [CanonicalRowCompletion.summand_mul_fixed_twist]
  simp only [rayMonoid_apply, completedIndex]
  ring
