module

public import OAI.NumberTheory.DirichletL.Detector.Row
public import OAI.NumberTheory.DirichletL.Detector.PhysicalCoefficient

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRow

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve ProbeCompleted

local notation "O" => ActualEisensteinCubic.O

def baseRowCoefficient (η) (Xi : O →* ℂ)
    (s : O) (hs : Supported (Ideal.span {s}))  :=
  targetMonoid η * InitialMeanSquare.conjugateMonoid Xi * reciprocityPhaseMonoid s hs

variable (S : Finset (Ideal O)) (D I J : Ideal O)

lemma spectralSummand_mul_fixed_twist
    (φ Ψ) (t) :
    spectralSummand S D (φ*Ψ) t I J =
      φ (completedIndex I J) * spectralSummand S D Ψ t I J := by
  have hc (η : O →* ℂ) : cubeWeight η J =
      star (FiniteGaussPhase.angularFactor (primaryGenerator J))^3 *
        η _^3 / Ideal.absNorm J := rfl
  unfold spectralSummand
  rw [hc, hc]
  simp only [columnWeight, MonoidHom.mul_apply, map_mul, map_pow, mul_pow, completedIndex]
  ring

theorem spectralSummand_row_separation
    (η) (Xi) (s : O)
    (hs : Supported (Ideal.span {s})) (m) (t) :
    spectralSummand S D (rowCoefficient η Xi s hs m) t I J =
      idealRowHom m (Ideal.span {completedIndex I J}) *
        spectralSummand S D (baseRowCoefficient η Xi s hs) t I J := by
  rw [show rowCoefficient η Xi s hs m = (idealRowHom m).toMonoidHom.comp principalIdealHom.toMonoidHom * baseRowCoefficient η Xi s hs by
      exact mul_comm _ _, spectralSummand_mul_fixed_twist]
  rfl

theorem spectralSummand_zero_completedIndex
    (Ψ) (t) (hz : completedIndex I J=0) :
    spectralSummand S D Ψ t I J=0 := by
  rcases mul_eq_zero.mp hz with hI | hJ
  · simp only [spectralSummand, columnWeight, show squarefreeGaussCoefficient I=0 by
        unfold squarefreeGaussCoefficient
        grind, zero_mul, zero_div, mul_zero]
  · simp only [spectralSummand, show cubeWeight Ψ J=0 by
        change star (FiniteGaussPhase.angularFactor (primaryGenerator J))^3 *
          Ψ _^3 / Ideal.absNorm J =0
        simp [(pow_eq_zero_iff (by decide)).mp hJ, FiniteGaussPhase.angularFactor], mul_zero, zero_mul]
