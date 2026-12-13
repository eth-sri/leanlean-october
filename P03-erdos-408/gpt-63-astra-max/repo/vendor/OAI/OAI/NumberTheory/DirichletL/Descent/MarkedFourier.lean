module

public import OAI.NumberTheory.DirichletL.Descent.Completion
public import OAI.NumberTheory.DirichletL.Descent.Poisson

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open CompletedGauss
open CubicEisenstein hiding summand

section
variable (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (X : ℝ)

theorem completed_summand_primary_support (I J : EisIdeal) (h : summand Ψ W X I J ≠ 0) :
    primaryGenerator (I * J ^ 3) ≠ 0 := by
  have hI : primaryGenerator I ≠ 0 := by
    intro hz
    apply h
    simp [summand, columnWeight, squarefreeGaussCoefficient, hz]
  have hJ : primaryGenerator J ≠ 0 := by
    intro hz
    apply h
    rw [summand, cubeWeight_zero_of_primaryGenerator_zero Ψ J hz]
    ring
  rw [primaryGenerator_mul, show primaryGenerator (J ^ 3) = primaryGenerator J ^ 3 from
    map_pow primaryGeneratorHom J 3]
  positivity

theorem markedCompletedT_congr_primary
    (d e : EisIdeal → ℂ) (h : ∀ A, primaryGenerator A ≠ 0 → d A = e A) :
    markedCompletedT Ψ W X d = markedCompletedT Ψ W X e := by
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  by_cases hz : summand Ψ W X I J = 0
  · simp only [hz, zero_mul]
  · rw [h (I * J ^ 3) <| completed_summand_primary_support Ψ W X I J hz]

end

theorem finiteAdditiveFourierCoeff_zero_delta {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (h : R) :
    finiteAdditiveFourierCoeff ψ (if · = 0 then 1 else 0) h =
      (Fintype.card R : ℂ)⁻¹ := by
  simp [finiteAdditiveFourierCoeff]

end OAI.SevenEighths.InverseMoment
