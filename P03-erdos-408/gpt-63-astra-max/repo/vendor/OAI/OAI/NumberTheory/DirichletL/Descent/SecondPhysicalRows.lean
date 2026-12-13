module

public import OAI.NumberTheory.DirichletL.Descent.SecondSupportedEnergy
public import OAI.NumberTheory.DirichletL.Descent.SecondCorrelatedCutoff

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic CompletedGauss
open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen)
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

section
variable {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)

def actualSecondMultiplier : Eis :=
  primeSubsetGenerator (spans p) x.firstDivisor *
    primeSubsetGenerator (spans p) x.second.divisor

omit [DecidableEq ι] in
theorem actualSecondMultiplier_ne_zero :
    actualSecondMultiplier p x ≠ 0 := by
  apply mul_ne_zero
  · exact primeSubsetGenerator_ne_zero _ _
  · exact primeSubsetGenerator_ne_zero _ _

end

section
variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) {Jo Jn : ℕ}
  (x : MarkedSecondSource ι Jo Jn) (u v : Eisˣ)
include hpr

include hp in

theorem actual_second_row_norm_sq :
    ‖eisEmbedding (actualSecondChild p u v x).2.2‖^2 =
      ‖eisEmbedding <| actualSecondMultiplier p x*x.second.frequency‖^2 := by
  change ‖eisEmbedding <| primaryGenerator (sourceIdeal p x.firstDivisor)*
      primaryGenerator (sourceIdeal p x.second.divisor)*secondUnitFrequency u v x.second.frequency‖^2 = _
  rw [sourceIdeal_gen p hp hpr,sourceIdeal_gen p hp hpr]
  simp only [map_mul,norm_mul,mul_pow,secondUnitFrequency_norm,actualSecondMultiplier,
    primeSubsetGenerator_norm_eq_productNorm,primeProductNorm]

include hp in

theorem actual_second_row_ball (R : ℝ) :
    x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R ↔
      (actualSecondChild p u v x).2.2 ∈ nonzeroChildFrequencyBall 1 R := by
  rw [mem_nonzeroChildFrequencyBall _ <| actualSecondMultiplier_ne_zero p x,
    mem_nonzeroChildFrequencyBall _ one_ne_zero,one_mul,actual_second_row_norm_sq p hp hpr]

end

omit [DecidableEq ι] in
theorem actual_second_row_radius_one
    {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn) (R : ℝ)
    (hsource : source.Nonempty)
    (hrows : ∀ x ∈ source,
      x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R) : 1 ≤ R := by
  obtain ⟨x,hx⟩ := hsource
  by_contra hR
  simpa [nonzeroChildFrequencyBall_empty _ (actualSecondMultiplier_ne_zero p x) R <| lt_of_not_ge hR] using hrows x hx

end OAI.SevenEighths.InverseMoment
