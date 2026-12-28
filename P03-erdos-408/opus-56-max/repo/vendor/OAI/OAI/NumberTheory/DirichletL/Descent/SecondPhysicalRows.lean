module

public import OAI.NumberTheory.DirichletL.Descent.SecondSupportedEnergy
public import OAI.NumberTheory.DirichletL.Descent.ChildCutoff

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic CompletedGauss

open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen)

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

section
variable {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)

def actualSecondMultiplier  :=
  primeSubsetGenerator (fun i => Ideal.span {p i}) x.firstDivisor *
    primeSubsetGenerator (fun i => Ideal.span {p i}) x.second.divisor

omit [DecidableEq ι] in
theorem actualSecondMultiplier_ne_zero :
    actualSecondMultiplier p x ≠ 0 := by
  apply mul_ne_zero
  · exact primeSubsetGenerator_ne_zero _ _
  · exact primeSubsetGenerator_ne_zero _ _

end

include hp in

theorem actual_second_row_norm_sq
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (u v : Eisˣ) :
    ‖eisEmbedding (actualSecondChild p u v x).2.2‖^2 =
      ‖eisEmbedding (actualSecondMultiplier p x*x.second.frequency)‖^2 := by
  change ‖eisEmbedding (primaryGenerator (sourceIdeal p x.firstDivisor)*
      primaryGenerator (sourceIdeal p x.second.divisor)*secondUnitFrequency u v x.second.frequency)‖^2 = _
  rw [sourceIdeal_gen p hp hpr,sourceIdeal_gen p hp hpr]
  simp only [map_mul,norm_mul,mul_pow,secondUnitFrequency_norm,actualSecondMultiplier,
    primeSubsetGenerator_norm_eq_productNorm,primeProductNorm]

omit [DecidableEq ι] in
theorem actual_second_row_radius_one
    {Jo Jn } (source : Finset (MarkedSecondSource ι Jo Jn)) (R)
    (hsource : source.Nonempty)
    (hrows : ∀ x ∈ source,
      x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R) : 1 ≤ R := by
  obtain ⟨x,hx⟩ := hsource
  by_contra hR
  have he := by
      have ha := (actualSecondMultiplier_ne_zero p x)
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hm := (mem_nonzeroChildFrequencyBall (OAI.SevenEighths.InverseMoment.actualSecondMultiplier p x) ha R k).mp hk
      exact (not_le_of_gt (lt_of_not_ge hR)) ((EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq
        (OAI.SevenEighths.InverseMoment.actualSecondMultiplier p x *k) (mul_ne_zero ha (by
            intro hk
            simp [hk] at hm))).trans hm.2)
  grind
