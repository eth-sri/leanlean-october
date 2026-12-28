module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedDualSource

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein InverseMoment

open scoped Classical ContDiff

noncomputable section

namespace PrimeFamily

variable {ι : Type*} (P : PrimeFamily ι)

theorem marked_source_of_controlled [Fintype ι]
    (_hP : Pairwise (Function.onFun IsCoprime P.ideal)) (j) (S)
    (φ) (hφnorm : ∀ n, ‖φ n‖≤1)
    (Q) (hQ : Q≠0) (hφperiod : CanonicalCoefficientClass.FactorsModulo Q φ)
    (c) (hc : c≠0) [Fintype (Eis⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤Ideal.span { 9 }*Q)
    (G : ∀ h, FixedFourierGeometry c h)
    (N) (hN : ∀ h, 9 *(G h).c0∣N)
    (C : ∀ h : Eis⧸Ideal.span {c}, ∀ A : Finset ι,
      ControlledStratumArithmetic (fun i : A => P.generator i.val) N (G h).a0 (G h).c0 (G h).mode)
    (W) (hWcompact : HasCompactSupport W)
    (lo hi) (hlo : 0<lo) (hsupp : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X) (hX : 0<X) :
    markedCompletedT (φ*unmarkedSexticTwist P.generator P.generator_good j S) W X
      (fun A => ∏ i∈S, if Ideal.span {P.generator i}∣A then 1 else 0)=
    thetaDerivativeScalar⁻¹*∑ t : FixedActiveCuspIndex c P.generator,
      fixedActiveFunctionWeight P.generator P.generator_ne_zero
        (mixedPrimeFunction P.generator P.generator_good j S) c hc φ t *
      (fixedActiveCuspDatum P.generator P.generator_ne_zero P.generator_primary c G N hN
        C t).smoothedKernel W X := by
  let Qall := Q*Ideal.span {∏ i, P.generator i} *Ideal.span {∏ i∈S, P.generator i}
  let call := ConcretePrimeRowBridge.idealGenerator (Ideal.span {9}*Qall)
  have hcall : call≠0 := by
    apply ConcretePrimeRowBridge.idealGenerator_ne_zero
    apply mul_ne_zero _ (mul_ne_zero (mul_ne_zero hQ
          (by simpa  using Finset.prod_ne_zero_iff.mpr (fun i _ => P.generator_ne_zero i)))
          (by simpa  using Finset.prod_ne_zero_iff.mpr (fun i _ => P.generator_ne_zero i)))
    simp
  let : Finite (Eis⧸Ideal.span {call}) := ConcreteTraceCRT.finite_quotient_span hcall
  let : Fintype (Eis⧸Ideal.span {call}) := Fintype.ofFinite _
  have hp := P.generator_ne_zero
  have hprimary := P.generator_primary
  have hg := P.generator_good
  have hcallQ : Ideal.span {call} ≤ Ideal.span {(9 : Eis)} * (Q * Ideal.span {∏ i, P.generator i} * Ideal.span {∏ i ∈ S, P.generator i}) := (by rw [ConcretePrimeRowBridge.span_idealGenerator])
  have hnorm (n : Eis) : ‖(φ * unmarkedSexticTwist P.generator hg j S) n‖ ≤ 1 := by
    rw [MonoidHom.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n)).trans
      (unmarkedSexticTwist_norm P.generator hg j S n)
  have hperiod : CanonicalCoefficientClass.FactorsModulo (Q * Ideal.span {∏ i, P.generator i})
      (φ * unmarkedSexticTwist P.generator hg j S) := by
    intro x y hxy
    simp only [MonoidHom.mul_apply]
    rw [hφperiod x y (Ideal.mul_le_left hxy),
      unmarkedSexticTwist_periodic P.generator hg j S x y (Ideal.mul_le_right hxy)]
  apply markedCompletedT_of_cusp_multiplier P.generator S (fun i _ => P.generator_prime i) _ hnorm _ hperiod
    call hcall hcallQ (fixedActiveCuspDatum P.generator hp hprimary c G N hN C)
    (fixedActiveFunctionWeight P.generator hp (mixedPrimeFunction P.generator hg j S) c hc φ) ?_
    W hWcompact lo hi hlo hsupp hW X hX
  intro n
  rw [fixedActiveFunction_multiplier P.generator hp hprimary (mixedPrimeFunction P.generator hg j S)
    c hc G N hN C Q hcQ φ hφperiod,
    markedThetaQuotient_mk P.generator S _ _ hperiod call hcallQ,
    fixedThetaTwist_mul, mixedPrimeFunction_product]
  ring
