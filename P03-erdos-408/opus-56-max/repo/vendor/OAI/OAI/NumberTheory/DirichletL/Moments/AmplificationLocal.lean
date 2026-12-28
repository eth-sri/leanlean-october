module

public import OAI.NumberTheory.DirichletL.Moments.Amplification

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationLocal

open CompletedGauss ConcreteTraceCRT CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePrimePower ProbePhysical CenteredMomentUnequal CenteredMomentSupportedCorrelation

local notation "O" => ActualEisensteinCubic.O

def centralLocal (p : O) (hp : p ≠ 0) (n : ℕ) (h : O)  :=
  sexticGauss (p^(n+1)) (pow_ne_zero _ hp) h / Ideal.absNorm (Ideal.span {p}) ^(n+1)

theorem gauss_unit_scale_norm (a : O) (ha : Supported (Ideal.span {a}))
    (b h : O) (hcop : IsCoprime b a) :
    ‖sexticGauss a (supportedElement_ne_zero a ha) (b*h)‖ =
      ‖sexticGauss a (supportedElement_ne_zero a ha) h‖ := by
  let := finite_quotient_span (supportedElement_ne_zero a ha)
  let : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := CenteredMomentCommonSupport.isUnit_residue_of_coprime a b hcop.symm
  rw [sexticGauss_unit_scale a ha b h hcop,norm_mul,norm_inv,show ‖idealRowHom b (Ideal.span {a})‖ = 1 by
      change ‖supportedModulusCharacter a ha (Ideal.Quotient.mk _ b)‖ = 1
      rw [← hu]
      exact FiniteRayExpansion.norm_char_unit _ u,inv_one,one_mul]

variable (p : O) (hp : Prime p)

theorem primeGauss_actual_norm_sq [(Ideal.span {p}).IsMaximal]
    (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2) :
    ‖primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1‖^2 =
      Ideal.absNorm (Ideal.span {p}) := by
  let : Field (O ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let : Finite (O ⧸ Ideal.span {p}) := finite_quotient_span hp.ne_zero
  let : Fintype (O ⧸ Ideal.span {p}) := Fintype.ofFinite _
  have he : primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1 =
      gaussSum (actualSextic (Ideal.span {p}) hg) (CubicEisenstein.quotientTrace p hp.ne_zero) := by
    simp [primeGauss,tsum_fintype,gaussSum]
  rw [he,FiniteFieldSieve.primitive_gauss_norm_sq _ _ (by
      intro he
      have ho := CenteredMomentCanonical.actualSextic_order_six (Ideal.span {p}) hg hc
      rw [he,orderOf_one] at ho
      norm_num at ho) (show (CubicEisenstein.quotientTrace p hp.ne_zero).IsPrimitive from GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp.ne_zero)]
  norm_cast
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

theorem centralLocal_unit_norm (hs : Supported (Ideal.span {p}))
    (n) (h k : O) (hph : ¬p ∣ h) :
    ‖centralLocal p hp.ne_zero n (h*k)‖ = ‖centralLocal p hp.ne_zero n k‖ := by
  unfold centralLocal
  rw [norm_div,norm_div,gauss_unit_scale_norm _ (supported_power p hs (n+1)) h k
    ((hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right)]
