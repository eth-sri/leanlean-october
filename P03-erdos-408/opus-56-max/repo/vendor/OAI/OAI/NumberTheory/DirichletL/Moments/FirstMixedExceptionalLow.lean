module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedExceptionalCap
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedCommonRadius
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalizationActual

public section

namespace OAI.SevenEighths.CenteredMomentFirstMixedExceptionalLow

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic CenteredMomentFirstMixedAllowance CenteredMomentFirstMixedNormalizationActual CenteredMomentFirstExceptionalPrefactor CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius CenteredMomentSectorLocalization CenteredMomentCanonicalFirst CenteredMomentPrimeElements CenteredMomentSecondHeightFamily CenteredMomentAmplificationErrorEnergy

local notation "O"=>HeckeFamily.O

open CenteredMomentFirstMixedExceptionalCap CenteredMomentFirstMixedCommonRadius

variable (η τ : Character) (I J E : Ideal O) (hI : Supported I) (hJ : Supported J) (hIJ : primeSupport I=primeSupport J) (A : Finset (CommonIndex I J)) (hE : E=Ideal.span {primeSubsetGenerator (fun P:CommonIndex I J=>P.val) A}) (K X Z j sigma delta reserve r : ℝ) (hZ : 1<Z) (hmod : τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}* Ideal.span {primeSubsetGenerator (fun P : CommonIndex I J => P.val) A*activeConductor I J})
include hI hJ hIJ A hE j hZ hmod

theorem actual_main_exceptional_reference
    (hK:0<K)(hX:0<X) :
    X/ I.absNorm *(X/ I.absNorm)^((1:ℝ)/3)* mainCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve ^((5:ℝ)/6)*Z^(-sigma/3)/(τ.modulus.absNorm *(X/ I.absNorm)^2*Z^ allowance I J Z) *Z^(-2*max r 0/3)≤
      Z^(Real.logb Z X-5*(Real.logb Z K+Real.logb Z η.modulus.absNorm)/6+4*sigma/3+5*(delta+reserve)/6) :=by
  have hz := zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hr : 0 ≤ max r 0 := le_max_right _ _
  have hi : 0 ≤ Real.logb Z I.absNorm := by
    apply Real.logb_nonneg hZ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI.1)
  have hs:=actual_main_column_saving η τ fixedBadMask I J E hI hJ A
    K X Z j sigma delta reserve hZ hmod
  simp only [commonPart_of_equal_support I J hI.1 hIJ,commonPart_of_equal_support J I hJ.1 hIJ.symm,extracted_allowance_eq I J hI.1 hJ.1 hIJ Z] at hs
  have he:=(actual_exceptional_reference η τ I J hI hJ hIJ A K X Z j
    (Real.logb Z (mainCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve)-j) 0 0 (sigma/3) hK hX hZ hmod).le
  rw [←hE, show j+(Real.logb Z (mainCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve)-j)=Real.logb Z (mainCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve) by ring,
    Real.rpow_logb hz hZ.ne' (by
        unfold mainCommonRadius
        positivity)] at he
  simp only [neg_zero,Real.rpow_zero,mul_one,div_one] at he
  rw [show -sigma/3=-(sigma/3) by ring]
  apply (mul_le_mul_of_nonneg_right he
        (Real.rpow_nonneg hz.le (-2*max r 0/3))).trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith

theorem actual_error_exceptional_reference
    (M) [NeZero M] (H)
    (Sbad : Finset (Ideal O)) (hbad : fixedBadPrimes⊆Sbad)
    (p0 : O) (hp0 : p0∈CenteredMomentPrimeElements.elementPool
      (CenteredMomentPrimePool.primePool M H Sbad (1/2) 1 (Z^(sigma/3))))
    (k) (hk : k=1 ∨ k=6 ∨ k=7)
    (hK:0<K)(hX:0<X) :
    X/ I.absNorm *localErrorCost p0 (k-1)*(X/ I.absNorm / normValue p0 ^k)^((1:ℝ)/3)* errorCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve p0 k ^((5:ℝ)/6)/(τ.modulus.absNorm *(X/ I.absNorm)^2*Z^ allowance I J Z) *Z^(-2*max r 0/3)≤
      Z^(Real.logb Z X-5*(Real.logb Z K+Real.logb Z η.modulus.absNorm)/6+3*sigma/2+5*(delta+reserve)/6) :=by
  have hz:0<Z:=zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hr : 0 ≤ max r 0 := le_max_right _ _
  have hi : 0 ≤ Real.logb Z I.absNorm := by
    apply Real.logb_nonneg hZ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI.1)
  have hs:=actual_error_column_saving η τ fixedBadMask I J E hI hJ A
    K X Z j sigma delta reserve hZ hmod M H Sbad hbad p0 hp0 k hk
  simp only [commonPart_of_equal_support I J hI.1 hIJ,commonPart_of_equal_support J I hJ.1 hIJ.symm,extracted_allowance_eq I J hI.1 hJ.1 hIJ Z] at hs
  have hp:=elementPool_data _
    (fun Q hQ=>(primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ).1)
    (fun Q hQ=>(primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ).2) p0 hp0
  have hl : 0 ≤ Real.logb Z (normValue p0) :=
    Real.logb_nonneg hZ (normValue_ge_one p0 hp.1.ne_zero)
  have hw : 0 ≤ errorRemoval p0 Z k := by unfold errorRemoval; positivity
  have he:=actual_error_reference_le η τ I J hI hJ hIJ A K X Z j
    (Real.logb Z (errorCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve p0 k)-j) hK hX hZ hmod p0 hp.1.ne_zero k hk
  rw [←hE, show j+(Real.logb Z (errorCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve p0 k)-j)=Real.logb Z (errorCommonRadius Z (Real.logb Z J.absNorm) (nominalLog I J E K X Z) (Real.logb Z I.absNorm) sigma delta reserve p0 k) by ring,
    Real.rpow_logb hz hZ.ne' (by
        unfold errorCommonRadius
        positivity)] at he
  apply (mul_le_mul_of_nonneg_right he
        (Real.rpow_nonneg hz.le (-2*max r 0/3))).trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith
