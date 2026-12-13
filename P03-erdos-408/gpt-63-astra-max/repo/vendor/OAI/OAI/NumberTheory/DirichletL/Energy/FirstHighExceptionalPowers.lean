module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedExceptionalLow

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstHighExceptionalPowers
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentFirstMixedAllowance CenteredMomentFirstMixedNormalizationActual
open CenteredMomentFirstExceptionalPrefactor CenteredMomentFirstAmplificationChoice
open CenteredMomentAmplifiedRetainedRadius CenteredMomentSectorLocalization
open CenteredMomentCanonicalFirst CenteredMomentPrimeElements CenteredMomentSecondHeightFamily
open CenteredMomentAmplificationErrorEnergy CenteredMomentFirstMixedExceptionalCap
open CenteredMomentFirstMixedCommonRadius

variable (η τ : Character) (I J E : HeckeIdeal) (hI : Supported I) (hJ : Supported J)
  (hIJ:primeSupport I=primeSupport J) (A : Finset <| CommonIndex I J)
  (hE:E=⟮primeSubsetGenerator (fun P:CommonIndex I J=>P.val) A⟯)
  (K X Z j sigma delta reserve Mdecl : ℝ) (hZ : 1<Z)
  (hmod : τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) A*activeConductor I J⟯)
include hI hJ hIJ hE j hZ hmod

theorem actual_main_exceptional_uniform_cap (hK:0<K)(hX:0<X)
    (hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mdecl) :
    X/𝒩 I*(X/𝒩 I)^((1:ℝ)/3)*mainCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve^((5:ℝ)/6)*Z^(-sigma/3)/((τ.modulus.absNorm:ℝ)*(X/𝒩 I)^2*Z^allowance I J Z)*Z^(-2*max (Mdecl/4-Real.logb Z 𝒩 I) 0/3)≤
      Z^(Real.logb Z X-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+4*sigma/3+5*(delta+reserve)/6):=by
  have hz :=zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hrLower:=le_max_left (Mdecl/4-Real.logb Z 𝒩 I) (0:ℝ)
  have hc:=commonPart_of_equal_support I J hI.1 hIJ
  have hd:=commonPart_of_equal_support J I hJ.1 hIJ.symm
  have hs:=actual_main_column_saving η τ fixedBadMask I J E hI hJ A
    K X Z j sigma delta reserve hZ hmod
  dsimp only at hs
  simp only [hc,hd,extracted_allowance_eq I J hI.1 hJ.1 hIJ Z] at hs
  have he:=actual_exceptional_reference η τ I J hI hJ hIJ A K X Z j
    (Real.logb Z (mainCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve)-j) 0 0 (sigma/3) hK hX hZ hmod |>.le
  rw [←hE] at he
  rw [show j+(Real.logb Z (mainCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve)-j)=Real.logb Z (mainCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve) by ring,
    Real.rpow_logb hz hZ.ne' <| by unfold mainCommonRadius;positivity] at he
  simp only [neg_zero,Real.rpow_zero,mul_one,div_one] at he
  rw [show -sigma/3=-(sigma/3) by ring]
  apply mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg hz.le <| -2*max (Mdecl/4-Real.logb Z 𝒩 I) 0/3) |>.trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith

theorem actual_error_exceptional_uniform_cap
    (M : HeckeIdeal) [NeZero M] (H : Subgroup (HeckeO ⧸ M)ˣ)
    (Sbad : HeckeIdeals) (hbad : fixedBadPrimes⊆Sbad)
    (p0 : HeckeO) (hp0 : p0∈CenteredMomentPrimeElements.elementPool
      (CenteredMomentPrimePool.primePool M H Sbad (1/2) 1 <| Z^(sigma/3)))
    (k : ℕ) (hk : k=1 ∨ k=6 ∨ k=7)
    (hK:0<K)(hX:0<X)
    (hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mdecl) :
    X/𝒩 I*localErrorCost p0 (k-1)*(X/𝒩 I/normValue p0^k)^((1:ℝ)/3)*errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k^((5:ℝ)/6)/((τ.modulus.absNorm:ℝ)*(X/𝒩 I)^2*Z^allowance I J Z)*Z^(-2*max (Mdecl/4-Real.logb Z 𝒩 I-errorRemoval p0 Z k) 0/3)≤
      Z^(Real.logb Z X-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+3*sigma/2+5*(delta+reserve)/6):=by
  have hz :=zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hrLower:=le_max_left (Mdecl/4-Real.logb Z 𝒩 I-errorRemoval p0 Z k) (0:ℝ)
  have hc:=commonPart_of_equal_support I J hI.1 hIJ
  have hd:=commonPart_of_equal_support J I hJ.1 hIJ.symm
  have hs:=actual_error_column_saving η τ fixedBadMask I J E hI hJ A
    K X Z j sigma delta reserve hZ hmod M H Sbad hbad p0 hp0 k hk
  dsimp only at hs
  simp only [hc,hd,extracted_allowance_eq I J hI.1 hJ.1 hIJ Z] at hs
  have hp:=elementPool_data _
    (fun Q hQ=>primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ |>.1)
    (fun Q hQ=>primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ |>.2) p0 hp0
  have hl :=
    Real.logb_nonneg hZ <| normValue_ge_one p0 hp.1.ne_zero
  have he:=actual_error_reference_le η τ I J hI hJ hIJ A K X Z j
    (Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k)-j) hK hX hZ hmod p0 hp.1.ne_zero k hk
  rw [←hE] at he
  rw [show j+(Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k)-j)=Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k) by ring,
    Real.rpow_logb hz hZ.ne' <| by unfold errorCommonRadius;positivity] at he
  apply mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg hz.le <| -2*max (Mdecl/4-Real.logb Z 𝒩 I-errorRemoval p0 Z k) 0/3) |>.trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith

end OAI.SevenEighths.CenteredMomentEnergyFirstHighExceptionalPowers
