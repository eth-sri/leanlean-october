module

public import OAI.NumberTheory.DirichletL.Moments.FirstSecondInputGates
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalizationActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstMixedExceptionalCap
open scoped Classical
open HeckeFamily CompletedGauss CenteredMomentFirstMixedAllowance CenteredMomentFirstPhysicalSource
open CenteredMomentFirstExceptionalPrefactor CenteredMomentSecondHeightFamily
variable {ι:Type*}[Fintype ι]

lemma fixed_presentation_log_nonneg (Z:ℝ)(hZ:1<Z):0≤Real.logb Z fixedPresentationCost:=by
  have h₁:(1:ℝ)≤𝒩 ⟮fixedBadMask⟯:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr fixedBadMask_ne_zero
  have h₂:(1:ℝ)≤𝒩 ⟮(72:HeckeO)⟯:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num
  apply Real.logb_nonneg hZ
  unfold fixedPresentationCost
  nlinarith

lemma extracted_allowance_eq (C D:HeckeIdeal)(hC:C≠0)(hD:D≠0)
    (hCD:primeSupport C=primeSupport D)(Z:ℝ):extractedAllowance C D Z=allowance C D Z:=by
  simp only [extractedAllowance,allowance,commonPart_of_equal_support C D hC hCD,
    commonPart_of_equal_support D C hD hCD.symm]

end OAI.SevenEighths.CenteredMomentFirstMixedExceptionalCap

namespace OAI.SevenEighths.CenteredMomentFirstMixedDiagonal
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentFirstPhysicalSource CenteredMomentFirstCanonicalFamily CenteredMomentFirstScale
open CenteredMomentFirstMixedAllowance CenteredMomentFirstMixedExceptionalCap
open CenteredMomentFirstMixedNormalization CenteredMomentFirstMixedNormalizationActual
open CenteredMomentFirstExceptionalPrefactor CenteredMomentSectorLocalization
open CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius
open CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily
open CenteredMomentAmplificationErrorEnergy

variable (η τ:Character) (C D:HeckeIdeal) (hC:Supported C) (hD:Supported D)
  (hCD:primeSupport C=primeSupport D) (E:Finset <| CommonIndex C D)
include hC hD hCD

theorem actual_common_diagonal
    (K V Z w wo branch sigma delta reserve eps:ℝ)(hK:0<K)(hV:0<V)(hZ:1<Z)
    (hw:0≤w)(hwo:0≤wo)(heps:0≤eps)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯):
    let c:=Real.logb Z 𝒩 C;
    let d:=Real.logb Z 𝒩 D;
    let K0:=nominalLog C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z;
    V/𝒩 C*Z^(-wo)*
      Z^(K0+max (d-c-2*w+wo) 0+branch*sigma+delta+reserve)*
      (V/𝒩 C/Z^w)^eps/
      ((τ.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z)≤
      Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
        branch*sigma+delta+reserve+eps*Real.logb Z V):=by
  have hz :=zero_lt_one.trans hZ
  have hnc:=norm_pos C hC.1
  have hnd:=norm_pos D hD.1
  have hne:=norm_pos _ (subsetGenerator_supported C D hC E).1
  have hnr:=active_norm_pos C D
  have hnq:=norm_pos _ τ.modulus_ne_bot
  have hc:0≤Real.logb Z 𝒩 C:=Real.logb_nonneg hZ <| by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hd:0≤Real.logb Z 𝒩 D:=Real.logb_nonneg hZ <| by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1
  have hallow:=allowance_nonneg C D Z
  have hfix:=fixed_presentation_log_nonneg Z hZ
  have hm:max (Real.logb Z 𝒩 D-Real.logb Z 𝒩 C-2*w+wo) 0≤
      Real.logb Z 𝒩 D+wo:=max_le (by linarith) <| by linarith
  have he :=mul_nonneg heps <| add_nonneg hc hw
  have hq:=actual_reference_width η τ C D hC E K Z hK hZ hmod
  have hnom:nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z=
      Real.logb Z 𝒩 ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯+
      Real.logb Z 𝒩 ⟮activeConductor C D⟯+2*Real.logb Z V-
      Real.logb Z K-Real.logb Z 𝒩 C-Real.logb Z 𝒩 D:=by
    rw [nominalLog,nominal_equal_support C D _ hC.1 hD.1 hCD K V]
    simp (disch := positivity) only [Real.logb_div,Real.logb_mul,Real.logb_pow]
    ring
  dsimp only
  apply Real.logb_le_iff_le_rpow hZ (by positivity) |>.mp
  simp (disch := positivity) only [Real.logb_div,Real.logb_mul,Real.logb_rpow hz hZ.ne',Real.logb_rpow_eq_mul_logb_of_pos,Real.logb_pow]
  rw [hnom]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hq,hm,he,hfix,hallow]

variable (K V Z sigma delta reserve eps:ℝ) (hK:0<K) (hV:0<V) (hZ:1<Z) (heps:0≤eps)
  (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
include hK hV hZ heps hmod

theorem actual_main_diagonal :
    V/𝒩 C*mainCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve*(V/𝒩 C)^eps/
      ((τ.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z)≤
      Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
        2*sigma+delta+reserve+eps*Real.logb Z V):=by
  simpa only [mainCommonRadius,zero_mul,mul_zero,sub_zero,add_zero,neg_zero,
    Real.rpow_zero,mul_one,div_one] using
    actual_common_diagonal η τ C D hC hD hCD E K V Z 0 0 2 sigma delta reserve eps
      hK hV hZ (le_refl _) (le_refl _) heps hmod

theorem actual_error_diagonal (p:HeckeO)(hp:p≠0)(k:ℕ)(hk:k=1 ∨ k=6 ∨ k=7):
    V/𝒩 C*localErrorCost p (k-1)*errorCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve p k*(V/𝒩 C/normValue p^k)^eps/
      ((τ.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z)≤
      Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
        sigma+delta+reserve+eps*Real.logb Z V):=by
  have hpv:=normValue_pos p hp
  have hcpos:=norm_pos C hC.1
  have hqpos:=norm_pos _ τ.modulus_ne_bot
  have hl :=Real.logb_nonneg hZ <| normValue_ge_one p hp
  have hw:0≤errorRemoval p Z k:=by unfold errorRemoval;positivity
  have hh:=actual_common_diagonal η τ C D hC hD hCD E K V Z
    (errorRemoval p Z k) (errorMoving p Z k) 1 sigma delta reserve eps hK hV hZ hw (by unfold errorMoving;split_ifs <;> positivity) heps hmod
  dsimp only at hh
  rw [one_mul,errorRemoval_power p hp Z hZ k] at hh
  apply le_trans ?_ hh
  unfold errorCommonRadius
  gcongr
  exact actual_error_weight p hp Z hZ k hk

end OAI.SevenEighths.CenteredMomentFirstMixedDiagonal

namespace OAI.SevenEighths.CenteredMomentFirstMixedExceptionalLow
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
  (K X Z j sigma delta reserve r : ℝ) (hZ : 1<Z)
  (hmod : τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) A*activeConductor I J⟯)
include hI hJ hIJ hE j hZ hmod

theorem actual_main_exceptional_reference (hK:0<K)(hX:0<X) :
    X/𝒩 I*(X/𝒩 I)^((1:ℝ)/3)*mainCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve^((5:ℝ)/6)*Z^(-sigma/3)/((τ.modulus.absNorm:ℝ)*(X/𝒩 I)^2*Z^allowance I J Z)*Z^(-2*max r 0/3)≤
      Z^(Real.logb Z X-5*(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))/6+4*sigma/3+5*(delta+reserve)/6):=by
  have hz :=zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hr : 0 ≤ max r 0 := le_max_right _ _
  have hi : 0 ≤ Real.logb Z 𝒩 I := by
    apply Real.logb_nonneg hZ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1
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
    (Real.rpow_nonneg hz.le <| -2*max r 0/3) |>.trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith

theorem actual_error_exceptional_reference
    (M : HeckeIdeal) [NeZero M] (H : Subgroup (HeckeO ⧸ M)ˣ)
    (Sbad : HeckeIdeals) (hbad : fixedBadPrimes⊆Sbad)
    (p0 : HeckeO) (hp0 : p0∈CenteredMomentPrimeElements.elementPool
      (CenteredMomentPrimePool.primePool M H Sbad (1/2) 1 <| Z^(sigma/3)))
    (k : ℕ) (hk : k=1 ∨ k=6 ∨ k=7)
    (hK:0<K)(hX:0<X) :
    X/𝒩 I*localErrorCost p0 (k-1)*(X/𝒩 I/normValue p0^k)^((1:ℝ)/3)*errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k^((5:ℝ)/6)/((τ.modulus.absNorm:ℝ)*(X/𝒩 I)^2*Z^allowance I J Z)*Z^(-2*max r 0/3)≤
      Z^(Real.logb Z X-5*(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))/6+3*sigma/2+5*(delta+reserve)/6):=by
  have hz :=zero_lt_one.trans hZ
  have hf:=fixed_presentation_log_nonneg Z hZ
  have hr : 0 ≤ max r 0 := le_max_right _ _
  have hi : 0 ≤ Real.logb Z 𝒩 I := by
    apply Real.logb_nonneg hZ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1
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
  have hw : 0 ≤ errorRemoval p0 Z k := by unfold errorRemoval; positivity
  have he:=actual_error_reference_le η τ I J hI hJ hIJ A K X Z j
    (Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k)-j) hK hX hZ hmod p0 hp.1.ne_zero k hk
  rw [←hE] at he
  rw [show j+(Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k)-j)=Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 J) (nominalLog I J E K X Z) (Real.logb Z 𝒩 I) sigma delta reserve p0 k) by ring,
    Real.rpow_logb hz hZ.ne' <| by unfold errorCommonRadius;positivity] at he
  apply mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg hz.le <| -2*max r 0/3) |>.trans
  rw [←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  simp only [nominalLog] at hs ⊢
  linarith

end OAI.SevenEighths.CenteredMomentFirstMixedExceptionalLow
