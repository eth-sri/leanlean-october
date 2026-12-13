module

public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalPrefactor
public import OAI.NumberTheory.DirichletL.Moments.FirstSourceConductorCaps
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstExceptionalPrefactor
open scoped Classical
open ActualEisensteinCubic CenteredMomentCanonicalFirst CenteredMomentCompleteCommon
open CenteredMomentFirstScale IdealMobiusDivisorSum

lemma commonPart_of_equal_support (C D:EisIdeal)(hC:C≠0)
    (hCD:primeSupport C=primeSupport D):commonPart C D=C := by
  have he:commonPart C D=commonPart C C:=by
    simp only [commonPart,commonSupport,←hCD]
  exact he.trans <| commonPart_self C hC

lemma nominal_equal_support (C D E:EisIdeal)(hC:C≠0)(hD:D≠0)
    (hCD:primeSupport C=primeSupport D)(K V:ℝ):
    firstNominalScale C D E K V=
      𝒩 E*⟮activeConductor C D⟯.absNorm*V^2/
        (K*𝒩 C*D.absNorm) := by
  rw [firstNominalScale,commonPart_of_equal_support C D hC hCD,
    commonPart_of_equal_support D C hD hCD.symm]

end OAI.SevenEighths.CenteredMomentFirstExceptionalPrefactor

namespace OAI.SevenEighths.CenteredMomentFirstMixedRoot
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentFirstMixedAllowance
open CenteredMomentFirstCanonicalAllowance CenteredMomentFirstNonexceptionalPrefactor
open CenteredMomentCanonicalFirst CenteredMomentRankinRadical CenteredMomentFirstPhysicalSource
open CenteredMomentFirstCanonicalFamily ActualEisensteinCubic ConcreteTraceCRT HeckeFamily
open CenteredMomentFirstScale CenteredMomentSupportedCorrelation

section
variable (C D:HeckeIdeal)

lemma active_span_swap :
    ⟮activeConductor D C⟯=⟮activeConductor C D⟯:=by
  rw [activeConductor_span_filter,activeConductor_span_filter,
    CenteredMomentCompleteCommon.commonSupport_comm D C]
  congr 1
  apply Finset.filter_congr
  intro P hP
  simp only [CenteredMomentActive.netExponent]
  omega

lemma allowance_pair (hC:Supported C)(hD:Supported D)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)(Z:ℝ)(hZ:1<Z):
    allowance C D Z+allowance D C Z≤
      Real.logb Z 𝒩 C+Real.logb Z 𝒩 D-
        2*Real.logb Z 𝒩 (commonRadical C D)-
        Real.logb Z 𝒩 ⟮activeConductor C D⟯:=by
  simpa only [allowance,active_span_swap C D] using (actual_allowance_sum C D hC hD hCD Z hZ)

end

lemma allowance_root (Z C D P R b:ℝ)(hZ:1<Z)(hC:0<C)(hD:0<D)(hP:0<P)(hR:0<R)
    (hb:b≤Real.logb Z C+Real.logb Z D-2*Real.logb Z P-Real.logb Z R):
    Real.sqrt R/Real.sqrt (C*D)*Z^(b/2)≤1/P:=by
  have hb':b≤(Real.log C+Real.log D-2*Real.log P-Real.log R)/Real.log Z:=by
    convert hb using 1 ; simp only [Real.logb] ; ring
  have hh :=
    le_div_iff₀ (Real.log_pos hZ) |>.mp hb'
  apply Real.log_le_log_iff (by positivity) (by positivity) |>.mp
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_sqrt,
    Real.log_rpow,Real.log_one]
  nlinarith

lemma paired_reference_root (qL qR V C D Z bL bR EL ER:ℝ)
    (hqL:0<qL)(hqR:0<qR)(hV:0<V)(hC:0<C)(hD:0<D)(hZ:0<Z)
    (_hEL:0≤EL)(_hER:0≤ER):
    Real.sqrt (qL*(V/C)^2*Z^bL*EL*(qR*(V/D)^2*Z^bR*ER))=
      V^2/(C*D)*Real.sqrt (qL*qR)*Z^((bL+bR)/2)*Real.sqrt (EL*ER):=by
  have hbase:Real.sqrt (qL*(V/C)^2*Z^bL*(qR*(V/D)^2*Z^bR))=
      V^2/(C*D)*Real.sqrt (qL*qR)*Z^((bL+bR)/2):=by
    apply Real.log_injOn_pos
    · simp only [Set.mem_Ioi];positivity
    · simp only [Set.mem_Ioi];positivity
    · simp (disch := positivity) only [Real.log_sqrt,Real.log_mul,Real.log_div,
        Real.log_pow,Real.log_rpow]
      ring
  rw [show qL*(V/C)^2*Z^bL*EL*(qR*(V/D)^2*Z^bR*ER)=
    qL*(V/C)^2*Z^bL*(qR*(V/D)^2*Z^bR)*(EL*ER) by ring,
    Real.sqrt_mul <| by positivity,hbase]

theorem actual_fixed_reference_pair (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (E:Finset <| CommonIndex C D)(η:Character)(ξ₁ ξ₂:RayFourExpansion.RayCharacter)
    (F:FixedPair η C D hC E ξ₁ ξ₂)
    (K A₀ B₀ a T M Z EL ER:ℝ)(hK:0<K)(hA:0<A₀)(hB:0<B₀)
    (ha:0<a)(hT:0<T)(hZ:1<Z)(hEL:0≤EL)(hER:0≤ER)
    (hl:a*T≤𝒩 C*Real.exp M*A₀)
    (hr:a*T≤𝒩 D*Real.exp M*B₀):
    ‖scalar C D hC E K A₀ B₀‖/T*
      Real.sqrt ((F.left.modulus.absNorm:ℝ)*(T/𝒩 C)^2*Z^allowance C D Z*EL*
        ((F.right.modulus.absNorm:ℝ)*(T/𝒩 D)^2*Z^allowance D C Z*ER))≤
      ‖inactiveWeight C D E‖*(Real.exp M/a)*fixedPresentationCost*K*(η.modulus.absNorm:ℝ)/
        (commonRadical C D).absNorm*Real.sqrt (EL*ER):=by
  have hF :=fixedPresentationCost_pos
  have hNC :=norm_pos C hC.1
  have hND :=norm_pos D hD.1
  have hNR :=active_norm_pos C D
  have hP :=norm_pos _ <| commonRadical_ne_zero C D
  have hqL :=norm_pos _ F.left.modulus_ne_bot
  have hqR :=norm_pos _ F.right.modulus_ne_bot
  have he :=
    norm_pos_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero _ <| subsetGenerator_supported C D hC E
  have hs:=scalar_conductor_algebra _ _ K T _ _ _ (Real.exp M/a) fixedPresentationCost
    (η.modulus.absNorm:ℝ) (F.left.modulus.absNorm:ℝ) (F.right.modulus.absNorm:ℝ)
    (norm_nonneg _) (norm_nonneg _) hK.le hT (mul_pos hNC hND)
    (sq_pos_of_pos he) (norm_pos_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero _ <| activeConductor_supported C D hC) (by positivity) fixedPresentationCost_pos.le (Nat.cast_nonneg _)
    hqL.le hqR.le (weighted_scalar_volume C D hC E K A₀ B₀ a T M hK hA hB ha hT hl hr)
    F.conductor_caps.1 F.conductor_caps.2
  have haR:=allowance_root Z 𝒩 C 𝒩 D
    𝒩 (commonRadical C D) 𝒩 ⟮activeConductor C D⟯
    (allowance C D Z+allowance D C Z) hZ hNC hND hP hNR
    <| allowance_pair C D hC hD hCD Z hZ
  rw [←eisEmbedding_norm_sq_eq_absNorm_span,Real.sqrt_sq <| norm_nonneg _] at haR
  rw [paired_reference_root _ _ T _ _ Z _ _ EL ER hqL hqR hT hNC hND
    (zero_lt_one.trans hZ) hEL hER]
  calc
    _=‖scalar C D hC E K A₀ B₀‖*T/(𝒩 C*D.absNorm)*
        Real.sqrt ((F.left.modulus.absNorm:ℝ)*F.right.modulus.absNorm)*
        (Z^((allowance C D Z+allowance D C Z)/2)*Real.sqrt (EL*ER)):=by
      field_simp
    _ ≤ ‖inactiveWeight C D E‖*(Real.exp M/a)*fixedPresentationCost*K*(η.modulus.absNorm:ℝ)*
        (‖eisEmbedding <| activeConductor C D‖/Real.sqrt (𝒩 C*D.absNorm)*
          Z^((allowance C D Z+allowance D C Z)/2))*Real.sqrt (EL*ER) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hs <| by positivity) <| by ring
    _≤‖inactiveWeight C D E‖*(Real.exp M/a)*fixedPresentationCost*K*(η.modulus.absNorm:ℝ)*
        (1/(commonRadical C D).absNorm)*Real.sqrt (EL*ER):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haR <| by positivity)
        <| Real.sqrt_nonneg _
    _=_:=by ring

open CenteredMomentFirstPhysicalSourceSupport CenteredMomentCommonRadialData
open CenteredMomentExceptionalAmplitudePair

theorem original_fixed_reference_pair {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:Input ι)(R seed:HeckeIdeal)(a₁ a₂:ℝ)(ha₁:0<a₁)(ha₂:0<a₂)
    (hs₁:∀x,s.W₁ x≠0→a₁≤x)(hs₂:∀x,s.W₂ x≠0→a₂≤x)
    (m A:HeckeO)(t:ℝ)(S:HeckeIdeals)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (E:Finset <| CommonIndex C D)(ξ₁ ξ₂:RayFourExpansion.RayCharacter)
    (F:FixedPair s.η C D hC E ξ₁ ξ₂)
    (rows:Finset HeckeO)(W:𝒮ℂ)(U:Fin 4→ℝ→ℂ)
    (K K₀ H₀ A₀ B₀ M Z EL ER:ℝ)(hK:0<K)(hA:0<A₀)(hB:0<B₀)(hZ:1<Z)
    (hEL:0≤EL)(hER:0≤ER)(hwin:∀i y,U i y≠0→|y|≤M)
    (hn:block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
      C D hC hD E rows W U K K₀ H₀ A₀ B₀≠0):
    let V:=volume s.toData;
    ‖scalar C D hC E K A₀ B₀‖/V*
      Real.sqrt ((F.left.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z*EL*
        ((F.right.modulus.absNorm:ℝ)*(V/𝒩 D)^2*Z^allowance D C Z*ER))≤
      ‖inactiveWeight C D E‖*(Real.exp M/((∏i,s.lo i)*a₁*a₂))*fixedPresentationCost*K*
        (s.η.modulus.absNorm:ℝ)/(commonRadical C D).absNorm*Real.sqrt (EL*ER):=by
  have ha:0<(∏i,s.lo i)*a₁*a₂:=
    mul_pos (mul_pos (Finset.prod_pos fun i _=>s.lo_pos i) ha₁) ha₂
  obtain ⟨hl,hr⟩:=block_reference_lower s.η m A t S
    (CenteredMomentOriginalCommonHarmonic.coefficient s R seed) C D hC hD E rows W U
    K K₀ H₀ A₀ B₀ ((∏i,s.lo i)*a₁*a₂) (volume s.toData) M hA hB
    (fun I hi=>original_column_lower s R seed I a₁ a₂ ha₁.le ha₂.le hs₁ hs₂ hi) hwin hn
  exact actual_fixed_reference_pair C D hC hD hCD E s.η ξ₁ ξ₂ F
    K A₀ B₀ _ _ M Z EL ER hK hA hB ha (volume_pos s.toData) hZ hEL hER hl hr

end OAI.SevenEighths.CenteredMomentFirstMixedRoot

namespace OAI.SevenEighths.CenteredMomentFirstMixedNormalizationActual
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentSecondHeightFamily CenteredMomentFirstPhysicalSource
open CenteredMomentFirstCanonicalFamily CenteredMomentFirstExceptionalPrefactor
open CenteredMomentFirstMixedNormalization CenteredMomentFirstMixedAllowance
open CenteredMomentDescentLedger CenteredMomentSectorLocalization CenteredMomentCanonicalFirst
open CenteredMomentFirstScale CenteredMomentAmplificationErrorEnergy
open CenteredMomentFirstAmplificationChoice

variable (η τ:Character) (C D:HeckeIdeal) (hC:Supported C)
include hC

theorem actual_reference_width
    (E:Finset <| CommonIndex C D)(K Z:ℝ)(_hK:0<K)(_hZ:1<Z)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯):
    Real.logb Z K+Real.logb Z (τ.modulus.absNorm:ℝ)-
      Real.logb Z 𝒩 ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯-
      Real.logb Z 𝒩 ⟮activeConductor C D⟯=
      Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)+Real.logb Z fixedPresentationCost:=by
  have hE:=norm_pos _ (subsetGenerator_supported C D hC E).1
  have hR:=active_norm_pos C D
  have hq:=norm_pos _ η.modulus_ne_bot
  have hfixed:=fixedPresentationCost_pos
  rw [fixed_presentation_norm η τ C D E hmod]
  simp only [eisEmbedding_norm_sq_eq_absNorm_span]
  simp (disch := positivity) only [Real.logb_mul]
  ring

variable (hD:Supported D) (hCD:primeSupport C=primeSupport D) (E:Finset <| CommonIndex C D)
include hD hCD

theorem actual_exceptional_reference (K V Z j g w wo ell:ℝ)
    (hK:0<K)(hV:0<V)(hZ:1<Z)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯):
    let c:=Real.logb Z 𝒩 C;
    let d:=Real.logb Z 𝒩 D;
    let q:=Real.logb Z (τ.modulus.absNorm:ℝ);
    let K0:=Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V;
    let M:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)+Real.logb Z fixedPresentationCost;
    V/𝒩 C*Z^(-wo)*(V/𝒩 C/Z^w)^((1:ℝ)/3)*
      (Z^(j+g))^((5:ℝ)/6)*Z^(-ell)/
      ((τ.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z)=
      Z^(Real.logb Z V-5*M/6-firstSaving c (d+K0-j) w q wo (allowance C D Z) g ell):=by
  have hh:=exceptional_reference_identity Z V 𝒩 C 𝒩 D
    𝒩 ⟮primeSubsetGenerator (fun P =>P.val) E⟯
    𝒩 ⟮activeConductor C D⟯ K (τ.modulus.absNorm:ℝ)
    w wo (allowance C D Z) j g ell hZ hV (norm_pos C hC.1) (norm_pos D hD.1)
    (norm_pos _ (subsetGenerator_supported C D hC E).1) (active_norm_pos C D) hK
    <| norm_pos _ τ.modulus_ne_bot
  dsimp only at hh ⊢
  rw [actual_reference_width η τ C D hC E K Z hK hZ hmod] at hh
  rw [nominal_equal_support C D _ hC.1 hD.1 hCD K V]
  exact hh

theorem actual_error_reference_le (K V Z j g:ℝ)(hK:0<K)(hV:0<V)(hZ:1<Z)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
    (p:HeckeO)(hp:p≠0)(k:ℕ)(hk:k=1 ∨ k=6 ∨ k=7):
    let c:=Real.logb Z 𝒩 C;
    let d:=Real.logb Z 𝒩 D;
    let q:=Real.logb Z (τ.modulus.absNorm:ℝ);
    let K0:=Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V;
    let M:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)+Real.logb Z fixedPresentationCost;
    V/𝒩 C*localErrorCost p (k-1)*
      (V/𝒩 C/normValue p^k)^((1:ℝ)/3)*(Z^(j+g))^((5:ℝ)/6)/
      ((τ.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z)≤
      Z^(Real.logb Z V-5*M/6-firstSaving c (d+K0-j) (errorRemoval p Z k) q
        (errorMoving p Z k) (allowance C D Z) g 0):=by
  have hCpos:=norm_pos C hC.1
  have hqpos:=norm_pos _ τ.modulus_ne_bot
  have hnpos:=normValue_pos p hp
  have hh:=actual_exceptional_reference η τ C D hC hD hCD E K V Z j g
    (errorRemoval p Z k) (errorMoving p Z k) 0 hK hV hZ hmod
  dsimp only at hh ⊢
  rw [errorRemoval_power p hp Z hZ k,neg_zero,Real.rpow_zero,mul_one] at hh
  rw [←hh]
  apply div_le_div_of_nonneg_right _ <| by positivity
  apply mul_le_mul_of_nonneg_right _ <| by positivity
  apply mul_le_mul_of_nonneg_right _ <| by positivity
  exact mul_le_mul_of_nonneg_left (actual_error_weight p hp Z hZ k hk) <| by positivity

end OAI.SevenEighths.CenteredMomentFirstMixedNormalizationActual
