module

public import OAI.NumberTheory.DirichletL.Eisenstein.FixedConductor

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal UniqueFactorizationMonoid
open scoped ContDiff

namespace CanonicalRowCompletion

section
open CompletedGauss CanonicalQuadraticSieve

lemma prime_dvd_iff_factor_count_pos (P A:EisIdeal) (hP:Prime P) (hA:A≠0) :
    P∣A ↔ 0<(normalizedFactors A).count P := by
  simp only [Multiset.count_pos,UniqueFactorizationMonoid.mem_normalizedFactors_iff hA,hP,true_and]

variable (I F:EisIdeal) (hI:I≠0) (hF:F≠0) (m f z:Eis) (hm0:m≠0) (hf:⟮f⟯=F)
  (hz:⟮z⟯=I) (um:Eisˣ) (am bm:ℕ) (g:Eis) (hg:Supported ⟮g⟯)
  (hm:m=um.val*lambda^am*(2:Eis)^bm*g) (u:Eisˣ) (a b:ℕ) (r:Eis) (hr:Supported ⟮r⟯)
  (hx:f^4*z=u.val*lambda^a*(2:Eis)^b*r)
include hI hF hm0 hf hz hg hm hr hx

theorem goodMaskMovingIdeal_dvd_iff
    (P:EisIdeal) [P.IsMaximal] (hgood:lambda∉P) (hodd:ringChar (Eis⧸P)≠2) :
    P∣goodMaskMovingIdeal g r ↔ P∣I*(⟮m⟯*F) := by
  have hP :=Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  have hmI :=Ideal.span_singleton_eq_bot.not.mpr hm0
  rw [prime_dvd_iff_factor_count_pos P _ hP (goodMaskMovingIdeal_supported g r hg hr).1,
    prime_dvd_iff_factor_count_pos P _ hP <| mul_ne_zero hI <| mul_ne_zero hmI hF,
    goodMaskMovingIdeal_count I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx P hgood hodd,
    normalizedFactors_mul hI <| mul_ne_zero hmI hF,normalizedFactors_mul hmI hF]
  simp only [Multiset.count_add]
  omega

theorem goodMaskMovingIdeal_primeSupport :
    IdealMobiusDivisorSum.primeSupport (goodMaskMovingIdeal g r)=
      (IdealMobiusDivisorSum.primeSupport <| I*(⟮m⟯*F)).filter
        (fun P=>lambda∉P ∧ ringChar (Eis⧸P)≠2) := by
  have hs:=goodMaskMovingIdeal_supported g r hg hr
  have hprod:=mul_ne_zero hI <| mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF
  ext P
  simp only [IdealMobiusDivisorSum.primeSupport,Finset.mem_filter,Multiset.mem_toFinset]
  constructor
  · intro hP
    obtain ⟨hmax,hgood,hodd⟩:=supported_factors_good _ hs P hP
    let :=hmax
    have hp :=prime_of_normalized_factor P hP
    exact ⟨UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod |>.mpr ⟨hp,
      goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
        u a b r hr hx P hgood hodd |>.mp (UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1 |>.mp hP).2⟩,hgood,hodd⟩
  · rintro ⟨hP,hgood,hodd⟩
    have hp :=prime_of_normalized_factor P hP
    let :=Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
    exact UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1 |>.mpr ⟨hp,
      goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
        u a b r hr hx P hgood hodd |>.mpr (UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod |>.mp hP).2⟩

end

end CanonicalRowCompletion

namespace CubicEisenstein

section
open scoped MatrixGroups
open CubicKubota CompletedGauss CompletedDyadic

namespace FixedCuspShape
variable {H:SL(2,Eis)} (s:FixedCuspShape H)

lemma amplitude_source_nonzero (p:ThetaFullIndex)
    (hp:s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val≠0) :
    (sourceCuspCoefficients s.index).value (thetaFullFrequency p)≠0 := by
  intro hz
  apply hp
  simp only [amplitude,fixedConjugateCuspArray,fixedCuspArray,show (sourceCuspCoefficients s.index).value
      (fixedCuspArrayIndex p.1 p.2.1 p.2.2.1.val p.2.2.2.val)=0 by
    simpa only [thetaFullFrequency_eq_fixedCuspArrayIndex] using hz,zero_div,ite_self,
    star_zero,zero_mul]

lemma amplitude_integral_phase (p:ThetaFullIndex) (c d:Eis) (hc:c≠0) :
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val *
      ShortDraftTrace.breveE (cuspFrequency (thetaFullFrequency p)*eisEmbedding (s.upper 0 0)^2*
        (eisEmbedding d/eisEmbedding c)/(sourceCuspScale s.index:ℂ)) =
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val *
      ShortDraftTrace.breveE (-(eisEmbedding d*
        (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency p)/eisLam^4))/
          eisEmbedding c) := by
  by_cases hp:s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val=0
  · rw [hp,zero_mul,zero_mul]
  · rw [sourceCuspPhaseNumerator_phase s.index (s.upper 0 0) (thetaFullFrequency p) c d hc
      <| s.amplitude_source_nonzero p hp]

lemma datum_integral_phase (g:levelTwo) (c:Eis) (hc:c≠0)
    (hg:((g:SL(2,Eis))*H) 1 0=c) (p:ThetaFullIndex) :
    fixedConjugateCuspArray s.index p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
      sourceFrequencyAngle (thetaFullFrequency p)*
      ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*
        ((s.datum g <| by rwa [hg]).dualPoint/(sourceCuspScale s.index:ℂ))) =
    s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
      ShortDraftTrace.breveE (-(eisEmbedding (((g:SL(2,Eis))*H) 1 1)*
        (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency p)/eisLam^4))/
          eisEmbedding c) := by
  have hphase:=s.datum_additive_phase g (by rwa [hg])
    (cuspFrequency <| thetaFullFrequency p) (sourceCuspScale s.index:ℂ)
  simp only [hg] at hphase
  exact Eq.trans (by
      rw [show -cuspFrequency (thetaFullFrequency p)*
          ((s.datum g <| by rwa [hg]).dualPoint/(sourceCuspScale s.index:ℂ))=
        -cuspFrequency (thetaFullFrequency p)*(s.datum g <| by rwa [hg]).dualPoint/
          (sourceCuspScale s.index:ℂ) by ring,hphase]
      unfold amplitude
      rw [←thetaFullFrequency_eq_fixedCuspArrayIndex]
      ring)
    <| s.amplitude_integral_phase p c _ hc

def stratumShapeFactor (c:Eis) : ℂ :=
  -star (levelTwoComplexCharacter s.gamma)*eisEmbedding (s.upper 0 0)^2*
    (𝒩 ⟮c⟯:ℂ)/eisEmbedding c^2

lemma datum_common_row_factor (g:levelTwo) (c:Eis) (hc:c≠0)
    (hg:((g:SL(2,Eis))*H) 1 0=c) :
    (s.datum g <| by rwa [hg]).multiplier*(𝒩 ⟮c⟯:ℂ)=
      s.stratumShapeFactor c*star (levelTwoComplexCharacter g) := by
  have hm:=s.smoothed_row_factor g <| by rwa [hg]
  simp only [s.datum_heightScale,hg,ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span] at hm
  rw [hm]
  unfold stratumShapeFactor
  ring

end FixedCuspShape

end
open scoped MatrixGroups
open CubicKubota CompletedGauss CompletedDyadic

namespace FixedCuspShape
variable {H:SL(2,Eis)} (s:FixedCuspShape H)

theorem sum_smoothedKernel_integral_phase {ι:Type*} [Fintype ι]
    (g:ι→levelTwo) (c:Eis) (hc:c≠0) (hC:∀v,((g v:SL(2,Eis))*H) 1 0=c)
    (w:ι→ℂ) (W:ℝ→ℂ) (a b:ℝ) (ha:0<a) (hsupp:Function.support W⊆Set.Icc a b)
    (hW:ContDiff ℝ ∞ W) (X:ℝ) (hX:0<X) :
    (∑v,w v*(s.datum (g v) <| by rw [hC v];exact hc).smoothedKernel W X)=
      fixedRadialCoefficientScalar*s.stratumShapeFactor c*
      ∑'p:ThetaFullIndex,
        s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val /
          ((ramifiedScale 1 completedRamifiedStep p.2.1*
            Real.sqrt 𝒩 p.2.2.1.val*𝒩 p.2.2.2.val:ℝ):ℂ)*
        CubicReflectionKernel.paperKernel (Vstar W)
          (X/(27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2)*
            ramifiedScale 1 completedRamifiedStep p.2.1^3*
            𝒩 p.2.2.1.val*𝒩 p.2.2.2.val^3)*
        (∑v,w v*star (levelTwoComplexCharacter <| g v)*
          ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,Eis))*H) 1 1)*
            (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency p)/eisLam^4))/
              eisEmbedding c)) := by
  let d :=fun v=>s.datum (g v) <| by rw [hC v];exact hc
  have he:=sum_smoothedKernel_common_cusp d w s.index 𝒩 ⟮c⟯
    (fun _=>rfl) (by
      intro v
      dsimp only [d]
      rw [s.datum_heightScale,hC v,ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]) W a b ha hsupp hW X hX
  rw [he]
  conv_rhs => rw [mul_assoc]
  apply congrArg (fixedRadialCoefficientScalar*·)
  rw [←tsum_mul_left]
  apply tsum_congr
  intro p
  rw [sourceCusp_full_index_kernel_argument p s.index 𝒩 ⟮c⟯ X]
  let A :=fixedConjugateCuspArray s.index p.1 p.2.1 p.2.2.1.val p.2.2.2.val*
    sourceFrequencyAngle (thetaFullFrequency p)
  let B :=s.amplitude p.1 p.2.1 p.2.2.1.val p.2.2.2.val
  let lengthScale :=fun v=>w v*((d v).multiplier*(𝒩 ⟮c⟯:ℂ))*
    ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*((d v).dualPoint/(sourceCuspScale s.index:ℂ)))
  let R :=fun v=>w v*star (levelTwoComplexCharacter <| g v)*
    ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,Eis))*H) 1 1)*
      (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency p)/eisLam^4))/eisEmbedding c)
  have hs:A*(∑v,lengthScale v)=s.stratumShapeFactor c*B*(∑v,R v):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    dsimp only [lengthScale,R]
    calc
      _=w v*((d v).multiplier*(𝒩 ⟮c⟯:ℂ)*
          (A*ShortDraftTrace.breveE (-cuspFrequency (thetaFullFrequency p)*
            ((d v).dualPoint/(sourceCuspScale s.index:ℂ))))):=by ring
      _=w v*(s.stratumShapeFactor c*star (levelTwoComplexCharacter <| g v)*
          (B*ShortDraftTrace.breveE (-(eisEmbedding (((g v:SL(2,Eis))*H) 1 1)*
            (eisEmbedding (sourceCuspPhaseNumerator s.index (s.upper 0 0) <| thetaFullFrequency p)/eisLam^4))/eisEmbedding c))):=by
        rw [s.datum_common_row_factor (g v) c hc <| hC v,s.datum_integral_phase (g v) c hc (hC v) p]
    ring
  grind

end FixedCuspShape

end CubicEisenstein

namespace CompletedGauss

section
open CubicEisenstein CanonicalQuadraticSieve CompletedDyadic

variable (cusp:Fin 3) (u:Eisˣ) (phaseArray:ℕ→EisIdeal→EisIdeal→ℂ)
  (hphase:∀m n b,‖phaseArray m n b‖≤1) (m:ℕ) (n b:EisIdeal)

def fixedCuspArrayWithPhase : ℂ :=
  phaseArray m n b*fixedConjugateCuspArray cusp u m n b

include hphase in
lemma fixedCuspArrayWithPhase_norm_le_one : ‖fixedCuspArrayWithPhase cusp u phaseArray m n b‖≤1 := by
  rw [fixedCuspArrayWithPhase,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (hphase m n b) |>.trans <| fixedConjugateCuspArray_norm_le_one cusp u m n b

end

end CompletedGauss

end OAI
