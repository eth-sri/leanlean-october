module

public import OAI.NumberTheory.DirichletL.Detector.GramWindowMobius
public import OAI.NumberTheory.DirichletL.Detector.GramPhysicalScale

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion ConcreteTraceCRT CenteredMomentMobiusRegroup UniqueFactorizationMonoid CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

section
variable (C : SupportedIdeal) (Y : ℝ)

def commonResidualScale  := Y/Ideal.absNorm C.val

lemma commonResidualScale_pos (hY : 0<Y) : 0<commonResidualScale C Y :=
  div_pos hY (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr C.property.1))

end

lemma common_column_ratio (C I) (Y) :
    Ideal.absNorm (supportedIdealProduct C I).val /Y= Ideal.absNorm I.val /commonResidualScale C Y := by
  rw [supported_dilation_norm,Nat.cast_mul,commonResidualScale,div_div_eq_mul_div]
  ring

theorem original_common_window_source (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ) (C) (k : O)
    (u) (a b) (r : O) (hr : Supported (Ideal.span {r}))
    (hpr : λ₀^2∣r-1) (hk : k=u.val*λ₀^a*(2:O)^b*r)
    (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c)
    (hc : ∀i,1≤c i) (hcop : Pairwise (Function.onFun IsCoprime P)) (he : C.val=∏i,P i^c i)
    [Fintype (O⧸∏i,P i^c i)] [∀i,Fintype (O⧸P i^c i)]
    (W) (hW : HasCompactSupport W) (Y Q) (hY : 0<Y) (hQ : 0<Q)
    (U : SchwartzMap ℝ ℂ) (v) :
    let N:=commonResidualScale C Y
    let hN:=commonResidualScale_pos C Y hY
    let F:=lowGaussColumns W hW N hN
    (∑I∈F,∑J∈F,if IsCoprime I.val J.val then
      lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C I).val:ℝ)/Y) *
      star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C J).val:ℝ)/Y))*
      actualCorrelation (primaryGenerator (supportedIdealProduct C I).val)
        (primaryGenerator (supportedIdealProduct C J).val)
        ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C I).property)
        ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C J).property)
        (primaryGenerator C.val*k)*
      paperRadialFourier U (Q*‖eisEmbedding (primaryGenerator C.val*k)‖^2/
        ‖eisEmbedding (primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val)‖^2)
      else 0)=
      ∑D∈divisorPool F Subtype.val,(moebius D:ℂ)*∑'n : O,∑'m : O,
        jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c (primaryGenerator D*n) (primaryGenerator D*m)*
          shellProfile W v U (frequencyScale C k Y Q) (‖eisEmbedding n‖^2/(N/Ideal.absNorm D))
            (‖eisEmbedding m‖^2/(N/Ideal.absNorm D)) := by
  dsimp only
  have hpc : λ₀^2∣primaryGenerator C.val-1 :=
    (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property)).2
  rw [← show (∑I∈lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY),∑J∈lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY), if IsCoprime I.val J.val then jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c (primaryGenerator I.val) (primaryGenerator J.val)* shellProfile W v U (frequencyScale C k Y Q) ((Ideal.absNorm I.val:ℝ)/ commonResidualScale C Y) ((Ideal.absNorm J.val:ℝ)/ commonResidualScale C Y) else 0)= ∑D∈divisorPool (lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)) Subtype.val,(moebius D:ℂ)* ∑'n : O,∑'m : O, jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c (primaryGenerator D*n) (primaryGenerator D*m)* shellProfile W v U (frequencyScale C k Y Q) (‖eisEmbedding n‖^2/(commonResidualScale C Y /Ideal.absNorm D)) (‖eisEmbedding m‖^2/(commonResidualScale C Y /Ideal.absNorm D)) by
      let F := lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)
      let f := fun I J : SupportedIdeal=>jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c
        (primaryGenerator I.val) (primaryGenerator J.val)*
          shellProfile W v U (frequencyScale C k Y Q) ((Ideal.absNorm I.val:ℝ)/ commonResidualScale C Y) ((Ideal.absNorm J.val:ℝ)/ commonResidualScale C Y)
      change (∑I∈F,∑J∈F,if IsCoprime I.val J.val then f I J else 0)=_
      rw [show (∑I∈F,∑J∈F,if IsCoprime I.val J.val then f I J else 0)= ∑D∈divisorPool F Subtype.val,(moebius D:ℂ)* ∑'I : SupportedIdeal,∑'J : SupportedIdeal, f (supportedIdealProduct (poolDivisor F D) I) (supportedIdealProduct (poolDivisor F D) J) by
          have hf : ∀I J,I∉F ∨ J∉F→f I J=0 := (by
                intro I J h
                grind [shell_window_support])
          rw [finite_pair_mobius F F Subtype.val Subtype.val (fun J _=>J.property.1) f]
          apply Finset.sum_congr rfl
          intro D hD
          congr 1
          have hd := poolDivisor_val F D hD
          rw [finite_pair_eq_tsum F F (fun I J=>if D∣I.val ∧ D∣J.val then f I J else 0) (by
            grind)]
          convert supported_divisor_pair_tsum (poolDivisor F D) f using 1
          rw [hd]]
      apply Finset.sum_congr rfl
      intro D hD
      congr 1
      let D₀ := poolDivisor F D
      dsimp only [f]
      simp only [supported_dilation_generator,shell_dilated_column]
      convert jointExtension_ideal_lattice S hS hbad σ (primaryGenerator C.val) k (primaryGenerator D₀.val)
            (by
                have h := dvd_add (hpc.mul_right (OAI.CompletedGauss.primaryGenerator ↑D₀)) ((primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ D₀.property)).2)
                convert h using 1
                ring) u a b r hr P hg c
            (fun n m=>shellProfile W v U (frequencyScale C k Y Q) (‖eisEmbedding n‖^2/(commonResidualScale C Y /Ideal.absNorm D₀.val))
              (‖eisEmbedding m‖^2/(commonResidualScale C Y /Ideal.absNorm D₀.val))) using 1
      rw [poolDivisor_val F D hD]]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs with hIJ
  · have hni : Supported (Ideal.span {primaryGenerator I.val}) := (supported_span_primaryGenerator_iff _).mpr I.property
    have hnj : Supported (Ideal.span {primaryGenerator J.val}) := (supported_span_primaryGenerator_iff _).mpr J.property
    have hpi : λ₀^2∣primaryGenerator I.val-1 := (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).2
    have hpj : λ₀^2∣primaryGenerator J.val-1 := (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property)).2
    rw [jointExtension_source S hS σ (primaryGenerator C.val) k
      ((supported_span_primaryGenerator_iff _).mpr C.property) u a b r hr hpr hk P hg c hc hcop (by rw [(primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property)).1,he])
      _ _ hni hnj hpi hpj (by
          apply (Ideal.isCoprime_span_singleton_iff _ _).mp
          simpa only [(primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).1,
            (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property)).1] using hIJ), lowGramCoefficient_eq_primary S hS hbad σ,lowGramCoefficient_eq_primary S hS hbad σ,
      show Q*‖eisEmbedding (primaryGenerator C.val*k)‖^2/ ‖eisEmbedding (primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val)‖^2= frequencyScale C k Y Q/ ((Ideal.absNorm I.val:ℝ)/commonResidualScale C Y *((Ideal.absNorm J.val:ℝ)/commonResidualScale C Y)) by
          rw [lowGram_kernel_scale Y Q hY hQ,common_column_ratio,common_column_ratio,
            map_mul,norm_mul,mul_pow,primary_norm]
          unfold frequencyScale
          ring,common_column_ratio,common_column_ratio]
    simp only [supported_dilation_generator,shellProfile,star_mul]
    ring
  · rfl
