module

public import OAI.NumberTheory.DirichletL.Detector.GramWindowMobius
public import OAI.NumberTheory.DirichletL.Detector.GramPhysicalScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion ConcreteTraceCRT
open CenteredMomentMobiusRegroup UniqueFactorizationMonoid CenteredMomentSupportedCorrelation
open EisensteinSchwartzPoisson
variable {ι : Type*} [Fintype ι]

section
variable (C : SupportedIdeal) (Y : ℝ)

def commonResidualScale : ℝ := Y/Ideal.absNorm C.val

lemma commonResidualScale_pos (hY : 0<Y) : 0<commonResidualScale C Y :=
  div_pos hY <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr C.property.1

end

lemma common_column_ratio (C I : SupportedIdeal) (Y : ℝ) :
    𝒩 (supportedIdealProduct C I).val/Y=𝒩 I.val/commonResidualScale C Y := by
  rw [supported_dilation_norm,Nat.cast_mul,commonResidualScale,div_div_eq_mul_div]
  ring

lemma common_kernel_scale (C I J : SupportedIdeal) (k : Eis) (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q) :
    Q*‖eisEmbedding <| primaryGenerator C.val*k‖^2/
      ‖eisEmbedding <| primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val‖^2=
      frequencyScale C k Y Q/
        (𝒩 I.val/commonResidualScale C Y*(𝒩 J.val/commonResidualScale C Y)) := by
  rw [lowGram_kernel_scale Y Q hY hQ,common_column_ratio,common_column_ratio,
    map_mul,norm_mul,mul_pow,primary_norm]
  unfold frequencyScale
  ring

theorem original_common_window_source (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (C : SupportedIdeal) (k : Eis)
    (u : Eisˣ) (a b : ℕ) (r : Eis) (hr : Supported ⟮r⟯)
    (hpr : λ₀^2∣r-1) (hk : k=u.val*λ₀^a*(2:Eis)^b*r)
    (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (hcop : Pairwise <| Function.onFun IsCoprime P) (he : C.val=∏i,P i^c i)
    [Fintype <| Eis⧸∏i,P i^c i] [∀i,Fintype <| Eis⧸P i^c i]
    (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q)
    (U : 𝒮ℂ) (v : ℝ) :
    let N:=commonResidualScale C Y
    let hN:=commonResidualScale_pos C Y hY
    let F:=lowGaussColumns W hW N hN
    (∑I∈F,∑J∈F,if IsCoprime I.val J.val then
      lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C I).val/Y)*
      star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C J).val/Y))*
      actualCorrelation (primaryGenerator (supportedIdealProduct C I).val)
        (primaryGenerator (supportedIdealProduct C J).val)
        (supported_span_primaryGenerator_iff _ |>.mpr (supportedIdealProduct C I).property)
        (supported_span_primaryGenerator_iff _ |>.mpr (supportedIdealProduct C J).property)
        (primaryGenerator C.val*k)*
      paperRadialFourier U (Q*‖eisEmbedding <| primaryGenerator C.val*k‖^2/
        ‖eisEmbedding <| primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val‖^2)
      else 0)=
      ∑D∈divisorPool F Subtype.val,(moebius D:ℂ)*∑'n : Eis,∑'m : Eis,
        jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c (primaryGenerator D*n) (primaryGenerator D*m)*
          shellProfile W v U (frequencyScale C k Y Q) (‖eisEmbedding n‖^2/(N/Ideal.absNorm D))
            (‖eisEmbedding m‖^2/(N/Ideal.absNorm D)) := by
  dsimp only
  rw [←original_window_mobius_lattice S hS hbad σ (primaryGenerator C.val) k (primaryGenerator_spec _ <| supported_primaryGenerator_ne_zero _ C.property).2
    u a b r hr P hg c W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)
    U v <| frequencyScale C k Y Q]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs with hIJ
  · have hij : IsCoprime (primaryGenerator I.val) <| primaryGenerator J.val := by
      apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
      simpa only [primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property) |>.1,
        primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property) |>.1] using hIJ
    rw [jointExtension_source S hS σ (primaryGenerator C.val) k
      (supported_span_primaryGenerator_iff _ |>.mpr C.property) u a b r hr hpr hk P hg c hc hcop (by
        rw [primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property) |>.1,he])
      _ _ (supported_span_primaryGenerator_iff _ |>.mpr I.property) (supported_span_primaryGenerator_iff _ |>.mpr J.property) (primaryGenerator_spec _ <| supported_primaryGenerator_ne_zero _ I.property).2 (primaryGenerator_spec _ <| supported_primaryGenerator_ne_zero _ J.property).2 hij,
      lowGramCoefficient_eq_primary S hS hbad σ,lowGramCoefficient_eq_primary S hS hbad σ,
      common_kernel_scale C I J k Y Q hY hQ,common_column_ratio,common_column_ratio]
    simp only [supported_dilation_generator,shellProfile,star_mul]
    ring
  · rfl

end OAI.SevenEighths.ProbeGramCommon
