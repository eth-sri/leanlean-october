module

public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalSource
public import OAI.NumberTheory.DirichletL.Moments.Tail

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open ProbePhysical CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT
open CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson

lemma actual_correlation_radial_summable (I J : SupportedIdeal) (C : Eis) (hC : C≠0)
    (U : 𝒮ℂ) (Q : ℝ) (hQ : 0<Q) :
    Summable fun k : Eis=>actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val)
      (supported_span_primaryGenerator_iff _ |>.mpr I.property)
      (supported_span_primaryGenerator_iff _ |>.mpr J.property) (C*k)*
      paperRadialFourier U (Q*‖eisEmbedding <| C*k‖^2/
        ‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2) := by
  let t:=Q*‖eisEmbedding C‖^2/‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2
  have ht := div_pos (mul_pos hQ <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hC) <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| mul_ne_zero
      (supported_primaryGenerator_ne_zero _ I.property) <| supported_primaryGenerator_ne_zero _ J.property
  have hs := paperRadialFourier_lattice_summable_norm U t ht
  let B := 𝒩 I.val*Ideal.absNorm J.val
  have hb (k : Eis) : ‖actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val)
      (supported_span_primaryGenerator_iff _ |>.mpr I.property)
      (supported_span_primaryGenerator_iff _ |>.mpr J.property) <| C*k‖≤B := by
    simpa only [primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property) |>.1,
      primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property) |>.1] using (CenteredMomentTail.actualCorrelation_norm_le (primaryGenerator I.val) (primaryGenerator J.val)
        (supported_span_primaryGenerator_iff _ |>.mpr I.property)
        (supported_span_primaryGenerator_iff _ |>.mpr J.property) <| C*k)
  have harg (k : Eis) : Q*‖eisEmbedding <| C*k‖^2/‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2=t*‖eisEmbedding k‖^2 := by
    simp only [map_mul,norm_mul,mul_pow,t]
    ring
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun k=>norm_nonneg _) _ <| hs.mul_left B
  intro k
  rw [norm_mul,harg]
  bound

lemma originalCommonBlock_summable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal)
    (σ : RayFourExpansion.RayRing) (C : SupportedIdeal) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q) (U : 𝒮ℂ) (v : ℝ) :
    Summable (originalCommonBlock S hS σ C · W hW Y Q hY U v) := by
  unfold originalCommonBlock
  apply summable_sum
  intro I hI
  apply summable_sum
  intro J hJ
  by_cases hij : IsCoprime I.val J.val
  · simp only [hij,ite_true]
    have hs := actual_correlation_radial_summable (supportedIdealProduct C I) (supportedIdealProduct C J)
      (primaryGenerator C.val) (supported_primaryGenerator_ne_zero _ C.property) U Q hQ |>.subtype (·≠0)
    simpa only [Function.comp_def,mul_assoc] using hs.mul_left
      <| lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C I).val/Y)*
       star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C J).val/Y))
  · simp [*]

end OAI.SevenEighths.ProbeGramCommon
