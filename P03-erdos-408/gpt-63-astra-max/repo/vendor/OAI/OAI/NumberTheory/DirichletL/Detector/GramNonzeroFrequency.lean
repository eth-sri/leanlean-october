module

public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT CenteredMomentSupportedCorrelation
open EisensteinSchwartzPoisson

lemma nonzero_tsum_indicator (f : Eis→ℂ) :
    (∑'k : Eis,if k=0 then 0 else f k)=∑'k : GramFrequency,f k.val := by
  rw [←tsum_subtype_eq_of_support_subset (s:={k : Eis | k≠0}) <| by
    intro k hk hz
    subst k
    exact hk <| by simp]
  apply tsum_congr
  intro k
  exact ite_eq_right k.property

def gramFrequencyNeg : GramFrequency≃GramFrequency where
  toFun k:=⟨-k.val,neg_ne_zero.mpr k.property⟩
  invFun k:=⟨-k.val,neg_ne_zero.mpr k.property⟩
  left_inv k:=Subtype.ext <| neg_neg k.val
  right_inv k:=Subtype.ext <| neg_neg k.val

lemma actual_common_nonzero_tsum (C n₁ n₂ : Eis)
    (hC : Supported ⟮C⟯) (h₁ : Supported ⟮n₁⟯) (h₂ : Supported ⟮n₂⟯)
    (F : Eis→ℂ) :
    (∑'j : GramFrequency,actualCorrelation (C*n₁) (C*n₂)
      (supported_mul_elements C n₁ hC h₁) (supported_mul_elements C n₂ hC h₂) j.val*F j.val)=
      ∑'k : GramFrequency,actualCorrelation (C*n₁) (C*n₂)
        (supported_mul_elements C n₁ hC h₁) (supported_mul_elements C n₂ hC h₂) (C*k.val)*F (C*k.val) := by
  have hh := actual_common_frequency_tsum C n₁ n₂ hC h₁ h₂ fun j=>if j=0 then 0 else F j
  simp only [mul_ite,mul_zero,mul_eq_zero,supported_element_ne_zero C hC,false_or] at hh
  simpa only [nonzero_tsum_indicator] using hh

lemma actual_gcd_nonzero_frequency_source (I J : SupportedIdeal) (U : 𝒮ℂ) (Q : ℝ) :
    (∑'h : GramFrequency,actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val)
      (supported_span_primaryGenerator_iff _ |>.mpr I.property)
      (supported_span_primaryGenerator_iff _ |>.mpr J.property) (-h.val)*
      paperRadialFourier U (Q*‖eisEmbedding h.val‖^2/‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2))=
      ∑'k : GramFrequency,actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val)
        (supported_span_primaryGenerator_iff _ |>.mpr I.property)
        (supported_span_primaryGenerator_iff _ |>.mpr J.property) (primaryGenerator (gcdCommon I J).val*k.val)*
        paperRadialFourier U (Q*‖eisEmbedding <| primaryGenerator (gcdCommon I J).val*k.val‖^2/
          ‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2) := by
  have hn := gramFrequencyNeg.tsum_eq fun h =>
    actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val)
      (supported_span_primaryGenerator_iff _ |>.mpr I.property)
      (supported_span_primaryGenerator_iff _ |>.mpr J.property) h.val*
      paperRadialFourier U (Q*‖eisEmbedding h.val‖^2/‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2)
  simp only [gramFrequencyNeg,Equiv.coe_fn_mk,map_neg,norm_neg] at hn
  rw [hn]
  have hh := actual_common_nonzero_tsum (primaryGenerator (gcdCommon I J).val)
    (primaryGenerator (gcdLeft I J).val) (primaryGenerator (gcdRight I J).val)
    (supported_span_primaryGenerator_iff _ |>.mpr (gcdCommon I J).property)
    (supported_span_primaryGenerator_iff _ |>.mpr (gcdLeft I J).property)
    (supported_span_primaryGenerator_iff _ |>.mpr (gcdRight I J).property)
    fun h=>paperRadialFourier U <| Q*‖eisEmbedding h‖^2/
      ‖eisEmbedding <| primaryGenerator I.val*primaryGenerator J.val‖^2
  simpa only [←gcd_generator_left I J,←gcd_generator_right I J] using hh

end OAI.SevenEighths.ProbeGramCommon
