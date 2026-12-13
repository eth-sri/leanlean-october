module

public import OAI.NumberTheory.DirichletL.Detector.RawIndexGrouping
public import OAI.NumberTheory.DirichletL.Detector.RawRadialJoin

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CanonicalQuadraticSieve

section
variable (S : EisIdeals)

def sourceOuterEquiv : SourceOuter S ≃
    {K : {I : EisIdeal // Supported I} // ∀P∈S,¬P∣K.val} where
  toFun K := ⟨⟨K.val,K.property.1⟩,K.property.2⟩
  invFun K := ⟨K.val.val,K.val.property,K.property⟩
  left_inv _K := rfl
  right_inv _K := rfl

lemma sourceOuter_tsum (f : {I : EisIdeal // Supported I}→ℂ) :
    (∑'K : {I : EisIdeal // Supported I},if ∀P∈S,¬P∣K.val then f K else 0)=
      ∑'K : SourceOuter S,f ⟨K.val,K.property.1⟩ := by
  have hs := tsum_subtype {K : {I : EisIdeal // Supported I} | ∀P∈S,¬P∣K.val} f
  exact Eq.trans (by
      apply tsum_congr
      intro K
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> rfl)
    <| hs.symm.trans (sourceOuterEquiv S |>.tsum_eq fun K=>f K.val).symm

end
open MeasureTheory CubicEisenstein

variable (η : HeckeFamily.Character) (C : CalibrationData) (D : EisIdeal)
  (W0 W1 : 𝒮ℂ) (X Y Z ξ υ : ℝ)

def rawNestedPhysicalProbe : ℂ :=
  ∑'K : SourceOuter C.excluded,verticalIntegral υ (fun w=>verticalIntegral 4 fun t=>
    ∑'IJ : CompletedPair,verticalIntegral ξ (fun z=>∑'H : NonzeroFrequency,
      rawPhysicalMellinTerm η C C.excluded D IJ.1 IJ.2 K.val K.property.1 W0 W1 X Y Z H.val t w z))

theorem nestedMellinPhysicalProbe_eq_raw :
    nestedMellinPhysicalProbe η C D W0 W1 X Y Z ξ υ=
      rawNestedPhysicalProbe η C D W0 W1 X Y Z ξ υ := by
  unfold nestedMellinPhysicalProbe rawNestedPhysicalProbe
  rw [sourceOuter_tsum]
  apply tsum_congr
  intro K
  dsimp only
  simp_rw [rawPhysicalMellinTerm_radial_join,tsum_mul_left]
  apply congrArg <| verticalIntegral υ
  funext w
  unfold rawRadialOuterFactor
  simp only [fullIdealWeight,ite_eq_right K.property.1.1]
  unfold verticalIntegral
  simp_rw [mul_assoc,integral_const_mul]
  simp only [Complex.ofReal_natCast]
  ring_nf
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  ring_nf

end OAI.SevenEighths.ProbePhysical
