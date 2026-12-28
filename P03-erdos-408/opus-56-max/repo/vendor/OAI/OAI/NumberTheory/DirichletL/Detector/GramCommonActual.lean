module

public import OAI.NumberTheory.DirichletL.Detector.GramCommonSum
public import OAI.NumberTheory.DirichletL.Detector.GramCommonLinear
public import OAI.NumberTheory.DirichletL.Moments.SupportedCorrelation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open CenteredMomentCorrelation CenteredMomentSupportedCorrelation CanonicalQuadraticSieve ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

variable (C : O) (hC : Supported (Ideal.span {C})) (n₁ n₂ : O)

def actualCommon (k : O) : ℂ := by
  letI := finite_quotient_span (supported_element_ne_zero C hC)
  letI : Fintype (ResidueQ C) := Fintype.ofFinite _
  exact fullCorrelation (fun x : ResidueQ C=>Ideal.Quotient.mk _ n₂*x)
    (fun y : ResidueQ C=>Ideal.Quotient.mk _ n₁*y)
    (supportedModulusCharacter C hC) (supportedModulusCharacter C hC) (Ideal.Quotient.mk _ k)

lemma actualCommon_parameter (a b k)
    (hab : a*n₁+b*n₂=1) :
    letI := finite_quotient_span (supported_element_ne_zero C hC)
    letI : Fintype (ResidueQ C) := Fintype.ofFinite _
    actualCommon C hC n₁ n₂ k=
      ∑t : ResidueQ C,
        supportedModulusCharacter C hC (Ideal.Quotient.mk _ (b*k)+Ideal.Quotient.mk _ n₁*t)*
          star (supportedModulusCharacter C hC (Ideal.Quotient.mk _ (-a*k)+Ideal.Quotient.mk _ n₂*t)) := by
  let := finite_quotient_span (supported_element_ne_zero C hC)
  let : Fintype (ResidueQ C) := Fintype.ofFinite _
  rw [actualCommon,fullCorrelation_bezout _ _ _ _ _ (by rw [←map_mul,←map_mul,←map_add,hab,map_one])]
  simp only [map_mul,map_neg]
