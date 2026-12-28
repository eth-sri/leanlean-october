module

public import OAI.NumberTheory.DirichletL.Detector.RawIndexGrouping

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

variable (S : Finset (Ideal O))

def sourceOuterEquiv : SourceOuter S ≃
    {K : {I : Ideal O // Supported I} // ∀P∈S,¬P∣K.val} where
  toFun K := ⟨⟨K.val,K.property.1⟩,K.property.2⟩
  invFun K := ⟨K.val.val,K.val.property,K.property⟩
  left_inv _K := rfl
  right_inv _K := rfl

lemma sourceOuter_tsum (f : {I : Ideal O // Supported I}→ℂ) :
    (∑'K : {I : Ideal O // Supported I},if ∀P∈S,¬P∣K.val then f K else 0)=
      ∑'K : SourceOuter S,f ⟨K.val,K.property.1⟩ := by
  calc
    _ = _ := by
      apply tsum_congr
      intro K
      simp only [Set.indicator, Set.mem_ofPred_eq]
      simp
    _ = _ := (tsum_subtype {K : {I : Ideal O // Supported I} | ∀P∈S,¬P∣K.val} f).symm.trans ((sourceOuterEquiv S).tsum_eq (fun K=>f K.val)).symm
