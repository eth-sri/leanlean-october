module

public import OAI.NumberTheory.DirichletL.Moments.SourceRectangle
public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceRectangleMask

open HeckeFamily CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentSourceRectangle CenteredMomentDivisorRowEnergy CenteredMomentExtraction

local notation "O" => ActualEisensteinCubic.O

theorem rowWeight_ideal_mask (η) (m A z : O) (t)
    (hmLam : goodLambda∣m) (hm2 : (2:O)∣m) (R I) :
    (if IsCoprime I R then (1:ℂ) else 0)*rowWeight η m A z t I=
      rowWeight η (m*idealGenerator R) A z t I := by
  by_cases hI : Supported I
  · change (if IsCoprime I R then 1 else 0)*
      (idealCoeff η I*idealRowHom (m^6*(A*z)) I * Ideal.absNorm I ^(Complex.I*t))=
      idealCoeff η I*idealRowHom ((m*idealGenerator R)^6*(A*z)) I * Ideal.absNorm I ^(Complex.I*t)
    rw [show (m*idealGenerator R)^6*(A*z)= idealGenerator R ^6*(m^6*(A*z)) by ring,idealRowHom_argument_mul (idealGenerator R ^6) (m^6*(A*z)) I,
      idealRowHom_sixth_mask (idealGenerator R) I hI,span_idealGenerator]
    ring
  · rw [rowWeight_zero_of_not_supported η m A z t hmLam hm2 I hI,
      rowWeight_zero_of_not_supported η (m*idealGenerator R) A z t
        (hmLam.trans (dvd_mul_right _ _)) (hm2.trans (dvd_mul_right _ _)) I hI,mul_zero]

theorem source_polynomial_eq_maskedRectangle {ι } [Fintype ι] [DecidableEq ι]
    (η) (m A z : O) (t)
    (hmLam : goodLambda∣m) (hm2 : (2:O)∣m)
    (slots : ι→Finset (Ideal O)) (S₁ S₂)
    (R L) (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂) :
    ∑ I∈CenteredMomentSourceMass.finiteColumns (tuplePool slots S₁ S₂),
      CenteredMomentSourceMass.finiteColumnCoefficient (tuplePool slots S₁ S₂)
        (CenteredMomentSourceProfileMass.profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L) I * rowWeight η m A z t I =
      maskedRectangle η (m*idealGenerator R) A z t slots
        (fun i I=>ν i I*Wslot i ((Ideal.absNorm I:ℝ)/P i)) L W₁ W₂
        (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
        (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) :=
  (show ∑ I∈OAI.SevenEighths.CenteredMomentSourceMass.finiteColumns (tuplePool slots S₁ S₂), OAI.SevenEighths.CenteredMomentSourceMass.finiteColumnCoefficient (tuplePool slots S₁ S₂) (OAI.SevenEighths.CenteredMomentSourceProfileMass.profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L) I * rowWeight η m A z t I = fullMaskedRectangle η m A z t slots ν (fun i I=>Wslot i ((Ideal.absNorm I:ℝ)/P i)) R L W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ by
      rw [finite_column_regroup,sum_tuplePool]
      unfold fullMaskedRectangle
      apply Finset.sum_congr rfl
      intro v hv
      rw [← finite_plain_rectangle S₁ S₂ W₁ W₂ B₁ B₂ X₁ X₂ Y₁ Y₂ h₁ h₂]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      simp only [OAI.SevenEighths.CenteredMomentSourceProfileMass.profileCoefficient,pack_product,pack_slot,pack_left,pack_right]
      ring).trans
    (by
        unfold fullMaskedRectangle maskedRectangle
        apply Finset.sum_congr (by ext;simp)
        intro v hv
        congr 1
        apply tsum_congr
        intro I
        apply tsum_congr
        intro J
        rw [idealRectangle_extract]
        grind [rowWeight_ideal_mask])
