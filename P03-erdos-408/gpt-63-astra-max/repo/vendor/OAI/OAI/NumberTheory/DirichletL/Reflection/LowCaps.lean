module

public import OAI.NumberTheory.DirichletL.Reflection.ActualSizeCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CompletedGauss

lemma low_actual_scale_caps (J I Q Q₀ : EisIdeal) (hJ : J≠0) (hI : I≠0) (hQ : Q≠0)
    (hpower : rowPowerfulPart J=rowPowerfulPart I) (hmask : rowMaskPart J Q=rowMaskPart I Q)
    (A : Finset <| FreeReflection.pool J Q Q₀)
    (Z Ck d ell0 shift η QK QP : ℝ) (hZ : 2≤Z) (hCkp : 0<Ck) (hCk : Ck≤Z)
    (hQn : 𝒩 Q≤Z) (hd : 0≤d) (hell : 0≤ell0)
    (hellcap : ell0≤1/6-d+η) (hshift : |shift|≤η) (hη : η≤1)
    (hIn : 𝒩 I≤Ck*Z^(5/6-2*d))
    (hK : QK≤2*Ck*Z^(5/6-2*d)) (hP : QP/2≤Z^ell0) :
    𝒩 I≤Z^2 ∧
    𝒩 (∏ b : A,(poolPrimeFamily J Q Q₀ |>.restrict A).ideal b)≤Z ^ᵣ 8 ∧
      QK≤Z ^ᵣ 8 ∧ QP≤Z ^ᵣ 8 ∧ (Z^(1+ell0+shift))⁻¹≤Z ^ᵣ 8 := by
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hcp : Ck*Z^(5/6-2*d)≤Z^2 := by
    calc
      _ ≤ Z*Z^(5/6-2*d) := mul_le_mul_of_nonneg_right hCk <| Real.rpow_nonneg hz.le _
      _ = Z^(1+(5/6-2*d)) := by rw [Real.rpow_add hz,Real.rpow_one]
      _ ≤ _ := by
        rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hz1 <| by linarith
  have hi := hIn.trans hcp
  refine ⟨hi,?_,?_,?_,?_⟩
  · calc
      _ ≤ 𝒩 I*𝒩 Q := original_pool_restricted_norm J I Q Q₀ hJ hI hQ hpower hmask A
      _ ≤ Z^2*Z := mul_le_mul hi hQn (Nat.cast_nonneg _) <| sq_nonneg _
      _ = Z ^ᵣ 3 := by norm_num;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1 <| by norm_num
  · calc
      QK ≤ 2*(Ck*Z^(5/6-2*d)) := by linarith
      _ ≤ Z*Z^2 := mul_le_mul hZ hcp (by positivity) hz.le
      _ = Z ^ᵣ 3 := by norm_num;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1 <| by norm_num
  · calc
      QP ≤ 2*Z^ell0 := by linarith
      _ ≤ Z*Z^ell0 := mul_le_mul_of_nonneg_right hZ <| Real.rpow_nonneg hz.le _
      _ = Z^(1+ell0) := by rw [Real.rpow_add hz,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1 <| by linarith
  · rw [←Real.rpow_neg hz.le]
    exact Real.rpow_le_rpow_of_exponent_le hz1 <| by grind

lemma low_reflection_parameters (η : ℝ) (hη : 0<η) :
    0<η/(200*(1+η)) ∧
    η/(200*(1+η))*(8+8+2*(η/2+57+η))+η/2≤2*η := by
  constructor
  · positivity
  · apply mul_le_mul_iff_left₀ (by positivity) |>.mp
    field_simp
    nlinarith [sq_nonneg η]

end OAI.SevenEighths.InverseReflectedPhase
