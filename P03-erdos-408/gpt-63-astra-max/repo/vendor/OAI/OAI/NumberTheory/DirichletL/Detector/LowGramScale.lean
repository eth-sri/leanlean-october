module

public import OAI.NumberTheory.DirichletL.Detector.LowGramIntegrated

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

lemma compensated_gram_ratio (q X Y L : ℝ) (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hL : 0<L) :
    (Y/L)^2/(q*(X/L)*(Y/L))=Y/(q*X) := by
  field_simp

lemma compensated_gram_scale_bound (q X Y L δ : ℝ)
    (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hL : 1≤L) (hδ : 0≤δ)
    (hP : q*X≤Y) (htail : L*Y≤q^2*X^2) :
    q*(X/L)*(Y/L)/(Y/L)*
      (1+((Y/L)^2/(q*(X/L)*(Y/L))) ^ᵣ (1/6)+
        ((Y/L)^2/(q*(X/L)*(Y/L)))^2/(Y/L))*(Y/L)^δ ≤
      3*(q*X/L)*(Y/(q*X)) ^ᵣ (1/6)*Y^δ := by
  have hl := lt_of_lt_of_le zero_lt_one hL
  have hr : 1≤(Y/(q*X)) ^ᵣ (1/6) := Real.one_le_rpow (le_div_iff₀ (mul_pos hq hX) |>.mpr <| by simpa using hP) <| by norm_num
  have ht : (Y/(q*X))^2/(Y/L)≤1 := by
    rw [show (Y/(q*X))^2/(Y/L)=L*Y/(q^2*X^2) by field_simp]
    exact div_le_one (by positivity) |>.mpr htail
  have hys := Real.rpow_le_rpow (by positivity)
    (div_le_self hY.le hL) hδ
  rw [compensated_gram_ratio q X Y L hq hX hY hl]
  rw [show q*(X/L)*(Y/L)/(Y/L)=q*X/L by field_simp]
  calc
    _≤q*X/L*(3*(Y/(q*X)) ^ᵣ (1/6))*Y^δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) <| by positivity) hys
        (by positivity) <| by positivity
    _=_ := by ring

variable (Z δ : ℝ) (hZ : 0<Z)
include hZ

lemma source_gram_power :
    Z ^ᵣ (17/48)*(Z ^ᵣ (1/8)) ^ᵣ (1/6)*(Z ^ᵣ (23/48))^δ=
      Z ^ᵣ (3/8+23/48*δ) := by
  rw [←Real.rpow_mul hZ.le,←Real.rpow_mul hZ.le,←Real.rpow_add hZ,←Real.rpow_add hZ]
  congr 1
  ring

lemma source_gram_sqrt_power :
    Real.sqrt (Z ^ᵣ (3/8+23/48*δ))=Z ^ᵣ (3/16+23/96*δ) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hZ.le]
  congr 1
  ring

end OAI.SevenEighths.ProbePhysical
