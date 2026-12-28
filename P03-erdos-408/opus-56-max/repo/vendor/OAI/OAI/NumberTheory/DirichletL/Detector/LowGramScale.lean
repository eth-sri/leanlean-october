module

public import OAI.NumberTheory.DirichletL.Detector.LowGramApplied

public section

namespace OAI.SevenEighths.ProbePhysical

variable (q X Y L : ℝ)

lemma compensated_gram_ratio (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hL : 0<L) :
    (Y/L)^2/(q*(X/L)*(Y/L))=Y/(q*X) := by
  field_simp

lemma compensated_gram_scale_bound (δ : ℝ)
    (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hL : 1≤L) (hδ : 0≤δ)
    (hP : q*X≤Y) (htail : L*Y≤q^2*X^2) :
    q*(X/L)*(Y/L)/(Y/L) *
      (1+((Y/L)^2/(q*(X/L)*(Y/L)))^(1/6:ℝ)+
        ((Y/L)^2/(q*(X/L)*(Y/L)))^2/(Y/L))*(Y/L)^δ ≤
      3*(q*X/L)*(Y/(q*X))^(1/6:ℝ)*Y^δ := by
  have hp : 1≤Y/(q*X) := (le_div_iff₀ (mul_pos hq hX)).mpr (by simpa using hP)
  have hr : 1≤(Y/(q*X))^(1/6:ℝ) := Real.one_le_rpow hp (by norm_num)
  have ht : (Y/(q*X))^2/(Y/L)≤1 := by
    rw [show (Y/(q*X))^2/(Y/L)=L*Y/(q^2*X^2) by field_simp]
    exact (div_le_one (by positivity)).mpr htail
  rw [compensated_gram_ratio q X Y L hq hX hY (lt_of_lt_of_le zero_lt_one hL), show q*(X/L)*(Y/L)/(Y/L)=q*X/L by field_simp]
  calc
    _≤ q*X/L *(3*(Y/(q*X))^(1/6:ℝ))*Y^δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.rpow_le_rpow (by positivity)
            (div_le_self hY.le hL) hδ)
        (by positivity) (by positivity)
    _=_ := by ring
