module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorSaturation

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorDyadicGeometry
open scoped Classical

lemma log_scale_bounds (U x : ℝ) (hU : 8≤U) (hx : 1≤x) (hxU : x≤8*U^21) :
    0≤Real.logb U x ∧ Real.logb U x≤22 ∧ U^Real.logb U x=x := by
  have hUp : 0<U := by linarith
  have hU1 : 1<U := by linarith
  have he := Real.rpow_logb hUp hU1.ne' <| by linarith
  refine ⟨Real.logb_nonneg hU1 hx,?_,he⟩
  apply Real.rpow_le_rpow_left_iff hU1 |>.mp
  rw [he,show (22 : ℝ)=((22 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  nlinarith

lemma dyadic_scale_bounds (U : ℝ) (hU : 8≤U) (j k : ℕ)
    (hprod : (2 : ℝ)^j*(2 : ℝ)^k<8*U^21) :
    0≤Real.logb U ((2 : ℝ)^j) ∧ Real.logb U ((2 : ℝ)^j)≤22 ∧
      0≤Real.logb U ((2 : ℝ)^k) ∧ Real.logb U ((2 : ℝ)^k)≤22 ∧
      U^(Real.logb U <| (2 : ℝ)^j)=(2 : ℝ)^j ∧
      U^(Real.logb U <| (2 : ℝ)^k)=(2 : ℝ)^k := by
  obtain ⟨hj,hk⟩ := HeckeDetectorDyadicBridge.scales_le_eight_terminal (U^21) j k hprod
  obtain ⟨hr,hr',he⟩ := log_scale_bounds U ((2 : ℝ)^j) hU (one_le_pow₀ <| by norm_num) hj
  obtain ⟨hm,hm',he'⟩ := log_scale_bounds U ((2 : ℝ)^k) hU (one_le_pow₀ <| by norm_num) hk
  grind

lemma support_exponents (U t r m ε : ℝ) (hU : 1<U) (hcost : 8≤U^ε)
    (hleft : U^r<4*U^t) (hright : U^t/8<U^r*U^m) :
    r≤t+ε ∧ t-ε≤r+m := by
  have hUp : 0<U := by linarith
  constructor
  · apply Real.rpow_le_rpow_left_iff hU |>.mp
    calc
      _ ≤ U^ε*U^t := le_trans hleft.le <| mul_le_mul_of_nonneg_right (by linarith) <| Real.rpow_nonneg hUp.le _
      _ = _ := by rw [←Real.rpow_add hUp]; congr 1; ring
  · apply Real.rpow_le_rpow_left_iff hU |>.mp
    exact le_trans
      (le_of_eq_of_le (Real.rpow_sub hUp _ _) <| div_le_div_of_nonneg_left (Real.rpow_nonneg hUp.le _) (by norm_num) hcost)
      <| le_of_le_of_eq hright.le (Real.rpow_add hUp _ _).symm

lemma truncation_scale (U t : ℝ) (hU : 2≤U) (ht : 1≤t) (ht' : t≤3/2) :
    2≤U^t ∧ U^t≤U ^ᵣ (3/2) := by
  have hU1 : 1≤U := by linarith
  constructor
  · apply hU.trans
    simpa using Real.rpow_le_rpow_of_exponent_le hU1 ht
  · exact Real.rpow_le_rpow_of_exponent_le hU1 ht'

end OAI.SevenEighths.HeckeDetectorDyadicGeometry
