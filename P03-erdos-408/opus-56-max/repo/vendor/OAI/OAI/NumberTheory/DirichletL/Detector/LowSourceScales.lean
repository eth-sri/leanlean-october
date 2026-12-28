module

public import OAI.NumberTheory.DirichletL.Detector.LowGramScale
public import OAI.NumberTheory.DirichletL.Detector.LowTupleGram
public import OAI.NumberTheory.DirichletL.Detector.PhysicalCrudeMass

public section

namespace OAI.SevenEighths.ProbePhysical

lemma source_scale_ratio (Z : ℝ) (hZ : 0<Z) :
    Z^(23/48:ℝ)/Z^(17/48:ℝ)=Z^(1/8:ℝ) := by
  rw [←Real.rpow_sub hZ]
  norm_num

lemma source_compensated_scale_admissible (q Z L : ℝ) (hq : 1≤q) (hZ : 1≤Z)
    (hL : 1≤L) (hql : q≤Z^(1/8:ℝ)) (hLl : L≤Z^(11/48:ℝ)) :
    1≤Z^(23/48:ℝ)/L ∧
    q*Z^(17/48:ℝ)≤Z^(23/48:ℝ) ∧
    L*Z^(23/48:ℝ)≤q^2*(Z^(17/48:ℝ))^2 := by
  have hz := lt_of_lt_of_le zero_lt_one hZ
  constructor
  · apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hL)).mpr
    simpa using hLl.trans (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num))
  constructor
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hz (17/48))).mp
    rwa [source_scale_ratio Z hz]
  · calc
      _≤_ := mul_le_mul_of_nonneg_right hLl (by positivity)
      _=_ := by
          rw [←Real.rpow_add hz,←Real.rpow_natCast,←Real.rpow_mul hz.le]
          norm_num
      _≤_ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq)

lemma lowGramFactor_source_bound (C) (Z L δ) (hZ : 1≤Z)
    (hL : 1≤L) (hql : elementNorm C.generator≤Z^(1/8:ℝ))
    (hLl : L≤Z^(11/48:ℝ)) (hδ : 0≤δ) :
    lowGramFactor C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L) δ≤
      Real.sqrt (3*elementNorm C.generator/L)*Z^(3/16+ 23/96 *δ) :=
  by
      have hq := (calibration_elementNorm_ge_one C)
      apply (Real.sqrt_le_sqrt (by
          have hz : 0<Z := lt_of_lt_of_le zero_lt_one hZ
          obtain ⟨_,hqp,ht⟩ := source_compensated_scale_admissible (OAI.SevenEighths.ProbePhysical.elementNorm C.generator) Z L hq hZ hL hql hLl
          apply (compensated_gram_scale_bound (OAI.SevenEighths.ProbePhysical.elementNorm C.generator) (Z^(17/48)) (Z^(23/48)) L δ (show 0< OAI.SevenEighths.ProbePhysical.elementNorm C.generator from lt_of_lt_of_le zero_lt_one hq)
                (by positivity) (by positivity) hL hδ hqp ht).trans
          have hp := Real.rpow_le_rpow (by positivity) (show Z^(23/48:ℝ)/(OAI.SevenEighths.ProbePhysical.elementNorm C.generator *Z^(17/48:ℝ))≤Z^(1/8:ℝ) by
              rw [←source_scale_ratio Z hz]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (le_mul_of_one_le_left (by positivity) hq)) (show 0≤ 1/6 by norm_num)
          calc
            _≤3*(OAI.SevenEighths.ProbePhysical.elementNorm C.generator *Z^(17/48:ℝ)/L)*(Z^(1/8:ℝ))^(1/6:ℝ)*(Z^(23/48:ℝ))^δ := by gcongr
            _= 3* OAI.SevenEighths.ProbePhysical.elementNorm C.generator /L *(Z^(17/48:ℝ)*(Z^(1/8:ℝ))^(1/6:ℝ)*(Z^(23/48:ℝ))^δ) := by ring
            _=_ := by rw [show Z^(17/48:ℝ)*(Z^(1/8:ℝ))^(1/6:ℝ)*(Z^(23/48:ℝ))^δ= Z^(3/8+ 23/48 *δ:ℝ) by
                rw [←Real.rpow_mul hz.le,←Real.rpow_mul hz.le,←Real.rpow_add hz,←Real.rpow_add hz]
                congr 1
                ring])).trans_eq
      rw [Real.sqrt_mul (by positivity), show Real.sqrt (Z^(3/8+ 23/48 *δ:ℝ))=Z^(3/16+ 23/96 *δ:ℝ) by
          rw [Real.sqrt_eq_rpow,←Real.rpow_mul (lt_of_lt_of_le zero_lt_one hZ).le]
          congr 1
          ring]
