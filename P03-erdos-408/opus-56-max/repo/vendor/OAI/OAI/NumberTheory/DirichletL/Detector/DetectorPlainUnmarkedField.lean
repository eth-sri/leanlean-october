module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainProfileControl
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeDetectorPlainUnmarkedField

open CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorEnergyInitialState

def radialSupportUpper  := Classical.choose radialMajorant_support_bound

theorem radialSupportUpper_spec : 0<radialSupportUpper ∧
    Function.support radialMajorant ⊆Set.Iic radialSupportUpper :=
  Classical.choose_spec radialMajorant_support_bound

lemma unmarked_power_eq (U m e:ℝ)(hU:1≤U):
    U^(max 1 (2*m)+e)=max U ((U^m)^2)*U^e := by
  have hpos := zero_lt_one.trans_le hU
  rw [Real.rpow_add hpos]
  congr 1
  rw [show (U^m)^2=U^(2*m) by
      rw [←Real.rpow_natCast,←Real.rpow_mul hpos.le]
      ring]
  by_cases hm:1≤2*m
  · rw [max_eq_right hm,max_eq_right]
    simpa  using Real.rpow_le_rpow_of_exponent_le hU hm
  · have hm' := le_of_not_ge hm
    rw [max_eq_left hm',max_eq_left]
    · exact Real.rpow_one U
    · simpa  using Real.rpow_le_rpow_of_exponent_le hU hm'
