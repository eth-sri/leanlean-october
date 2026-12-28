module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicScale
public import OAI.NumberTheory.DirichletL.Hecke.DyadicTailBudget

public section

namespace OAI.SevenEighths.HeckeDyadic

open HeckeFamily HeckeReciprocalGrowth HeckeLogarithmic

variable (χ : Character) (U H : ℝ)

theorem presentation_cost (ε : ℝ)
    (hQ : χ.modulus.absNorm ≤U) (hH : 0≤H) (hε : 0≤ε) (hε' : ε≤1) :
    presentationComplexity χ H ^ε≤2*U^(2*ε)*(3+H)^2 := by
  have hU : 1≤U := (HeckeLogarithmicInput.modulus_norm_ge_one χ).trans hQ
  have hc := presentationComplexity_le_of_modulus_le χ U H hQ
  rw [abs_of_nonneg hH] at hc
  have hp := Real.rpow_le_rpow (by unfold presentationComplexity complexity; positivity) hc hε
  rw [show (2*U^2*(3+H)^2)^ε=2^ε*U^(2*ε)*(3+H)^(2*ε) by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num) (by positivity)]
      simp only [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤U),
        ←Real.rpow_mul (by linarith : 0≤3+H),Nat.cast_ofNat]] at hp
  exact hp.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hε') (Real.rpow_nonneg (by linarith) _))
    (by
        rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)) (Real.rpow_nonneg (by linarith) _) (by positivity))

theorem positive_central_cost (a e ε η r : ℝ)
    (hQ : χ.modulus.absNorm ≤U) (hH : 0≤H) (hε : 0≤ε) (hε' : ε≤1)
    (hheight : (3+H)^4≤U^η) :
    (U^r)^(a+6*e-1/2)* presentationComplexity χ H ^ε≤
      2*U^((a-1/2+6*e)*r+2*ε+η) := by
  have hU := lt_of_lt_of_le zero_lt_one ((HeckeLogarithmicInput.modulus_norm_ge_one χ).trans hQ)
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left ((presentation_cost χ U H ε hQ hH hε hε').trans
        (mul_le_mul_of_nonneg_left (by
            apply le_trans _ hheight
            exact pow_le_pow_right₀ (by linarith) (by decide)) (by positivity))) (by positivity)
    _ = _ := by
      rw [show (U^r)^(a+6*e-1/2)=U^((a-1/2+6*e)*r) by
          rw [←Real.rpow_mul hU.le]
          congr 1
          ring, Real.rpow_add hU,Real.rpow_add hU]
      ring
