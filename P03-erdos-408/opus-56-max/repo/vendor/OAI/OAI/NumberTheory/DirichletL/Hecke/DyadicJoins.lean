module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicEstimates

public section

namespace OAI

open Set Complex

namespace SevenEighths.HeckeDyadic

open HeckeFamily

theorem horizontal_join_bound (χ) (inverse) (W)
    (D σ freq l r y C K : ℝ) (n)
    (hD : 1≤D) (hlr : l≤r) (hC : 0≤C) (_hK : 0≤K)
    (hm : ∀ x ∈ Icc l r, (1+|y|)^n*‖mellin W ((x : ℂ)+y*I)‖≤C)
    (hs : ∀ x ∈ Icc l r, ‖series χ inverse ((x : ℂ)+y*I+shift σ freq)‖≤K) :
    ‖∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+y*I)‖ ≤
      C*D^(r+σ-1/2)*K/(1+|y|)^n *|r-l| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [integrand_norm χ inverse W D σ freq (by linarith)]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul (show ‖mellin W (x+y*I)‖≤C/(1+|y|)^n by
          apply (le_div_iff₀ (by positivity)).mpr
          grind) (show D^(x+σ-1/2)≤D^(r+σ-1/2) from Real.rpow_le_rpow_of_exponent_le hD (by grind)) (by positivity) (by positivity))
        (hs x (by grind)) (norm_nonneg _) (by positivity)
    _ = _ := by ring
