module

public import OAI.NumberTheory.DirichletL.Energy.CanonicalReferencePaid

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyChildEnvelopeFitting

open HeckeFamily CenteredMomentFiniteProfileExceptional QuadraticInitialBound CenteredMomentSecondNonexceptionalChosenBlock

local notation "O" => HeckeFamily.O

variable {a b : ℝ} (Cc C₀ C₁ : ℝ) (p : Profiles a b) (T : Finset (ℕ×ℕ))

section
variable (height : ℝ) (degree : ℕ) (Z exponent : ℝ)

def coefficient :=
  Cc*(C₀+C₁)*diagonalControl CenteredMomentFirstAmplificationChoice.ballProfile*
    p.control T ^2*(1+height)^degree*Z^exponent

lemma coefficient_nonneg(hC:0≤Cc)(h₀:0≤C₀)(h₁:0≤C₁)
    (hH:0≤height)(hZ:0≤Z):0≤coefficient Cc C₀ C₁ p T height degree Z exponent:=by
  unfold coefficient
  have hd:=diagonalControl_nonneg CenteredMomentFirstAmplificationChoice.ballProfile
  positivity

end

theorem paid_rhs_fit
    (R C:Ideal O)(hR:R≠0)(hC:C≠0)(τ)(Q:Ideal O)(dyad)
    (v height)(degree)(Z BR BC εmask exponent loss reference ratio)
    (hCc:0≤Cc)(h₀:0≤C₀)(h₁:0≤C₁)(hH:0≤height)(hZ:1≤Z)(hε:0≤εmask)
    (hRN:(R.absNorm:ℝ)≤Z^BR)(hCN:(C.absNorm:ℝ)≤Z^BC)
    (hloss:exponent≤loss)(href:0≤reference)(hratio:0≤ratio):
    Cc*((R*C).radical.absNorm:ℝ)^εmask*(C₀+C₁)*
      diagonalControl (canonicalRadial τ Q dyad).profile* p.control T ^2*
      (1+(|v|+height))^degree*reference*ratio^((1:ℝ)/6)*Z^exponent≤
    coefficient Cc C₀ C₁ p T height degree Z ((BR+BC)*εmask+loss)*
      reference*ratio^((1:ℝ)/6)*(1+‖v‖)^(2*degree) :=by
  have hZ0 := zero_lt_one.trans_le hZ
  have hr:=show ((R*C).radical.absNorm:ℝ)^εmask≤Z^((BR+BC)*εmask) by
      have hRC:R*C≠0:=mul_ne_zero hR hC
      rw [Real.rpow_mul hZ0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) ((show ((R*C).radical.absNorm:ℝ)≤(R*C).absNorm by
          exact_mod_cast Nat.le_of_dvd
            (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hRC))
            (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr (Ideal.le_radical (I:=R*C))))).trans (by
          rw [map_mul,Nat.cast_mul,Real.rpow_add hZ0]
          gcongr)) hε
  have ht:=show (1+(|v|+height))^degree≤(1+height)^degree*(1+‖v‖)^(2*degree) by
      have hp:=pow_le_pow_left₀ (by positivity:0≤1+(|v|+height)) (show 1+(|v|+height)≤(1+height)*(1+‖v‖) by
          rw [Real.norm_eq_abs]
          nlinarith [mul_nonneg hH (abs_nonneg v)]) degree
      rw [mul_pow] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by simp) (by omega)) (by positivity))
  have hp:=Real.rpow_le_rpow_of_exponent_le hZ hloss
  have hd:=diagonalControl_nonneg CenteredMomentFirstAmplificationChoice.ballProfile
  change Cc* (R*C).radical.absNorm ^εmask*(C₀+C₁)*
    diagonalControl CenteredMomentFirstAmplificationChoice.ballProfile* p.control T ^2*
    (1+(|v|+height))^degree*reference*ratio^(1/6)*Z^exponent≤_
  calc
    _≤Cc*Z^((BR+BC)*εmask)*(C₀+C₁)*
      diagonalControl CenteredMomentFirstAmplificationChoice.ballProfile* p.control T ^2*
      ((1+height)^degree*(1+‖v‖)^(2*degree))*reference*ratio^((1:ℝ)/6)*Z^loss:=by
        gcongr
    _=_:=by
      unfold coefficient
      rw [Real.rpow_add hZ0]
      ring
