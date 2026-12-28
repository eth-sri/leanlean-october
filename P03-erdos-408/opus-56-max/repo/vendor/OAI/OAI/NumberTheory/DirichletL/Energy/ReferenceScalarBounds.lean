module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors

public section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceScalarBounds

open CenteredMomentEnergyState CenteredMomentNaturalRowSource

section
variable {Z Bmask bΦ : ℝ} (s : NaturalState Z Bmask bΦ)

lemma radical_power(d)(hd:0≤d):
    s.puncture.radical.absNorm ^d≤Z^(Bmask*d) :=by
  have hh:=Real.rpow_le_rpow (Nat.cast_nonneg _) s.radical_bound hd
  simpa only [←Real.rpow_mul (zero_lt_one.trans_le s.base_ge_one).le] using hh

lemma conductor_power
    (Mcap d)(hs:s.width≤Mcap)(hd:0≤d):
    max 1 (fixedConductorFactor *bΦ*Z^s.width) ^d≤
      max 1 (fixedConductorFactor *bΦ) ^d*Z^(Mcap*d) :=by
  have hZ:0<Z:=zero_lt_one.trans_le s.base_ge_one
  have hz:1≤Z^Mcap:=Real.one_le_rpow s.base_ge_one (s.width_nonneg.trans hs)
  have hc:1≤max 1 (fixedConductorFactor*bΦ):=le_max_left _ _
  have hh:=Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) (show max 1 (fixedConductorFactor*bΦ*Z^s.width)≤ max 1 (fixedConductorFactor*bΦ) *Z^Mcap by
      apply max_le
      · nlinarith
      · apply le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hZ.le _))
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.base_ge_one hs)
          (zero_le_one.trans hc)) hd
  rwa [Real.mul_rpow (zero_le_one.trans hc) (Real.rpow_nonneg hZ.le _),←Real.rpow_mul hZ.le] at hh

end

lemma log_interval (Z L d)(hZ:1≤Z)(hL:0≤L)(hd:0<d):
    1+2*(L*Real.log Z)≤(1+2*L/d)*Z^d :=by
  have hone:=Real.one_le_rpow hZ hd.le
  have hh:=mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (zero_le_one.trans hZ) hd) (show 0≤2*L by positivity)
  grind
