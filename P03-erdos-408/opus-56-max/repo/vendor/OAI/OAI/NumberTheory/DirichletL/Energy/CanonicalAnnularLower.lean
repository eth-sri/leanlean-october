module

public import OAI.NumberTheory.DirichletL.Energy.CanonicalAnnularPower

public section

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalAnnularLower

open HeckeFamily CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstAmplificationChoice CenteredMomentPrimeElements CenteredMomentSectorLocalization

local notation "Ray"=>RayFourExpansion.RayCharacter

lemma exceptional_cap_antitone (Z r s:ℝ)(hZ:1≤Z)(hrs:r≤s):
    Z^(-2*max s 0/3)≤Z^(-2*max r 0/3):=by
  apply Real.rpow_le_rpow_of_exponent_le hZ
  grind

lemma main_powers_antitone (q Z K ell deficit paid saving r s)
    (hZ:1≤Z)(hK:0≤K)(hrs:r≤s):
    ∀j,mainPowers q Z K ell deficit paid saving s j≤mainPowers q Z K ell deficit paid saving r j :=by
  intro j
  fin_cases j <;> simp only [mainPowers,Matrix.cons_val,Fin.reduceFinMk,le_refl]
  exact mul_le_mul_of_nonneg_left (exceptional_cap_antitone Z r s hZ hrs) (Real.rpow_nonneg hK _)

lemma error_powers_antitone (p)(k)(q Z K deficit paid saving r s)
    (hZ:1≤Z)(hK:0≤K)(hrs:r≤s):
    ∀j,errorPowers p k q Z K deficit paid saving s j≤errorPowers p k q Z K deficit paid saving r j :=by
  intro j
  fin_cases j <;> simp only [errorPowers,Matrix.cons_val,Fin.reduceFinMk,le_refl]
  exact mul_le_mul_of_nonneg_left (exceptional_cap_antitone Z r s hZ hrs) (Real.rpow_nonneg hK _)

lemma source_coefficients_mono (P)(mainFactor)(hf:0≤mainFactor)
    (am bm)(ae be)(alpha)
    (hm:∀j,am j≤bm j)(he:∀p i χ j,ae p i χ j≤be p i χ j):
    ∀j,sourceCoefficients P mainFactor am ae alpha j≤sourceCoefficients P mainFactor bm be alpha j :=by
  intro j
  unfold sourceCoefficients
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (mul_le_mul_of_nonneg_left (hm j) hf)
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (by positivity) (CenteredMomentAmplificationErrorEnergy.localErrorCost_nonneg p (errorIndex i)))
  apply Finset.sum_le_sum
  intro χ _
  exact mul_le_mul_of_nonneg_right (he p i χ j)
    (Real.rpow_nonneg (pow_nonneg (by unfold normValue;positivity) _) _)
