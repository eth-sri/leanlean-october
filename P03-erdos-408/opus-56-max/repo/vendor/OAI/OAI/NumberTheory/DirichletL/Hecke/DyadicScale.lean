module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicReflectedPointwise

public section

namespace OAI.SevenEighths.HeckeDyadic

open HeckeFamily HeckeDeletionBounds HeckeReciprocalGrowth HeckeLogarithmic

variable (χ : Character)

theorem radical_norm_le_modulus :
    ((radical χ.modulus).absNorm : ℝ)≤χ.modulus.absNorm := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot))
    (map_dvd Ideal.absNorm (by
        unfold radical SmoothMobiusCorrection.primeProduct
        rw [SmoothMobiusCorrection.prod_primeSet χ.modulus (fun J => J)]
        exact IdealMobiusDivisorSum.support_product_dvd χ.modulus_ne_bot (Finset.Subset.refl _)))

theorem presentationComplexity_le_of_modulus_le (U H : ℝ)
    (hQ : (χ.modulus.absNorm : ℝ)≤U) :
    presentationComplexity χ H≤2*U^2*(3+|H|)^2 := by
  have hR := (radical_norm_le_modulus χ).trans hQ
  have hU : 0≤U := by linarith
  unfold presentationComplexity complexity
  calc
    _ ≤ U*(2*U*(3+|H|)^2) := by gcongr
    _ = _ := by ring
