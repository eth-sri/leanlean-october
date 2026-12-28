module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

public section

namespace OAI.SevenEighths.CenteredMomentSourceInputTailSeed

lemma paid_seed_term (Z Bseed saving seedNorm A : ℝ) (hZ : 0<Z)
    (hs : 0<seedNorm) (hcap : seedNorm≤Z^Bseed) (hA : 0≤A) :
    A*Z^(-(saving+Bseed))≤A*Z^(-saving)/seedNorm := by
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (by
        apply (le_div_iff₀ hs).mpr
        calc
          _≤_ :=
            mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hZ.le _)
          _=_ := by rw [←Real.rpow_add hZ];simp) hA
