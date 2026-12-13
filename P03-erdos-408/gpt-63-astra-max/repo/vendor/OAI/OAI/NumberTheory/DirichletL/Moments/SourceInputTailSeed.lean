module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceInputTailSeed
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma paid_seed_power (Z Bseed saving seedNorm : ℝ) (hZ : 0<Z)
    (hs : 0<seedNorm) (hcap : seedNorm≤Z^Bseed) :
    Z^(-(saving+Bseed))≤Z^(-saving)/seedNorm := by
  apply le_div_iff₀ hs |>.mpr
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hcap <| Real.rpow_nonneg hZ.le _) <| by rw [←Real.rpow_add hZ];simp

lemma paid_seed_term (Z Bseed saving seedNorm A : ℝ) (hZ : 0<Z)
    (hs : 0<seedNorm) (hcap : seedNorm≤Z^Bseed) (hA : 0≤A) :
    A*Z^(-(saving+Bseed))≤A*Z^(-saving)/seedNorm := by
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (paid_seed_power Z Bseed saving seedNorm hZ hs hcap) hA

end OAI.SevenEighths.CenteredMomentSourceInputTailSeed
