module

public import OAI.NumberTheory.DirichletL.Detector.GaussianPartition

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss

variable (Z : ℝ) (j : ℕ) (y : ℝ)

def gaussianDyadicProfile  :=
  gaussianAnnulus y*gaussianMellinProfile (2 ^j*y/Z)/ Real.sqrt y

lemma gaussianDyadicProfile_Vstar (hy : 0<y) :
    Vstar (gaussianDyadicProfile Z j) y=
      gaussianAnnulus y*gaussianMellinProfile (2 ^j*y/Z) := by
  have h : (Real.sqrt y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  simp only [Vstar,gaussianDyadicProfile]
  field_simp
