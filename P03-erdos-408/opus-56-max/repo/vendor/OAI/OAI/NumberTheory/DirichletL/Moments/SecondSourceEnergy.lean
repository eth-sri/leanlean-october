module

public import OAI.NumberTheory.DirichletL.Moments.FirstSectorEnergy
public import OAI.NumberTheory.DirichletL.Moments.OriginalChildEnergy
public import OAI.NumberTheory.DirichletL.Moments.HeckeColumnWindow

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondSourceEnergy

open HeckeFamily CenteredMomentLiveDomain CenteredMomentHeckeColumnWindow

local notation "O" => ActualEisensteinCubic.O

def secondSourceKernel (I J) (W : 𝓢(ℝ,ℂ)) (K)  :=
  ∑' h : O, primaryGaussRow I h*star (primaryGaussRow J h) *
    W (‖ConcreteTraceCRT.eisEmbedding h‖^2/K)

theorem heightCoeff_mul (τ) (t) (I J) :
    heightCoeff τ t (I*J)=heightCoeff τ t I*heightCoeff τ t J := by
  simp only [heightCoeff,map_mul,Nat.cast_mul,show ((Ideal.absNorm I:ℂ)* Ideal.absNorm J)^(Complex.I*t)= Ideal.absNorm I ^(Complex.I*t)* Ideal.absNorm J ^(Complex.I*t) by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm I))
        (Nat.cast_nonneg (Ideal.absNorm J)) (Complex.I*t)]
  ring
