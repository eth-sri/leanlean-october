module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedPairEnergy

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentReflectedUniformPair

open EisensteinSchwartzPoisson CenteredMomentReflectedProfileMeasure

def heightScale (A n) (s t : ℝ)  := (1+s)^A/(1+‖t‖)^n

def normalizedReflected (V W) (A n) (s t x)  :=
  logWindow V x* heightScale A n s t *
    paperRadialFourier (CompletedHeight.normTwistedSource W t) (s*x)

section
variable (C : ℝ) (J : ℕ)

section
variable (v : ℝ)

def envelope  := C/(1+v^2)/(1+‖v‖)^J

lemma envelope_weight :
    envelope C J v*(1+‖v‖)^J=C/(1+v^2) := by
  unfold envelope
  field_simp

end

lemma envelope_integral :
    ∫v : ℝ,envelope C J v*(1+‖v‖)^J =C*Real.pi := by
  simp_rw [envelope_weight,div_eq_mul_inv]
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

end

lemma normalized_density_bound (A n J) (s t C) (hs : 0<s)
    (b : 𝓢(ℝ,ℂ))
    (hp : ∀v : ℝ,(1+s)^A*(1+‖v‖)^(J+2)*‖b v‖≤C*(1+‖t‖)^n) :
    ∀v,‖((heightScale A n s t :ℂ) • b) v‖≤envelope C J v := by
  intro v
  have hb := CubicReflectionKernel.weighted_two_to_cauchy (by positivity) v (show (1+‖v‖)^2*((1+‖v‖)^J*‖(((heightScale A n s t:ℝ):ℂ) • b) v‖)≤C by
      rw [smul_apply,norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (show 0<heightScale A n s t by
            unfold heightScale
            positivity).le]
      unfold heightScale
      have hh := (div_le_iff₀ (show 0<(1+‖t‖)^n by positivity)).mpr (hp v)
      convert hh using 1
      ring)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
