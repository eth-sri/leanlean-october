module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierActual
public import OAI.NumberTheory.DirichletL.Hecke.DyadicSource

@[expose] public noncomputable section

namespace OAI

open Set Complex

namespace SevenEighths.HeckeDetectorDyadicBridge

open HeckeFamily HeckeDyadic HeckeDetectorFourier

lemma norm_phase (x D : ℝ) (hx : 0<x) (hD : 0<D) (s : ℂ) (t) :
    (x : ℂ)^(-s)*FourierBridge.logPhase t (Real.log (x/D)) =
      (D : ℂ)^(-s)*((x/D : ℝ) : ℂ)^(-HeckeDyadic.shift s.re (2*Real.pi*t-s.im)) := by
  have hxD := div_pos hx hD
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxD.ne'), ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hD.le,
    ← Complex.ofReal_log hxD.le]
  unfold FourierBridge.logPhase HeckeDyadic.shift
  rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hx.ne' hD.ne']
  congr 1
  rw [show s=s.re+s.im*I by simp]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, add_zero, add_im, mul_im, mul_one, zero_add]
  push_cast
  ring

section
variable (χ : Character) (inverse : Bool) (W : ℝ→ℂ) (D : ℝ)

lemma polynomial_eq_finite (σ freq) (S)
    (hcover : ∀ J, J≠0 → W (J.absNorm /D)≠0 → J∈S) :
    polynomial χ inverse W D σ freq =
      D ^(-(1/2 : ℂ))*∑ J∈S,
        coefficient χ inverse J*W (J.absNorm /D)*
          (J.absNorm /D : ℝ) ^(-HeckeDyadic.shift σ freq) := by
  unfold polynomial
  congr 1
  let f : Ideal O→ℂ := fun J => coefficient χ inverse J*W ((J.absNorm : ℝ)/D)*
    ((J.absNorm : ℝ)/D : ℝ)^(-HeckeDyadic.shift σ freq)
  have he := tsum_subtype_eq_of_support_subset (show Function.support f ⊆ {J : Ideal O | J≠0} by
      intro J hJ hzero
      subst J
      apply hJ
      dsimp only [f]
      rw [coefficient_zero, zero_mul, zero_mul])
  apply he.trans
  apply tsum_eq_sum
  intro J hJ
  by_cases hj : J=0
  · subst J
    dsimp only [f]
    rw [coefficient_zero, zero_mul, zero_mul]
  grind

theorem phase_sum_eq_polynomial (hD : 0<D) (s) (t) (S)
    (hS : ∀ J∈S, J≠0)
    (hcover : ∀ J, J≠0 → W (J.absNorm /D)≠0 → J∈S) :
    ∑ J∈S, coefficient χ inverse J* J.absNorm ^(-s)*
      W (J.absNorm /D)*FourierBridge.logPhase t (Real.log (J.absNorm /D)) =
      D ^((1/2 : ℂ)-s)*polynomial χ inverse W D s.re (2*Real.pi*t-s.im) := by
  rw [polynomial_eq_finite χ inverse W D s.re _ S hcover,
    ← mul_assoc, show (D : ℂ)^((1/2 : ℂ)-s)*(D : ℂ)^(-(1/2 : ℂ))=(D : ℂ)^(-s) by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
        congr 1
        ring, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hp := norm_phase J.absNorm D (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hS J hJ))) hD s t
  simp only [Complex.ofReal_natCast] at hp
  grind

end

def inverseProfile (V W : ℝ→ℂ) (Dstar D x)  :=
  V (D*x/Dstar)*W x

lemma weighted_eq (χ) (s) (J : Ideal O) (hJ : J≠0) :
    IdealEuler.weighted (idealCoeff χ) s J=idealCoeff χ J*(J.absNorm : ℂ)^(-s) := by
  simp only [IdealEuler.weighted, IdealEuler.normWeight, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight, ite_eq_right hJ]

lemma normalization_norm (D : ℝ) (hD : 0<D) (s) :
    ‖(D : ℂ)^((1/2 : ℂ)-s)‖=D^(1/2-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
  congr 1
  simp

theorem pair_phase_norm (χ) (V W₁ W₂) (Dstar D N)
    (hD : 0<D) (hN : 0<N) (s) (t) (S R)
    (hS : ∀ J∈S, J≠0) (hR : ∀ J∈R, J≠0)
    (hcoverS : ∀ J, J≠0 → inverseProfile V W₁ Dstar D (J.absNorm /D)≠0 → J∈S)
    (hcoverR : ∀ J, J≠0 → W₂ (J.absNorm /N)≠0 → J∈R) :
    ‖phasePolynomial S (inverseCoefficient χ V W₁ Dstar D s)
        (fun J => Real.log (J.absNorm /D)) t‖ *
      ‖phasePolynomial R (plainCoefficient χ W₂ N s)
        (fun J => Real.log (J.absNorm /N)) t‖ =
      D^(1/2-s.re)*N^(1/2-s.re)*
        (‖polynomial χ true (inverseProfile V W₁ Dstar D) D s.re (2*Real.pi*t-s.im)‖ *
         ‖polynomial χ false W₂ N s.re (2*Real.pi*t-s.im)‖) := by
  rw [show phasePolynomial S (inverseCoefficient χ V W₁ Dstar D s) (fun J => Real.log ((J.absNorm : ℝ)/D)) t = (D : ℂ)^((1/2 : ℂ)-s)* polynomial χ true (inverseProfile V W₁ Dstar D) D s.re (2*Real.pi*t-s.im) by
      rw [← phase_sum_eq_polynomial χ true (inverseProfile V W₁ Dstar D) D hD s t S hS hcoverS]
      unfold phasePolynomial
      apply Finset.sum_congr rfl
      intro J hJ
      rw [inverseCoefficient, weighted_eq χ s J (hS J hJ), show inverseProfile V W₁ Dstar D (↑(Ideal.absNorm J) /D)=V (↑(Ideal.absNorm J) /Dstar)*W₁ (↑(Ideal.absNorm J) /D) by
          unfold inverseProfile
          congr 2
          field_simp]
      simp only [coefficient, ite_true]
      ring,
    show phasePolynomial R (plainCoefficient χ W₂ N s) (fun J => Real.log ((J.absNorm : ℝ)/N)) t = (N : ℂ)^((1/2 : ℂ)-s)*polynomial χ false W₂ N s.re (2*Real.pi*t-s.im) by
        rw [← phase_sum_eq_polynomial χ false W₂ N hN s t R hR hcoverR]
        unfold phasePolynomial
        apply Finset.sum_congr rfl
        intro J hJ
        rw [plainCoefficient, weighted_eq χ s J (hR J hJ)]
        rfl,
    norm_mul, norm_mul, normalization_norm D hD s, normalization_norm N hN s]
  ring
