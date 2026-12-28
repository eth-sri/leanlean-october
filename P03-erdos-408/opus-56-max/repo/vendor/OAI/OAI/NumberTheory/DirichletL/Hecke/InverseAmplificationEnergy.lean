module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationMask

public section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic

theorem prime_column_energy (χ ψ) (P)
    (hm : idealCoeff ψ=IdealEuler.deletePrimes {P} (idealCoeff χ))
    (W) (a b) (ha : 0<a) (hWs : Function.support W⊆Icc a b)
    (hW : ContDiff ℝ ∞ W) (D σ freq) (hD : 0<D) :
    ‖polynomial χ true W D σ freq‖^2≤
      2*(‖polynomial ψ true W D σ freq‖^2+
        ‖polynomial ψ true W (D/ P.val.absNorm) σ freq‖^2) := by
  have hN : (1 : ℝ)≤P.val.absNorm := by
    exact_mod_cast (SmoothMobiusCorrection.prime_norm_two_le P).trans' (by norm_num)
  have hNp : (0 : ℝ)<P.val.absNorm := by linarith
  rw [show polynomial χ true W D σ freq=polynomial ψ true W D σ freq- idealCoeff χ P.val*(P.val.absNorm : ℂ)^(-(1/2 : ℂ))* polynomial ψ true W (D/(P.val.absNorm : ℝ)) σ freq by
      let N : ℝ := P.val.absNorm
      have hN : 0<N := by
        dsimp [N]
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
      have hc : 1< 2-σ +σ := by linarith
      have he (t : ℝ) : integrand χ true W D σ freq (((2-σ : ℝ) : ℂ)+t*I)=
          integrand ψ true W D σ freq (((2-σ : ℝ) : ℂ)+t*I)-
          idealCoeff χ P.val*(N : ℂ)^(-(1/2 : ℂ)) *
            integrand ψ true W (D/N) σ freq ((2-σ : ℝ)+t*I) := by
        let w : ℂ := (2-σ : ℝ)+t*I +shift σ freq
        have hr := show series χ true w=(1-idealCoeff χ P.val*(P.val.absNorm : ℂ)^(-w))*series ψ true w by
            have hs : 1<w.re := (show 1<w.re by
                  dsimp [w]
                  simp)
            have hL : LFunction ψ w=LFunction χ w*(1-idealCoeff χ P.val*P.val.absNorm^(-w)) := by
              rw [LFunction_eq_series ψ hs,LFunction_eq_series χ hs,hm,
                IdealEuler.series_deletePrimes {P} (idealCoeff χ) (idealCoeff_norm_le_one χ) w hs]
              simp only [Finset.prod_singleton]
              change IdealEuler.series (idealCoeff χ) w *
                (1-idealCoeff χ P.val*CubicEisenstein.fullIdealWeight w P.val)=_
              rw [CubicEisenstein.fullIdealWeight,ite_eq_right P.property.ne_zero]
            have h0 : w≠0 := by intro h; norm_num [h] at hs
            have h1 : w≠1 := by intro h; norm_num [h] at hs
            simp only [series,ite_true,HeckeReciprocal.reciprocal_eq_inv χ h0 h1,
              HeckeReciprocal.reciprocal_eq_inv ψ h0 h1]
            have hχ := LFunction_ne_zero_of_one_lt_re χ hs
            have hψ := LFunction_ne_zero_of_one_lt_re ψ hs
            grind
        have hp := show (D : ℂ)^(w-(1/2 : ℂ))*(N : ℂ)^(-w)= (N : ℂ)^(-(1/2 : ℂ))*((D/N : ℝ) : ℂ)^(w-(1/2 : ℂ)) by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hD hN).ne'), ←Complex.ofReal_log hD.le,←Complex.ofReal_log hN.le,
              ←Complex.ofReal_log (div_pos hD hN).le,Real.log_div hD.ne' hN.ne', ←Complex.exp_add,←Complex.exp_add]
            congr 1
            push_cast
            ring
        unfold integrand
        rw [hr]
        change mellin W _*(D : ℂ)^(w-(1/2 : ℂ))*
          ((1-idealCoeff χ P.val*(N : ℂ)^(-w))*series ψ true w)=_
        grind
      have hI := integrand_vertical_integrable ψ true W a b ha hWs hW D (2-σ) σ freq hD hc
      have hJ := integrand_vertical_integrable ψ true W a b ha hWs hW (D/N) (2-σ) σ freq (div_pos hD hN) hc
      rw [polynomial_mellin χ true W a b ha hWs hW D (2-σ) σ freq hD hc,
        polynomial_mellin ψ true W a b ha hWs hW D (2-σ) σ freq hD hc,
        polynomial_mellin ψ true W a b ha hWs hW (D/P.val.absNorm) (2-σ) σ freq (div_pos hD hN) hc]
      change 1/(2*Real.pi) * ∫ t : ℝ, integrand χ true W D σ freq ((2-σ : ℝ)+t*I) =_
      simp_rw [he]
      rw [MeasureTheory.integral_sub hI (hJ.const_mul _),MeasureTheory.integral_const_mul]
      change _= 1/(2*Real.pi) *(∫ t : ℝ, integrand ψ true W D σ freq ((2-σ : ℝ)+t*I))-
        idealCoeff χ P.val*N^(-(1/2))*
          (1/(2*Real.pi) * ∫ t : ℝ, integrand ψ true W (D/N) σ freq ((2-σ : ℝ)+t*I))
      ring]
  have hn := norm_sub_le (polynomial ψ true W D σ freq)
    (idealCoeff χ P.val*(P.val.absNorm : ℂ)^(-(1/2 : ℂ))*polynomial ψ true W (D/(P.val.absNorm : ℝ)) σ freq)
  rw [norm_mul] at hn
  nlinarith [norm_nonneg (polynomial ψ true W D σ freq- idealCoeff χ P.val*(P.val.absNorm : ℂ)^(-(1/2 : ℂ))*polynomial ψ true W (D/P.val.absNorm) σ freq), sq_nonneg (‖polynomial ψ true W D σ freq‖- ‖polynomial ψ true W (D/P.val.absNorm) σ freq‖), mul_le_of_le_one_left (norm_nonneg (polynomial ψ true W (D/(P.val.absNorm : ℝ)) σ freq)) (show ‖idealCoeff χ P.val*(P.val.absNorm : ℂ)^(-(1/2 : ℂ))‖≤1 by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (idealCoeff_norm_le_one χ P.val)).trans (by
            change ‖((P.val.absNorm : ℝ) : ℂ)^(-(1/2 : ℂ))‖≤1
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hNp]
            norm_num
            exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)))]
