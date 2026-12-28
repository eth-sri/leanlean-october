module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeDyadicContour
public import OAI.NumberTheory.DirichletL.Hecke.DyadicJoins
public import OAI.NumberTheory.DirichletL.Hecke.DyadicPointwise

public section

namespace OAI

open MeasureTheory Set Complex

open scoped ContDiff

namespace SevenEighths.HeckePrimeDyadic

open HeckeFamily HeckeDyadic

variable (χ : Character)

theorem horizontal_join_bound (W)
    (D σ freq l r y C K : ℝ) (n)
    (hD : 1≤D) (hlr : l≤r) (hC : 0≤C) (_hK : 0≤K)
    (hm : ∀ x ∈ Icc l r, (1+|y|)^n*‖mellin W ((x : ℂ)+y*I)‖≤C)
    (hs : ∀ x ∈ Icc l r, ‖series χ ((x : ℂ)+y*I+shift σ freq)‖≤K) :
    ‖∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+y*I)‖ ≤
      C*D^(r+σ-1/2)*K/(1+|y|)^n *|r-l| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [integrand_norm χ W D σ freq (by linarith)]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul (show ‖mellin W (x+y*I)‖≤C/(1+|y|)^n by
          apply (le_div_iff₀ (by positivity)).mpr
          grind) (show D^(x+σ-1/2)≤D^(r+σ-1/2) from Real.rpow_le_rpow_of_exponent_le hD (by grind)) (by positivity) (by positivity))
        (hs x (by grind)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem polynomial_bound_of_rectangle (hχ : χ.residue≠1)
    (W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq l r T C₂ Cn K : ℝ) (n)
    (hD : 1≤D) (hlr : l≤r) (hr : 1<r+σ) (hT : 0≤T)
    (hC₂ : 0≤C₂) (hCn : 0≤Cn) (hK : 0≤K)
    (hm₂ : ∀ t : ℝ, (1+|t|)^2*‖mellin W (l +t*I)‖≤C₂)
    (hmn : ∀ x ∈ Icc l r, ∀ t : ℝ,
      (1+|t|)^(n+2)*‖mellin W ((x : ℂ)+t*I)‖≤Cn)
    (hz : ∀ s ∈ uIcc l r ×ℂ uIcc (-T) T, LFunction χ (s+shift σ freq)≠0)
    (hs : ∀ s ∈ uIcc l r ×ℂ uIcc (-T) T,
      ‖series χ (s+shift σ freq)‖≤K) :
    ‖polynomial χ W D σ freq‖≤ 1/(2*Real.pi) *
      (C₂*D^(l+σ-1/2)*K*Real.pi +
       2*(Cn*D^(r+σ-1/2)*K/(1+T)^n)*|r-l| +
       Cn*D^(r+σ-1/2)*eulerBound (r+σ) /(1+T)^n*Real.pi) := by
  have hDp : 0<D := by linarith
  have hmem (x t : ℝ) (hx : x∈Icc l r) (ht : t∈Icc (-T) T) :
      (x : ℂ)+t*I ∈ uIcc l r ×ℂ uIcc (-T) T := by
    change ((x : ℂ)+t*I).re∈uIcc l r ∧ ((x : ℂ)+t*I).im∈uIcc (-T) T
    simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -T≤T)] using And.intro hx ht
  have hcentral := show ‖∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)‖ ≤ C₂*D^(l+σ-1/2)*K*Real.pi by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hint := integrable_inv_one_add_sq.const_mul (C₂*D^(l+σ-1/2)*K)
      calc
        _ ≤ _ := by
          apply norm_integral_le_of_norm_le hint.integrableOn
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [integrand_norm χ W D σ freq hDp]
          simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
            sub_self, add_zero]
          calc
            _ ≤ _ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (CubicReflectionKernel.weighted_two_to_cauchy (norm_nonneg _) t (hm₂ t)) (Real.rpow_nonneg hDp.le _))
                ((fun t ht => hs _ (hmem l t ⟨le_rfl,hlr⟩ ht)) t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        _ ≤ _ :=
          integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with t; positivity) hint
        _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hm (x : ℝ) (hx : x∈Icc l r) (t : ℝ) :
      (1+|t|)^n*‖mellin W ((x : ℂ)+t*I)‖≤Cn := by
    apply le_trans _ (hmn x hx t)
    gcongr
    · simp
    · omega
  have hbottom := horizontal_join_bound χ W D σ freq l r (-T) Cn K n hD hlr hCn hK
    (fun x hx => hm x hx (-T)) (fun x hx => hs _ (hmem x (-T) hx ⟨le_rfl,by linarith⟩))
  have htop := horizontal_join_bound χ W D σ freq l r T Cn K n hD hlr hCn hK
    (fun x hx => hm x hx T) (fun x hx => hs _ (hmem x T hx ⟨by linarith,le_rfl⟩))
  simp only [abs_neg,abs_of_nonneg hT,ofReal_neg] at hbottom htop
  have htail := show ‖∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ W D σ freq ((r : ℂ)+t*I)‖ ≤ Cn*D^(r+σ-1/2)*eulerBound (r+σ) /(1+T)^n*Real.pi by
      apply rapid_tail_bound _ _ T n
      · exact mul_nonneg (mul_nonneg hCn (Real.rpow_nonneg hDp.le _))
          (tsum_nonneg (fun I => mul_nonneg (IdealMangoldt.value_nonneg _) (Real.rpow_nonneg (norm_pos I).le _)))
      · exact hT
      · intro t
        rw [integrand_norm χ W D σ freq hDp]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
          sub_self, add_zero]
        calc
          _ = _ := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right ((hmn r ⟨hlr,le_rfl⟩) t) (Real.rpow_nonneg hDp.le _))
            (series_norm_le χ hr (s := r+t*I+shift σ freq) (by simp)) (norm_nonneg _) (mul_nonneg hCn (Real.rpow_nonneg hDp.le _))
  rw [show polynomial χ W D σ freq = (1/(2*Real.pi) : ℂ)* ((∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)) + I*((∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+ -T *I)) - ∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+T*I)) + ∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ W D σ freq ((r : ℂ)+t*I)) by
      rw [show polynomial χ W D σ freq = (1/(2*Real.pi) : ℂ)*∫ t : ℝ, mellin W ((r : ℂ)+t*Complex.I) * (D : ℂ)^((r : ℂ)+t*Complex.I +OAI.SevenEighths.HeckeDyadic.shift σ freq-(1/2 : ℂ)) * series χ ((r : ℂ)+t*Complex.I +OAI.SevenEighths.HeckeDyadic.shift σ freq) by
          rw [show polynomial χ W D σ freq = (D : ℂ)^(OAI.SevenEighths.HeckeDyadic.shift σ freq-(1/2 : ℂ)) * ∑' I : NonzeroIdeal, twistedCoefficient χ σ freq I * W (OAI.SevenEighths.HeckeDyadic.norm I/D) by
              have he (I : NonzeroIdeal) : summand χ W D σ freq I =
                  D^ OAI.SevenEighths.HeckeDyadic.shift σ freq * (twistedCoefficient χ σ freq I * W (OAI.SevenEighths.HeckeDyadic.norm I/D)) := by
                unfold summand twistedCoefficient
                rw [CompletedGauss.positive_quotient_cpow_neg _ _ (norm_pos I) hDp]
                ring
              unfold polynomial
              simp_rw [he]
              rw [tsum_mul_left, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hDp.ne')]
              congr 2
              ring, CompletedGauss.weightedMellin_inversion OAI.SevenEighths.HeckeDyadic.norm norm_pos
            (twistedCoefficient χ σ freq) r (by
                have hf := (IdealLogDerivative.mangoldt_weighted_summable_norm
                  (idealCoeff χ) (idealCoeff_norm_le_one χ) ((r+σ : ℝ) : ℂ)
                  (by simpa using hr)).comp_injective (Subtype.val_injective : Function.Injective
                    (fun I : NonzeroIdeal => I.val))
                convert hf using 1
                ext I
                simp only [Function.comp_apply, twistedCoefficient, coefficient, IdealEuler.weighted, IdealEuler.normWeight,
                  MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight,
                  ite_eq_right_iff.mpr (fun h => (I.property h).elim), norm_mul]
                change ‖(IdealMangoldt.value I.val : ℂ)‖ * ‖idealCoeff χ I.val‖ *
                    ‖(OAI.SevenEighths.HeckeDyadic.norm I : ℂ)^(-OAI.SevenEighths.HeckeDyadic.shift σ freq)‖ * OAI.SevenEighths.HeckeDyadic.norm I ^(-r) =
                  ‖(IdealMangoldt.value I.val : ℂ)‖ * (‖idealCoeff χ I.val‖ *
                    ‖(OAI.SevenEighths.HeckeDyadic.norm I : ℂ)^(-((r+σ : ℝ) : ℂ))‖)
                rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos I),
                  Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos I)]
                simp only [Complex.neg_re, shift_re, Complex.ofReal_re]
                rw [mul_assoc, mul_assoc, ← Real.rpow_add (norm_pos I)]
                congr 3
                ring)
            W a b ha hWs hW D hDp]
          rw [mul_left_comm, ← integral_const_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          rw [show ∑' I : NonzeroIdeal, twistedCoefficient χ σ freq I*(OAI.SevenEighths.HeckeDyadic.norm I : ℂ)^(-(↑r + ↑t * Complex.I)) = series χ (↑r + ↑t * Complex.I +OAI.SevenEighths.HeckeDyadic.shift σ freq) by
              rw [series_eq_tsum χ (by simpa using hr)]
              apply tsum_congr
              intro I
              unfold twistedCoefficient
              rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_pos I).ne')]
              congr 2
              ring]
          have he : (D : ℂ)^(OAI.SevenEighths.HeckeDyadic.shift σ freq- 1/2)*D^(r+t*Complex.I) =
              D^(r+t*Complex.I +OAI.SevenEighths.HeckeDyadic.shift σ freq- 1/2) := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hDp.ne')]
            congr 1
            ring
          grind]
      change 1/(2*Real.pi) * ∫ t : ℝ, integrand χ W D σ freq (r+t*I) = _
      rw [← integral_add_compl measurableSet_Icc
        (by
            apply (((CompletedGauss.compactMellin_vertical_integrable W a b ha hWs hW r).norm).mul_const (D^(r+σ-1/2)*eulerBound (r+σ))).mono'
              (show Continuous (fun t : ℝ => integrand χ W D σ freq ((r : ℂ)+t*I)) by
                  apply continuous_iff_continuousAt.mpr
                  intro t
                  apply (integrand_differentiableAt χ W a b ha hWs hW D σ freq hDp
                    (series_differentiableAt_right χ (by simpa using hr))).continuousAt.comp
                  fun_prop).aestronglyMeasurable
            apply ae_of_all
            intro t
            rw [integrand_norm χ W D σ freq hDp]
            simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
              sub_self, add_zero]
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_left
              (series_norm_le χ hr (by simp))
            positivity), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T≤T)]
      rw [show ∫ t : ℝ in -T..T, integrand χ W D σ freq ((r : ℂ)+t*I) = (∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)) + I*((∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+ -T *I)) - ∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+T*I)) by
          have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
            (integrand χ W D σ freq) (l+ -T *I) (r+T*I)
            (by simpa using (by
                intro s hs
                exact (integrand_differentiableAt χ W a b ha hWs hW D σ freq hDp
                  (by
                      have h := (LFunction_entire_nonprincipal χ hχ).analyticAt (s + OAI.SevenEighths.HeckeDyadic.shift σ freq)
                      exact (h.deriv.neg.div h (hz s hs)).differentiableAt)).differentiableWithinAt))
          have hh := congrArg (fun z => -I*z) (by simpa [smul_eq_mul] using h)
          ring_nf at hh ⊢
          simp only [I_sq] at hh
          linear_combination hh],
    norm_mul, show ‖(1/(2*Real.pi) : ℂ)‖= 1/(2*Real.pi) by simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_four_sides _ _ _ _).trans (by linarith)
