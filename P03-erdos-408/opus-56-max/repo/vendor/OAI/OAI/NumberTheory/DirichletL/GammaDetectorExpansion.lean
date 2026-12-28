module

public import OAI.NumberTheory.DirichletL.GammaZeroDetector
public import OAI.NumberTheory.DirichletL.Hecke.DetectorWitnessArithmetic
public import Mathlib.Analysis.MellinInversion

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Filter Complex

namespace SevenEighths.GammaDetectorExpansion

open GammaZeroDetector HeckeFamily

section
variable (t : ℝ)

def line  := 2+t*I

@[simp] theorem line_re : (line t).re = 2 := by simp [line]

@[simp] theorem line_im : (line t).im = t := by simp [line]

end

theorem gamma_line_integrable : Integrable (fun t => Gamma (line t)) := by
  obtain ⟨C,hC,hbound⟩ := gamma_rapid_bound 2 2 (by norm_num) 2
  apply (integrable_inv_one_add_sq.const_mul C).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    exact fun t => (gamma_differentiableAt_right (by simp)).continuousAt.comp
      (by unfold line; fun_prop)
  · filter_upwards [] with t
    have hb := hbound (line t) (by simp) (by simp)
    simp only [line_im] at hb
    have hp : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [sq_abs t, abs_nonneg t]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith

theorem gamma_mellin_inverse {x : ℝ} (hx : 0 < x) :
    ((2*Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, x ^(-line t)*Gamma (line t) = Complex.exp (- x) := by
  let f : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ)
  have hm (s : ℂ) (hs : 0 < s.re) : mellin f s = Gamma s := by
    rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  have hline (t : ℝ) : mellin f (line t) = Gamma (line t) := hm _ (by simp)
  have hi := mellinInv_mellin_eq 2 f hx (show MellinConvergent f (2 : ℂ) by
      simpa only [MellinConvergent, f, smul_eq_mul, mul_comm] using
        GammaIntegral_convergent (by norm_num : 0 < (2 : ℂ).re)) (by
      change Integrable (fun t : ℝ => mellin f (line t))
      simpa only [hline] using gamma_line_integrable) (by fun_prop)
  change (1/(2*Real.pi)) • ∫ t : ℝ, (x : ℂ)^(-line t) • mellin f (line t) = f x at hi
  simp_rw [hline] at hi
  simp only [smul_eq_mul, f, ofReal_exp, ofReal_neg] at hi
  convert hi using 1; simp

section
variable (a : ℂ)

def gammaTerm (N : ℝ) (ρ) (Y t : ℝ)  :=
  Y ^ line t *Gamma (line t)*a* N ^(-(ρ+line t))

section
variable {N Y : ℝ} (hN : 0 < N) (hY : 0 < Y) (ρ : ℂ)
include hN hY

theorem gammaTerm_separate (t) :
    gammaTerm a N ρ Y t = a* N ^(-ρ) *
      ((N/Y : ℝ) ^(-line t)*Gamma (line t)) := by
  rw [gammaTerm, neg_add, cpow_add _ _ (ofReal_ne_zero.mpr hN.ne'),
    ofReal_div, div_cpow_ofReal_nonneg hN.le hY.le, cpow_neg Y, div_inv_eq_mul]
  ring

theorem gammaTerm_integral :
    ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, gammaTerm a N ρ Y t =
      a* N ^(-ρ)*Complex.exp (- N / Y) := by
  simp_rw [gammaTerm_separate a hN hY ρ]
  rw [integral_const_mul]
  calc
    _ = a*N^(-ρ) *(((2*Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, ((N/Y : ℝ) : ℂ)^(-line t)*Gamma (line t)) := by ring
    _ = _ := by rw [gamma_mellin_inverse (div_pos hN hY)]; push_cast; ring

end

end

@[simp] theorem gammaTerm_zero (N : ℝ) (ρ : ℂ) (Y t : ℝ) : gammaTerm 0 N ρ Y t = 0 := by
  simp [gammaTerm]

section
variable (a : ℂ) {N Y : ℝ} (hN : 0 < N) (hY : 0 < Y) (ρ : ℂ)
include hN hY

theorem gammaTerm_norm (t) :
    ‖gammaTerm a N ρ Y t‖ = Y^2 * (‖a‖*N^(-(ρ.re+2))) * ‖Gamma (line t)‖ := by
  simp only [gammaTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hY,
    norm_cpow_eq_rpow_re_of_pos hN, neg_re, add_re, line_re, Real.rpow_two]
  ring

theorem gammaTerm_integrable :
    Integrable (gammaTerm a N ρ Y) := by
  apply (gamma_line_integrable.norm.const_mul (Y^2*(‖a‖*N^(-(ρ.re+2))))).mono'
  · apply Continuous.aestronglyMeasurable
    have hl : Continuous line := by unfold line; fun_prop
    exact ((((differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hY.ne'))).continuous.comp hl).mul (by
        apply continuous_iff_continuousAt.mpr
        intro t
        exact (gamma_differentiableAt_right (by simp)).continuousAt.comp hl.continuousAt)).mul continuous_const).mul ((((differentiable_const ρ).add differentiable_id).neg.const_cpow
          (Or.inl (ofReal_ne_zero.mpr hN.ne'))).continuous.comp hl)
  · exact ae_of_all _ (fun t => (gammaTerm_norm a hN hY ρ t).le)

end

theorem gamma_expansion {ι } [Countable ι] (a : ι → ℂ) (N : ι → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hzero : ∀ i, N i = 0 → a i = 0)
    (ρ) {Y : ℝ} (hY : 0 < Y)
    (hsum : Summable (fun i => ‖a i‖* N i ^(-(ρ.re+2)))) :
    HasSum (fun i => a i* N i ^(-ρ)*Complex.exp (- N i / Y))
      (((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' i, gammaTerm (a i) (N i) ρ Y t) := by
  have hint (i : ι) : Integrable (gammaTerm (a i) (N i) ρ Y) := by
    by_cases hi : N i = 0
    · rw [hzero i hi, funext (gammaTerm_zero _ _ _)]
      simp
    grind [gammaTerm_integrable]
  have hnorm (i : ι) (t : ℝ) :
      ‖gammaTerm (a i) (N i) ρ Y t‖ =
        Y^2*(‖a i‖* N i ^(-(ρ.re+2))) *‖Gamma (line t)‖ := by
    by_cases hi : N i = 0
    · simp [hzero i hi]
    grind [gammaTerm_norm]
  have hi := (hasSum_integral_of_summable_integral_norm hint (by
      simp_rw [hnorm, integral_const_mul]
      convert hsum.mul_left (Y^2* ∫ t : ℝ, ‖Gamma (line t)‖) using 1
      funext i
      ring)).mul_left
    (((2*Real.pi : ℝ) : ℂ)⁻¹)
  have he (i : ι) : ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, gammaTerm (a i) (N i) ρ Y t =
      a i*(N i : ℂ)^(-ρ)*Complex.exp (-(N i : ℂ)/(Y : ℂ)) := by
    by_cases hn : N i = 0
    · simp [hzero i hn]
    grind [gammaTerm_integral]
  grind

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

private instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

section
variable (χ : Character) (V : ℝ → ℂ)

theorem cutoffTerm_weighted (D) (J) (s) :
    cutoffTerm χ V D J s = UniqueFactorizationMonoid.moebius J *
      V (J.absNorm /D) * IdealEuler.weighted (idealCoeff χ) s J := by
  simp only [cutoffTerm, HeckeDyadic.coefficient, ite_true,
    IdealEuler.weighted, IdealEuler.normWeight, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  ring

theorem cutoffTerm_hasSum {D } (hD : 0 < D)
    (hV : ∀ x, 2 ≤ x → V x = 0) (s) :
    HasSum (fun J => cutoffTerm χ V D J s) (cutoff χ V D s) :=
  hasSum_sum_of_ne_finset_zero (by
      intro J hJ
      by_cases hzero : J = 0
      · subst J; exact cutoffTerm_zero χ V D s
      · have hv := hV (J.absNorm/D) ((le_div_iff₀ hD).mpr (show 2*D < (J.absNorm : ℝ) by
            by_contra h
            exact hJ ((mem_cutoffSet hD.le).mpr ⟨hzero, le_of_not_gt h⟩)).le)
        simp [cutoffTerm, hv])

def pairCoefficient (D) (p : Ideal O × Ideal O)  :=
  UniqueFactorizationMonoid.moebius p.1 * V (p.1.absNorm /D) *
    idealCoeff χ (p.1*p.2)

end

def pairNorm (p : Ideal O × Ideal O) : ℝ := (p.1*p.2).absNorm

variable (χ : Character) (V : ℝ → ℂ)

section
variable (D : ℝ)

theorem pairCoefficient_zero_norm
    (p) (hp : pairNorm p = 0) : pairCoefficient χ V D p = 0 := by
  have hn : (p.1*p.2).absNorm = 0 := by unfold pairNorm at hp; exact_mod_cast hp
  rw [pairCoefficient, Ideal.absNorm_eq_zero_iff.mp hn, show (⊥ : Ideal O) = 0 from rfl, HeckeFamily.idealCoeff_zero, mul_zero]

theorem pairTerm_eq (s)
    (p) :
    pairCoefficient χ V D p * pairNorm p ^(-s) =
      cutoffTerm χ V D p.1 s * IdealEuler.weighted (idealCoeff χ) s p.2 := by
  rw [cutoffTerm_weighted]
  by_cases hp : p.1*p.2 = 0
  · rw [pairCoefficient_zero_norm χ V D p (by simp [pairNorm, hp]), zero_mul, mul_assoc, ← map_mul, hp, map_zero, mul_zero]
  · rw [mul_assoc, ← map_mul]
    simp only [pairCoefficient, pairNorm, Complex.ofReal_natCast,
      IdealEuler.weighted, IdealEuler.normWeight, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      CubicEisenstein.fullIdealWeight, ite_eq_right hp]
    ring

end

section
variable {D : ℝ} (hD : 0 < D) (hV : ∀ x : ℝ, 2 ≤ x → V x = 0)
include hD hV

theorem pairSeries_eq (s) (hs : 1 < s.re) :
    ∑' p : Ideal O × Ideal O, pairCoefficient χ V D p * pairNorm p ^(-s) =
      cutoff χ V D s * LFunction χ s := by
  simp_rw [pairTerm_eq]
  rw [← tsum_mul_tsum_of_summable_norm (cutoffTerm_hasSum χ V hD hV s).summable.norm
    (IdealEuler.weighted_summable_norm _ (idealCoeff_norm_le_one χ) s hs), (cutoffTerm_hasSum χ V hD hV s).tsum_eq, LFunction_eq_series χ hs]
  rfl

theorem pairGamma_tsum {ρ } (hρ : -1 < ρ.re)
    (Y t) :
    ∑' p : Ideal O × Ideal O, gammaTerm (pairCoefficient χ V D p) (pairNorm p) ρ Y t =
      detectorIntegrand χ V D Y ρ (line t) := by
  calc
    _ = Y^ line t *Gamma (line t)*
        ∑' p : Ideal O × Ideal O, pairCoefficient χ V D p* pairNorm p ^(-(ρ+line t)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      unfold gammaTerm
      ring
    _ = _ := by rw [pairSeries_eq χ V hD hV _ (by
        simp only [add_re, line_re]
        linarith)]; unfold detectorIntegrand; ring

end

variable (D : ℝ) (ρ : ℂ) (Y : ℝ)

def pairExponential
    (p)  :=
  pairCoefficient χ V D p* pairNorm p ^(-ρ)*Complex.exp (- pairNorm p / Y)

theorem pairExponential_fiber (J : Ideal O) :
    ∑' p : CompletedGauss.MulFiber J, pairExponential χ V D ρ Y p.val =
      HeckeDetectorWitnessArithmetic.exponentialTerm χ V D ρ Y J := by
  have he (p : CompletedGauss.MulFiber J) :
      pairExponential χ V D ρ Y p.val =
        UniqueFactorizationMonoid.moebius p.val.1 *V (p.val.1.absNorm/D)*
          IdealEuler.weighted (idealCoeff χ) ρ (p.val.1*p.val.2) *
          Complex.exp (-(J.absNorm : ℝ)/Y) := by
    rw [pairExponential, pairTerm_eq, cutoffTerm_weighted, mul_assoc _ _
      (IdealEuler.weighted (idealCoeff χ) ρ p.val.2), ← map_mul]
    congr 2
    rw [pairNorm, p.property]
  simp_rw [he]
  rw [tsum_mul_right, HeckeDetectorWitnessArithmetic.weighted_fiber]
  rfl
