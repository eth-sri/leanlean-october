module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.MainTermDifference

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped FourierTransform SchwartzMap Classical ContDiff

namespace CubicReflectionKernel

variable (V : ℝ → ℂ)

def inverseMellinIntegrand (j) (y : ℝ) (s)  :=
  y ^ (-s) * mellinEulerData V j s

section
variable (a b : ℝ) (ha : 0 < a) (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
include a b ha hsupp hV

theorem inverseMellinIntegrand_differentiableAt
    (j) (y) (hy : 0 < y) (s) (hs : -(5 / 6) < s.re) :
    DifferentiableAt ℂ (inverseMellinIntegrand V j y) s := (differentiableAt_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    (mellinEulerData_differentiableAt V a b ha hsupp hV j s hs)

section
variable (A j : ℕ)

section
variable (σ : ℝ) (hσ : σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ)) (y : ℝ) (hy : 0 < y)
include hσ hy

theorem inverseMellinIntegrand_vertical_integrable :
    Integrable (fun t : ℝ => inverseMellinIntegrand V j y (σ + t * Complex.I)) := by
  apply (mellinEulerData_vertical_integrable V a b ha hsupp hV A j σ hσ).bdd_mul
    (c := y ^ (-σ))
  · exact ((show Continuous (fun t : ℝ => -((σ : ℂ) + t * Complex.I)) by fun_prop).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).aestronglyMeasurable
  · filter_upwards [] with t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp

theorem mellinInv_euler_shift :
    mellinInv 0 (mellinEulerData V j) y = mellinInv σ (mellinEulerData V j) y := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ t : ℝ, ‖inverseMellinIntegrand V j y ((σ : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2) by
      obtain ⟨C, hC, hb⟩ := mellinEulerData_strip_bound V a b ha hsupp hV A j
      obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image ((Real.continuous_const_rpow hy.ne').comp continuous_neg).continuousOn
      refine ⟨(|B| + 1) * C, by positivity, ?_⟩
      intro σ hσ t
      rw [inverseMellinIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
      calc
        _ ≤ _ :=
          mul_le_mul (show y ^ (-σ) ≤ |B| + 1 from (hB (Set.mem_image_of_mem _ hσ)).trans (by grind)) (hb σ hσ t) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hshift (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ)) :
      ∫ t : ℝ, inverseMellinIntegrand V j y ((-(1 / 4) : ℝ) + t * Complex.I) =
      ∫ t : ℝ, inverseMellinIntegrand V j y ((ρ : ℂ) + t * Complex.I) := by
    apply VerticalContourShift.integral_eq_of_strip_decay
      (inverseMellinIntegrand V j y) (-(1 / 4)) ρ C hρ.1
    · grind [inverseMellinIntegrand_differentiableAt]
    · apply inverseMellinIntegrand_vertical_integrable V a b ha hsupp hV A j
        (-(1 / 4)) ⟨le_rfl, hρ.1.trans hρ.2⟩ y hy
    · exact inverseMellinIntegrand_vertical_integrable V a b ha hsupp hV A j ρ hρ y hy
    grind
  simpa only [mellinInv, smul_eq_mul, inverseMellinIntegrand] using
    congrArg (fun z => (1 / (2 * Real.pi)) • z) ((hshift 0 (by simp)).symm.trans (hshift σ hσ))

end

theorem mellinInv_euler_line_bound :
    ∃ C, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4)) (A : ℝ),
      ∀ y, 0 < y → ‖mellinInv σ (mellinEulerData V j) y‖ ≤ C * y ^ (-σ) := by
  obtain ⟨C, hC, hb⟩ := mellinEulerData_strip_bound V a b ha hsupp hV A j
  refine ⟨C / 2, by positivity, ?_⟩
  intro σ hσ y hy
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [smul_eq_mul]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ ∫ t : ℝ, y ^ (-σ) * C * (1 + t ^ 2)⁻¹ := by
              apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
              filter_upwards [] with t
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
              simpa only [div_eq_mul_inv, mul_assoc] using
                mul_le_mul_of_nonneg_left (hb σ hσ t) (Real.rpow_nonneg hy.le (-σ))
            _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]) (by positivity)
    _ = _ := by field_simp

end

end

def paperEulerKernel (j) (x)  :=
  mellinInv 0 (mellinEulerData V j) (paperScale * x)

section
variable (logSource : SchwartzMap ℝ ℂ) (hlog : ∀ u, logSource u = V (Real.exp u)) (j : ℕ)
include logSource hlog

theorem mellinEulerData_axis (u : ℝ) :
    mellinEulerData V j (2 * Real.pi * u * Complex.I) =
      (-2 * Real.pi * Complex.I * u) ^ j * spectralProfile logSource u := by
  rw [mellinEulerData, mellinData, show 2 * Real.pi * u * Complex.I = (2 * Real.pi * u : ℝ) * Complex.I by
      push_cast
      ring, mellin_axis_eq_fourier V logSource hlog, show -((2 * Real.pi * u : ℝ) * Complex.I) = -2 * Real.pi * Complex.I * u by
      push_cast
      ring, spectralProfile, axisMultiplier]
  ring

theorem paperEulerKernel_eq_euler (x) (hx : 0 < x) :
    paperEulerKernel V j x = LocalLogFourier.eulerDeriv (paperKernel V) j x := by
  rw [show LocalLogFourier.eulerDeriv (paperKernel V) j x = iteratedDeriv j (reflectedLogProfile logSource) (Real.log (paperScale * x)) by
      rw [LocalLogFourier.eulerDeriv, show (fun t : ℝ => paperKernel V (x * Real.exp t)) = fun t : ℝ => reflectedLogProfile logSource (Real.log (paperScale * x) + t) by
          funext t
          rw [paperKernel_eq_logFourier V logSource hlog _ (mul_pos hx (Real.exp_pos t)), ← mul_assoc, Real.log_mul (ne_of_gt (mul_pos paperScale_pos hx))
            (ne_of_gt (Real.exp_pos t)), Real.log_exp], iteratedDeriv_comp_const_add]
      simp, reflectedLogProfile_deriv]
  unfold paperEulerKernel
  rw [mellinInv_eq_fourierInv 0 _ (mul_pos paperScale_pos hx)]
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, one_smul,
    Real.fourierInv_eq_fourier_neg, neg_neg, zero_add]
  grind [mellinEulerData_axis]

end

variable (a b : ℝ) (ha : 0 < a) (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V) (A j : ℕ)
include a b ha hsupp hV

theorem paperKernel_euler_decay_at_line (σ) (hσ : σ ∈ Set.Icc (-(1 / 4)) (A : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖LocalLogFourier.eulerDeriv (paperKernel V) j x‖ ≤ C * x ^ (-σ) := by
  obtain ⟨C, hC, hb⟩ := mellinInv_euler_line_bound V a b ha hsupp hV A j
  refine ⟨C * paperScale ^ (-σ), mul_pos hC (Real.rpow_pos_of_pos paperScale_pos _), ?_⟩
  intro x hx
  rw [← paperEulerKernel_eq_euler V (logSchwartz V a b ha hsupp hV) (by simp) j x hx]
  unfold paperEulerKernel
  rw [mellinInv_euler_shift V a b ha hsupp hV A j σ hσ _ (mul_pos paperScale_pos hx)]
  have hbound := hb σ hσ (paperScale * x) (mul_pos paperScale_pos hx)
  rw [Real.mul_rpow paperScale_pos.le hx.le] at hbound
  linarith

theorem paperKernel_euler_power_decay :
    ∃ C, 0 < C ∧ ∀ x, 0 < x →
      ‖LocalLogFourier.eulerDeriv (paperKernel V) j x‖ ≤ C * x ^ (1 / 4 : ℝ) ∧
      ‖LocalLogFourier.eulerDeriv (paperKernel V) j x‖ ≤ C * x ^ (-(A : ℝ)) := by
  obtain ⟨CL, hCL, hL⟩ := paperKernel_euler_decay_at_line V a b ha hsupp hV A j _ (show -(1 / 4 : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) A by grind)
  obtain ⟨CR, hCR, hR⟩ := paperKernel_euler_decay_at_line V a b ha hsupp hV A j _ (show (A : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) A by grind)
  refine ⟨max CL CR, lt_of_lt_of_le hCL (le_max_left _ _), ?_⟩
  intro x hx
  constructor
  · exact (show ‖LocalLogFourier.eulerDeriv (paperKernel V) j x‖ ≤ CL * x ^ (1 / 4 : ℝ) by grind).trans
      (mul_le_mul_of_nonneg_right (le_max_left CL CR) (Real.rpow_nonneg hx.le _))
  · exact (hR x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right CL CR) (Real.rpow_nonneg hx.le _))

end CubicReflectionKernel

namespace DescentFiberCost

open ConcretePrimeRowBridge

abbrev O := ActualEisensteinCubic.O

theorem finite_ideal_count_real (s : Finset (Ideal O)) (H : ℝ) (hH : 1 ≤ H)
    (hpos : ∀ I ∈ s, I ≠ ⊥) (hN : ∀ I ∈ s, (Ideal.absNorm I : ℝ) ≤ H) :
    (s.card : ℝ) ≤ 128 * H := by
  have hfloor : ⌊H⌋₊ ≤ H := Nat.floor_le (by linarith)
  have hr : s.card ≤ 64 * ((⌊H⌋₊ : ℝ) + 1) := by exact_mod_cast (Finset.card_le_card (by
          intro I hI
          apply mem_idealsUpTo.mpr
          refine ⟨?_, Nat.le_floor (hN I hI)⟩
          exact Nat.one_le_iff_ne_zero.mpr (fun h => hpos I hI (Ideal.absNorm_eq_zero_iff.mp h)))).trans (CompactScaleBridge.idealsUpTo_card_le ⌊H⌋₊)
  linarith

theorem fixed_triple_count
    (s : Finset (Ideal O × Ideal O × Ideal O)) (B T W : ℝ)
    (hB : 1 ≤ B) (hT : 1 ≤ T) (hW : 1 ≤ W)
    (hpos : ∀ x ∈ s, x.1 ≠ ⊥ ∧ x.2.1 ≠ ⊥ ∧ x.2.2 ≠ ⊥)
    (hN : ∀ x ∈ s, (Ideal.absNorm x.1 : ℝ) ≤ B ∧
      Ideal.absNorm x.2.1 ≤ T ∧ Ideal.absNorm x.2.2 ≤ W) :
    (s.card : ℝ) ≤ 128 ^ 3 * B * T * W := by
  let a := s.image Prod.fst
  let b := s.image (fun x => x.2.1)
  let c := s.image (fun x => x.2.2)
  have hsub : s ⊆ a ×ˢ b ×ˢ c := by
    grind
  have ha : a.card ≤ 128 * B := by
    apply finite_ideal_count_real a B hB
    · grind
    grind
  have hb : b.card ≤ 128 * T := by
    apply finite_ideal_count_real b T hT
    · grind
    grind
  have hc : c.card ≤ 128 * W := by
    apply finite_ideal_count_real c W hW
    · grind
    grind
  apply (show (s.card : ℝ) ≤ a.card * (b.card * c.card) by
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_product] at hcard
      exact_mod_cast hcard).trans
  calc
    _ ≤ 128 * B * (128 * T * (128 * W)) := by gcongr
    _ = _ := by ring

end DescentFiberCost

namespace EisensteinSchwartzPoisson

section
variable (f : 𝓢(ℂ, ℂ))

theorem fourier_real_line_integrable :
    Integrable (fun x : ℝ => 𝓕 (f : ℂ → ℂ) x) := by
  simpa only [horizontalSlice_apply, complexPoint_eq, mul_zero, add_zero,
    Complex.ofReal_zero, SchwartzMap.fourier_coe] using show Integrable (fun x => horizontalSlice (𝓕 f) 0 x) by fun_prop

theorem fourier_real_line_integral :
    ∫ x : ℝ, 𝓕 (f : ℂ → ℂ) x =
      ∫ y : ℝ, f (Complex.I * y) := by
  let g : ℝ → ℂ := partialFourier f 0
  have hF : 𝓕 g = fun x : ℝ => 𝓕 (f : ℂ → ℂ) (x : ℂ) := by
    funext x
    simpa only [g, complexPoint_eq, Complex.ofReal_zero, mul_zero, add_zero] using fourier_partialFourier f x 0
  have hgi : Integrable (𝓕 g) := by rw [hF]; exact fourier_real_line_integrable f
  have hinv : 𝓕⁻ (𝓕 g) (0 : ℝ) = g 0 :=
    (partialFourier_integrable f 0).fourierInv_fourier_eq hgi
      (partialFourier_continuous f 0).continuousAt
  calc
    _ = ∫ x : ℝ, 𝓕 g x := by grind
    _ = 𝓕⁻ (𝓕 g) 0 := by simp [Real.fourierInv_eq]
    _ = _ := hinv
    _ = _ := by simp [g, partialFourier_eq_integral, complexPoint_eq]

end

theorem paperFrequency_imaginary (x : ℝ) :
    paperFrequency (x * Complex.I) = (2 / Real.sqrt 3 * x : ℝ) := by
  simp [paperFrequency]
  ring_nf
  simp

theorem paperRadialFourier_square (W) (x) :
    paperRadialFourier W (x ^ 2) =
      (2 / Real.sqrt 3) • 𝓕 (fun z : ℂ => W (‖z‖ ^ 2))
        (2 / Real.sqrt 3 * x : ℝ) := by
  have h := paperFourier_radial W (x * Complex.I)
  rw [show ‖x * Complex.I‖ ^ 2 = x ^ 2 by simp, paperFourier_eq_standard, paperFrequency_imaginary] at h
  exact h.symm

theorem integral_even_eq_twice_Ioi (F : ℝ → ℂ) (hF : Integrable F)
    (heven : ∀ x, F (-x) = F x) :
    ∫ x : ℝ, F x = 2 * ∫ x : ℝ in Ioi 0, F x := by
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hF, compl_Ioi, show ∫ x : ℝ in Iic 0, F x = ∫ x : ℝ in Ioi 0, F x by
      calc
        _ = _ := by simp
        _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun x _ => heven x)]
  ring

theorem paperRadialFourier_halfline_integral (W : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ in Ioi 0, paperRadialFourier W (x ^ 2) =
      ∫ x : ℝ in Ioi 0, W (x ^ 2) := by
  have h := show ∫ x : ℝ, paperRadialFourier W (x ^ 2) = ∫ x : ℝ, W (x ^ 2) by
      have hc : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
      calc
        _ = (2 / Real.sqrt 3) •
            ∫ x : ℝ, 𝓕 (radialTest W : ℂ → ℂ) (2 / Real.sqrt 3 * x : ℝ) := by
          simp only [paperRadialFourier_square, show (radialTest W : ℂ → ℂ) = fun z => W _ from rfl, integral_smul]
        _ = ∫ x : ℝ, 𝓕 (radialTest W : ℂ → ℂ) x := by
          rw [Measure.integral_comp_mul_left
            (fun x : ℝ => 𝓕 (radialTest W : ℂ → ℂ) x) (2 / Real.sqrt 3), abs_of_pos (inv_pos.mpr hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        _ = _ := fourier_real_line_integral _
        _ = _ := by
          simp
  rw [integral_even_eq_twice_Ioi _ (by
      have h := ((fourier_real_line_integrable (radialTest W)).comp_mul_left' (show 2 / Real.sqrt 3 ≠ 0 by positivity)).smul
        (2 / Real.sqrt 3)
      change Integrable (fun x => (2 / Real.sqrt 3) •
        𝓕 (radialTest W : ℂ → ℂ) ((2 / Real.sqrt 3 * x : ℝ) : ℂ)) at h
      simpa only [paperRadialFourier_square, show (radialTest W : ℂ → ℂ) = fun z => W _ from rfl] using h)
    (by simp), integral_even_eq_twice_Ioi _ (by
        simpa [horizontalSlice_apply, complexPoint_eq, radialTest_apply,
          Complex.norm_real, Real.norm_eq_abs, sq_abs] using show Integrable (fun x : ℝ => horizontalSlice (radialTest W) 0 x) by fun_prop)
    (by simp)] at h
  grind

end EisensteinSchwartzPoisson

namespace CubicReflectionKernel

variable (a b : ℝ)

def logRadius  := |Real.log a| + |Real.log b| + 1

theorem logRadius_pos : 0 < logRadius a b := by unfold logRadius; positivity

def logCutoff : ContDiffBump (0 : ℝ) where
  rIn := logRadius a b
  rOut := logRadius a b + 1
  rIn_pos := logRadius_pos a b
  rIn_lt_rOut := by linarith

def logOuterCutoff : ContDiffBump (0 : ℝ) where
  rIn := logRadius a b + 1
  rOut := logRadius a b + 2
  rIn_pos := by have := logRadius_pos a b; linarith
  rIn_lt_rOut := by linarith

section
variable (u : ℝ)

def expCorrection  := logOuterCutoff a b u * (Real.exp u - u)

def patchedExp  := u + expCorrection a b u

end

theorem expCorrection_compact : HasCompactSupport (expCorrection a b) :=
  (logOuterCutoff a b).hasCompactSupport.mul_right

theorem expCorrection_smooth : ContDiff ℝ ∞ (expCorrection a b) :=
  (logOuterCutoff a b).contDiff.mul (Real.contDiff_exp.sub contDiff_id)

theorem patchedExp_temperate : Function.HasTemperateGrowth (patchedExp a b) :=
  Function.HasTemperateGrowth.id'.add ((expCorrection_compact a b).hasTemperateGrowth
    (expCorrection_smooth a b))

theorem patchedExp_proper :
    ∃ k C, ∀ u, ‖u‖ ≤ C * (1 + ‖patchedExp a b u‖) ^ k := by
  obtain ⟨u₀, hu₀⟩ := (expCorrection_smooth a b).continuous.norm.exists_forall_ge_of_hasCompactSupport
    (expCorrection_compact a b).norm
  refine ⟨1, ‖expCorrection a b u₀‖ + 1, ?_⟩
  intro u
  have htriangle : ‖u‖ ≤ ‖patchedExp a b u‖ + ‖expCorrection a b u‖ := by
    simpa only [patchedExp, add_sub_cancel_right] using
      norm_sub_le (patchedExp a b u) (expCorrection a b u)
  nlinarith [norm_nonneg (patchedExp a b u), norm_nonneg (expCorrection a b u₀), hu₀ u]

def logPullbackCLM : SchwartzMap ℝ ℂ →L[ℝ] SchwartzMap ℝ ℂ :=
  (SchwartzMap.smulLeftCLM ℂ (logCutoff a b)).comp
    (SchwartzMap.compCLM ℝ (patchedExp_temperate a b) (patchedExp_proper a b))

theorem logPullbackCLM_apply (W) (u) :
    logPullbackCLM a b W u = logCutoff a b u • W (patchedExp a b u) := by
  rw [logPullbackCLM, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
    ((logCutoff a b).hasCompactSupport.hasTemperateGrowth (logCutoff a b).contDiff)]
  rfl

theorem logCutoff_eq_one_of_source (ha : 0 < a) (u)
    (hu : Real.exp u ∈ Set.Icc a b) : logCutoff a b u = 1 := by
  apply (logCutoff a b).one_of_mem_closedBall
  have hl := Real.log_le_log ha hu.1
  have hr := Real.log_le_log (Real.exp_pos u) hu.2
  simp only [Real.log_exp] at hl hr
  change dist u 0 ≤ logRadius a b
  rw [Real.dist_eq, sub_zero]
  apply abs_le.mpr
  constructor <;> dsimp [logRadius] <;>
    linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b), abs_nonneg (Real.log a), abs_nonneg (Real.log b)]

theorem patchedExp_eq_exp_of_cutoff_ne_zero (u) (hu : logCutoff a b u ≠ 0) :
    patchedExp a b u = Real.exp u := by
  have hmem : u ∈ Function.support (logCutoff a b) := hu
  rw [(logCutoff a b).support_eq] at hmem
  simp [patchedExp, expCorrection, by
      apply (logOuterCutoff a b).one_of_mem_closedBall
      change dist u 0 ≤ logRadius a b + 1
      change dist u 0 < logRadius a b + 1 at hmem
      exact le_of_lt hmem]

theorem logPullbackCLM_eq_actual (ha : 0 < a) (W : SchwartzMap ℝ ℂ)
    (hsupp : Function.support W ⊆ Set.Icc a b) (u) :
    logPullbackCLM a b W u = W (Real.exp u) := by
  rw [logPullbackCLM_apply]
  by_cases hW : W (Real.exp u) = 0
  · by_cases hcut : logCutoff a b u = 0
    · simp [hcut, hW]
    · rw [patchedExp_eq_exp_of_cutoff_ne_zero a b u hcut, hW, smul_zero]
  · have hcut := logCutoff_eq_one_of_source a b ha u (hsupp hW)
    rw [patchedExp_eq_exp_of_cutoff_ne_zero a b u (by positivity), hcut, one_smul]
