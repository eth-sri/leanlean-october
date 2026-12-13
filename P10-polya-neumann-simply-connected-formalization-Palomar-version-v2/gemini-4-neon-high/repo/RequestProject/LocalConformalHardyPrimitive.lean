module

public import RequestProject.ConormalNormalization
public import RequestProject.PhysicalHardyWeights
public import RequestProject.HardyPrimitiveTrace
public import RequestProject.DiskHardyDerivative
public import RequestProject.LocalConformalHardyExtension
public import RequestProject.NeumannH1SmoothMultiplier
public import RequestProject.LocalConformalArcReparam
public import RequestProject.BoundaryFourierMultiplier
public import RequestProject.NeumannHardyTraceInjective
public import RequestProject.LocalConformalGradientComponents

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def normalizedHardyAverage (b : L2Z) (n : ℤ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * fromL2 (1 / 2 : ℝ) b n

def normalizedHardyMultiplier (c : ℤ → ℂ) (hc : IsWL1 (1 / 2 : ℝ) c) : L2Z →L[ℂ] L2Z :=
  (seqOpBound_seqConv (by norm_num : (0 : ℝ) ≤ 1 / 2) hc).toCLM

theorem normalizedHardyMultiplier_apply (c : ℤ → ℂ) (hc : IsWL1 (1 / 2 : ℝ) c) (b : L2Z) (n : ℤ) :
    normalizedHardyMultiplier c hc b n =
      ((sobWeight n ^ (1 / 2 : ℝ) : ℝ) : ℂ) * seqConv c (fromL2 (1 / 2 : ℝ) b) n := rfl

def normalizedHardyPrimitiveGain (a : ℤ → ℂ) (ha : IsWL1 (1 / 2 : ℝ) a) : L2Z →L[ℂ] L2Z :=
  (seqOpBound_antiPrim (by norm_num : (0 : ℝ) ≤ 1 / 2) ha).toCLM

def normalizedHardyPrimitive (a : ℤ → ℂ) (ha : IsWL1 (1 / 2 : ℝ) a) : L2Z →L[ℂ] L2Z :=
  (sobolevSmoothing 1 (by norm_num)).comp (normalizedHardyPrimitiveGain a ha)

private lemma normalizedHardyPrimitive_apply (a : ℤ → ℂ) (ha : IsWL1 (1 / 2 : ℝ) a) (b : L2Z) (n : ℤ) :
    normalizedHardyPrimitive a ha b n =
      ((sobWeight n ^ (1 / 2 : ℝ) : ℝ) : ℂ) * antiPrim a (fromL2 (1 / 2 : ℝ) b) n := by
  change sobolevSmoothing 1 (by norm_num) (normalizedHardyPrimitiveGain a ha b) n = _
  simp only [sobolevSmoothing, diagOp_apply]
  change ((sobWeight n ^ (-(1 : ℝ)) : ℝ) : ℂ) *
      (((sobWeight n ^ ((1 / 2 : ℝ) + 1) : ℝ) : ℂ) * antiPrim a (fromL2 (1 / 2 : ℝ) b) n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (sobWeight_pos n)]
  norm_num

def localConformalHardyPrimitiveMultiplier (F : ℂ → ℂ) : ℤ → ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun θ => conj (deriv (physicalCircleTrace F) θ))

theorem localConformalHardyPrimitiveMultiplier_isWL1 {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) :
    IsWL1 (1 / 2 : ℝ) (localConformalHardyPrimitiveMultiplier F) :=
  (physicalCircleTrace_fourier_weights_of_smooth_neighborhood hR F hFs).1.of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (sobWeight_pos n).le _) (norm_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_sobWeight n) (by norm_num)) (norm_nonneg _))

theorem localConformalHardyPrimitiveMultiplier_strictNegative {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    IsStrictNegativeFourierSupport (localConformalHardyPrimitiveMultiplier F) :=
  physicalCircleTrace_conj_deriv_strictNegative_of_neighborhood hR F (hFs.of_le (by simp)) hhol

def localConformalHardyPrimitive (D : ConformalChart) : L2Z →L[ℂ] L2Z :=
  normalizedHardyPrimitive (localConformalHardyPrimitiveMultiplier D.F)
    (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)

theorem localConformalHardyPrimitive_nonpositive (D : ConformalChart) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    IsNonpositiveFourierSupport (localConformalHardyPrimitive D b) := fun n hn => by
  rw [localConformalHardyPrimitive, normalizedHardyPrimitive_apply,
    antiPrim_nonpositive (localConformalHardyPrimitiveMultiplier_strictNegative D.hR D.F D.hFs D.hhol)
      (fun k hk => by simp [fromL2, hbn k hk]) n hn, mul_zero]

theorem fromL2_normalizedHardyPrimitive (a : ℤ → ℂ) (ha : IsWL1 (1 / 2 : ℝ) a) (b : L2Z) :
    fromL2 (1 / 2 : ℝ) (normalizedHardyPrimitive a ha b) = antiPrim a (fromL2 (1 / 2 : ℝ) b) := by
  funext n
  rw [fromL2, normalizedHardyPrimitive_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (sobWeight n ^ (-(1 / 2 : ℝ))), sobWeight_rpow_mul_neg, Complex.ofReal_one, one_mul]

theorem normalizedHardyAverage_primitive (a : ℤ → ℂ) (ha : IsWL1 (1 / 2 : ℝ) a) (b : L2Z) :
    normalizedHardyAverage (normalizedHardyPrimitive a ha b) =
      antiPrim a (normalizedHardyAverage b) := by
  change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • fromL2 (1 / 2 : ℝ) (normalizedHardyPrimitive a ha b) =
    antiPrim a ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • fromL2 (1 / 2 : ℝ) b)
  rw [fromL2_normalizedHardyPrimitive,
    (seqOpBound_antiPrim (by norm_num : (0 : ℝ) ≤ 1 / 2) ha).map_smul _ _
      (isSobolevSeq_fromL2 (1 / 2 : ℝ) b)]

def diskSmoothCoefficientCircle (a : SmoothH1Coefficient) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun q => a (fourier (T := 2 * Real.pi) 1 q),
    a.smooth.continuous.comp (fourier (T := 2 * Real.pi) 1).continuous⟩

private lemma fourier_one_circle (θ : ℝ) :
    fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) = circleMap 0 1 θ := by
  rw [fourier_coe_two_pi, circleMap_zero]; simp

theorem diskSmoothCoefficientCircle_apply (a : SmoothH1Coefficient) (θ : ℝ) :
    diskSmoothCoefficientCircle a (θ : AddCircle (2 * Real.pi)) = a (circleMap 0 1 θ) := by
  change a (fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi))) = _
  rw [fourier_one_circle]

private lemma fourierCoeffOn_circle (A : C(AddCircle (2 * Real.pi), ℂ)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) n = fourierCoeff A n := by
  have he : AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) = A := by
    funext q; exact congrArg A ((AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply q)
  have h := fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0) (fun θ : ℝ => A (θ : AddCircle (2 * Real.pi))) n
  rw [he] at h; simpa using h.symm

theorem diskSmoothCoefficientCircle_coeff (a : SmoothH1Coefficient) (n : ℤ) :
    fourierCoeff (diskSmoothCoefficientCircle a) n =
      fourierCoeffOn Real.two_pi_pos (fun θ => a (circleMap 0 1 θ)) n := by
  rw [← fourierCoeffOn_circle]; congr 1; funext θ; exact diskSmoothCoefficientCircle_apply a θ

private lemma real_fderiv_of_hol {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {z : ℂ} (hz : z ∈ U) (v : ℂ) :
    fderiv ℝ F z v = deriv F z * v := by
  rw [(hF.differentiableAt (hU.mem_nhds hz)).fderiv_restrictScalars ℝ]
  change fderiv ℂ F z v = _; exact fderiv_eq_deriv_mul

private lemma seqConv_nonpositive {c h : ℤ → ℂ}
    (hc : IsNonpositiveFourierSupport c) (hh : IsNonpositiveFourierSupport h) :
    IsNonpositiveFourierSupport (seqConv c h) := fun n hn => by
  unfold seqConv
  rw [show (fun k => c k * h (n - k)) = (fun _ : ℤ => (0 : ℂ)) from funext fun k => by
    by_cases hk : 0 < k
    · simp [hc k hk]
    · simp [hh (n - k) (by omega)], tsum_zero]

theorem localConformalHardyH1Extension_primitive_gradient (D : ConformalChart) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    h1Gradient D.Ω 0 (localConformalHardyH1Extension D (localConformalHardyPrimitive D b)) =
      h1Value D.Ω (localConformalHardyH1Extension D b) := by
  let a : SmoothH1Coefficient := smoothTraceTestsH1Coefficient
    ⟨fun z => conj (dirD (smoothDiskCutoff D.R D.hR D.F) 1 z),
      ((smoothDiskCutoff_testFunction D.hR D.hFs).dirD 1).conj⟩
  have ha_cl : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → a z = conj (fderiv ℝ D.F z 1) := fun hz => by
    change conj (fderiv ℝ (smoothDiskCutoff D.R D.hR D.F) _ 1) = _
    rw [fderiv_smoothDiskCutoff_eq D.hR D.F hz]
  have ha_fderiv : ∀ {z}, z ∈ ball (0 : ℂ) 1 → ∀ v, fderiv ℝ (a : ℂ → ℂ) z v = conj (deriv (deriv D.F) z * v) :=
    fun {z} hz v => by
      have he : (a : ℂ → ℂ) =ᶠ[𝓝 z] fun w => conj (deriv D.F w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [ha_cl (ball_subset_closedBall hw), real_fderiv_of_hol isOpen_ball D.hhol hw 1, mul_one]
      rw [he.fderiv_eq (𝕜 := ℝ)]
      have hd := (D.hhol.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
      have h := (Complex.conjCLE.hasFDerivAt.comp z (hd.restrictScalars ℝ).hasFDerivAt).fderiv
      rw [show (fun w => conj (deriv D.F w)) = Complex.conjCLE ∘ deriv D.F from rfl, h]
      exact congrArg conj (real_fderiv_of_hol isOpen_ball (D.hhol.deriv isOpen_ball) hz v)
  have ha_CR : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (a : ℂ → ℂ) z 1 = Complex.I * fderiv ℝ (a : ℂ → ℂ) z Complex.I :=
    fun z hz => by
      rw [ha_fderiv hz 1, ha_fderiv hz Complex.I]; simp only [mul_one, map_mul, Complex.conj_I]
      linear_combination conj (deriv (deriv D.F) z) * Complex.I_sq
  let ca := diskSmoothCoefficientCircle a
  have hca_wl1 : IsWL1 (1 / 2 : ℝ) (fourierCoeff ca) := by
    have h2 := (periodic_contDiff_four_fourier_weights
      ((a.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_circleMap 0 1))
      ((periodic_circleMap 0 1).comp (a : ℂ → ℂ))).2
    change Summable (fun n => sobWeight n ^ (1 / 2 : ℝ) * ‖fourierCoeff (diskSmoothCoefficientCircle a) n‖)
    simp_rw [diskSmoothCoefficientCircle_coeff]
    exact h2.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (sobWeight_pos n).le _) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_sobWeight n) (by norm_num)) (norm_nonneg _))
  have hshift : ∀ n : ℤ, localConformalHardyPrimitiveMultiplier D.F n = (-Complex.I) * fourierCoeff ca (n + 1) := by
    intro n
    let B : C(AddCircle (2 * Real.pi), ℂ) := (-Complex.I) • ((fourier (T := 2 * Real.pi) (-1)) * ca)
    have he : (fun θ => conj (deriv (physicalCircleTrace D.F) θ)) = fun θ : ℝ => B (θ : AddCircle (2 * Real.pi)) :=
      funext fun θ => by
        rw [localConformal_circleTrace_deriv D.hR D.F D.hFs D.hhol]
        simp only [map_mul, Complex.conj_I, B, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
        rw [fourier_neg, fourier_one_circle, diskSmoothCoefficientCircle_apply,
          ha_cl (circleMap_mem_closedBall 0 (by norm_num) θ)]; ring
    change fourierCoeffOn Real.two_pi_pos (fun θ => conj (deriv (physicalCircleTrace D.F) θ)) n = _
    rw [he, fourierCoeffOn_circle]
    change fourierCoeff ((-Complex.I) • (fun q => fourier (T := 2 * Real.pi) (-1) q * ca q)) n = _
    rw [fourierCoeff.const_smul, smul_eq_mul]
    congr 1
    simp only [fourierCoeff, smul_eq_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      change fourier (T := 2 * Real.pi) (-n) q * (fourier (T := 2 * Real.pi) (-1) q * ca q) =
        fourier (T := 2 * Real.pi) (-(n + 1)) q * ca q
      rw [← mul_assoc, ← fourier_add, show -n + (-1 : ℤ) = -(n + 1) by omega])
  have hcn : IsNonpositiveFourierSupport (fourierCoeff ca) := fun n hn => by
    have ha' := localConformalHardyPrimitiveMultiplier_strictNegative D.hR D.F D.hFs D.hhol (n - 1) (by omega)
    rw [hshift, sub_add_cancel] at ha'
    exact (mul_eq_zero.mp ha').resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hbn_from : IsNonpositiveFourierSupport (fromL2 (1 / 2 : ℝ) b) := fun n hn => by
    simp only [fromL2, hbn n hn, mul_zero]
  have hder : diskHardyDerivativeData (normalizedHardyPrimitiveGain
      (localConformalHardyPrimitiveMultiplier D.F)
      (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs) b) =
      normalizedHardyMultiplier (fourierCoeff ca) hca_wl1 b := by
    ext n; by_cases hn : 0 < n
    · rw [diskHardyDerivativeData_apply_pos _ hn, normalizedHardyMultiplier_apply,
        seqConv_nonpositive hcn hbn_from n hn, mul_zero]
    · set k : ℕ := Int.toNat (-n)
      have hnk : n = -(k : ℤ) := by omega
      rw [hnk, diskHardyDerivativeData_apply_neg, normalizedHardyMultiplier_apply]
      change (diskHardyDerivativeWeight k : ℂ) * (((sobWeight (-((k + 1 : ℕ) : ℤ)) ^ ((1 / 2 : ℝ) + 1) : ℝ) : ℂ) *
        antiPrim (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) (-((k + 1 : ℕ) : ℤ))) = _
      rw [antiPrim, if_neg (by omega), primSeq]
      have hconv : seqConv (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) (-((k + 1 : ℕ) : ℤ)) =
          (-Complex.I) * seqConv (fourierCoeff ca) (fromL2 (1 / 2 : ℝ) b) (-(k : ℤ)) := by
        unfold seqConv
        calc _ = (-Complex.I) * ∑' j : ℤ, fourierCoeff ca (j + 1) * fromL2 (1 / 2 : ℝ) b (-(k : ℤ) - (j + 1)) := by
              rw [← tsum_mul_left]; exact tsum_congr fun j => by
                rw [hshift j, show -((k + 1 : ℕ) : ℤ) - j = -(k : ℤ) - (j + 1) by omega]; ring
          _ = _ := congrArg ((-Complex.I) * ·) ((Equiv.addRight (1 : ℤ)).tsum_eq
                (fun j => fourierCoeff ca j * fromL2 (1 / 2 : ℝ) b (-(k : ℤ) - j)))
      rw [hconv]
      have hsw : ∀ m : ℕ, sobWeight (-(m : ℤ)) = ((m + 1 : ℕ) : ℝ) := fun m => by
        simp only [sobWeight, Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), Nat.cast_add, Nat.cast_one]; ring
      have hscale : (diskHardyDerivativeWeight k : ℂ) *
          (((sobWeight (-((k + 1 : ℕ) : ℤ)) ^ ((1 / 2 : ℝ) + 1) : ℝ) : ℂ) /
            (Complex.I * (-((k + 1 : ℕ) : ℂ)))) * (-Complex.I) =
          ((sobWeight (-(k : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [hsw, hsw, show k + 1 + 1 = k + 2 by omega, Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        simp only [diskHardyDerivativeWeight, Real.sqrt_div (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hx : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
        have hy : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
        have hsy : (Real.sqrt ((k + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))).ne'
        push_cast at hx hy hsy ⊢; field_simp [hx, hy, hsy, Complex.I_ne_zero]
      simp only [Int.cast_neg, Int.cast_natCast]
      calc _ = ((diskHardyDerivativeWeight k : ℂ) *
            (((sobWeight (-((k + 1 : ℕ) : ℤ)) ^ ((1 / 2 : ℝ) + 1) : ℝ) : ℂ) /
              (Complex.I * (-((k + 1 : ℕ) : ℂ)))) * (-Complex.I)) *
            seqConv (fourierCoeff ca) (fromL2 (1 / 2 : ℝ) b) (-(k : ℤ)) := by ring
        _ = _ := by rw [hscale]
  have hprod : neumannH1SmoothMultiplier (ball (0 : ℂ) 1) a (diskHardyExtension b) =
      diskHardyExtension (normalizedHardyMultiplier (fourierCoeff ca) hca_wl1 b) := by
    apply neumannH1_eq_of_antiholomorphic_same_trace unitDisk_bounded
      isLipschitzDomain_unitDisk unitCircle_isBoundaryParam
    · rw [h1Gradient_neumannH1SmoothMultiplier, h1Gradient_neumannH1SmoothMultiplier,
        diskHardyExtension_cauchyRiemann, map_smul, smul_add]
      congr 1
      apply Lp.ext
      filter_upwards [h1SmoothCoefficientDerivativeL2_ae (ball (0 : ℂ) 1) a 0 _,
        h1SmoothCoefficientDerivativeL2_ae (ball (0 : ℂ) 1) a 1 _,
        Lp.coeFn_smul Complex.I (h1SmoothCoefficientDerivativeL2 (ball (0 : ℂ) 1) a 1 _),
        ae_restrict_mem measurableSet_ball] with z hx hy hs hz
      rw [hx, hs, Pi.smul_apply, smul_eq_mul, hy]
      change fderiv ℝ (a : ℂ → ℂ) z 1 * _ = Complex.I * (fderiv ℝ (a : ℂ → ℂ) z Complex.I * _)
      rw [ha_CR z hz]; ring
    · exact diskHardyExtension_cauchyRiemann _
    · change diskH1Trace _ = diskH1Trace _
      apply boundaryFourier.injective; apply lp.ext
      rw [← fromL2_half_diskHalfTrace, ← fromL2_half_diskHalfTrace]
      congr 1
      have hp := diskHalfTrace_smoothMultiplier a ca (diskSmoothCoefficientCircle_apply a) hca_wl1
        (diskHardyExtension b)
      rw [diskHalfTrace_diskHardyExtension_eq_of_nonpositive b hbn] at hp
      rw [diskHalfTrace_diskHardyExtension_eq_of_nonpositive _ fun n hn => by
        rw [normalizedHardyMultiplier_apply, seqConv_nonpositive hcn hbn_from n hn, mul_zero], hp]
      rfl
  apply localConformalWeightedL2Pullback_injective D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC D.hK
  apply localConformalAntiholomorphicPhaseMultiplier_injective D.F D.hhol D.hC
  rw [← localConformalH1Pullback_gradient_antiholomorphic D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC D.hK _
      (localConformalHardyH1Extension_cauchyRiemann D _)]
  change h1Gradient (ball (0 : ℂ) 1) 0 (D.pull (localConformalHardyH1Extension D _)) = _
  rw [localConformalH1Pullback_hardyExtension, localConformalHardyPrimitive, normalizedHardyPrimitive,
    ContinuousLinearMap.comp_apply, diskHardyExtension_smoothing_gradient, hder, ← hprod,
    h1Value_neumannH1SmoothMultiplier,
    localConformalWeightedL2Pullback_h1Value D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC D.hK,
    localConformalMassPullback_apply]
  change _ = localConformalAntiholomorphicPhaseMultiplier D.F (lpBoundedMultiplier _ _ _ (h1Value _ (D.pull _)))
  rw [localConformalH1Pullback_hardyExtension]
  apply Lp.ext
  filter_upwards [h1SmoothCoefficientL2_ae (ball (0 : ℂ) 1) a _,
    localConformalAntiholomorphicPhaseMultiplier_ae D.F _,
    lpBoundedMultiplier_ae (localConformalMassDensity D.F)
      (localConformalMassDensity_aemeasurable D.hR D.F D.hFs)
      (localConformalMassDensity_ae_bound D.F D.hK) _,
    ae_restrict_mem measurableSet_ball] with z ha hp hm hz
  rw [ha, hp, hm, ha_cl (ball_subset_closedBall hz), ← mul_assoc]
  have hd : deriv D.F z ≠ 0 := fun he => by
    have h := D.hC z hz; rw [he, norm_zero] at h; norm_num at h
  have hs : (‖fderiv ℝ D.F z 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    rw [real_fderiv_of_hol isOpen_ball D.hhol hz 1, mul_one]; exact norm_ne_zero_iff.mpr hd
  exact (congrArg (· * _) (div_mul_cancel₀ (conj (fderiv ℝ D.F z 1)) hs)).symm

theorem localConformalHardyH1Extension_primitive_gradient_y (D : ConformalChart) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    h1Gradient D.Ω 1 (localConformalHardyH1Extension D (localConformalHardyPrimitive D b)) =
      (-Complex.I) • h1Value D.Ω (localConformalHardyH1Extension D b) := by
  calc _ = (-Complex.I) • h1Gradient D.Ω 0 (localConformalHardyH1Extension D (localConformalHardyPrimitive D b)) := by
        rw [localConformalHardyH1Extension_cauchyRiemann, smul_smul]; simp
    _ = _ := by rw [localConformalHardyH1Extension_primitive_gradient D b hbn]

end PolyaNeumann

end
