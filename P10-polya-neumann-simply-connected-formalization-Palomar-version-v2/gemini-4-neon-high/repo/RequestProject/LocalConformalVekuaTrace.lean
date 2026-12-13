module

public import RequestProject.LocalConformalVekuaSeries
public import RequestProject.HardyVolterraBridge
public import RequestProject.VolterraUniqueness

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def localConformalCenteredCircle {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) : C(AddCircle (2 * Real.pi), ℂ) :=
  diskSmoothCoefficientCircle (smoothTraceTestsH1Coefficient
    ⟨smoothDiskCutoff R hR (fun z => F z - F 1), smoothDiskCutoff_testFunction hR (hFs.sub contDiffOn_const)⟩)

theorem localConformalCenteredCircle_apply {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) (θ : ℝ) :
    localConformalCenteredCircle hR F hFs (θ : AddCircle (2 * Real.pi)) = F (circleMap 0 1 θ) - F 1 := by
  rw [localConformalCenteredCircle, diskSmoothCoefficientCircle_apply]
  change smoothDiskCutoff R hR (fun z => F z - F 1) (circleMap 0 1 θ) = _
  exact smoothDiskCutoff_eq_closedDisk hR _ (sphere_subset_closedBall (circleMap_mem_sphere (0 : ℂ) (by norm_num) θ))

private lemma centeredCircle_isWL1 {R s : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) (hs : s ≤ 2) :
    IsWL1 s (fourierCoeff (localConformalCenteredCircle hR F hFs)) := by
  have hc : fourierCoeff (localConformalCenteredCircle hR F hFs) =
      fourierCoeffOn Real.two_pi_pos (fun θ => physicalCircleTrace F θ - physicalCircleTrace F 0) :=
    funext fun n => by
      rw [localConformalCenteredCircle, diskSmoothCoefficientCircle_coeff]
      congr 1; funext θ
      change smoothDiskCutoff R hR (fun z => F z - F 1) (circleMap 0 1 θ) = _
      rw [smoothDiskCutoff_eq_closedDisk hR _ (sphere_subset_closedBall (circleMap_mem_sphere (0 : ℂ) (by norm_num) θ))]
      simp [physicalCircleTrace, circleMap_zero]
  rw [hc]
  exact (physicalCircleTrace_fourier_weights_of_smooth_neighborhood hR F hFs).2.of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (sobWeight_pos n).le _) (norm_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_sobWeight n) hs) (norm_nonneg _))

theorem localConformalCenteredCircle_isWL1_half {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) :
    IsWL1 (1 / 2 : ℝ) (fourierCoeff (localConformalCenteredCircle hR F hFs)) :=
  centeredCircle_isWL1 hR F hFs (by norm_num)

private lemma summable_of_isWL1 {s : ℝ} (hs : 0 ≤ s) {c : ℤ → ℂ} (hc : IsWL1 s c) : Summable c :=
  (hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (one_le_sobWeight n) hs)).of_norm

private lemma circle_coeff_pow (A : C(AddCircle (2 * Real.pi), ℂ))
    (hA : Summable (fourierCoeff A)) (j : ℕ) :
    fourierCoeff (A ^ j) = seqConvPow (fourierCoeff A) j := by
  induction j with
  | zero =>
    funext n
    change fourierCoeff (fun _ : AddCircle (2 * Real.pi) => (1 : ℂ)) n = seqDelta n
    rw [show (fun _ : AddCircle (2 * Real.pi) => (1 : ℂ)) = fourier (T := 2 * Real.pi) 0 from funext fun _ => by simp,
      fourierCoeff_fourier]
    simp [seqDelta, Pi.single_apply]
  | succ j ih =>
    have hp : Integrable (A ^ j : C(AddCircle (2 * Real.pi), ℂ)) AddCircle.haarAddCircle :=
      (A ^ j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [pow_succ']
    change fourierCoeff (fun q => A q * (A q) ^ j) = seqConv (fourierCoeff A) (seqConvPow (fourierCoeff A) j)
    simpa only [ContinuousMap.pow_apply, ih] using fourierCoeff_mul_eq_seqConv A hA hp

private lemma fromL2_injective (s : ℝ) : Function.Injective (fromL2 s) := fun b d hbd =>
  lp.ext <| funext fun n => mul_left_cancel₀
    (by exact_mod_cast (Real.rpow_pos_of_pos (sobWeight_pos n) (-s)).ne' : ((sobWeight n ^ (-s) : ℝ) : ℂ) ≠ 0)
    (congrFun hbd n)

private lemma strongRecon_add {c d : ℤ → ℂ}
    (hc : Summable (fun n => ‖c n‖)) (hd : Summable (fun n => ‖d n‖)) :
    hardyCircleReconstruction (c + d) = hardyCircleReconstruction c + hardyCircleReconstruction d := by
  unfold hardyCircleReconstruction
  simp only [Pi.add_apply, add_smul]
  exact (Summable.of_norm (by simpa [norm_smul, fourier_norm] using hc)).tsum_add
    (Summable.of_norm (by simpa [norm_smul, fourier_norm] using hd))

private def strongCircleRecon : L2Z →L[ℂ] C(AddCircle (2 * Real.pi), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b => hardyCircleReconstruction (fromL2 ((1 / 2 : ℝ) + 1) b)
      map_add' := fun b d => by
        rw [fromL2_add]
        exact strongRecon_add (sq_tsum_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (isSobolevSeq_fromL2 _ b)).1
          (sq_tsum_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (isSobolevSeq_fromL2 _ d)).1
      map_smul' := fun a b => by
        rw [fromL2_smul]; unfold hardyCircleReconstruction
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul]; exact tsum_const_smul'' a }
    (Real.sqrt evalConst) fun b => by
      have hp := isSobolevSeq_fromL2 ((1 / 2 : ℝ) + 1) b
      obtain ⟨hs, hsq⟩ := sq_tsum_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hp
      have he : 0 ≤ evalConst := tsum_nonneg fun n => by have := sobWeight_pos n; positivity
      have hn := norm_sobVec ((1 / 2 : ℝ) + 1) _ hp
      rw [sobVec_fromL2] at hn
      have hs' : Summable (fun n => ‖fromL2 ((1 / 2 : ℝ) + 1) b n • fourier (T := 2 * Real.pi) n‖) := by
        simpa only [norm_smul, fourier_norm, mul_one] using hs
      calc _ ≤ ∑' n : ℤ, ‖fromL2 ((1 / 2 : ℝ) + 1) b n‖ := by
            change ‖∑' n : ℤ, fromL2 ((1 / 2 : ℝ) + 1) b n • fourier (T := 2 * Real.pi) n‖ ≤ _
            simpa only [norm_smul, fourier_norm, mul_one] using norm_tsum_le_tsum_norm hs'
        _ = Real.sqrt ((∑' n : ℤ, ‖fromL2 ((1 / 2 : ℝ) + 1) b n‖) ^ 2) :=
            (Real.sqrt_sq (tsum_nonneg fun _ => norm_nonneg _)).symm
        _ ≤ Real.sqrt (evalConst * sobNormSq ((1 / 2 : ℝ) + 1) (fromL2 ((1 / 2 : ℝ) + 1) b)) :=
            Real.sqrt_le_sqrt hsq
        _ = _ := by rw [Real.sqrt_mul he, ← hn]

theorem fromL2_half_localConformalDiskHalfTrace {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1)) (u : NeumannH1 (F '' ball (0 : ℂ) 1)) :
    fromL2 (1 / 2 : ℝ) (localConformalDiskHalfTrace hR F hFs hL u) =
      boundaryFourier (localConformalDiskH1Trace hR F hFs hL u) :=
  fromL2_half_diskHalfTrace (localConformalH1Pullback hR F hFs hL u)

theorem localConformalDiskH1Trace_affineMultiplier_pow (D : ConformalChart) (j : ℕ)
    (u : NeumannH1 D.Ω) :
    localConformalDiskH1Trace D.hR D.F D.hFs D.hL (((neumannH1AffineMultiplier D.hb (D.F 1)) ^ j) u) =
      boundaryContinuousMultiplier ((localConformalCenteredCircle D.hR D.F D.hFs) ^ j)
        (localConformalDiskH1Trace D.hR D.F D.hFs D.hL u) := by
  have hone : ∀ v : NeumannH1 D.Ω,
      localConformalDiskH1Trace D.hR D.F D.hFs D.hL (neumannH1AffineMultiplier D.hb (D.F 1) v) =
        boundaryContinuousMultiplier (localConformalCenteredCircle D.hR D.F D.hFs)
          (localConformalDiskH1Trace D.hR D.F D.hFs D.hL v) := fun v =>
    (denseRange_smoothTraceH1Lin D.hb D.hL).induction_on v
      (isClosed_eq ((localConformalDiskH1Trace D.hR D.F D.hFs D.hL).continuous.comp
        (neumannH1AffineMultiplier D.hb (D.F 1)).continuous)
        ((boundaryContinuousMultiplier _).continuous.comp (localConformalDiskH1Trace D.hR D.F D.hFs D.hL).continuous))
      fun f => by
        let af : smoothTraceTests := ⟨fun z => (z - D.F 1) * f z,
          ⟨(contDiff_id.sub contDiff_const).mul f.property.1, f.property.2.1.mul_left, subset_univ _⟩⟩
        have hsm : neumannH1AffineMultiplier D.hb (D.F 1) (smoothTraceH1 D.Ω f) = smoothTraceH1 D.Ω af := by
          apply h1Value_injective D.hL.1.1
          rw [h1Value_neumannH1AffineMultiplier, h1Value_smoothTraceH1, h1Value_smoothTraceH1]
          apply Lp.ext
          filter_upwards [neumannAffineL2Multiplier_ae (D.F 1) (neumannH1AffineBound_spec D.hb (D.F 1)) _,
            (smoothTraceTests_memLp D.Ω f).coeFn_toLp, (smoothTraceTests_memLp D.Ω af).coeFn_toLp] with z hm hf hp
          rw [hm]; change (z - D.F 1) * ((smoothTraceTests_memLp D.Ω f).toLp (f : ℂ → ℂ)) z = _
          rw [hf, hp]
        change localConformalDiskH1Trace D.hR D.F D.hFs D.hL (neumannH1AffineMultiplier D.hb (D.F 1) (smoothTraceH1 _ f)) = _
        rw [hsm]; apply Lp.ext
        filter_upwards [localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC af,
          boundaryContinuousMultiplier_ae _ (localConformalDiskH1Trace D.hR D.F D.hFs D.hL (smoothTraceH1 _ f)),
          localConformalDiskH1Trace_smooth_ae D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC f] with θ hp hm hf
        change localConformalDiskH1Trace D.hR D.F D.hFs D.hL (smoothTraceH1 _ af) θ =
          boundaryContinuousMultiplier _ (localConformalDiskH1Trace D.hR D.F D.hFs D.hL (smoothTraceH1 _ f)) θ
        rw [hp, hm, hf, localConformalCenteredCircle_apply]
  induction j with
  | zero =>
    apply Lp.ext
    filter_upwards [boundaryContinuousMultiplier_ae ((localConformalCenteredCircle D.hR D.F D.hFs) ^ 0)
      (localConformalDiskH1Trace D.hR D.F D.hFs D.hL u)] with θ hθ
    simpa only [pow_zero, ContinuousLinearMap.one_apply, ContinuousMap.one_apply, one_mul] using hθ.symm
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, hone, ih]
    apply Lp.ext
    filter_upwards [boundaryContinuousMultiplier_ae _ (boundaryContinuousMultiplier _ _),
      boundaryContinuousMultiplier_ae ((localConformalCenteredCircle D.hR D.F D.hFs) ^ j) _,
      boundaryContinuousMultiplier_ae ((localConformalCenteredCircle D.hR D.F D.hFs) ^ (j + 1)) _] with θ ha hj hs
    rw [ha, hj, hs]; simp only [ContinuousMap.pow_apply, pow_succ', ContinuousMap.mul_apply]; ring

theorem localConformalDiskHalfTrace_affineMultiplier_pow (D : ConformalChart) (j : ℕ)
    (u : NeumannH1 D.Ω) :
    localConformalDiskHalfTrace D.hR D.F D.hFs D.hL (((neumannH1AffineMultiplier D.hb (D.F 1)) ^ j) u) =
      normalizedHardyMultiplier (seqConvPow (fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs)) j)
        (wl1Norm_seqConvPow_le (by norm_num) (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) j).1
        (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL u) := by
  apply fromL2_injective (1 / 2 : ℝ); funext n
  have hpow := circle_coeff_pow _ (summable_of_isWL1 (by norm_num) (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs)) j
  rw [fromL2_half_localConformalDiskHalfTrace, localConformalDiskH1Trace_affineMultiplier_pow,
    boundaryFourier_continuousMultiplier _ (hpow ▸ summable_of_isWL1 (by norm_num)
      (wl1Norm_seqConvPow_le (by norm_num) (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) j).1),
    hpow, fromL2, normalizedHardyMultiplier_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (sobWeight n ^ (-(1 / 2 : ℝ))), sobWeight_rpow_mul_neg, Complex.ofReal_one, one_mul,
    fromL2_half_localConformalDiskHalfTrace]

theorem fromL2_localConformalHardyPrimitive_pow (D : ConformalChart) (j : ℕ) (b : L2Z) :
    fromL2 (1 / 2 : ℝ) (((localConformalHardyPrimitive D) ^ j) b) =
      antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j (fromL2 (1 / 2 : ℝ) b) := by
  induction j with
  | zero => simp [antiPrimIter]
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    change fromL2 (1 / 2 : ℝ) (normalizedHardyPrimitive _ _ _) = _
    rw [fromL2_normalizedHardyPrimitive, ih]; exact (Function.iterate_succ_apply' _ _ _).symm

theorem normalizedHardyAverage_localConformalHardyPrimitive_pow (D : ConformalChart) (j : ℕ) (b : L2Z) :
    normalizedHardyAverage (((localConformalHardyPrimitive D) ^ j) b) =
      antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j (normalizedHardyAverage b) := by
  induction j with
  | zero => simp [antiPrimIter]
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    change normalizedHardyAverage (normalizedHardyPrimitive _ _ _) = _
    rw [normalizedHardyAverage_primitive, ih]; exact (Function.iterate_succ_apply' _ _ _).symm

def localConformalPrimitiveCircle (F : ℂ → ℂ) : C(AddCircle (2 * Real.pi), ℂ) :=
  hardyCircleReconstruction (localConformalHardyPrimitiveMultiplier F)

theorem localConformalPrimitiveCircle_coeff {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) :
    fourierCoeff (localConformalPrimitiveCircle F) = localConformalHardyPrimitiveMultiplier F :=
  hardyCircleReconstruction_fourierCoeff (summable_norm_of_isWL1_one
    (physicalCircleTrace_fourier_weights_of_smooth_neighborhood hR F hFs).1)

theorem localConformalPrimitiveCircle_apply {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R)) (θ : ℝ) :
    localConformalPrimitiveCircle F (θ : AddCircle (2 * Real.pi)) = conj (deriv (physicalCircleTrace F) θ) := by
  have ha : Summable (fun n => ‖localConformalHardyPrimitiveMultiplier F n‖) :=
    summable_norm_of_isWL1_one (physicalCircleTrace_fourier_weights_of_smooth_neighborhood hR F hFs).1
  change hardyCircleReconstruction (localConformalHardyPrimitiveMultiplier F) (θ : AddCircle (2 * Real.pi)) = _
  rw [hardyCircleReconstruction_coe ha]
  exact hardyFourierTrace_physical_conj_deriv_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top)) θ

theorem localConformalHardyPrimitive_pow_volterra_of_H1 (D : ConformalChart) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (normalizedHardyAverage b))
    (j : ℕ) (θ : ℝ) :
    hardyFourierTrace (normalizedHardyAverage (((localConformalHardyPrimitive D) ^ j) b)) θ =
      volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
        (hardyFourierTrace (normalizedHardyAverage b)) j θ := by
  have hcc := localConformalPrimitiveCircle_coeff D.hR D.F D.hFs
  rw [normalizedHardyAverage_localConformalHardyPrimitive_pow, ← hcc,
    hardyFourierTrace_antiPrimIter_eq_volterraPrimitiveIterate (localConformalPrimitiveCircle D.F)
      (hcc ▸ (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1) hb1
      (hcc ▸ localConformalHardyPrimitiveMultiplier_strictNegative D.hR D.F D.hFs D.hhol)
      (fun n hn => by simp [normalizedHardyAverage, fromL2, hbn n hn])]
  rw [show (fun s : ℝ => localConformalPrimitiveCircle D.F (s : AddCircle (2 * Real.pi))) =
      fun s => conj (deriv (physicalCircleTrace D.F) s) from funext (localConformalPrimitiveCircle_apply D.hR D.F D.hFs)]

theorem fromL2_half_smoothing_one (b : L2Z) :
    fromL2 (1 / 2 : ℝ) (sobolevSmoothing 1 (by norm_num) b) = fromL2 ((1 / 2 : ℝ) + 1) b := by
  funext n
  simp only [fromL2, sobolevSmoothing, diagOp_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (sobWeight_pos n)]; norm_num

def localConformalVekuaBoundary (D : ConformalChart) (E : ℂ) : L2Z →L[ℂ] L2Z :=
  (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL).comp (localConformalVekuaH1AtBoundaryOrigin D E)

private lemma vekuaBoundary_strong_remainder (D : ConformalChart) (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    ∃ (hT : ∀ j : ℕ, IsSobolevSeq ((1 / 2 : ℝ) + 1)
          (vekuaBdryTerm (fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs))
            (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) (j + 1))) (r : L2Z),
      HasSum (fun j : ℕ => physicalVekuaCoeff E (j + 1) • sobVec ((1 / 2 : ℝ) + 1) _ (hT j)) r ∧
      localConformalVekuaBoundary D E b - b = sobolevSmoothing 1 (by norm_num) r := by
  have hterm : ∀ j n, localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
      (((neumannH1AffineMultiplier D.hb (D.F 1)) ^ j)
        (localConformalHardyH1Extension D (((localConformalHardyPrimitive D) ^ j) b))) n =
      ((sobWeight n ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        vekuaBdryTerm (fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs))
          (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) j n := fun j n => by
    rw [localConformalDiskHalfTrace_affineMultiplier_pow,
      localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive D _
        (localConformalHardyPrimitive_pow_nonpositive D b hbn j),
      normalizedHardyMultiplier_apply, fromL2_localConformalHardyPrimitive_pow]; rfl
  obtain ⟨hT, hN, -⟩ := vekuaBdry_sub_one_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (centeredCircle_isWL1 D.hR D.F D.hFs (by norm_num))
    (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
    (isSobolevSeq_fromL2 (1 / 2 : ℝ) b) E
  let f : ℕ → L2Z := fun j => physicalVekuaCoeff E (j + 1) • sobVec ((1 / 2 : ℝ) + 1) _ (hT j)
  have hs : HasSum f (∑' j, f j) := (show Summable (fun j => ‖f j‖) from hN).of_norm.hasSum
  have hm := (sobolevSmoothing 1 (by norm_num)).hasSum hs
  have hsmooth : ∀ j, sobolevSmoothing 1 (by norm_num) (f j) =
      physicalVekuaCoeff E (j + 1) • localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
        (((neumannH1AffineMultiplier D.hb (D.F 1)) ^ (j + 1))
          (localConformalHardyH1Extension D (((localConformalHardyPrimitive D) ^ (j + 1)) b))) := fun j => by
    ext n; simp only [f, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sobolevSmoothing,
      diagOp_apply, sobVec_apply, hterm]
    have hw : ((sobWeight n ^ (-(1 : ℝ)) : ℝ) : ℂ) * ((sobWeight n ^ ((1 / 2 : ℝ) + 1) : ℝ) : ℂ) =
        ((sobWeight n ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (sobWeight_pos n)]; norm_num
    linear_combination physicalVekuaCoeff E (j + 1) *
      vekuaBdryTerm (fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs))
        (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) (j + 1) n * hw
  have ht := (hasSum_nat_add_iff' 1).2 (localConformalVekuaH1_halfTrace_hasSum D (D.F 1) E b)
  have h0 : physicalVekuaCoeff E 0 • localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
      (((neumannH1AffineMultiplier D.hb (D.F 1)) ^ 0)
        (localConformalHardyH1Extension D (((localConformalHardyPrimitive D) ^ 0) b))) = b := by
    simp only [physicalVekuaCoeff_zero, pow_zero, ContinuousLinearMap.one_apply, one_smul]
    exact localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive D b hbn
  simp only [Finset.sum_range_one, h0] at ht
  exact ⟨hT, ∑' j, f j, hs, ht.unique (by simpa only [hsmooth] using hm)⟩

theorem localConformalVekuaBoundary_raw_H1 (D : ConformalChart) (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) (localConformalVekuaBoundary D E b)) := by
  obtain ⟨_, r, _, hr⟩ := vekuaBoundary_strong_remainder D E b hbn
  rw [show localConformalVekuaBoundary D E b = b + sobolevSmoothing 1 (by norm_num) r from
    (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _), fromL2_add, fromL2_half_smoothing_one]
  exact isSobolevSeq_add hb1 (sobNormSq_mono (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ) + 1)
    (isSobolevSeq_fromL2 ((1 / 2 : ℝ) + 1) r)).1

theorem localConformalVekuaBoundary_volterra_hasSum_of_H1 (D : ConformalChart) (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (θ : ℝ) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E j * (D.F (circleMap 0 1 θ) - D.F 1) ^ j *
      volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
        (hardyFourierTrace (fromL2 (1 / 2 : ℝ) b)) j θ)
      (hardyFourierTrace (fromL2 (1 / 2 : ℝ) (localConformalVekuaBoundary D E b)) θ) := by
  obtain ⟨hT, r, hs, hr⟩ := vekuaBoundary_strong_remainder D E b hbn
  have hseq : fromL2 (1 / 2 : ℝ) (localConformalVekuaBoundary D E b) =
      fromL2 (1 / 2 : ℝ) b + fromL2 ((1 / 2 : ℝ) + 1) r := by
    rw [show localConformalVekuaBoundary D E b = b + sobolevSmoothing 1 (by norm_num) r from
      (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _), fromL2_add, fromL2_half_smoothing_one]
  have hr1 : IsSobolevSeq 1 (fromL2 ((1 / 2 : ℝ) + 1) r) :=
    (sobNormSq_mono (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ) + 1) (isSobolevSeq_fromL2 _ r)).1
  have hbs : Summable (fun n => ‖fromL2 (1 / 2 : ℝ) b n‖) :=
    (sq_tsum_norm_le (s := 0) (by norm_num) (by simpa using hb1)).1
  have hrs : Summable (fun n => ‖fromL2 ((1 / 2 : ℝ) + 1) r n‖) :=
    (sq_tsum_norm_le (s := 0) (by norm_num) (by simpa using hr1)).1
  have hsum : Summable (fun n => ‖(fromL2 (1 / 2 : ℝ) b + fromL2 ((1 / 2 : ℝ) + 1) r) n‖) :=
    (sq_tsum_norm_le (s := 0) (by norm_num) (by simpa using isSobolevSeq_add hb1 hr1)).1
  have hval : hardyFourierTrace (fromL2 (1 / 2 : ℝ) (localConformalVekuaBoundary D E b)) θ =
      hardyFourierTrace (fromL2 (1 / 2 : ℝ) b) θ + strongCircleRecon r (θ : AddCircle (2 * Real.pi)) := by
    rw [hseq, ← hardyCircleReconstruction_coe hsum, strongRecon_add hbs hrs, ContinuousMap.add_apply,
      hardyCircleReconstruction_coe hbs]; rfl
  have hterm_vol : ∀ j : ℕ, hardyFourierTrace
      (vekuaBdryTerm (fourierCoeff (localConformalCenteredCircle D.hR D.F D.hFs))
        (localConformalHardyPrimitiveMultiplier D.F) (fromL2 (1 / 2 : ℝ) b) j) θ =
      (D.F (circleMap 0 1 θ) - D.F 1) ^ j *
        volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
          (hardyFourierTrace (fromL2 (1 / 2 : ℝ) b)) j θ := fun j => by
    let A := localConformalPrimitiveCircle D.F
    let G := localConformalCenteredCircle D.hR D.F D.hFs
    let h := fromL2 (1 / 2 : ℝ) b
    have ha : IsWL1 1 (localConformalHardyPrimitiveMultiplier D.F) :=
      (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1
    have hsi : Summable (fun n => ‖antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j h n‖) :=
      summable_norm_antiPrimIter_of_H1 ha hb1 j
    let H := hardyCircleReconstruction (antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j h)
    have hH : fourierCoeff H = antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j h :=
      hardyCircleReconstruction_fourierCoeff hsi
    have hg := localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs
    have hGp := circle_coeff_pow G (summable_of_isWL1 (by norm_num) hg) j
    have hP : fourierCoeff ((G ^ j) * H) = vekuaBdryTerm (fourierCoeff G) (localConformalHardyPrimitiveMultiplier D.F) h j := by
      change fourierCoeff (fun q => (G ^ j) q * H q) = _
      rw [fourierCoeff_mul_eq_seqConv (G ^ j)
        (hGp ▸ summable_of_isWL1 (by norm_num) (wl1Norm_seqConvPow_le (by norm_num) hg j).1)
        (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hGp, hH]; rfl
    have hPabs : Summable (fun n => ‖fourierCoeff ((G ^ j) * H) n‖) := by
      rw [hP]
      have hg0 : IsWL1 0 (seqConvPow (fourierCoeff G) j) :=
        (wl1Norm_seqConvPow_le (by norm_num) hg j).1.of_nonneg_of_le
          (fun n => mul_nonneg (Real.rpow_nonneg (sobWeight_pos n).le _) (norm_nonneg _))
          (fun n => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_sobWeight n) (by norm_num)) (norm_nonneg _))
      have hi0 : IsWL1 0 (antiPrimIter (localConformalHardyPrimitiveMultiplier D.F) j h) := by
        simpa only [IsWL1, Real.rpow_zero, one_mul] using hsi
      simpa only [vekuaBdryTerm, IsWL1, Real.rpow_zero, one_mul] using
        (wl1Norm_seqConv_le (by norm_num : (0 : ℝ) ≤ 0) hg0 hi0).2.1
    have hcc := localConformalPrimitiveCircle_coeff D.hR D.F D.hFs
    have hJ := hardyFourierTrace_antiPrimIter_eq_volterraPrimitiveIterate A (hcc ▸ ha) hb1
      (hcc ▸ localConformalHardyPrimitiveMultiplier_strictNegative D.hR D.F D.hFs D.hhol)
      (fun n hn => by simp [h, fromL2, hbn n hn]) j θ
    rw [hcc, show (fun s : ℝ => A (s : AddCircle (2 * Real.pi))) = fun s => conj (deriv (physicalCircleTrace D.F) s)
      from funext (localConformalPrimitiveCircle_apply D.hR D.F D.hFs)] at hJ
    rw [← hP, hardyFourierTrace_fourierCoeff _ hPabs θ]
    change (G (θ : AddCircle (2 * Real.pi))) ^ j * H (θ : AddCircle (2 * Real.pi)) = _
    rw [localConformalCenteredCircle_apply, hardyCircleReconstruction_coe hsi, hJ]
  have heval := (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * Real.pi))).hasSum (strongCircleRecon.hasSum hs)
  have ht : ∀ j : ℕ, strongCircleRecon (physicalVekuaCoeff E (j + 1) • sobVec ((1 / 2 : ℝ) + 1) _ (hT j))
      (θ : AddCircle (2 * Real.pi)) =
      physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 θ) - D.F 1) ^ (j + 1) *
        volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
          (hardyFourierTrace (fromL2 (1 / 2 : ℝ) b)) (j + 1) θ := fun j => by
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    change physicalVekuaCoeff E (j + 1) * hardyCircleReconstruction (fromL2 ((1 / 2 : ℝ) + 1) (sobVec _ _ (hT j))) _ = _
    rw [fromL2_sobVec, hardyCircleReconstruction_coe (sq_tsum_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (hT j)).1,
      hterm_vol (j + 1)]; ring
  refine (hasSum_nat_add_iff' 1).1 ?_
  change HasSum (fun j => _) (hardyFourierTrace _ θ - _)
  have htail : HasSum (fun j : ℕ => physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 θ) - D.F 1) ^ (j + 1) *
      volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
        (hardyFourierTrace (fromL2 (1 / 2 : ℝ) b)) (j + 1) θ)
      (strongCircleRecon r (θ : AddCircle (2 * Real.pi))) := heval.congr_fun fun j => (ht j).symm
  simpa only [Finset.sum_range_one, physicalVekuaCoeff_zero, pow_zero, one_mul, volterraPrimitiveIterate,
    hval, add_sub_cancel_left] using htail

theorem localConformalVekuaH1_eq_zero_input_of_coordinate_trace_zero (D : ConformalChart) (E : ℂ)
    (b : L2Z) (hbn : IsNonpositiveFourierSupport b)
    (ht : localConformalDiskH1Trace D.hR D.F D.hFs D.hL (localConformalVekuaH1AtBoundaryOrigin D E b) = 0) :
    b = 0 := by
  have hz : localConformalVekuaBoundary D E b = 0 := fromL2_injective (1 / 2 : ℝ) <| by
    change fromL2 (1 / 2 : ℝ) (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
      (localConformalVekuaH1AtBoundaryOrigin D E b)) = fromL2 (1 / 2 : ℝ) 0
    rw [fromL2_half_localConformalDiskHalfTrace, ht, map_zero]; funext n; simp [fromL2]
  obtain ⟨_, r, _, hr⟩ := vekuaBoundary_strong_remainder D E b hbn
  rw [hz, zero_sub] at hr
  have hb3 : IsSobolevSeq ((1 / 2 : ℝ) + 1) (fromL2 (1 / 2 : ℝ) b) := by
    rw [show b = sobolevSmoothing 1 (by norm_num) (-r) by rw [map_neg, ← hr, neg_neg], fromL2_half_smoothing_one]
    exact isSobolevSeq_fromL2 _ (-r)
  have hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b) := (sobNormSq_mono (by norm_num) hb3).1
  have hbs := (sq_tsum_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hb3).1
  set h := hardyFourierTrace (fromL2 (1 / 2 : ℝ) b)
  have hh : Continuous h := continuous_hardyFourierTrace hbs
  let A := localConformalPrimitiveCircle D.F
  let G := localConformalCenteredCircle D.hR D.F D.hFs
  have ha : Continuous (fun s => conj (deriv (physicalCircleTrace D.F) s)) := by
    rw [← show (fun s : ℝ => A (s : AddCircle (2 * Real.pi))) = _ from funext (localConformalPrimitiveCircle_apply D.hR D.F D.hFs)]
    exact A.continuous.comp (AddCircle.continuous_mk' _)
  have hshift : ∀ j, volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
      (volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h 1) j =
      volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h (j + 1) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => funext t; change (∫ s in (0 : ℝ)..t, _ * _) = _; rw [ih]; rfl
  have hzero : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), h t = 0 := by
    set K := ‖-E / 4‖; set B := ‖G‖; set M := ‖A‖; set x := K * B * M * (2 * Real.pi)
    refine continuous_eq_zero_of_norm_le_volterra hh (by positivity : 0 ≤ K * B * M * Real.exp x) fun t ht => ?_
    have hsum0 := localConformalVekuaBoundary_volterra_hasSum_of_H1 D E b hbn hb1 t
    rw [hz, show fromL2 (1 / 2 : ℝ) 0 = 0 from funext fun _ => by simp [fromL2],
      show hardyFourierTrace (0 : ℤ → ℂ) t = 0 by simp [hardyFourierTrace]] at hsum0
    have hsum := (hasSum_nat_add_iff' 1).2 hsum0
    simp only [Finset.sum_range_one, physicalVekuaCoeff_zero, pow_zero, one_mul, volterraPrimitiveIterate, zero_sub] at hsum
    change HasSum _ (-h t) at hsum
    set I := ∫ s in (0 : ℝ)..t, ‖h s‖
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _
    have ha_le : ∀ s, ‖conj (deriv (physicalCircleTrace D.F) s)‖ ≤ M := fun s => by
      rw [← localConformalPrimitiveCircle_apply D.hR D.F D.hFs]; exact A.norm_coe_le_norm _
    have hfirst : ∀ s ∈ Icc 0 t, ‖volterraPrimitiveIterate (fun u => conj (deriv (physicalCircleTrace D.F) u)) h 1 s‖ ≤ M * I :=
      fun s hs => by
        change ‖∫ u in (0 : ℝ)..s, _‖ ≤ _
        calc _ ≤ ∫ u in (0 : ℝ)..s, ‖conj (deriv (physicalCircleTrace D.F) u) * h u‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ u in (0 : ℝ)..s, M * ‖h u‖ := intervalIntegral.integral_mono_on hs.1
              ((ha.mul hh).norm.intervalIntegrable 0 s) ((continuous_const.mul hh.norm).intervalIntegrable 0 s)
              fun u _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_le u) (norm_nonneg _)
          _ = M * ∫ u in (0 : ℝ)..s, ‖h u‖ := intervalIntegral.integral_const_mul _ _
          _ ≤ M * I := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
              (Eventually.of_forall fun _ => norm_nonneg _) (hh.norm.intervalIntegrable 0 t)) (norm_nonneg A)
    have hmajor : ∀ j : ℕ, ‖physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 t) - D.F 1) ^ (j + 1) *
        volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h (j + 1) t‖ ≤
        (K * B * M * I) * (x ^ j / (j.factorial : ℝ)) := fun j => by
      have hc : ‖physicalVekuaCoeff E (j + 1)‖ ≤ K ^ (j + 1) := by
        rw [norm_physicalVekuaCoeff]
        exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (j + 1)))
      have hg : ‖(D.F (circleMap 0 1 t) - D.F 1) ^ (j + 1)‖ ≤ B ^ (j + 1) := by
        rw [norm_pow, ← localConformalCenteredCircle_apply D.hR D.F D.hFs]
        exact pow_le_pow_left₀ (norm_nonneg _) (G.norm_coe_le_norm _) _
      have hmt : 0 ≤ M * t := mul_nonneg (norm_nonneg A) ht.1
      have hj := (hshift j ▸ volterraPrimitiveIterate_bound_uniform ha
        (continuous_volterraPrimitiveIterate ha hh 1) ht.1 (norm_nonneg A) (mul_nonneg (norm_nonneg A) hI)
        (fun s _ => ha_le s) hfirst j t ⟨ht.1, le_rfl⟩).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hmt (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg A)) j)
          (mul_nonneg (norm_nonneg A) hI)) (Nat.cast_nonneg _))
      calc _ ≤ (K ^ (j + 1) * B ^ (j + 1)) * ((M * I) * (M * (2 * Real.pi)) ^ j / (j.factorial : ℝ)) := by
            simp only [norm_mul]; gcongr
        _ = _ := by dsimp only [x]; rw [pow_succ, pow_succ, mul_pow, mul_pow, mul_pow]; ring
    have hmaj : Summable (fun j : ℕ => (K * B * M * I) * (x ^ j / (j.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial x).mul_left _
    have hn : Summable (fun j => ‖physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 t) - D.F 1) ^ (j + 1) *
        volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h (j + 1) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor hmaj
    calc ‖h t‖ = ‖∑' j : ℕ, physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 t) - D.F 1) ^ (j + 1) *
            volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h (j + 1) t‖ := by
          rw [← norm_neg (h t), ← hsum.tsum_eq]; rfl
      _ ≤ ∑' j : ℕ, ‖physicalVekuaCoeff E (j + 1) * (D.F (circleMap 0 1 t) - D.F 1) ^ (j + 1) *
            volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s)) h (j + 1) t‖ :=
          norm_tsum_le_tsum_norm hn
      _ ≤ ∑' j : ℕ, (K * B * M * I) * (x ^ j / (j.factorial : ℝ)) := Summable.tsum_le_tsum hmajor hn hmaj
      _ = (K * B * M * Real.exp x) * I := by rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring
  refine fromL2_injective (1 / 2 : ℝ) (funext fun n => ?_)
  change fromL2 (1 / 2 : ℝ) b n = fromL2 (1 / 2 : ℝ) 0 n
  rw [← congrFun (hardyCircleReconstruction_fourierCoeff hbs) n, fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hi : (∫ θ in (0 : ℝ)..2 * Real.pi, fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) •
      hardyCircleReconstruction (fromL2 (1 / 2 : ℝ) b) (θ : AddCircle (2 * Real.pi))) = 0 := by
    calc _ = ∫ _ in (0 : ℝ)..2 * Real.pi, (0 : ℂ) := intervalIntegral.integral_congr fun θ hθ => by
          rw [uIcc_of_le Real.two_pi_pos.le] at hθ
          change fourier _ _ • _ = (0 : ℂ)
          rw [hardyCircleReconstruction_coe hbs]
          change fourier _ _ • h θ = 0
          rw [hzero θ hθ, smul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hi, smul_zero]; simp [fromL2]

end PolyaNeumann

end
