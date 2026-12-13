module

public import HypoellipticAleksandrov.Parabolic.MovingLensSourceABP
public import Mathlib.Tactic.Positivity

/-!
# Supplied-source lower bound on a physical moving lens

This module closes the physical-coordinate contact/area argument with the
finite restricted parabolic norm of the supplied source.  It uses no
transformed operator or measure surface.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal MatrixOrder

private def movingLensSourceConstant (d : Nat) (lam kappa : Real) : Real :=
  (4 / ((d : Real) + 1)) *
    ((movingLensVelocityFootprint d kappa ^ d) /
      ((volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal * lam ^ d)) ^
        (1 / ((d : Real) + 1) : Real)

private theorem movingLensSourceConstant_pos
    d {lam kappa} (hlam : 0 < lam) (hkappa : 0 < kappa) :
    0 < movingLensSourceConstant d lam kappa := by
  refine mul_pos (div_pos (by norm_num) (by positivity))
    (Real.rpow_pos_of_pos (div_pos (pow_pos ?_ d) (mul_pos
      (PDE.volume_euclideanBall_toReal_pos 0 (by norm_num)) (pow_pos hlam d))) _)
  exact add_pos_of_pos_of_nonneg hkappa
    (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (le_of_lt hkappa) _))

section
variable {d : ℕ}

private theorem measurable_movingLensSourceSignSet_of_localC2 {xi eps tau} {y : PDE.Vec d}
    {u}
    (hlocal : ∀ z ∈ movingLensActive xi eps tau y, ContDiffAt Real 2 u z) :
    MeasurableSet (movingLensSourceSignSet xi eps tau y u) := by
  let O := {z | 0 < z.1 /\ z.1 < tau /\
    PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1}
  have hO : IsOpen O := by
    rw [show O = {z | 0 < z.1 /\
        PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1} ∩
          {z | z.1 < tau} by
      aesop]
    exact (isOpen_movingLensPositiveSpatialStrict xi eps y).inter
      (isOpen_Iio.preimage continuous_fst)
  have hO_active : O ⊆ movingLensActive xi eps tau y := by
    rintro z ⟨hzpos, hzlt, hzspatial⟩
    exact ⟨hzpos, hzlt.le, hzspatial⟩
  have huO : ContDiffOn Real 2 u O := fun z hz =>
    (hlocal z (hO_active hz)).contDiffWithinAt
  have hDu : ContDiffOn Real 1 (fderiv Real u) O :=
    huO.fderiv_of_isOpen hO (by norm_num)
  have hD2u : ContDiffOn Real 0 (fderiv Real (fderiv Real u)) O :=
    hDu.fderiv_of_isOpen hO (by norm_num)
  have htime : ContinuousOn (timeDerivative u) O := by
    unfold timeDerivative
    simpa using hDu.continuousOn.clm_apply continuousOn_const
  have hhess : ContinuousOn (velocityHessian u) O := by
    unfold velocityHessian
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simpa using hD2u.continuousOn.clm_apply continuousOn_const |>.clm_apply continuousOn_const
  have hpsdclosed : IsClosed {H : PDE.Mat d | H.PosSemidef} := by
    have hhermitian : IsClosed {H : PDE.Mat d | H.IsHermitian} := by
      have hset :
          {H : PDE.Mat d | H.IsHermitian} =
            ⋂ i : Fin d, ⋂ j : Fin d, {H : PDE.Mat d | H j i = H i j} := by
        ext H
        simp
        constructor
        · intro h i j
          exact h.apply i j
        · intro h
          apply Matrix.IsHermitian.ext
          intro i j
          exact h i j
      rw [hset]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)
    have hset :
        {H : PDE.Mat d | H.PosSemidef} =
          {H : PDE.Mat d | H.IsHermitian} ∩
            ⋂ q : PDE.Vec d, {H : PDE.Mat d | 0 ≤ dotProduct q (H.mulVec q)} := by
      ext H
      simp
      exact Matrix.posSemidef_iff_dotProduct_mulVec
    rw [hset]
    refine hhermitian.inter (isClosed_iInter fun q => ?_)
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  rw [show movingLensSourceSignSet xi eps tau y u =
      (O ∩ {z | 0 < u z}) ∩ (O ∩ {z | 0 ≤ timeDerivative u z}) ∩
        (O ∩ {z | (-velocityHessian u z).PosSemidef}) by
    ext z
    constructor
    · rintro ⟨ht0, httau, hspatial, hpositivez, htimez, hpsdz⟩
      exact ⟨⟨⟨⟨ht0, httau, hspatial⟩, hpositivez⟩,
        ⟨⟨ht0, httau, hspatial⟩, htimez⟩⟩,
        ⟨⟨ht0, httau, hspatial⟩, hpsdz⟩⟩
    · rintro ⟨⟨⟨hOpositive, hpositivez⟩, ⟨hOtime, htimez⟩⟩, ⟨hOpsd, hpsdz⟩⟩
      exact ⟨hOpositive.1, hOpositive.2.1, hOpositive.2.2,
        hpositivez, htimez, hpsdz⟩]
  refine ((((huO.continuousOn).isOpen_inter_preimage hO isOpen_Ioi).measurableSet).inter ?_).inter (by
    rw [show O ∩ {z | (-velocityHessian u z).PosSemidef} = O \ (O ∩
        (-velocityHessian u ·) ⁻¹' {H : PDE.Mat d | H.PosSemidef}ᶜ) by
      aesop]
    exact hO.measurableSet.diff
      ((hhess.neg).isOpen_inter_preimage hO hpsdclosed.isOpen_compl).measurableSet)
  rw [show O ∩ {z | 0 ≤ timeDerivative u z} =
      O \ (O ∩ timeDerivative u ⁻¹' Set.Iio 0) by
    ext z
    constructor
    · rintro ⟨hz, htimez⟩
      simp_all
    · rintro ⟨hz, hnotnegative⟩
      exact ⟨hz, le_of_not_gt fun hnegative => hnotnegative ⟨hz, hnegative⟩⟩]
  exact hO.measurableSet.diff
    (htime.isOpen_inter_preimage hO isOpen_Iio).measurableSet

private theorem movingLens_source_height_le_constant_mul_norm {lam kappa tau eps} {y}
    {A} {F u}
    (hd : 0 < d) (hlam : 0 < lam) (hkappa : 0 < kappa)
    (hkappa_one : kappa <= 1) (htau : 0 < tau) (htau_kappa : tau <= kappa⁻¹)
    (heps : 0 < eps) (heps_small : 2 * eps ^ 2 < kappa ^ 2)
    (hy : PDE.vecNormSq y <= d * kappa ^ (-4 : Int))
    (hucont : ContinuousOn u
      (movingLensClosed (movingLensSignXi kappa) eps tau y))
    (hFcont : ContinuousOn F
      (movingLensClosed (movingLensSignXi kappa) eps tau y))
    (hulocal : ∀ z ∈ movingLensActive (movingLensSignXi kappa) eps tau y,
      ContDiffAt Real 2 u z)
    (hlower : HasLowerEllipticityOn lam A
      (movingLensActive (movingLensSignXi kappa) eps tau y))
    (hsub : ∀ z ∈ movingLensActive (movingLensSignXi kappa) eps tau y,
      parabolicOperator A u z <= F z)
    (hboundary : ∀ z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y \
      movingLensActive (movingLensSignXi kappa) eps tau y, u z <= 0) :
    u (tau, tau • y) <= movingLensSourceConstant d lam kappa *
      parabolicLpNormOn d F
        (movingLensClosed (movingLensSignXi kappa) eps tau y) := by
  let L := movingLensClosed (movingLensSignXi kappa) eps tau y
  let R := movingLensVelocityFootprint d kappa
  let omega := (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal
  let q := ((d : Real) + 1) ^ (d + 1)
  let I := ∫ z in L, |F z| ^ (d + 1) ∂volume
  have hLcompact : IsCompact L := isCompact_movingLensClosed (by
    unfold movingLensSignXi
    positivity) heps htau.le
  have hLmeas := hLcompact.measurableSet
  have hFmem :
    MemLp F (parabolicExponent d)
    (volume.restrict (movingLensClosed (movingLensSignXi kappa) eps tau y)) := by
    let L := movingLensClosed (movingLensSignXi kappa) eps tau y
    have hLcompact : IsCompact L :=
      isCompact_movingLensClosed (by
        unfold movingLensSignXi
        positivity) heps htau.le
    have hLmeas := hLcompact.measurableSet
    letI : IsFiniteMeasure (volume.restrict L) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hLcompact.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hLcompact.exists_bound_of_continuousOn hFcont
    refine MemLp.of_bound (hFcont.aestronglyMeasurable hLmeas) C ?_
    filter_upwards [ae_restrict_mem hLmeas] with z hz
    exact hC z hz
  have hnorm :
    parabolicLpNormOn d F
    (movingLensClosed (movingLensSignXi kappa) eps tau y) =
    (∫ z in movingLensClosed (movingLensSignXi kappa) eps tau y,
      |F z| ^ (d + 1) ∂volume) ^ (1 / (d + 1) : Real) := by
    have hp : 0 < (d : Real) + 1 := by positivity
    have hFmem' : MemLp F (ENNReal.ofReal ((d : Real) + 1))
        (volume.restrict (movingLensClosed (movingLensSignXi kappa) eps tau y)) := by
      rw [<- parabolicExponent_eq_ofReal]
      exact hFmem
    rw [parabolicLpNormOn, parabolicELpNormOn, parabolicExponent_eq_ofReal]
    calc
      (eLpNorm F (ENNReal.ofReal ((d : Real) + 1))
          (volume.restrict (movingLensClosed (movingLensSignXi kappa) eps tau y))).toReal =
        (∫ z in movingLensClosed (movingLensSignXi kappa) eps tau y,
          ‖F z‖ ^ ((d : Real) + 1) ∂volume) ^ (1 / ((d : Real) + 1) : Real) :=
        PDE.toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp hFmem'
      _ = (∫ z in movingLensClosed (movingLensSignXi kappa) eps tau y,
          |F z| ^ (d + 1) ∂volume) ^ (1 / ((d : Real) + 1) : Real) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        rw [Real.norm_eq_abs,
          show ((d : Real) + 1) = ((d + 1 : Nat) : Real) by norm_num,
          Real.rpow_natCast]
  have hR : 0 < R := add_pos_of_pos_of_nonneg hkappa
      (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (le_of_lt hkappa) _))
  have homega : 0 < omega := PDE.volume_euclideanBall_toReal_pos (0 : PDE.Vec d) (by norm_num)
  have hlamPow := pow_pos hlam d
  have hq : 0 < q := by positivity
  have hI : 0 <= I := integral_nonneg fun z => pow_nonneg (abs_nonneg _) _
  by_cases hMnonpos : u (tau, tau • y) <= 0
  · calc
      u (tau, tau • y) <= 0 := hMnonpos
      _ <= movingLensSourceConstant d lam kappa * parabolicLpNormOn d F L :=
        mul_nonneg (movingLensSourceConstant_pos d hlam hkappa).le
          (ENNReal.toReal_nonneg)
  let M := u (tau, tau • y)
  have hM := lt_of_not_ge hMnonpos
  have hwedge := by
    let xi := movingLensSignXi kappa
    let L := movingLensClosed xi eps tau y
    let S := movingLensSourceSignSet xi eps tau y u
    let q := ((d : Real) + 1) ^ (d + 1)
    have hqpos : 0 < q := by positivity
    have hdenpos := mul_pos hqpos (pow_pos hlam d)
    have harea := movingLensSlopeInterceptWedge_volume_le_lintegral_abs_det_fderiv
      hulocal (movingLensSlopeInterceptWedge_subset_image_signSet_local d hd kappa tau eps y hkappa hkappa_one htau htau_kappa heps heps_small hy u hucont hulocal hboundary M hM (rfl))
    have hSL : S ⊆ L := by
      intro z hz
      exact movingLensActive_subset_movingLensClosed xi eps tau y
        ⟨hz.1, hz.2.1.le, hz.2.2.1⟩
    have hpointwise : ∀ z ∈ S,
        ENNReal.ofReal |((fderiv Real (parabolicNormalMap u 0) z).det)| <=
          ENNReal.ofReal (|F z| ^ (d + 1) / (q * lam ^ d)) := by
      intro z hz
      have hzActive : z ∈ movingLensActive xi eps tau y :=
        ⟨hz.1, hz.2.1.le, hz.2.2.1⟩
      have hlo := hlower.le hzActive
      have hJ := abs_det_fderiv_parabolicNormalMap_le_source_of_signs (y₀ := 0)
        (hulocal z hzActive) hz.2.2.2.2.1 hz.2.2.2.2.2 (posDef_of_loewner_lower hlam hlo) (hsub z hzActive)
      have hdenle :=
        mul_le_mul_of_nonneg_left (det_lower_of_loewner hlam hlo) hqpos.le
      have hfirst : |((fderiv Real (parabolicNormalMap u 0) z).det)| <=
          (max (F z) 0) ^ (d + 1) / (q * lam ^ d) := by
        calc
          |((fderiv Real (parabolicNormalMap u 0) z).det)| <=
              (max (F z) 0) ^ (d + 1) / (q * (coefficientAt A z).det) := hJ
          _ <= (max (F z) 0) ^ (d + 1) / (q * lam ^ d) :=
            div_le_div_of_nonneg_left (pow_nonneg (le_max_right _ _) _) hdenpos hdenle
      apply ENNReal.ofReal_le_ofReal
      calc
        |((fderiv Real (parabolicNormalMap u 0) z).det)| <=
            (max (F z) 0) ^ (d + 1) / (q * lam ^ d) := hfirst
        _ <= |F z| ^ (d + 1) / (q * lam ^ d) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (le_max_right _ _)
              (max_le (le_abs_self _) (abs_nonneg _)) _) hdenpos.le
    have hsign :
        (∫⁻ z in S,
          ENNReal.ofReal |((fderiv Real (parabolicNormalMap u 0) z).det)| ∂volume) <=
          ∫⁻ z in S, ENNReal.ofReal (|F z| ^ (d + 1) /
            (q * lam ^ d)) ∂volume := by
      apply MeasureTheory.setLIntegral_mono_ae
      · apply AEMeasurable.ennreal_ofReal
        exact ((hFcont.mono hSL).aemeasurable (measurable_movingLensSourceSignSet_of_localC2 hulocal)).norm.pow_const
            (d + 1) |>.div_const _
      · exact ae_of_all _ fun z hz => hpointwise z hz
    calc
      volume (movingLensSlopeInterceptWedge d
          (movingLensVelocityFootprint d kappa) M) <=
          ∫⁻ z in S,
            ENNReal.ofReal |((fderiv Real (parabolicNormalMap u 0) z).det)| ∂volume := harea
      _ <= ∫⁻ z in S, ENNReal.ofReal (|F z| ^ (d + 1) /
          (q * lam ^ d)) ∂volume := hsign
      _ <= ∫⁻ z in L, ENNReal.ofReal (|F z| ^ (d + 1) /
          (q * lam ^ d)) ∂volume := MeasureTheory.lintegral_mono_set hSL
      _ = _ := rfl
  let g := fun z => |F z| ^ (d + 1) / (q * lam ^ d)
  have hgcont : ContinuousOn g L := by
    apply (hFcont.norm.pow _).div continuousOn_const
    intro z hz
    exact (mul_pos hq hlamPow).ne'
  have hgint : IntegrableOn g L volume := hgcont.integrableOn_compact hLcompact
  have hgtop : (∫⁻ z in L, ENNReal.ofReal (g z) ∂volume) ≠ ∞ := by
    apply ne_of_lt
    refine (lintegral_congr_ae ?_).symm ▸ ((MeasureTheory.hasFiniteIntegral_iff_norm _).mp
      hgint.integrable.hasFiniteIntegral)
    filter_upwards [ae_restrict_mem hLmeas] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg]
    bound
  have hreal := ENNReal.toReal_mono hgtop hwedge
  have hg_real : (∫⁻ z in L, ENNReal.ofReal (g z) ∂volume).toReal =
      ∫ z in L, g z ∂volume := by
    symm
    refine integral_eq_lintegral_of_nonneg_ae ?_ hgint.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hLmeas] with z hz
    exact div_nonneg (pow_nonneg (abs_nonneg _) _) (mul_nonneg hq.le hlamPow.le)
  have hpower : omega * M ^ (d + 1) /
      (4 ^ (d + 1) * R ^ d) <= I / (q * lam ^ d) := by
    rw [volume_movingLensSlopeInterceptWedge hR hM,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hM.le (by norm_num)),
      ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hM.le
        (mul_nonneg (by norm_num) hR.le)) _)] at hreal
    rw [hg_real] at hreal
    have hleft : (M / 4) * ((M / (4 * R)) ^ d * omega) =
        omega * M ^ (d + 1) / (4 ^ (d + 1) * R ^ d) := by
      rw [div_pow]
      field_simp [hR.ne']
      ring
    rw [hleft, integral_div] at hreal
    exact hreal
  have hrootpower := (by
    calc
      M ^ (d + 1) =
          (omega * M ^ (d + 1) / (4 ^ (d + 1) * R ^ d)) *
      (4 ^ (d + 1) * R ^ d / omega) := by
        field_simp [homega.ne', hR.ne']
      _ <= (I / (q * lam ^ d)) * (4 ^ (d + 1) * R ^ d / omega) :=
        mul_le_mul_of_nonneg_right hpower (div_nonneg
          (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hR.le _)) homega.le)
      _ = 4 ^ (d + 1) * R ^ d * I / (q * omega * lam ^ d) := by
        field_simp [homega.ne', hq.ne', hlamPow.ne'])
  have movingLensSourceConstant_mul_rpow_pow :
    (movingLensSourceConstant d lam kappa *
    I ^ (1 / (d + 1) : Real)) ^ (d + 1) =
    4 ^ (d + 1) * movingLensVelocityFootprint d kappa ^ d * I /
      (((d + 1) ^ (d + 1)) *
        (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal * lam ^ d) := by
    have hp : 0 < (d : Real) + 1 := by positivity
    have homega : 0 < (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal :=
      PDE.volume_euclideanBall_toReal_pos (0 : PDE.Vec d) (by norm_num)
    have hlamPow := pow_pos hlam d
    have hR : 0 < movingLensVelocityFootprint d kappa := by positivity
    have hpcast : (d : Real) + 1 = ((d + 1 : Nat) : Real) := by norm_num
    unfold movingLensSourceConstant
    rw [hpcast, mul_pow, mul_pow, one_div,
      Real.rpow_inv_natCast_pow (div_nonneg (pow_nonneg hR.le _) (mul_nonneg homega.le hlamPow.le)) (Nat.succ_ne_zero d),
      Real.rpow_inv_natCast_pow hI (Nat.succ_ne_zero d)]
    ring
  rw [← (movingLensSourceConstant_mul_rpow_pow)] at hrootpower
  have hroot := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d)
    (mul_nonneg (movingLensSourceConstant_pos d hlam hkappa).le
      (Real.rpow_nonneg hI _)) hrootpower
  calc
    u (tau, tau • y) = M := rfl
    _ <= movingLensSourceConstant d lam kappa * I ^ (1 / ((d : Real) + 1) : Real) := hroot
    _ = movingLensSourceConstant d lam kappa * parabolicLpNormOn d F L := by rw [hnorm]

end

open scoped Topology

/-!
# Source-aware small-seed moving-lens comparison

This module subtracts the strictly signed moving-lens barrier from a supplied
inhomogeneous supersolution.  The resulting nonnegative causal boundary data
are passed to the physical-coordinate supplied-source lower bound.
-/

theorem parabolicOperator_const_smul
    {d} A c
    u (z : TimeVelocity d) :
    parabolicOperator A (c • u) z = c * parabolicOperator A u z := by
  have htime : timeDerivative (c • u) z = c * timeDerivative u z := by
    unfold timeDerivative
    rw [fderiv_const_smul_field]
    rfl
  have hhessian : velocityHessian (c • u) z = c • velocityHessian u z := by
    have hsecond : fderiv Real (fderiv Real (c • u)) z =
        c • fderiv Real (fderiv Real u) z := by
      rw [fderiv_const_smul_field c]
      exact congrFun (fderiv_const_smul_field (f := fderiv Real u) c) z
    ext i j
    unfold velocityHessian
    rw [hsecond]
    rfl
  rw [parabolicOperator_apply, parabolicOperator_apply, htime, hhessian,
    HypoellipticAleksandrov.matrixContraction_smul_right]
  ring

private theorem parabolicOperator_sub_of_contDiffAt
    {d} A u v
    (z : TimeVelocity d) (hu : ContDiffAt Real 2 u z)
    (hv : ContDiffAt Real 2 v z) :
    parabolicOperator A (fun q => u q - v q) z =
      parabolicOperator A u z - parabolicOperator A v z := by
  have hfirst : fderiv Real (fun q => u q - v q) =ᶠ[𝓝 z]
      fun q => fderiv Real u q - fderiv Real v q := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)]
      with q huq hvq
    exact fderiv_fun_sub (huq.differentiableAt (by norm_num))
      (hvq.differentiableAt (by norm_num))
  have huFirstDiff :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvFirstDiff :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsecond : fderiv Real (fderiv Real (fun q => u q - v q)) z =
      fderiv Real (fderiv Real u) z - fderiv Real (fderiv Real v) z := by
    calc
      fderiv Real (fderiv Real (fun q => u q - v q)) z =
          fderiv Real (fun q => fderiv Real u q - fderiv Real v q) z :=
        hfirst.fderiv_eq
      _ = fderiv Real (fderiv Real u) z - fderiv Real (fderiv Real v) z :=
        fderiv_fun_sub huFirstDiff hvFirstDiff
  have htime : timeDerivative (fun q => u q - v q) z =
      timeDerivative u z - timeDerivative v z := by
    unfold timeDerivative
    rw [fderiv_fun_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
    rfl
  have hhessian : velocityHessian (fun q => u q - v q) z =
      velocityHessian u z - velocityHessian v z := by
    ext i j
    unfold velocityHessian
    rw [hsecond]
    rfl
  rw [parabolicOperator_apply, parabolicOperator_apply, parabolicOperator_apply,
    htime, hhessian]
  simp only [sub_eq_add_neg, HypoellipticAleksandrov.matrixContraction_add_right,
    HypoellipticAleksandrov.matrixContraction_neg_right]
  ring

private theorem movingLensSignExponent_pos d lam Lam kappa :
    0 < movingLensSignExponent d lam Lam kappa := by
  unfold movingLensSignExponent
  omega

/-- A supplied nonnegative source changes the small-seed terminal comparison
only by a structural multiple of its restricted parabolic norm. -/
theorem exists_movingLens_source_terminal_lower_bound
    d (hd : 0 < d) lam Lam kappa
    (hlam : 0 < lam) (hlamLam : lam <= Lam)
    (hkappa : 0 < kappa) (hkappa_one : kappa <= 1) :
    ∃ C, 0 < C ∧
      ∀ A U
        F u tau eps ell (y : PDE.Vec d),
        0 < tau -> tau <= kappa⁻¹ -> 0 < eps ->
        2 * eps ^ 2 < kappa ^ 2 ->
        0 < ell ->
        PDE.vecNormSq y <= d * kappa ^ (-4 : Int) ->
        IsOpen U ->
        movingLensClosed (movingLensSignXi kappa) eps tau y ⊆ U ->
        IsContinuousCoefficientOn A U ->
        ContinuousOn F U ->
        ContinuousOn u (movingLensClosed (movingLensSignXi kappa) eps tau y) ->
        (∀ z ∈ movingLensActive (movingLensSignXi kappa) eps tau y,
          ContDiffAt Real 2 u z) ->
        IsNonnegativeOn u
          (movingLensClosed (movingLensSignXi kappa) eps tau y) ->
        HasLowerEllipticityOn lam A
          (movingLensActive (movingLensSignXi kappa) eps tau y) ->
        HasUpperEllipticityOn Lam A
          (movingLensActive (movingLensSignXi kappa) eps tau y) ->
        IsNonnegativeOn F
          (movingLensActive (movingLensSignXi kappa) eps tau y) ->
        IsParabolicSupersolutionOn A (fun z => -F z) u
          (movingLensActive (movingLensSignXi kappa) eps tau y) ->
        (∀ v, PDE.vecNormSq v < eps ^ 2 -> ell <= u (0, v)) ->
        ell * eps ^ (2 * movingLensSignExponent d lam Lam kappa) /
            kappa ^ (2 * movingLensSignExponent d lam Lam kappa) <
          u (tau, tau • y) + C * parabolicLpNormOn d F
            (movingLensClosed (movingLensSignXi kappa) eps tau y) := by
  have exists_movingLens_source_lower_bound :
    ∃ C, 0 < C ∧
    ∀ A U
      F w tau eps (y : PDE.Vec d),
      0 < tau -> tau <= kappa⁻¹ -> 0 < eps ->
      2 * eps ^ 2 < kappa ^ 2 ->
      PDE.vecNormSq y <= d * kappa ^ (-4 : Int) ->
      IsOpen U ->
      movingLensClosed (movingLensSignXi kappa) eps tau y ⊆ U ->
      IsContinuousCoefficientOn A U ->
      ContinuousOn F U ->
      ContinuousOn w (movingLensClosed (movingLensSignXi kappa) eps tau y) ->
      (∀ z ∈ movingLensActive (movingLensSignXi kappa) eps tau y,
        ContDiffAt Real 2 w z) ->
      HasLowerEllipticityOn lam A
        (movingLensActive (movingLensSignXi kappa) eps tau y) ->
      HasUpperEllipticityOn Lam A
        (movingLensActive (movingLensSignXi kappa) eps tau y) ->
      IsNonnegativeOn F (movingLensActive (movingLensSignXi kappa) eps tau y) ->
      IsParabolicSupersolutionOn A (fun z => -F z) w
        (movingLensActive (movingLensSignXi kappa) eps tau y) ->
      (∀ z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y \
        movingLensActive (movingLensSignXi kappa) eps tau y, 0 <= w z) ->
      -C * parabolicLpNormOn d F
        (movingLensClosed (movingLensSignXi kappa) eps tau y) <=
        w (tau, tau • y) := by
    refine ⟨movingLensSourceConstant d lam kappa,
      movingLensSourceConstant_pos d hlam hkappa, ?_⟩
    intro A U F w tau eps y htau htau_kappa heps heps_small hy hU hLU hAcont hF hwcont
      hwlocal hlower hupper hFnonneg hsuper hboundary
    let u := fun z => -w z
    have hucont : ContinuousOn u
        (movingLensClosed (movingLensSignXi kappa) eps tau y) := hwcont.neg
    have hheight := movingLens_source_height_le_constant_mul_norm
      hd hlam hkappa hkappa_one htau htau_kappa heps heps_small hy hucont (hF.mono hLU) (by
        intro z hz
        exact (hwlocal z hz).neg)
      hlower (by
        intro z hz
        have h := hsuper z hz
        rw [parabolicOperator_neg]
        linarith) (by
        intro z hz
        linarith [hboundary z hz])
    linarith
  rcases exists_movingLens_source_lower_bound with ⟨C, hCpos, hC⟩
  refine ⟨C, hCpos, ?_⟩
  intro A U F u tau eps ell y htau htau_upper heps hsmall hell hy hU hLU hAcont
    hF hucont hudiff hunonneg hlower hupper hFnonneg hsuper hseed
  let xi := movingLensSignXi kappa
  let n := movingLensSignExponent d lam Lam kappa
  let psi := movingLensBarrier xi eps n y
  let c := ell * eps ^ (2 * n)
  let w := fun z => u z - c * psi z
  have hxi : 0 <= xi := movingLensSignXi_nonneg hkappa
  have hn : 0 < n := movingLensSignExponent_pos d lam Lam kappa
  have hc : 0 < c := by positivity
  have hpsiCont : ContinuousOn psi (movingLensClosed xi eps tau y) := by
    intro z hz
    exact (contDiffAt_movingLensBarrier (movingLensDenominator_pos hxi heps hz.1).ne').continuousAt.continuousWithinAt
  have hwSuper : IsParabolicSupersolutionOn A (fun z => -F z)
      w (movingLensActive xi eps tau y) := by
    intro z hz
    have hden :=
      movingLensDenominator_pos hxi heps hz.1.le
    have hden_lt := movingLensDenominator_lt_kappa_sq hkappa hsmall hz.2.1 htau_upper
    have hr :=
      (movingLensRadiusSq_lt_one_iff hden).2 hz.2.2
    have hpsiNeg := by
      exact parabolicOperator_movingLensBarrier_lt_zero_of_pointwise_loewner
        d lam Lam kappa hlam hlamLam hkappa hkappa_one A y z eps
        (hden) (hden_lt)
        hy (hr) (hlower z hz) (hupper z hz)
    have hoperator : parabolicOperator A w z =
        parabolicOperator A u z - c * parabolicOperator A psi z := by
      calc
        parabolicOperator A (fun q => u q - c * psi q) z =
            parabolicOperator A u z - parabolicOperator A (c • psi) z := parabolicOperator_sub_of_contDiffAt A u (c • psi) z (hudiff z hz)
              ((contDiffAt_movingLensBarrier hden.ne').const_smul c)
        _ = parabolicOperator A u z - c * parabolicOperator A psi z := by
          rw [parabolicOperator_const_smul]
    rw [hoperator]
    have huSuper := hsuper z hz
    nlinarith [mul_pos hc (neg_pos.mpr hpsiNeg)]
  have hwBoundary : ∀ z ∈ movingLensClosed xi eps tau y \
      movingLensActive xi eps tau y, 0 <= w z := by
    intro z hz
    rw [mem_movingLensClosed_diff_active_iff] at hz
    rcases hz with hinitial | hlateral
    · rcases hinitial with ⟨hzTime, hzTau, hzSpatial⟩
      have hden :=
        movingLensDenominator_pos hxi heps hzTime.ge
      have hdispInitial : movingLensDisplacement y z = z.2 := by
        unfold movingLensDisplacement
        rw [hzTime, zero_smul, sub_zero]
      have hdenInitial : movingLensDenominator xi eps z.1 = eps ^ 2 := by
        unfold movingLensDenominator
        rw [hzTime, mul_zero, zero_add]
      by_cases hstrict : PDE.vecNormSq (movingLensDisplacement y z) <
          movingLensDenominator xi eps z.1
      · have hseedPoint : ell <= u z := by
          have hzEq : z = (0, z.2) := by
            apply Prod.ext
            · exact hzTime
            · rfl
          rw [hzEq]
          exact hseed z.2 (by
            simpa only [hdispInitial, hdenInitial] using hstrict)
        have hrle :=
          (movingLensRadiusSq_le_one_iff hden).2 hzSpatial
        have hrproduct : 0 <= movingLensRadiusSq xi eps y z *
            (2 - movingLensRadiusSq xi eps y z) :=
          mul_nonneg (by
            unfold movingLensRadiusSq
            exact div_nonneg (PDE.vecNormSq_nonneg _) hden.le) (by linarith)
        have hfactor : (1 - movingLensRadiusSq xi eps y z) ^ 2 <= 1 := by
          nlinarith [hrproduct]
        have hpow : 0 < (eps ^ 2) ^ n :=
          pow_pos (sq_pos_of_pos heps) _
        have hbarrier : c * psi z <= ell := by
          calc
            c * psi z = ell * (1 - movingLensRadiusSq xi eps y z) ^ 2 := by
              dsimp only [c, psi, movingLensBarrier]
              rw [hdenInitial]
              rw [show eps ^ (2 * n) = (eps ^ 2) ^ n by ring]
              field_simp [hpow.ne']
            _ <= ell * 1 := mul_le_mul_of_nonneg_left hfactor hell.le
            _ = ell := mul_one ell
        dsimp only [w]
        linarith
      · have hbarrierZero : psi z = 0 := by
          dsimp only [psi, movingLensBarrier, movingLensRadiusSq]
          rw [(le_antisymm hzSpatial (le_of_not_gt hstrict))]
          field_simp [hden.ne']
          ring
        dsimp only [w]
        rw [hbarrierZero, mul_zero, sub_zero]
        exact hunonneg z ⟨hzTime.ge, hzTau, hzSpatial⟩
    · rcases hlateral with ⟨hzTime, hzTau, hspatialEq⟩
      have hden :=
        movingLensDenominator_pos hxi heps hzTime
      have hbarrierZero : psi z = 0 := by
        dsimp only [psi, movingLensBarrier, movingLensRadiusSq]
        rw [hspatialEq]
        field_simp [hden.ne']
        ring
      dsimp only [w]
      rw [hbarrierZero, mul_zero, sub_zero]
      exact hunonneg z ⟨hzTime, hzTau, hspatialEq.le⟩
  have hsource := hC A U F w tau eps y htau htau_upper heps hsmall hy hU hLU hAcont
    hF (hucont.sub (continuousOn_const.mul hpsiCont)) (by
      intro z hz
      exact (hudiff z hz).sub
        (ContDiffAt.const_smul c (contDiffAt_movingLensBarrier (movingLensDenominator_pos hxi heps hz.1.le).ne'))) hlower hupper hFnonneg hwSuper hwBoundary
  have hdenTerminalPos :=
    movingLensDenominator_pos hxi heps htau.le
  have hpsiTerminal : psi (tau, tau • y) =
      1 / (movingLensDenominator xi eps tau) ^ n := by
    dsimp only [psi, movingLensBarrier]
    have hdisp : movingLensDisplacement y (tau, tau • y) = 0 := by
      unfold movingLensDisplacement
      rw [sub_self]
    have hradius : movingLensRadiusSq xi eps y (tau, tau • y) = 0 := by
      unfold movingLensRadiusSq
      rw [hdisp]
      simp only [PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_div]
    rw [hradius]
    simp
  have hcomparison : c / (movingLensDenominator xi eps tau) ^ n <=
      u (tau, tau • y) + C * parabolicLpNormOn d F
        (movingLensClosed xi eps tau y) := by
    have hsource' := hsource
    dsimp only [w] at hsource'
    rw [hpsiTerminal] at hsource'
    have hrewrite : c * (1 / (movingLensDenominator xi eps tau) ^ n) =
        c / (movingLensDenominator xi eps tau) ^ n := by
      ring
    linarith
  have hdenPow :=
    pow_lt_pow_left₀ (movingLensDenominator_lt_kappa_sq hkappa hsmall le_rfl htau_upper) hdenTerminalPos.le hn.ne'
  have hstrict : ell * eps ^ (2 * n) / kappa ^ (2 * n) <
      c / (movingLensDenominator xi eps tau) ^ n := by
    have hrightPos : 0 < (movingLensDenominator xi eps tau) ^ n :=
      pow_pos hdenTerminalPos _
    calc
      ell * eps ^ (2 * n) / kappa ^ (2 * n) = c / (kappa ^ 2) ^ n := by ring
      _ < c / (movingLensDenominator xi eps tau) ^ n :=
        div_lt_div_of_pos_left hc hrightPos hdenPow
  exact hstrict.trans_le (hcomparison)

end HypoellipticAleksandrov.Parabolic
