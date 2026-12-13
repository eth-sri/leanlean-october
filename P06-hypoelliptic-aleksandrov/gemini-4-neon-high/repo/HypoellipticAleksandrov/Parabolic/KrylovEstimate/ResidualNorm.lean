module

public import HypoellipticAleksandrov.Parabolic.KrylovCylinder
public import Mathlib.Topology.TietzeExtension
public import HypoellipticAleksandrov.Parabolic.Scaling
public import Mathlib.Topology.UniformSpace.HeineCantor
public import HypoellipticAleksandrov.Parabolic.C2ToScalarC12
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.KrylovEstimate
open PDE Real
open Set Filter MeasureTheory
open scoped Topology ENNReal

section
variable {N : ℕ}

/-- Extend a continuous matrix field from a closed set, preserving its values there. -/
theorem exists_continuous_matrix_extension {K : Set (TimeVelocity N)} (hK : IsClosed K)
    (a : TimeVelocity N → Mat N) (ha : ContinuousOn a K) :
    ∃ ae : TimeVelocity N → Mat N,
      Continuous ae ∧ EqOn ae a K := by
  have he (i j : Fin N) : ∃ g : C(TimeVelocity N, ℝ),
      ∀ z : K, g z = a z i j := by
    let f : C(K, ℝ) := ⟨fun z => a z i j,
      (continuous_apply j).comp ((continuous_apply i).comp ha.domRestrict)⟩
    obtain ⟨g, hg⟩ := f.exists_extension' hK.isClosedEmbedding_subtypeVal
    exact ⟨g, fun z => congrFun hg z⟩
  choose g hg using he
  refine ⟨fun z i j => g i j z, ?_, ?_⟩
  · exact continuous_pi fun i => continuous_pi fun j => (g i j).continuous
  · intro z hz
    funext i j
    exact hg i j ⟨z, hz⟩

/-- Parabolic compression about the time midpoint and velocity centre. -/
def innerMap (t₀ h : ℝ) (v₀ : Vec N) (ρ : ℝ) :
    TimeVelocity N → TimeVelocity N :=
  parabolicAffine (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ ρ

/-- Strict compression sends the closed reference cylinder into the open source cylinder. -/
theorem innerMap_mapsTo (t₀ h : ℝ) (v₀ : Vec N) (hh : 0 < h)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    MapsTo (innerMap t₀ h v₀ ρ)
      (closedParabolicCylinder h (0 : Vec N))
      (krylovCylinder t₀ h v₀) := by
  intro z hz
  rcases hz with ⟨hztime, hzvel⟩
  have hr2 : ρ ^ 2 < 1 := by nlinarith
  have hmargin : 0 < (1 - ρ ^ 2) * h / 2 := by positivity
  change (t₀ - h < t₀ - h + (1 - ρ ^ 2) * h / 2 + ρ ^ 2 * z.1 ∧
    t₀ - h + (1 - ρ ^ 2) * h / 2 + ρ ^ 2 * z.1 < t₀) ∧ _
  constructor
  · constructor
    · nlinarith [sq_nonneg ρ, hztime.1]
    · nlinarith [mul_le_mul_of_nonneg_left hztime.2 (sq_nonneg ρ)]
  · change euclideanSqDist (v₀ + ρ • z.2) v₀ < 1 ^ 2
    have hd : euclideanSqDist (v₀ + ρ • z.2) v₀ =
        ρ ^ 2 * euclideanSqDist z.2 0 := by
      simp only [euclideanSqDist, add_sub_cancel_left, vecNormSq_smul, sub_zero]
    rw [hd]
    exact (mul_le_mul_of_nonneg_left hzvel (sq_nonneg ρ)).trans_lt (by simpa using hr2)

/-- At radius one, the forward boundary maps to the original bottom and lateral faces. -/
theorem innerMap_one_boundary (t₀ h : ℝ) (v₀ : Vec N) :
    MapsTo (innerMap t₀ h v₀ 1)
      (forwardParabolicBoundary h (0 : Vec N))
      (krylovParabolicBoundary t₀ h v₀) := by
  intro z hz
  have hm : innerMap t₀ h v₀ 1 z = (t₀ - h + z.1, v₀ + z.2) := by
    simp only [innerMap, parabolicAffine, one_pow, sub_self, zero_mul, zero_div,
      add_zero, one_mul, one_smul]
  rw [hm]
  rcases hz with hz | hz
  · left
    rcases hz with ⟨ht, hv⟩
    change z.1 = 0 at ht
    refine ⟨?_, ?_⟩
    · simpa only [ht, add_zero] using (mem_singleton (t₀ - h))
    · simpa only [euclideanClosedBall, euclideanSqDist, mem_setOf_eq,
        add_sub_cancel_left, sub_zero] using hv
  · right
    rcases hz with ⟨ht, hv⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa only [euclideanSphere, euclideanSqDist, mem_setOf_eq,
      add_sub_cancel_left, sub_zero] using hv

/-- Compression can approximate the uncompressed values uniformly on the closed cylinder. -/
theorem exists_innerMap_value_close (t₀ h : ℝ) (v₀ : Vec N) (hh : 0 < h)
    (u : TimeVelocity N → ℝ)
    (hu : ContinuousOn u (krylovClosedCylinder t₀ h v₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ z ∈ closedParabolicCylinder h (0 : Vec N),
        |u (innerMap t₀ h v₀ ρ z) - u (innerMap t₀ h v₀ 1 z)| ≤ ε := by
  let K := krylovClosedCylinder t₀ h v₀
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_euclideanClosedBall v₀ (by norm_num))
  let f : C(K, ℝ) := ⟨fun z => u z, hu.domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_extension' hK.isClosed.isClosedEmbedding_subtypeVal
  have hgeq (z : TimeVelocity N) (hz : z ∈ K) : g z = u z := congrFun hg ⟨z, hz⟩
  let K0 := closedParabolicCylinder h (0 : Vec N)
  have hK0 : IsCompact K0 := isCompact_closedParabolicCylinder h 0
  letI : CompactSpace K0 := isCompact_iff_compactSpace.mp hK0
  let F : ℝ → K0 → ℝ := fun ρ z => g (innerMap t₀ h v₀ ρ z)
  have hc : Continuous (Function.uncurry F) := by
    apply g.continuous.comp
    dsimp [F, innerMap, parabolicAffine]
    fun_prop
  have he : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ z : K0, dist (F 1 z) (F ρ z) < ε :=
    (Metric.tendstoUniformly_iff.mp (hc.tendstoUniformly F 1)) ε hε
  have he' : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ z : K0, dist (F 1 z) (F ρ z) < ε :=
    he.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hclose, hpos, hlt⟩ :=
    (he'.and (hp.and (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Iio 1))).exists
  refine ⟨ρ, hpos, hlt, fun z hz => ?_⟩
  have hzρ := innerMap_mapsTo t₀ h v₀ hh hpos hlt hz
  have hzρK : innerMap t₀ h v₀ ρ z ∈ K :=
    ⟨⟨hzρ.1.1.le, hzρ.1.2.le⟩, show euclideanSqDist _ v₀ ≤ 1 ^ 2 from hzρ.2.le⟩
  have hz1K : innerMap t₀ h v₀ 1 z ∈ K := by
    rcases hz with ⟨ht, hv⟩
    change (t₀ - h ≤ _ ∧ _ ≤ t₀) ∧ _
    simp only [innerMap, parabolicAffine, one_pow, sub_self, zero_mul, zero_div,
      add_zero, one_mul, one_smul]
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa only [euclideanClosedBall, euclideanSqDist, mem_setOf_eq,
      add_sub_cancel_left, sub_zero] using hv
  have hdist := hclose ⟨z, hz⟩
  dsimp [F] at hdist
  rw [hgeq _ hzρK, hgeq _ hz1K, dist_eq, abs_sub_comm] at hdist
  exact hdist.le

/-- The forward scalar residual, using the slice derivatives. -/
def residual (a : TimeVelocity N → Mat N)
    (u : TimeVelocity N → ℝ) (z : TimeVelocity N) : ℝ :=
  scalarTimeDerivative u z - matrixContraction (a z) (scalarSpatialHessian u z)

private theorem gradient_affine (f : Vec N → ℝ)
    (v : Vec N) (ρ : ℝ) (x : Vec N)
    (hf : DifferentiableAt ℝ f (v + ρ • x)) :
    classicalGradient (fun y => f (v + ρ • y)) x =
      ρ • classicalGradient f (v + ρ • x) := by
  have ha : HasFDerivAt (fun y : Vec N => v + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ (Vec N)) x := by
    simpa only [Pi.smul_def, id_eq] using! ((hasFDerivAt_id x).const_smul ρ).const_add v
  have hc := hf.hasFDerivAt.comp x ha
  ext i
  simp only [classicalGradient, Pi.smul_apply, smul_eq_mul]
  simp only [Function.comp_def] at hc
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private theorem hessian_affine (f : Vec N → ℝ)
    (v : Vec N) (ρ : ℝ) (x : Vec N)
    (hf : ContDiffAt ℝ 2 f (v + ρ • x)) :
    (fun i j => (fderiv ℝ (classicalGradient (fun y => f (v + ρ • y))) x
      (basisVec i)) j) =
    ρ ^ 2 • (fun i j => (fderiv ℝ (classicalGradient f) (v + ρ • x)
      (basisVec i)) j) := by
  have ha : HasFDerivAt (fun y : Vec N => v + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ (Vec N)) x := by
    simpa only [Pi.smul_def, id_eq] using! ((hasFDerivAt_id x).const_smul ρ).const_add v
  have hg : DifferentiableAt ℝ (classicalGradient f) (v + ρ • x) := by
    apply differentiableAt_pi.mpr
    intro i
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const (c := basisVec i))
  have he : classicalGradient (fun y => f (v + ρ • y)) =ᶠ[𝓝 x]
      (fun y => ρ • classicalGradient f (v + ρ • y)) := by
    have ht := ha.continuousAt.tendsto.eventually (hf.eventually (by norm_num))
    filter_upwards [ht] with y hy
    exact gradient_affine f v ρ y (hy.differentiableAt (by norm_num))
  have hc := (hg.hasFDerivAt.comp x ha).const_smul ρ
  change HasFDerivAt (fun y => ρ • classicalGradient f (v + ρ • y)) _ x at hc
  rw [he.fderiv_eq, hc.fderiv]
  ext i j
  simp
  ring

private theorem time_affine (u : TimeVelocity N → ℝ)
    (b : ℝ) (v : Vec N) (ρ : ℝ) (z : TimeVelocity N)
    (hu : DifferentiableAt ℝ (fun t => u (t, v + ρ • z.2)) (b + ρ ^ 2 * z.1)) :
    scalarTimeDerivative (u ∘ parabolicAffine b v ρ) z =
      ρ ^ 2 * scalarTimeDerivative u (parabolicAffine b v ρ z) := by
  have ha : HasDerivAt (fun t : ℝ => b + ρ ^ 2 * t) (ρ ^ 2) z.1 := by
    simpa using ((hasDerivAt_id z.1).const_mul (ρ ^ 2)).const_add b
  have hc := hu.hasDerivAt.comp z.1 ha
  change deriv (fun t => u (b + ρ ^ 2 * t, v + ρ • z.2)) z.1 = _
  simp only [Function.comp_def] at hc
  rw [hc.deriv]
  change _ * ρ ^ 2 = ρ ^ 2 * _
  exact mul_comm _ _

/-- Parabolic affine pullback preserves scalar C12 regularity and its selected derivatives. -/
theorem scalarC12On_affine_pullback {D : Set (TimeVelocity N)} (hD : IsOpen D)
    (u : TimeVelocity N → ℝ) (hu : IsScalarC12On u D)
    (b : ℝ) (v₀ : Vec N) {ρ : ℝ} (hρ : 0 < ρ) :
    IsScalarC12On (u ∘ parabolicAffine b v₀ ρ)
      (parabolicAffine b v₀ ρ ⁻¹' D) ∧
    ∀ z ∈ parabolicAffine b v₀ ρ ⁻¹' D,
      scalarTimeDerivative (u ∘ parabolicAffine b v₀ ρ) z =
          ρ ^ 2 * scalarTimeDerivative u (parabolicAffine b v₀ ρ z) ∧
      scalarSpatialHessian (u ∘ parabolicAffine b v₀ ρ) z =
          ρ ^ 2 • scalarSpatialHessian u (parabolicAffine b v₀ ρ z) := by
  let S := parabolicAffine b v₀ ρ ⁻¹' D
  have ht (z : TimeVelocity N) (hz : z ∈ S) :=
    time_affine u b v₀ ρ z (hu.timeSlice_differentiableAt hz)
  have hg (z : TimeVelocity N) (hz : z ∈ S) :=
    gradient_affine (fun y => u (b + ρ ^ 2 * z.1, y)) v₀ ρ z.2
      ((hu.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))
  have hh (z : TimeVelocity N) (hz : z ∈ S) :=
    hessian_affine (fun y => u (b + ρ ^ 2 * z.1, y)) v₀ ρ z.2
      (hu.spatialSlice_contDiffAt hz)
  have hm : MapsTo (parabolicAffine b v₀ ρ) S D := fun _ hz => hz
  have hc := (contDiff_parabolicAffine b v₀ ρ).continuous
  refine ⟨⟨hu.continuousOn.comp hc.continuousOn hm, ?_, ?_, ?_, ?_, ?_⟩,
    fun z hz => ⟨ht z hz, hh z hz⟩⟩
  · intro z hz
    have ha : DifferentiableAt ℝ (fun t : ℝ => b + ρ ^ 2 * t) z.1 := by fun_prop
    have hs := (hu.timeSlice_differentiableAt hz).comp z.1 ha
    simpa using! hs
  · intro z hz
    have ha : ContDiffAt ℝ 2 (fun y : Vec N => v₀ + ρ • y) z.2 := by
      fun_prop
    have hs := (hu.spatialSlice_contDiffAt hz).comp z.2 ha
    simpa using! hs
  · apply ((hu.continuousOn_scalarTimeDerivative.comp hc.continuousOn hm).const_mul
      (ρ ^ 2)).congr
    exact fun z hz => ht z hz
  · apply ((hu.continuousOn_scalarSpatialGradient.comp hc.continuousOn hm).const_smul
      ρ).congr
    exact fun z hz => hg z hz
  · apply ((hu.continuousOn_scalarSpatialHessian.comp hc.continuousOn hm).const_smul
      (ρ ^ 2)).congr
    exact fun z hz => hh z hz

private theorem coordinate_single_smooth (w : TimeVelocity N → ℝ)
    (hw : ContDiff ℝ 2 w) (c : TimeVelocityCoord N) (z : TimeVelocity N) :
    TimeVelocityMultiIndex.coordinateIteratedFDeriv (Pi.single c 1) w z =
      fderiv ℝ w z (timeVelocityBasis c) := by
  have hs := TimeVelocityMultiIndex.coordinateIteratedFDeriv_add_single_at
    (0 : TimeVelocityMultiIndex N) c w z (by
      simpa [TimeVelocityMultiIndex.order, VelocityMultiIndex.order,
        TimeVelocityMultiIndex.timeOrder, TimeVelocityMultiIndex.velocity, zero_add] using
        (hw.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt)
  have hzero : TimeVelocityMultiIndex.coordinateIteratedFDeriv
      (0 : TimeVelocityMultiIndex N) w = w := by
    funext y
    exact TimeVelocityMultiIndex.coordinateIteratedFDeriv_zero w y
  simpa only [zero_add, hzero] using hs

/-- For a smooth function the scalar residual is the existing ABP operator. -/
theorem scalar_residual_eq_parabolicOperator (a : TimeVelocity N → Mat N)
    (w : TimeVelocity N → ℝ) (hw : ContDiff ℝ 2 w) (z : TimeVelocity N) :
    residual a w z = parabolicOperator (fun t v => a (t, v)) w z := by
  have ht : scalarTimeDerivative w z = timeDerivative w z := by
    rw [scalarTimeDerivative_eq_coordinateIteratedFDeriv_of_contDiff_two hw z,
      coordinate_single_smooth w hw]
    rfl
  have hh : scalarSpatialHessian w z = velocityHessian w z := by
    ext i j
    rw [scalarSpatialHessian_apply_eq_coordinateIteratedFDeriv_of_contDiff_two hw z i j]
    have ho : TimeVelocityMultiIndex.order
        (Pi.single (velocityCoord j) 1 : TimeVelocityMultiIndex N) + 1 = 2 := by
      simp only [TimeVelocityMultiIndex.order_single]
    have hs := TimeVelocityMultiIndex.coordinateIteratedFDeriv_add_single_at
      (Pi.single (velocityCoord j) 1) (velocityCoord i) w z (by
        simpa only [TimeVelocityMultiIndex.order_single, Nat.cast_one,
          show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using! hw.contDiffAt)
    have hf : TimeVelocityMultiIndex.coordinateIteratedFDeriv
        (Pi.single (velocityCoord j) 1) w =
        (fun y => fderiv ℝ w y (timeVelocityBasis (velocityCoord j))) := by
      funext y
      exact coordinate_single_smooth w hw _ y
    rw [hs, hf]
    have hd := ((hw.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num)) z
    rw [fderiv_clm_apply hd (differentiableAt_const (c :=
      timeVelocityBasis (velocityCoord j)))]
    simp [timeVelocityBasis_velocity, velocityHessian, basisVec]
  simp only [residual, parabolicOperator, coefficientAt, ht, hh]

/-- The positive continuous residual is dominated in norm by an a.e. source. -/
theorem positive_residual_memLp_norm_le {Q : Set (TimeVelocity N)} (hQ : MeasurableSet Q)
    (a : TimeVelocity N → Mat N) (u f : TimeVelocity N → ℝ)
    (hg : AEStronglyMeasurable (residual a u) (volume.restrict Q))
    (hf : MemLp f (parabolicExponent N) (volume.restrict Q))
    (hsub : ∀ᵐ z ∂volume.restrict Q, residual a u z ≤ f z) :
    MemLp (fun z => max (residual a u z) 0) (parabolicExponent N)
        (volume.restrict Q) ∧
      parabolicLpNormOn N (fun z => max (residual a u z) 0) Q ≤
        parabolicLpNormOn N f Q := by
  have hm : AEStronglyMeasurable (fun z => max (residual a u z) 0)
      (volume.restrict Q) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hg
  have hb : ∀ᵐ z ∂volume.restrict Q, ‖max (residual a u z) 0‖ ≤ ‖f z‖ := by
    filter_upwards [hsub] with z hz
    rw [norm_eq_abs, abs_of_nonneg (le_max_right _ _), norm_eq_abs]
    exact max_le (hz.trans (le_abs_self _)) (abs_nonneg _)
  refine ⟨hf.of_le hm hb, ?_⟩
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae hm hb)

/-- Inward parabolic compression does not increase the amplified source norm. -/
theorem compressed_source_memLp_norm_le (hN : 1 ≤ N) (t₀ h : ℝ) (v₀ : Vec N) (hh : 0 < h)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (g : TimeVelocity N → ℝ)
    (hg : MemLp g (parabolicExponent N)
      (volume.restrict (krylovCylinder t₀ h v₀))) :
    MemLp (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z))
        (parabolicExponent N)
        (volume.restrict (parabolicInterior h (0 : Vec N))) ∧
      parabolicLpNormOn N (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z))
          (parabolicInterior h (0 : Vec N)) ≤
        parabolicLpNormOn N g (krylovCylinder t₀ h v₀) := by
  let S := parabolicInterior h (0 : Vec N)
  let J := innerMap t₀ h v₀ ρ '' S
  have hJ : J ⊆ krylovCylinder t₀ h v₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact innerMap_mapsTo t₀ h v₀ hh hρ hρ1
      (parabolicInterior_subset_closedParabolicCylinder h 0 hz)
  have hgJ :=
    hg.mono_measure (Measure.restrict_mono hJ le_rfl)
  have hscale := parabolicELpNormOn_pullback_raw
    (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ hρ g S
  change parabolicELpNormOn N (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z)) S =
    ‖ρ ^ 2‖ₑ * (ENNReal.ofReal ((ρ ^ (N + 2))⁻¹) ^
      (1 / parabolicExponent N).toReal) * parabolicELpNormOn N g J at hscale
  have hfac : ‖ρ ^ 2‖ₑ * (ENNReal.ofReal ((ρ ^ (N + 2))⁻¹) ^
      (1 / parabolicExponent N).toReal) ≤ 1 := by
    rw [enorm_eq_ofReal (sq_nonneg ρ), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
    apply ENNReal.ofReal_le_one.mpr
    have hp : (1 / parabolicExponent N).toReal = 1 / ((N : ℝ) + 1) := by
      have hpval : parabolicExponent N = ((N + 1 : ℕ) : ℝ≥0∞) := by
        simp only [parabolicExponent, Nat.cast_add, Nat.cast_one]
      rw [hpval, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      norm_num
    rw [hp, inv_rpow (by positivity)]
    rw [← rpow_natCast ρ (N + 2), ← rpow_mul hρ.le,
      ← rpow_neg hρ.le, ← rpow_natCast ρ 2, ← rpow_add hρ]
    have he : (2 : ℝ) + -((N + 2 : ℝ) * (1 / ((N : ℝ) + 1))) =
        (N : ℝ) / ((N : ℝ) + 1) := by field_simp; ring
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at *
    rw [he]
    exact rpow_le_one hρ.le hρ1.le (by positivity)
  have hnorm : parabolicELpNormOn N
      (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z)) S ≤
      parabolicELpNormOn N g J := by
    rw [hscale]
    exact (mul_le_mul_left hfac _).trans_eq (one_mul _)
  have hmem := hnorm.trans_lt hgJ
  refine ⟨hmem, ?_⟩
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (hnorm.trans (eLpNorm_mono_measure g (Measure.restrict_mono hJ le_rfl)))

end

end HypoellipticAleksandrov.Parabolic.KrylovEstimate
