module

public import HypoellipticAleksandrov.Parabolic.ABP
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.ClassicalWeakEquation
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ScalarAffine
public import HypoellipticAleksandrov.Parabolic.ParabolicMollifierJetCauchy
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Selected scalar and joint derivatives agree on smooth functions -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic.KrylovEstimate

open Filter
open scoped Topology

section
variable {N : ℕ} (w : TimeVelocity N → ℝ) (hw : ContDiff ℝ 2 w) (z : TimeVelocity N)
include hw

/-- The scalar time derivative equals the joint directional derivative. -/
theorem scalarTimeDerivative_eq_timeDerivative :
    scalarTimeDerivative w z = timeDerivative w z := by
  rw [scalarTimeDerivative_eq_coordinateIteratedFDeriv_of_contDiff_two hw z,
    coordinate_single_smooth w hw]
  rfl
/-- The scalar gradient equals the joint velocity gradient. -/
theorem scalarSpatialGradient_eq_velocityGradient :
    scalarSpatialGradient w z = velocityGradient w z := by
  ext i
  rw [scalarSpatialGradient_apply_eq_coordinateIteratedFDeriv_of_contDiff_two hw z i,
    coordinate_single_smooth w hw]
  rfl

/-- The scalar Hessian equals the joint velocity Hessian. -/
theorem scalarSpatialHessian_eq_velocityHessian :
    scalarSpatialHessian w z = velocityHessian w z := by
  ext i j
  rw [scalarSpatialHessian_apply_eq_coordinateIteratedFDeriv_of_contDiff_two hw z i j]
  have hs := TimeVelocityMultiIndex.coordinateIteratedFDeriv_add_single_at
    (Pi.single (velocityCoord j) 1) (velocityCoord i) w z (by
      simpa only [TimeVelocityMultiIndex.order_single, Nat.cast_one,
        show (1 : WithTop ℕ∞) + 1 = 2 from rfl] using! hw.contDiffAt)
  have hf : TimeVelocityMultiIndex.coordinateIteratedFDeriv
      (Pi.single (velocityCoord j) 1) w =
      (fderiv ℝ w · (timeVelocityBasis (velocityCoord j))) := by
    funext y
    exact coordinate_single_smooth w hw _ y
  rw [hs, hf]
  rw [fderiv_clm_apply (((hw.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)) z) (differentiableAt_const (c :=
    timeVelocityBasis (velocityCoord j)))]
  simp [timeVelocityBasis_velocity, velocityHessian, PDE.basisVec]

end

open Set MeasureTheory

/-! # Compactly supported continuous weak representatives of a scalar jet -/

/-- Localization supplies global continuous compactly supported selected weak derivatives. -/
theorem exists_compact_continuous_scalar_jet
    {N} {V K} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V)
    q (hq : IsScalarC12On q V) :
    ∃ w : ParabolicW12Function N univ 1,
      Continuous w.toFun ∧ HasCompactSupport w.toFun ∧
      Continuous w.timeDeriv ∧ HasCompactSupport w.timeDeriv ∧
      (∀ i, Continuous (fun z => w.velocityGrad z i) ∧
        HasCompactSupport (fun z => w.velocityGrad z i)) ∧
      (∀ i j, Continuous (fun z => w.velocityHessian z i j) ∧
        HasCompactSupport (fun z => w.velocityHessian z i j)) ∧
      EqOn w.toFun q K ∧ EqOn w.timeDeriv (scalarTimeDerivative q) K ∧
      EqOn w.velocityGrad (scalarSpatialGradient q) K ∧
      EqOn w.velocityHessian (scalarSpatialHessian q) K := by
  obtain ⟨U, hU, hKU, hUV, hcU⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  have hsub := subset_closure.trans hUV
  have hlocal : IsScalarC12On q U :=
    ⟨hq.continuousOn.mono hsub, fun z hz => hq.timeSlice_differentiableAt (hsub hz),
      fun z hz => hq.spatialSlice_contDiffAt (hsub hz),
      hq.continuousOn_scalarTimeDerivative.mono hsub,
      hq.continuousOn_scalarSpatialGradient.mono hsub,
      hq.continuousOn_scalarSpatialHessian.mono hsub⟩
  let w : ParabolicW12Function N U 1 :=
    { toFun := q
      timeDeriv := scalarTimeDerivative q
      velocityGrad := scalarSpatialGradient q
      velocityHessian := scalarSpatialHessian q
      memLp := memLp_on_of_continuousOn_compact_closure hq.continuousOn hU hcU hUV 1
      timeDeriv_memLp := memLp_on_of_continuousOn_compact_closure
        hq.continuousOn_scalarTimeDerivative hU hcU hUV 1
      velocityGrad_memLp := fun i => memLp_on_of_continuousOn_compact_closure
        ((continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialGradient)
        hU hcU hUV 1
      velocityHessian_memLp := fun i j => memLp_on_of_continuousOn_compact_closure
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialHessian))
        hU hcU hUV 1
      hasWeakTimeDeriv := IsScalarC12On.hasWeakTimeDerivOn hU hlocal
      hasWeakVelocityPartialDeriv := IsScalarC12On.hasWeakVelocityPartialDerivOn hU hlocal
      hasWeakVelocitySecondPartialDeriv :=
        IsScalarC12On.hasWeakVelocitySecondPartialDerivOn hU hlocal }
  obtain ⟨b, hb, hc, hbOne, hbU, hv, ht, hg, hh⟩ :=
    exists_smooth_compact_cutoff_mul_eventuallyEq_jet hK hU hcU hKU w le_rfl
  let W := w.mulContDiffHasCompactSupport_univ le_rfl hb hc hU hbU
  have hb2 : ContDiff ℝ 2 b := hb.of_le (by simp)
  have hgb i :=
    (continuous_apply i).comp (contDiff_velocityGradient hb2).continuous
  have hhb i j : Continuous (velocityHessian b · i j) :=
    (((hb2.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous.clm_apply continuous_const).clm_apply
      continuous_const
  have hvs : tsupport W.toFun ⊆ tsupport b := tsupport_mul_subset_left
  have hts :=
    tsupport_mul_timeDeriv_subset b q (scalarTimeDerivative q)
  have hgs i : tsupport (W.velocityGrad · i) ⊆ tsupport b :=
    tsupport_mul_velocityGrad_subset b q (scalarSpatialGradient q · i)
  have hhs i j : tsupport (W.velocityHessian · i j) ⊆ tsupport b :=
    tsupport_mul_velocityHessian_subset b q (scalarSpatialGradient q · i)
      (scalarSpatialGradient q · j) (scalarSpatialHessian q · i j)
  have hgc i :=
    ((hb.continuous.continuousOn.mul
      ((continuous_apply i).comp_continuousOn hlocal.continuousOn_scalarSpatialGradient)).add
      (hlocal.continuousOn.mul (hgb i).continuousOn)).continuous_of_tsupport_subset
      hU ((hgs i).trans hbU)
  have hhc i j := by
    apply ContinuousOn.continuous_of_tsupport_subset (s := U) _ hU ((hhs i j).trans hbU)
    exact (((hb.continuous.continuousOn.mul ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hlocal.continuousOn_scalarSpatialHessian))).add
      ((hgb j).continuousOn.mul ((continuous_apply i).comp_continuousOn
        hlocal.continuousOn_scalarSpatialGradient))).add
      (((continuous_apply j).comp_continuousOn hlocal.continuousOn_scalarSpatialGradient).mul
        (hgb i).continuousOn)).add (hlocal.continuousOn.mul (hhb i j).continuousOn)
  have compact (f : TimeVelocity N → ℝ) (hf : tsupport f ⊆ tsupport b) := hc.of_isClosed_subset (isClosed_tsupport _) hf
  have eqon {E} {f g : TimeVelocity N → E} (he : f =ᶠ[𝓝ˢ K] g) : EqOn f g K := by
    obtain ⟨O, _, hKO, hO⟩ := eventually_nhdsSet_iff_exists.mp he
    exact fun z hz => hO z (hKO hz)
  exact ⟨W, (hb.continuous.continuousOn.mul hlocal.continuousOn).continuous_of_tsupport_subset
    hU (hvs.trans hbU), compact _ hvs,
    ((hb.continuous.continuousOn.mul hlocal.continuousOn_scalarTimeDerivative).add
      (hlocal.continuousOn.mul
        ((hb2.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const).continuousOn)).continuous_of_tsupport_subset
      hU (hts.trans hbU), compact _ hts,
    fun i => ⟨hgc i, compact _ (hgs i)⟩,
    fun i j => ⟨hhc i j, compact _ (hhs i j)⟩, eqon hv, eqon ht,
    eqon hg, eqon hh⟩

open scoped Convolution

/-! # Uniform approximation of compactly supported continuous representatives -/

/-- Normalized mollification approximates a compactly supported continuous function uniformly. -/
theorem eventually_uniform_parabolicConvolution_close
    {N} f (hf : Continuous f)
    (hc : HasCompactSupport f) {ε} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z,
      |parabolicConvolution f (parabolicMollifier N n) z - f z| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) ε hε
  have hn := tendsto_parabolicMollifierScale_zero.eventually (gt_mem_nhds hδ)
  filter_upwards [hn] with n hn z
  have he := (parabolicMollifierBump N n).dist_normed_convolution_le
    hf.aestronglyMeasurable (μ := volume) (x₀ := z) (fun x hx => (hd (lt_trans hx hn)).le)
  change dist ((parabolicMollifier N n ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    volume] f) z) (f z) ≤ ε at he
  have heq : (parabolicMollifier N n ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] f) z = parabolicConvolution f (parabolicMollifier N n) z := by
    rw [convolution_lsmul_swap]
    congr 1
    funext x
    exact mul_comm _ _
  simpa [heq, Real.dist_eq] using he

/-! # Uniform approximation of the anisotropic scalar jet -/

/-- Smooth functions approximate all selected scalar derivatives on interior compact sets. -/
theorem exists_smooth_scalar_jet_close
    {N} {V K} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V)
    q (hq : IsScalarC12On q V)
    {ε} (hε : 0 < ε) :
    ∃ w, ContDiff ℝ 2 w ∧
      ∀ z ∈ K,
        |w z - q z| ≤ ε ∧
        |scalarTimeDerivative w z - scalarTimeDerivative q z| ≤ ε ∧
        (∀ i, |scalarSpatialGradient w z i -
          scalarSpatialGradient q z i| ≤ ε) ∧
        (∀ i j : Fin N, |scalarSpatialHessian w z i j -
          scalarSpatialHessian q z i j| ≤ ε) := by
  obtain ⟨W, hv, hvc, ht, htc, hg, hh, ev, et, eg, eh⟩ :=
    exists_compact_continuous_scalar_jet hV hK hKV q hq
  have ag := fun i => eventually_uniform_parabolicConvolution_close _ (hg i).1 (hg i).2 hε
  rw [← eventually_all] at ag
  have ah : ∀ᶠ n in atTop, ∀ i j, ∀ z,
      |parabolicConvolution (W.velocityHessian · i j)
        (parabolicMollifier N n) z - W.velocityHessian z i j| ≤ ε := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact fun j => eventually_uniform_parabolicConvolution_close _ (hh i j).1 (hh i j).2 hε
  obtain ⟨n, hn⟩ := ((eventually_uniform_parabolicConvolution_close W.toFun hv hvc hε).and ((eventually_uniform_parabolicConvolution_close W.timeDeriv ht htc hε).and (ag.and ah))).exists
  let w := parabolicConvolution W.toFun (parabolicMollifier N n)
  have hw : ContDiff ℝ 2 w := (W.contDiff_convolution le_rfl _ (contDiff_parabolicMollifier N n)
    (hasCompactSupport_parabolicMollifier N n)).of_le (by simp)
  refine ⟨w, hw, fun z hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← ev hz]
    exact hn.1 z
  · rw [scalarTimeDerivative_eq_timeDerivative w hw z, ← et hz]
    rw [W.timeDerivative_convolution le_rfl _ (contDiff_parabolicMollifier N n)
      (hasCompactSupport_parabolicMollifier N n)]
    exact hn.2.1 z
  · intro i
    rw [scalarSpatialGradient_eq_velocityGradient w hw z, ← eg hz]
    rw [congrFun ((W.velocityGradient_convolution le_rfl _ (contDiff_parabolicMollifier N n)
      (hasCompactSupport_parabolicMollifier N n)) i) z]
    exact hn.2.2.1 i z
  · intro i j
    rw [scalarSpatialHessian_eq_velocityHessian w hw z, ← eh hz]
    rw [congrFun ((W.velocityHessian_convolution le_rfl _ (contDiff_parabolicMollifier N n)
      (hasCompactSupport_parabolicMollifier N n)) i j) z]
    exact hn.2.2.2 i j z

/-! # Inward compression of the unit Krylov cylinder -/

section
variable {N : ℕ}

/-- Parabolic compression about the time midpoint and velocity centre. -/
def innerMap (t₀ h : ℝ) (v₀ : PDE.Vec N) (ρ : ℝ) :
    TimeVelocity N → TimeVelocity N :=
  parabolicAffine (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ ρ

/-- Strict compression sends the closed reference cylinder into the open source cylinder. -/
theorem innerMap_mapsTo t₀ h v₀ (hh : 0 < h)
    {ρ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Set.MapsTo (innerMap t₀ h v₀ ρ)
      (closedParabolicCylinder h (0 : PDE.Vec N))
      (krylovCylinder t₀ h v₀) := by
  intro z hz
  rcases hz with ⟨hztime, hzvel⟩
  have hr2 : ρ ^ 2 < 1 := by nlinarith
  change (t₀ - h < t₀ - h + (1 - ρ ^ 2) * h / 2 + ρ ^ 2 * z.1 ∧
    t₀ - h + (1 - ρ ^ 2) * h / 2 + ρ ^ 2 * z.1 < t₀) ∧ _
  constructor
  · constructor
    · nlinarith [sq_nonneg ρ, hztime.1]
    · nlinarith [mul_le_mul_of_nonneg_left hztime.2 (sq_nonneg ρ)]
  · change PDE.euclideanSqDist (v₀ + ρ • z.2) v₀ < 1 ^ 2
    have hd : PDE.euclideanSqDist (v₀ + ρ • z.2) v₀ =
        ρ ^ 2 * PDE.euclideanSqDist z.2 0 := by
      simp [PDE.euclideanSqDist, add_sub_cancel_left, PDE.vecNormSq_smul, sub_zero]
    rw [hd]
    exact (mul_le_mul_of_nonneg_left hzvel (sq_nonneg ρ)).trans_lt (by simpa using hr2)

/-- At radius one, the forward boundary maps to the original bottom and lateral faces. -/
theorem innerMap_one_boundary t₀ h v₀ :
    Set.MapsTo (innerMap t₀ h v₀ 1)
      (forwardParabolicBoundary h (0 : PDE.Vec N))
      (krylovParabolicBoundary t₀ h v₀) := by
  intro z hz
  have hm : innerMap t₀ h v₀ 1 z = (t₀ - h + z.1, v₀ + z.2) := by
    simp [innerMap, parabolicAffine]
  rw [hm]
  rcases hz with hz | hz
  · left
    rcases hz with ⟨ht, hv⟩
    change z.1 = 0 at ht
    refine ⟨?_, ?_⟩
    · simp_all
    · simpa [PDE.euclideanClosedBall, PDE.euclideanSqDist, Set.mem_setOf_eq, add_sub_cancel_left,
        sub_zero] using hv
  · right
    rcases hz with ⟨ht, hv⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa [PDE.euclideanSphere, PDE.euclideanSqDist, Set.mem_setOf_eq, add_sub_cancel_left, sub_zero] using hv

/-- Compression can approximate the uncompressed values uniformly on the closed cylinder. -/
theorem exists_innerMap_value_close t₀ h v₀ (hh : 0 < h)
    (u : TimeVelocity N → ℝ)
    (hu : ContinuousOn u (krylovClosedCylinder t₀ h v₀))
    {ε} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧
      ∀ z ∈ closedParabolicCylinder h 0,
        |u (innerMap t₀ h v₀ ρ z) - u (innerMap t₀ h v₀ 1 z)| ≤ ε := by
  let K := krylovClosedCylinder t₀ h v₀
  let f : C(K, ℝ) := ⟨fun z => u z, hu.domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_extension'
    (isCompact_Icc.prod (PDE.isCompact_euclideanClosedBall v₀ (by norm_num))).isClosed.isClosedEmbedding_subtypeVal
  have hgeq z hz : g z = u z := congrFun hg ⟨z, hz⟩
  let K0 := closedParabolicCylinder h (0 : PDE.Vec N)
  have hK0 : IsCompact K0 := isCompact_closedParabolicCylinder h 0
  letI : CompactSpace K0 := isCompact_iff_compactSpace.mp hK0
  let F : ℝ → K0 → ℝ := fun ρ z => g (innerMap t₀ h v₀ ρ z)
  have hc : Continuous (Function.uncurry F) := by
    apply g.continuous.comp
    dsimp [F, innerMap, parabolicAffine]
    fun_prop
  obtain ⟨ρ, hclose, hpos, hlt⟩ :=
    ((((Metric.tendstoUniformly_iff.mp (hc.tendstoUniformly F 1)) ε hε).filter_mono nhdsWithin_le_nhds).and (((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Iio 1))).exists
  refine ⟨ρ, hpos, hlt, fun z hz => ?_⟩
  have hzρ := innerMap_mapsTo t₀ h v₀ hh hpos hlt hz
  have hz1K : innerMap t₀ h v₀ 1 z ∈ K := by
    rcases hz with ⟨ht, hv⟩
    simp only [innerMap, parabolicAffine, one_pow, sub_self, zero_mul, zero_div,
      add_zero, one_mul, one_smul]
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa [PDE.euclideanClosedBall, PDE.euclideanSqDist, Set.mem_setOf_eq, add_sub_cancel_left,
      sub_zero] using hv
  have hdist := hclose ⟨z, hz⟩
  dsimp [F] at hdist
  rw [hgeq _ ⟨⟨hzρ.1.1.le, hzρ.1.2.le⟩, show PDE.euclideanSqDist _ v₀ ≤ 1 ^ 2 from hzρ.2.le⟩, hgeq _ hz1K, Real.dist_eq, abs_sub_comm] at hdist
  exact hdist.le

end

open scoped ENNReal

/-! # Restricted norms of the scalar residual and its inward compression -/

/-- The positive continuous residual is dominated in norm by an a.e. source. -/
theorem positive_residual_memLp_norm_le
    {N} {Q} (hQ : MeasurableSet Q)
    a u f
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
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    grind
  refine ⟨hf.of_le hm hb, ?_⟩
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae hm hb)

/-- Inward parabolic compression does not increase the amplified source norm. -/
theorem compressed_source_memLp_norm_le
    {N} (hN : 1 ≤ N) t₀ h v₀ (hh : 0 < h)
    {ρ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    g
    (hg : MemLp g (parabolicExponent N)
      (volume.restrict (krylovCylinder t₀ h v₀))) :
    MemLp (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z))
        (parabolicExponent N)
        (volume.restrict (parabolicInterior h 0)) ∧
      parabolicLpNormOn N (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z))
          (parabolicInterior h 0) ≤
        parabolicLpNormOn N g (krylovCylinder t₀ h v₀) := by
  let S := parabolicInterior h (0 : PDE.Vec N)
  let J := innerMap t₀ h v₀ ρ '' S
  have hJ : J ⊆ krylovCylinder t₀ h v₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact innerMap_mapsTo t₀ h v₀ hh hρ hρ1
      (parabolicInterior_subset_closedParabolicCylinder h 0 hz)
  have hscale := parabolicELpNormOn_pullback_raw
    (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ hρ g S
  change parabolicELpNormOn N (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z)) S =
    _ at hscale
  have hnorm : parabolicELpNormOn N
      (fun z => ρ ^ 2 * g (innerMap t₀ h v₀ ρ z)) S ≤
      parabolicELpNormOn N g J := by
    rw [hscale]
    refine (mul_le_mul_left ?_ _).trans_eq (one_mul _)
    rw [Real.enorm_eq_ofReal (sq_nonneg ρ), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
    apply ENNReal.ofReal_le_one.mpr
    have hp : (1 / parabolicExponent N).toReal = 1 / ((N : ℝ) + 1) := by
      have hpval : parabolicExponent N = (N + 1 : ℕ) := by
        simp [parabolicExponent]
      rw [hpval, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      norm_num
    rw [hp, Real.inv_rpow (by positivity)]
    rw [← Real.rpow_natCast ρ (N + 2), ← Real.rpow_mul hρ.le,
      ← Real.rpow_neg hρ.le, ← Real.rpow_natCast, ← Real.rpow_add hρ]
    have he : 2 + -((N + 2) * (1 / ((N : ℝ) + 1))) =
        N / ((N : ℝ) + 1) := by field_simp; ring
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at *
    rw [he]
    exact Real.rpow_le_one hρ.le hρ1.le (by positivity)
  refine ⟨hnorm.trans_lt
    (hg.mono_measure (Measure.restrict_mono hJ le_rfl)), ?_⟩
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (hnorm.trans (eLpNorm_mono_measure g (Measure.restrict_mono hJ le_rfl)))

/-! # Quantitative residual and restricted norm bounds -/

section
variable {N : ℕ}

/-- The scalar residual is continuous wherever the coefficient and selected jet are continuous. -/
theorem continuousOn_residual {V}
    a (q : TimeVelocity N → ℝ)
    (ha : ContinuousOn a V) (hq : IsScalarC12On q V) :
    ContinuousOn (residual a q) V := by
  apply hq.continuousOn_scalarTimeDerivative.sub
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact ((continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn ha)).mul
    ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialHessian))

/-- Smooth functions and continuous coefficients have a continuous scalar residual. -/
theorem continuous_residual a
    (q : TimeVelocity N → ℝ) (ha : Continuous a) (hq : ContDiff ℝ 2 q) :
    Continuous (residual a q) := by
  apply continuousOn_univ.mp
  exact continuousOn_residual a q ha.continuousOn (isScalarC12On_of_contDiff_two hq univ)

/-- A bounded coefficient contraction amplifies uniform selected-jet errors by a finite factor. -/
theorem residual_difference_le a
    q w (z : TimeVelocity N) {δ M}
    (hδ : 0 ≤ δ) (hM : (∑ i, ∑ j, |a i j|) ≤ M)
    (ht : |scalarTimeDerivative w z - scalarTimeDerivative q z| ≤ δ)
    (hh : ∀ i j, |scalarSpatialHessian w z i j - scalarSpatialHessian q z i j| ≤ δ) :
    |residual (fun _ => a) w z - residual (fun _ => a) q z| ≤ δ * (1 + M) := by
  have hmat : |matrixContraction a (scalarSpatialHessian w z) -
      matrixContraction a (scalarSpatialHessian q z)| ≤ δ * M := by
    simp [matrixContraction, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ i, ∑ j, a i j * (scalarSpatialHessian w z i j -
          scalarSpatialHessian q z i j)| ≤
          ∑ i, ∑ j, |a i j * (scalarSpatialHessian w z i j -
            scalarSpatialHessian q z i j)| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |a i j| * δ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        bound
      _ ≤ δ * M := by
        simp [← Finset.sum_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hM hδ
  have he : residual (fun _ => a) w z - residual (fun _ => a) q z =
      scalarTimeDerivative w z - scalarTimeDerivative q z -
      (matrixContraction a (scalarSpatialHessian w z) -
        matrixContraction a (scalarSpatialHessian q z)) := by unfold residual; ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add ht hmat).trans_eq (by ring))

/-- A nonnegative source plus a constant bounds the positive residual in the restricted norm. -/
theorem positive_norm_le_add_constant {Q} (hQ : MeasurableSet Q)
    (hfinite : volume Q < ⊤) F G
    (hF : AEStronglyMeasurable F (volume.restrict Q))
    (hG : MemLp G (parabolicExponent N) (volume.restrict Q))
    (hG0 : ∀ z ∈ Q, 0 ≤ G z) {e} (he : 0 ≤ e)
    (hbound : ∀ z ∈ Q, F z ≤ G z + e) :
    parabolicLpNormOn N (fun z => max (F z) 0) Q ≤
      parabolicLpNormOn N G Q + e * parabolicLpNormOn N (fun _ => 1) Q := by
  letI : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hle : ∀ᵐ z ∂volume.restrict Q, ‖max (F z) 0‖ ≤ ‖G z + e‖ := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (hG0 z hz) he)]
    bound
  have hmono := ENNReal.toReal_mono (hG.add (memLp_const e)).eLpNorm_ne_top (eLpNorm_mono_ae
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hF) hle)
  have hconst := by
    have h := lpNorm_const_smul e (fun _ => (1 : ℝ))
      (volume.restrict Q) (p := parabolicExponent N)
    simpa only [Pi.smul_def, smul_eq_mul, mul_one, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg he]
      using! h
  exact hmono.trans ((lpNorm_add_le hG (by simp [parabolicExponent]) (g := fun _ => e)).trans_eq (by rw [hconst]; rfl))

end

/-! # Continuous extension of the coefficient matrix from a closed set -/

/-- Extend a continuous matrix field from a closed set, preserving its values there. -/
theorem exists_continuous_matrix_extension
    {N} {K} (hK : IsClosed K)
    a (ha : ContinuousOn a K) :
    ∃ ae : TimeVelocity N → PDE.Mat N,
      Continuous ae ∧ Set.EqOn ae a K := by
  have he i j : ∃ g : C(TimeVelocity N, ℝ),
      ∀ z : K, g z = a z i j := by
    let f : C(K, ℝ) := ⟨fun z => a z i j,
      (continuous_apply j).comp ((continuous_apply i).comp ha.domRestrict)⟩
    obtain ⟨g, hg⟩ := f.exists_extension' hK.isClosedEmbedding_subtypeVal
    exact ⟨g, congrFun hg⟩
  choose g hg using he
  refine ⟨fun z i j => g i j z, ?_, ?_⟩
  · fun_prop
  · intro z hz
    funext i j
    exact hg i j ⟨z, hz⟩

open scoped MatrixOrder Matrix.Norms.Elementwise

/-! # Interior smoothing and boundary correction for the Krylov estimate -/

theorem small_tolerance {η c k} (hη : 0 < η) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ δ * c * k ≤ η := by
  let δ := η / (c * k + 1)
  have hd : 0 < c * k + 1 := by positivity
  have he := div_mul_cancel₀ η (ne_of_gt hd)
  have hp := div_pos hη hd
  refine ⟨δ, hp, ?_, ?_⟩ <;> nlinarith [mul_nonneg hc hk]

/-- Interior smoothing controls the residual norm and corrects the boundary. -/
theorem exists_smooth_subsolution_close
    N (hN : 1 ≤ N) (lam : ℝ) (hlam : 0 < lam)
    t₀ h v₀ (hh : 0 < h)
    a f u
    (ha : ContinuousOn a (krylovClosedCylinder t₀ h v₀))
    (hlo : ∀ z ∈ krylovClosedCylinder t₀ h v₀,
      lam • 1 ≤ a z)
    (hf : MemLp f (parabolicExponent N)
      (volume.restrict (krylovCylinder t₀ h v₀)))
    (hu : IsScalarC12UpTo u (krylovCylinder t₀ h v₀)
      (krylovClosedCylinder t₀ h v₀))
    (hsub : ∀ᵐ z ∂volume.restrict (krylovCylinder t₀ h v₀), residual a u z ≤ f z)
    (hb : ∀ z ∈ krylovParabolicBoundary t₀ h v₀, u z ≤ 0)
    {ε} (hε : 0 < ε) :
    ∃ (A : CoefficientField N) (F w : TimeVelocity N → ℝ),
      IsContinuousCoefficient A ∧ Continuous F ∧ ContDiff ℝ 2 w ∧
      (∀ z ∈ closedParabolicCylinder h 0,
        lam • 1 ≤ coefficientAt A z) ∧
      IsParabolicSubsolutionOn A F w (parabolicInterior h 0) ∧
      (∀ z ∈ forwardParabolicBoundary h 0, w z ≤ 0) ∧
      (∀ z ∈ closedParabolicCylinder h 0,
        |w z - u (innerMap t₀ h v₀ 1 z)| ≤ ε) ∧
      parabolicLpNormOn N (fun z => max (F z) 0)
          (parabolicInterior h 0) ≤
        parabolicLpNormOn N f (krylovCylinder t₀ h v₀) + ε := by
  let Q := krylovCylinder t₀ h v₀
  let K := krylovClosedCylinder t₀ h v₀
  let S := parabolicInterior h (0 : PDE.Vec N)
  let L := closedParabolicCylinder h (0 : PDE.Vec N)
  have hQ := isOpen_krylovCylinder t₀ h v₀
  have hQK : Q ⊆ K := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩,
      PDE.euclideanBall_subset_euclideanClosedBall v₀ 1 hz.2⟩
  have hL : IsCompact L := isCompact_closedParabolicCylinder h 0
  have hSL : S ⊆ L := parabolicInterior_subset_closedParabolicCylinder h 0
  obtain ⟨hgp, hgnorm⟩ := positive_residual_memLp_norm_le hQ.measurableSet a u f
    ((continuousOn_residual a u (ha.mono hQK) hu.isScalarC12On).aestronglyMeasurable hQ.measurableSet) hf hsub
  let gp := fun z => max (residual a u z) 0
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨ρ, hρ, hρ1, hvalue⟩ :=
    exists_innerMap_value_close t₀ h v₀ hh u hu.continuousOn hη
  let Φ := innerMap t₀ h v₀ ρ
  let q := u ∘ Φ
  let ar := a ∘ Φ
  have hΦ : Continuous Φ := (contDiff_parabolicAffine _ _ _).continuous
  have hLV := innerMap_mapsTo t₀ h v₀ hh hρ hρ1
  have hVK : MapsTo Φ (Φ ⁻¹' Q) K := fun z hz => hQK hz
  obtain ⟨hq, hjet⟩ := scalarC12On_affine_pullback hQ u hu.isScalarC12On
    (t₀ - h + (1 - ρ ^ 2) * h / 2) v₀ hρ
  have har := ha.comp hΦ.continuousOn (fun z hz => hVK (hLV hz))
  obtain ⟨ae, hae, he⟩ := exists_continuous_matrix_extension hL.isClosed ar har
  let total := fun z => ∑ i, ∑ j, |ar z i j|
  have htotal : ContinuousOn total L := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn har)).abs
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn htotal
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound z hz : total z ≤ M :=
    (le_abs_self _).trans ((hM₀ z hz).trans (le_max_left _ _))
  let k := parabolicLpNormOn N (fun _ => 1) S
  obtain ⟨δ, hδ, hδη, hδnorm⟩ := small_tolerance hη (add_nonneg zero_le_one hM) ENNReal.toReal_nonneg
  obtain ⟨w₀, hw₀, hwjet⟩ := exists_smooth_scalar_jet_close (hQ.preimage hΦ) hL hLV q hq hδ
  let w := fun z => w₀ z + -2 * η
  let F := residual ae w₀
  let G := fun z => ρ ^ 2 * gp (Φ z)
  have hG := compressed_source_memLp_norm_le hN t₀ h v₀ hh hρ hρ1 gp hgp
  have hG0 z : 0 ≤ G z :=
    mul_nonneg (sq_nonneg ρ) (le_max_right _ _)
  have hres z (hz : z ∈ L) :
      residual ar q z = ρ ^ 2 * residual a u (Φ z) := by
    obtain ⟨ht, hs⟩ := hjet z (hLV hz)
    change scalarTimeDerivative q z = ρ ^ 2 * scalarTimeDerivative u (Φ z) at ht
    change scalarSpatialHessian q z = ρ ^ 2 • scalarSpatialHessian u (Φ z) at hs
    unfold residual
    rw [ht, hs, matrixContraction_smul_right]
    change _ - ρ ^ 2 * matrixContraction (a (Φ z)) _ = _
    ring
  have hFbound z (hz : z ∈ S) : F z ≤ G z + δ * (1 + M) := by
    have hzL := hSL hz
    have hab := residual_difference_le (ar z) q w₀ z hδ.le (hbound z hzL)
      (hwjet z hzL).2.1 (hwjet z hzL).2.2.2
    have heq : residual ae w₀ z = residual (fun _ => ar z) w₀ z := by
      unfold residual
      rw [he hzL]
    have heq' : residual (fun _ => ar z) q z = residual ar q z := rfl
    rw [← heq, heq', hres z hzL] at hab
    have hpos : ρ ^ 2 * residual a u (Φ z) ≤ G z :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg ρ)
    have hab' := (le_abs_self _).trans hab
    linarith
  have hFnorm := positive_norm_le_add_constant (measurableSet_parabolicInterior h 0)
    ((measure_mono hSL).trans_lt hL.measure_lt_top) F G
    (continuous_residual ae w₀ hae hw₀).aestronglyMeasurable hG.1
    (fun z _ => hG0 z) (mul_nonneg hδ.le (add_nonneg zero_le_one hM)) hFbound
  refine ⟨fun t v => ae (t, v), F, w, hae, continuous_residual ae w₀ hae hw₀, hw₀.add contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change _ ≤ ae z
    rw [he hz]
    exact hlo (Φ z) (hVK (hLV hz))
  · intro z _
    rw [parabolicOperator_add_const]
    exact le_of_eq (scalar_residual_eq_parabolicOperator ae w₀ hw₀ z).symm
  · intro z hz
    have hzL : z ∈ L := by
      rcases hz with hz | hz
      · exact ⟨⟨by rw [hz.1], by rw [hz.1]; exact hh.le⟩, hz.2⟩
      · exact ⟨hz.1, hz.2.le⟩
    have hbu := hb _ (innerMap_one_boundary t₀ h v₀ hz)
    have hupper := (le_abs_self _).trans
      ((abs_sub_le _ _ _).trans (add_le_add (hwjet z hzL).1 (hvalue z hzL)))
    linarith
  · intro z hz
    have heq : w z - u (innerMap t₀ h v₀ 1 z) =
        w₀ z - u (innerMap t₀ h v₀ 1 z) + -2 * η := by ring
    rw [heq]
    have hneg : |(-2) * η| = 2 * η := by
      rw [abs_mul, abs_of_pos hη]; norm_num
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_sub_le _ _ _).trans (add_le_add (hwjet z hz).1 (hvalue z hz))) le_rfl).trans (by
      rw [hneg]
      dsimp [η] at *
      linarith))
  · exact hFnorm.trans ((add_le_add (hG.2.trans hgnorm) hδnorm).trans (add_le_add le_rfl (by change ε / 4 ≤ ε; linarith)))

end HypoellipticAleksandrov.Parabolic.KrylovEstimate

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.Elementwise

/-! # The scalar parabolic Aleksandrov estimate on the Krylov cylinders -/

/-- Krylov's scalar parabolic Aleksandrov estimate, uniformly over location and height. -/
theorem parabolic_aleksandrov
    N (hN : 1 ≤ N) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 ≤ C ∧
      ∀ t₀ v₀ h, 0 < h → h ≤ 1 →
      ∀ a f u,
        ContinuousOn a (krylovClosedCylinder t₀ h v₀) →
        (∀ z ∈ krylovClosedCylinder t₀ h v₀, (a z).IsSymm) →
        (∀ z ∈ krylovClosedCylinder t₀ h v₀,
          lam • 1 ≤ a z ∧ a z ≤ Lam • 1) →
        MemLp f (parabolicExponent N) (volume.restrict (krylovCylinder t₀ h v₀)) →
        IsScalarC12UpTo u (krylovCylinder t₀ h v₀) (krylovClosedCylinder t₀ h v₀) →
        (∀ᵐ z ∂volume.restrict (krylovCylinder t₀ h v₀),
          scalarTimeDerivative u z - matrixContraction (a z) (scalarSpatialHessian u z)
            ≤ f z) →
        (∀ z ∈ krylovParabolicBoundary t₀ h v₀, u z ≤ 0) →
        ∀ z ∈ krylovCylinder t₀ h v₀,
          u z ≤ C * parabolicLpNormOn N f (krylovCylinder t₀ h v₀) := by
  obtain ⟨C, hC, hABP⟩ := parabolic_abp_unit_of_lower_ellipticity N hN lam hlam
  refine ⟨C, hC.le, ?_⟩
  intro t₀ v₀ h hh hh1 a f u ha _hsym hell hf hu hsub hb z hz
  let Z := (z.1 - (t₀ - h), z.2 - v₀)
  have hZ : Z ∈ closedParabolicCylinder h 0 := by
    refine ⟨⟨by linarith [hz.1.1],
      by linarith [hz.1.2]⟩, ?_⟩
    change _ ≤ 1 ^ 2
    simpa [PDE.euclideanSqDist, Pi.sub_apply, sub_zero] using
      (show PDE.euclideanSqDist z.2 v₀ < 1 ^ 2 from hz.2).le
  have hmap : KrylovEstimate.innerMap t₀ h v₀ 1 Z = z := by
    apply Prod.ext
    · simp only [KrylovEstimate.innerMap, parabolicAffine, Z, one_pow,
        sub_self, zero_mul, zero_div, add_zero, one_mul]
      ring
    · simp only [KrylovEstimate.innerMap, parabolicAffine, Z, one_smul]
      simp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨A, F, w, hA, hF, hw, hlo, hsw, hbw, hclose, hnorm⟩ :=
    KrylovEstimate.exists_smooth_subsolution_close N hN lam hlam t₀ h v₀ hh a f u
      ha (fun y hy => (hell y hy).1) hf hu hsub hb hδ
  have hestimate := hABP hh hh1 0 A F w hA hF hw hlo hsw hbw Z hZ
  have hvalue := hclose Z hZ
  rw [hmap] at hvalue
  have hupper := (neg_le_abs (w Z - u z)).trans hvalue
  have herror : δ * (C + 1) = ε := div_mul_cancel₀ ε (by linarith)
  nlinarith

end HypoellipticAleksandrov.Parabolic
