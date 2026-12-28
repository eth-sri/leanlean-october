module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Bellman.BellmanLogRadialHaar
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import HypoellipticAleksandrov.Bellman.RadialMuNeZero
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology CompactlySupported ENNReal NNReal

namespace KineticAleksandrovChallenge

/-- Inverse radius scaling gives the exact inverse homogeneous weight. -/
theorem bellmanRadiusWeight_inverse_scale (alpha r : ℝ) (hr : 0 < r)
    (s : BellmanPositiveTime) :
    bellmanRadiusWeight alpha ((bellmanRadialScale r hr).symm s) =
      ENNReal.ofReal (r ^ (alpha - 1)) * bellmanRadiusWeight alpha s := by
  change ENNReal.ofReal ((r⁻¹ * s.val) ^ (1 - alpha)) = _
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) s.property.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)]
  have he : (r⁻¹) ^ (1 - alpha) = r ^ (alpha - 1) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [he]
  rfl

/-- The radial pushforward factor is the degree-two-plus-alpha adjoint factor. -/
theorem map_bellmanRadiusMeasure_radialScale (alpha r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanRadialScale r hr) (bellmanRadiusMeasure alpha) =
      ENNReal.ofReal (r ^ (alpha - 2)) • bellmanRadiusMeasure alpha := by
  unfold bellmanRadiusMeasure
  rw [bellman_map_withDensity _ _ _ (measurable_bellmanRadiusWeight alpha),
    map_bellmanPositiveTimeVolume_radialScale]
  have he : (fun s => bellmanRadiusWeight alpha ((bellmanRadialScale r hr).symm s)) =
      ENNReal.ofReal (r ^ (alpha - 1)) • bellmanRadiusWeight alpha :=
    funext (bellmanRadiusWeight_inverse_scale alpha r hr)
  rw [he, withDensity_smul_measure, withDensity_smul _
    (measurable_bellmanRadiusWeight alpha), smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  have hi : r⁻¹ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  rw [hi, ← Real.rpow_add hr]
  congr 2
  ring

/-- Scaling only the radius transforms the product by its literal radial factor. -/
theorem bellman_radial_product_scale {lam Lam : ℝ} (alpha r : ℝ) (hr : 0 < r)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl
      (BellmanSphere × BellmanCoefficient lam Lam)))
      ((bellmanRadiusMeasure alpha).prod pi) =
      ENNReal.ofReal (r ^ (alpha - 2)) • ((bellmanRadiusMeasure alpha).prod pi) := by
  change Measure.map (Prod.map (bellmanRadialScale r hr) id) _ = _
  rw [← Measure.map_prod_map _ _ (bellmanRadialScale r hr).measurable measurable_id,
    Measure.map_id, map_bellmanRadiusMeasure_radialScale, Measure.prod_smul_left]

/-- Dilation of the projected point equals scaling its radius before projection. -/
theorem bellman_radial_projection_commute {lam Lam : ℝ} (r : ℝ) (hr : 0 < r) :
    bellmanDilation r hr ∘ (sphereRadialPoint ) =
      sphereRadialPoint ∘ ((bellmanRadialScale r hr).prodCongr
        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))) := by
  funext w
  apply Subtype.ext
  exact bellmanPlaneDilation_comp r w.1.val w.2.1.val

/-- The coefficient-weighted product has the same radial scaling factor. -/
theorem bellman_radial_weighted_product_scale {lam Lam : ℝ} (alpha r : ℝ) (hr : 0 < r)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl
      (BellmanSphere × BellmanCoefficient lam Lam)))
      (((bellmanRadiusMeasure alpha).prod pi).withDensity
        (fun w => ENNReal.ofReal w.2.2.val)) =
      ENNReal.ofReal (r ^ (alpha - 2)) •
        (((bellmanRadiusMeasure alpha).prod pi).withDensity
          (fun w => ENNReal.ofReal w.2.2.val)) := by
  have hf : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => ENNReal.ofReal w.2.2.val) := by
    fun_prop
  rw [bellman_map_withDensity _ _ _ hf, bellman_radial_product_scale,
    withDensity_smul_measure]
  rfl

/-- Compact radial support proves integrability, including any continuous coefficient weight. -/
theorem bellman_radial_test_integrable {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (g : (ℝ × ℝ) → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ bellmanPuncturedSet)
    (weight : BellmanSphere × BellmanCoefficient lam Lam → ℝ) (hw : Continuous weight) :
    Integrable (fun w =>
      w.1.val ^ (1 - alpha) * (weight w.2 * g (sphereRadialPoint w).val))
      (bellmanPositiveTimeVolume.prod pi) := by
  have hr : Continuous (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => w.1.val ^ (1 - alpha)) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const
      (fun w => Or.inl w.1.property.ne')
  have hcont := hr.mul ((hw.comp continuous_snd).mul (hg.comp (continuous_subtype_val.comp (continuous_sphereRadialPoint lam Lam))))
  -- A compact punctured test pulls back to compact radial support uniformly over the sphere.
  exact hcont.integrable_of_hasCompactSupport
    (by
        obtain ⟨a, b, ha, hbounds⟩ := bellman_compact_test_gauge_bounds g hc hs
        have hK := (bellmanRadiusWindow_isCompact a b ha).prod
          (isCompact_univ : IsCompact (univ : Set (BellmanSphere × BellmanCoefficient lam Lam)))
        apply hK.of_isClosed_subset (isClosed_tsupport _)
        apply closure_minimal
        · intro w hw
          have hg : g (sphereRadialPoint w).val ≠ 0 := fun hz => hw (by simp [hz])
          have hb := hbounds _ (subset_tsupport g hg)
          rw [sphereRadialPoint_gauge] at hb
          exact ⟨hb, trivial⟩
        · exact hK.isClosed)

/-- Integrating the first radial measure integrates the actual radial density before projection. -/
theorem integral_radialMu {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (f : BellmanPuncturedPlane → ℝ) (hf : Continuous f) :
    (∫ q, f q ∂radialMu alpha pi) =
      ∫ w ,
        w.1.val ^ (1 - alpha) * f (sphereRadialPoint w)
        ∂bellmanPositiveTimeVolume.prod pi := by
  unfold radialMu
  rw [integral_map (continuous_sphereRadialPoint lam Lam).measurable.aemeasurable
    hf.aestronglyMeasurable]
  have hweight : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => bellmanRadiusWeight alpha w.1) :=
    (measurable_bellmanRadiusWeight alpha).comp measurable_fst
  unfold bellmanRadiusMeasure
  rw [prod_withDensity_left (measurable_bellmanRadiusWeight alpha),
    integral_withDensity_eq_integral_toReal_smul
      hweight
      (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp [bellmanRadiusWeight,
    ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _), smul_eq_mul]

/-- Integrating the second radial measure also retains the literal coefficient weight. -/
theorem integral_radialEta {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (f : BellmanPuncturedPlane → ℝ) (hf : Continuous f) (hlam : 0 ≤ lam) :
    (∫ q, f q ∂radialEta alpha pi) =
      ∫ w ,
        w.1.val ^ (1 - alpha) * (w.2.2.val * f (sphereRadialPoint w))
        ∂bellmanPositiveTimeVolume.prod pi := by
  unfold radialEta
  rw [integral_map (continuous_sphereRadialPoint lam Lam).measurable.aemeasurable
    hf.aestronglyMeasurable]
  have hcoeff : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => ENNReal.ofReal w.2.2.val) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hcoeff
    (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  have hweight : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => bellmanRadiusWeight alpha w.1) :=
    (measurable_bellmanRadiusWeight alpha).comp measurable_fst
  unfold bellmanRadiusMeasure
  rw [prod_withDensity_left (measurable_bellmanRadiusWeight alpha),
    integral_withDensity_eq_integral_toReal_smul
      hweight
      (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp [bellmanRadiusWeight, ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _),
    ENNReal.toReal_ofReal (hlam.trans w.2.2.property.1), smul_eq_mul]

/-- Compact radial support and continuity prove absolute integrability of the lift integrand. -/
theorem bellman_lift_integrand_integrable (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : Continuous zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    Integrable (fun r : BellmanPositiveTime => r.val ^ (-1 - alpha) *
      zeta (bellmanPlaneDilation r.val q)) bellmanPositiveTimeVolume := by
  have hd : Continuous (fun r : BellmanPositiveTime => bellmanPlaneDilation r.val q) := by
    unfold bellmanPlaneDilation
    fun_prop
  have hcont : Continuous (fun r : BellmanPositiveTime =>
      r.val ^ (-1 - alpha) * zeta (bellmanPlaneDilation r.val q)) :=
    (continuous_subtype_val.rpow_const
    (fun r : BellmanPositiveTime => Or.inl r.property.ne')).mul (hz.comp hd)
  -- The radial integrand has compact support for every fixed punctured spatial point.
  exact hcont.integrable_of_hasCompactSupport
    (by
        obtain ⟨U, _, hqU, a, b, ha, hwindow⟩ :=
          bellman_compact_test_local_radius_window zeta hc hs q hq
        have hK := bellmanRadiusWindow_isCompact a b ha
        apply hK.of_isClosed_subset (isClosed_tsupport _)
        apply closure_minimal
        · intro r hr
          have hz : zeta (bellmanPlaneDilation r.val q) ≠ 0 := by
            intro he
            exact hr (by simp only [he, mul_zero])
          exact hwindow q hqU r (subset_tsupport zeta hz)
        · exact hK.isClosed)

/-- The linear-map representation preserves the literal source dilation. -/
theorem bellmanDilationLinear_apply (r : ℝ) (q : ℝ × ℝ) :
    bellmanDilationLinear r q = bellmanPlaneDilation r q := rfl

/-- The joint derivative in a spatial direction has the literal dilation chain factor. -/
theorem bellmanLiftIntegrand_spatial_fderiv (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiff ℝ 1 zeta) (q : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (e : ℝ × ℝ) :
    fderiv ℝ (bellmanLiftIntegrand alpha zeta) (q, r) (e, 0) =
      r ^ (-1 - alpha) * fderiv ℝ zeta (bellmanPlaneDilation r q)
        (bellmanDilationLinear r e) := by
  have hf := bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hz
  have hd : DifferentiableAt ℝ (bellmanLiftIntegrand alpha zeta) (q, r) :=
    ((hf (q, r) ⟨trivial, hr⟩).contDiffAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hr⟩)).differentiableAt (by norm_num)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0
  have hpair : HasFDerivAt (fun x : ℝ × ℝ => (x, r)) L q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const r q)
  have hcomp := hd.hasFDerivAt.comp q hpair
  have hslice := (((hz.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).comp q
    (bellmanDilationLinear r).hasFDerivAt).const_mul (r ^ (-1 - alpha))
  change HasFDerivAt (fun x => bellmanLiftIntegrand alpha zeta (x, r)) _ q at hslice
  have he := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D e) (hcomp.unique hslice)
  simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, smul_apply, smul_eq_mul,
    bellmanDilationLinear_apply]
    using he

/-- The spatial derivative of a jointly C¹ integrand passes through its compact radius integral. -/
theorem bellman_joint_integral_fderiv {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (radius : A → ℝ) (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (U ×ˢ Ioi 0))
    (q : ℝ × ℝ) (hq : q ∈ U) (e : ℝ × ℝ) :
    fderiv ℝ (fun x => ∫ a, f (x, radius a) ∂mu) q e =
      ∫ a, fderiv ℝ f (q, radius a) (e, 0) ∂mu := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0
  let J :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) ℝ).flip L
  let g := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hmap : MapsTo (fun w : (ℝ × ℝ) × A => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : (ℝ × ℝ) × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  have hc1 := (J.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn.comp hcm.continuousOn hmap
  rw [(bellman_compact_parameter_hasFDerivAt mu hU
    (fun x a => f (x, radius a)) (fun x a => g (x, radius a)) (hf.continuousOn.comp hcm.continuousOn hmap) hc1 (fun x hx a => (((hf (x, radius a) ⟨hx, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hx, hrp a⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (radius a) x))) hq).fderiv, ContinuousLinearMap.integral_apply
    (bellman_compact_parameter_integrable mu (f := fun x a => g (x, radius a)) hc1 hq)]
  rfl

/-- The first derivative is the integral of the actual dilated test derivative. -/
theorem bellman_lift_fderiv (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ 1 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) (e : ℝ × ℝ) :
    fderiv ℝ (homogeneousLift alpha zeta) q e =
      ∫ r , r.val ^ (-1 - alpha) *
        fderiv ℝ zeta (bellmanPlaneDilation r.val q) (bellmanDilationLinear r.val e)
        ∂bellmanPositiveTimeVolume := by
  have hzglobal := bellman_compact_test_contDiff_order 1 zeta hz hs
  obtain ⟨U, hU, hqU, a, b, ha, hwindow⟩ :=
    bellman_compact_test_local_radius_window zeta hc hs q hq
  let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
  have hK := bellmanRadiusWindow_isCompact a b ha
  let := isCompact_iff_compactSpace.mp hK
  let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
  let := bellman_radius_window_volume_finite K hK
  let radius : K → ℝ := fun r => r.val.val
  have hrp : ∀ r : K, 0 < radius r := fun r => r.val.property
  have he : homogeneousLift alpha zeta =ᶠ[𝓝 q]
      fun x => ∫ r , bellmanLiftIntegrand alpha zeta (x, radius r) ∂mu := by
    filter_upwards [hU.mem_nhds hqU] with x hx
    apply bellman_integral_compact_radius_subtype K hK
    intro r hrK
    have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
      by_contra hn
      exact hrK (hwindow x hx r (subset_tsupport zeta hn))
    grind
  rw [he.fderiv_eq]
  rw [bellman_joint_integral_fderiv mu hU radius (continuous_subtype_val.comp continuous_subtype_val) hrp
    (bellmanLiftIntegrand alpha zeta) ((bellmanLiftIntegrand_contDiffOn_order 1 alpha zeta hzglobal).mono (Set.prod_mono (subset_univ U) Subset.rfl))
    q hqU e]
  simp_rw [bellmanLiftIntegrand_spatial_fderiv alpha zeta hzglobal _ _ (hrp _)]
  symm
  apply bellman_integral_compact_radius_subtype K hK
  intro r hrK
  rw [fderiv_of_notMem_tsupport ℝ (fun ht => hrK (hwindow q hqU r ht))]
  simp

/-- The first velocity derivative is the lift of the first test jet with its shifted weight. -/
theorem bellman_lift_dv (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ 1 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
    (hq : q ∈ bellmanPuncturedSet) :
    bellmanDv (homogeneousLift alpha zeta) q = homogeneousLift (alpha - 1) (bellmanDv zeta) q := by
  rw [bellmanDv, bellman_lift_fderiv alpha zeta hz hc hs q hq, homogeneousLift]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  have hv : bellmanDilationLinear r.val (0, 1) = r.val • (0, 1) := by
    simp [bellmanDilationLinear, ContinuousLinearMap.coe_snd']
  rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
  have hp : r.val ^ (-1 - alpha) * r.val = r.val ^ (-1 - (alpha - 1)) := by
    nth_rw 2 [← Real.rpow_one r.val]
    rw [← Real.rpow_add r.property]
    congr 1
    ring
  rw [hp]
  rfl

/-- The second velocity derivative is the lift of the second test jet with its shifted weight. -/
theorem bellman_lift_dvv (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
    (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv (homogeneousLift alpha zeta) q = homogeneousLift (alpha - 2) (bellmanDvv zeta) q := by
  have he : bellmanDv (homogeneousLift alpha zeta) =ᶠ[𝓝 q] homogeneousLift (alpha - 1) (bellmanDv zeta) := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with x hx
    exact bellman_lift_dv alpha zeta (hz.of_le (by norm_num)) hc hs x hx
  change fderiv ℝ (bellmanDv (homogeneousLift alpha zeta)) q (0, 1) = _
  rw [he.fderiv_eq]
  change bellmanDv (homogeneousLift (alpha - 1) (bellmanDv zeta)) q = _
  rw [bellman_lift_dv (alpha - 1) (bellmanDv zeta) ((hz.fderiv_of_isOpen bellmanPuncturedSet_isOpen (by norm_num)).clm_apply
      contDiffOn_const) (hc.fderiv_apply ℝ (0, 1))
    ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs) q hq]
  have heq : alpha - 1 - 1 = alpha - 2 := by ring
  rw [heq]
  rfl

/-- Integrating the two dilated stationary tests gives exactly the operator of the lifted test. -/
theorem bellman_lift_operator_integral (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
    (hq : q ∈ bellmanPuncturedSet) (b : ℝ) :
    bellmanOperator b (homogeneousLift alpha zeta) q =
      ∫ r ,
        (r.val ^ (1 - alpha) *
          ((bellmanPlaneDilation r.val q).2 * bellmanDx zeta
            (bellmanPlaneDilation r.val q))) +
        (r.val ^ (1 - alpha) * (b * bellmanDvv zeta (bellmanPlaneDilation r.val q)))
        ∂bellmanPositiveTimeVolume := by
  obtain ⟨⟨ht, htc, hts⟩, ⟨hv, hvc, hvs⟩⟩ :=
    bellman_radial_stationary_test_properties zeta hz hc hs
  have hiT := bellman_lift_integrand_integrable (alpha - 2)
    (fun q => q.2 * bellmanDx zeta q) ht htc hts q hq
  have hiV := (bellman_lift_integrand_integrable (alpha - 2)
    (bellmanDvv zeta) hv hvc hvs q hq).const_mul b
  have he : -1 - (alpha - 2) = 1 - alpha := by ring
  rw [he] at hiT hiV
  -- The first position derivative is the lift of the first test jet with its shifted weight.
  have bellman_lift_dx : bellmanDx (homogeneousLift alpha zeta) q = homogeneousLift (alpha - 3) (bellmanDx zeta) q := by
    rw [bellmanDx, bellman_lift_fderiv alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs q hq, homogeneousLift]
    apply integral_congr_ae
    apply ae_of_all
    intro r
    dsimp only
    have hv : bellmanDilationLinear r.val (1, 0) = r.val ^ 3 • (1, 0) := by
      simp [bellmanDilationLinear]
    rw [hv, map_smul, smul_eq_mul, ← mul_assoc]
    have hp : r.val ^ (-1 - alpha) * r.val ^ 3 = r.val ^ (-1 - (alpha - 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add r.property]
      congr 1
      ring
    rw [hp]
    rfl
  rw [integral_add hiT (hiV.congr (ae_of_all _ (fun r => by ring))), bellmanOperator,
    bellman_lift_dx,
    bellman_lift_dvv alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs q hq]
  unfold homogeneousLift
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    apply ae_of_all
    intro r
    dsimp only [bellmanPlaneDilation]
    have hp : r.val ^ (-1 - (alpha - 3)) = r.val ^ (1 - alpha) * r.val := by
      calc
        r.val ^ (-1 - (alpha - 3)) = r.val ^ ((1 - alpha) + 1) := by ring
        _ = _ := Real.rpow_add r.property _ _
        _ = r.val ^ (1 - alpha) * r.val := by simp
    grind
  ring

/-- Normalizing a punctured point by its literal gauge puts it on the source sphere. -/
def bellmanSpherePoint (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) : BellmanSphere :=
  ⟨bellmanPlaneDilation (bellmanGauge q)⁻¹ q, by
    rw [bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq)),
      inv_mul_cancel₀ (bellmanGauge_pos q hq).ne']⟩

/-- Equality on a neighborhood identifies the complete Bellman expression. -/
theorem bellman_operator_germ_eq {phi psi : (ℝ × ℝ) → ℝ} {q : ℝ × ℝ}
    (h : phi =ᶠ[𝓝 q] psi) (b : ℝ) : bellmanOperator b phi q = bellmanOperator b psi q := by
  have hv : bellmanDv phi =ᶠ[𝓝 q] bellmanDv psi :=
    (h.fderiv (𝕜 := ℝ)).mono (fun x hx => congrArg (fun L => L (0, 1)) hx)
  unfold bellmanOperator bellmanDx bellmanDvv
  rw [h.fderiv_eq, hv.fderiv_eq]

/-- Constant multiplication scales the complete Bellman expression. -/
theorem bellman_operator_mul (c b : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    bellmanOperator b (fun z => c * phi z) q = c * bellmanOperator b phi q := by
  change bellmanOperator b (c • phi) q = _
  rw [bellmanOperator, bellmanDx, fderiv_const_smul_field, bellmanDvv_smul]
  simp [bellmanOperator, bellmanDx]
  ring

/-- One homogeneous barrier and constant work for all punctured points and coefficients. -/
theorem exists_bellman_barrier (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    2 ≤ bellmanAdjointExponent (Lam / lam) ∧
    ∀ alpha : ℝ, bellmanAdjointExponent (Lam / lam) - 2 < alpha →
      alpha < 1 → ∃ phi : (ℝ × ℝ) → ℝ, ∃ c : ℝ,
        IsBellmanHomogeneous alpha phi ∧ 0 < c ∧
          ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
            c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q := by
  have hr : 1 ≤ Lam / lam := by
    apply (le_div_iff₀ hlam).2
    simpa only [one_mul] using hLam
  obtain ⟨hlo, hhi⟩ := bellmanAdjointExponent_range (Lam / lam) hr
  refine ⟨hlo, ?_⟩
  intro alpha ha ha1
  -- Above the adjoint threshold a homogeneous function has strictly positive sphere image.
  obtain ⟨phi, hhom, hpos⟩ : ∃ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi ∧
        ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
          0 < bellmanOperator b.val phi z.val := by
    obtain ⟨hapos, _, hgap⟩ := bellman_barrier_parameter_range lam Lam hlam hLam alpha ha ha1
    by_contra hno
    obtain ⟨pi, hpi, hann⟩ :=
      exists_annihilating_bellman_probability lam Lam alpha hno
    let := hpi
    -- An annihilating sphere probability makes the actual radial measures stationary.
    have radial_bellman_pair_stationary : IsBellmanAdjointPair lam Lam (2 + alpha) (radialMu alpha pi) (radialEta alpha pi) := by
      -- All measure-theoretic adjoint requirements hold before stationarity is established.
      obtain ⟨hm, he, hn, hlo, hhi, hdm, hde⟩ : IsBellmanRadon (radialMu alpha pi) ∧ IsBellmanRadon (radialEta alpha pi) ∧
              (radialMu alpha pi ≠ 0 ∨ radialEta alpha pi ≠ 0) ∧
              ENNReal.ofReal lam • radialMu alpha pi ≤ radialEta alpha pi ∧
              radialEta alpha pi ≤ ENNReal.ofReal Lam • radialMu alpha pi ∧
              HasBellmanDensityDegree (2 + alpha) (radialMu alpha pi) ∧
              HasBellmanDensityDegree (2 + alpha) (radialEta alpha pi) := by
          obtain ⟨hm, he⟩ := radial_bellman_measures_radon alpha pi
          obtain ⟨hlo, hhi⟩ := radial_bellman_measures_comparison alpha pi
          -- The first radial measure has degree two plus alpha in the source convention.
          -- The second radial measure has the same degree despite its diffusion coefficient weight.
          exact ⟨hm, he, Or.inl (radialMu_ne_zero alpha pi), hlo, hhi,
            (by
                apply bellman_degree_of_map_dilation
                intro r hr
                unfold radialMu
                have hf := (continuous_sphereRadialPoint lam Lam).measurable
                have hd := (bellmanDilationHomeomorph r hr).measurable
                change Measurable (bellmanDilation r hr) at hd
                rw [Measure.map_map hd hf,
                  bellman_radial_projection_commute,
                  ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
                    (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
                  bellman_radial_product_scale, Measure.map_smul _ hf.aemeasurable]
                grind), (by
                    apply bellman_degree_of_map_dilation
                    intro r hr
                    unfold radialEta
                    have hf := (continuous_sphereRadialPoint lam Lam).measurable
                    have hd := (bellmanDilationHomeomorph r hr).measurable
                    change Measurable (bellmanDilation r hr) at hd
                    rw [Measure.map_map hd hf,
                      bellman_radial_projection_commute,
                      ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
                        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
                      bellman_radial_weighted_product_scale, Measure.map_smul _ hf.aemeasurable]
                    grind)⟩
      refine ⟨hm, he, hn, hlo, hhi, ?_, hdm, hde⟩
      intro zeta hz hc hs
      obtain ⟨⟨ht, htc, hts⟩, ⟨hv, hvc, hvs⟩⟩ :=
        bellman_radial_stationary_test_properties zeta hz hc hs
      let FT : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
        fun w => w.1.val ^ (1 - alpha) *
          ((sphereRadialPoint w).val.2 * bellmanDx zeta (sphereRadialPoint w).val)
      let FV : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
        fun w => w.1.val ^ (1 - alpha) *
          (w.2.2.val * bellmanDvv zeta (sphereRadialPoint w).val)
      have hFT : Integrable FT (bellmanPositiveTimeVolume.prod pi) := by
        simpa using bellman_radial_test_integrable alpha pi
          (fun q => q.2 * bellmanDx zeta q) ht htc hts (fun _ => 1) continuous_const
      have hFV :=
        bellman_radial_test_integrable alpha pi (bellmanDvv zeta) hv hvc hvs
          (fun w => w.2.val) (continuous_subtype_val.comp continuous_snd)
      have hMT : (∫ q, q.val.2 * fderiv ℝ zeta q.val (1, 0) ∂radialMu alpha pi) =
          ∫ w, FT w ∂bellmanPositiveTimeVolume.prod pi :=
        integral_radialMu alpha pi (fun q => q.val.2 * bellmanDx zeta q.val)
          (ht.comp continuous_subtype_val)
      have hMV : (∫ q, fderiv ℝ (fun z => fderiv ℝ zeta z (0, 1)) q.val (0, 1)
          ∂radialEta alpha pi) = ∫ w, FV w ∂bellmanPositiveTimeVolume.prod pi :=
        integral_radialEta alpha pi (fun q => bellmanDvv zeta q.val)
          (hv.comp continuous_subtype_val) hlam.le
      rw [hMT, hMV, ← integral_add hFT hFV,
        integral_prod_symm (fun w => FT w + FV w) (hFT.add hFV)]
      calc
        (∫ w, ∫ r, FT (r, w) + FV (r, w) ∂bellmanPositiveTimeVolume ∂pi) =
            ∫ w, bellmanOperator w.2.val (homogeneousLift alpha zeta) w.1.val ∂pi := by
          apply integral_congr_ae
          apply ae_of_all
          intro w
          exact (bellman_lift_operator_integral alpha zeta hz hc hs w.1.val w.1.ne_zero
            w.2.val).symm
        _ = 0 := hann (homogeneousLift alpha zeta) (bellman_test_lift alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs)
    have hp := radial_bellman_pair_stationary
    have hd : 2 + alpha ∈ bellmanDegrees lam Lam := ⟨radialMu alpha pi, radialEta alpha pi, hp⟩
    rw [bellman_degrees_normalize lam Lam hlam] at hd
    have hupper := (bellmanAdjointExponent_characterization (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam)).1.1 hd
    exact (not_le_of_gt hgap) hupper
  -- Positivity on the compact sphere and diffusion interval gives the global homogeneous bound.
  obtain ⟨c, hc, hbound⟩ : ∃ c , 0 < c ∧ ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
          c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q := by
      -- An ordered coefficient interval contains its left endpoint.
      have bellmanCoefficient_nonempty : Nonempty (BellmanCoefficient lam Lam) := ⟨⟨lam, le_rfl, hLam⟩⟩
      let := bellmanCoefficient_nonempty
      obtain ⟨w0, _, hmin⟩ := isCompact_univ.exists_isMinOn
          univ_nonempty (hhom.image_continuous (lam := lam) (Lam := Lam)).continuousOn
      refine ⟨bellmanOperator w0.2.val phi w0.1.val, hpos w0.1 w0.2, ?_⟩
      intro q hq b hb
      let z := bellmanSpherePoint q hq
      -- The Bellman operator has degree alpha minus two on a C² homogeneous function.
      have hs := by
        have he : (fun z => phi (bellmanPlaneDilation (bellmanGauge q) z)) =ᶠ[𝓝 z.val]
            fun z => (bellmanGauge q) ^ alpha * phi z := by
          filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds z.ne_zero] with z hz
          exact hhom.2 (bellmanGauge q) (bellmanGauge_pos q hq) z hz
        have hj : (bellmanGauge q) ^ 2 * bellmanOperator b phi (bellmanPlaneDilation (bellmanGauge q) z.val) =
            (bellmanGauge q) ^ alpha * bellmanOperator b phi z.val := by
          rw [← bellmanOperator_comp_dilation (bellmanGauge q) (bellmanGauge_pos q hq) phi hhom.1 z.val z.ne_zero b,
            bellman_operator_germ_eq he b, bellman_operator_mul]
        apply mul_left_cancel₀ (pow_ne_zero 2 (bellmanGauge_pos q hq).ne')
        calc
          (bellmanGauge q) ^ 2 * bellmanOperator b phi (bellmanPlaneDilation (bellmanGauge q) z.val) =
              (bellmanGauge q) ^ alpha * bellmanOperator b phi z.val := hj
          _ = (bellmanGauge q) ^ 2 * ((bellmanGauge q) ^ (alpha - 2) * bellmanOperator b phi z.val) := by
            rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (bellmanGauge_pos q hq)]
            congr 2
            ring
      -- Dilating the normalized sphere point by its gauge recovers the original point.
      have bellmanSpherePoint_reconstruct : bellmanPlaneDilation (bellmanGauge q) (bellmanSpherePoint q hq).val = q := by
        rw [bellmanSpherePoint, bellmanPlaneDilation_comp,
          mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
        simp [bellmanPlaneDilation, one_pow]
      rw [bellmanSpherePoint_reconstruct] at hs
      rw [hs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (show (z, (⟨b, hb⟩ : BellmanCoefficient lam Lam)) ∈ univ from trivial)) (Real.rpow_nonneg (bellmanGauge_nonneg q) _)
  exact ⟨phi, c, hhom, hc, hbound⟩

/-- Extend the punctured homogeneous function by its forced value zero at the origin. -/
def bellmanOriginExtension (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q = (0, 0) then 0 else phi q

/-- Homogeneity is an equality on a neighborhood of every punctured point. -/
theorem IsBellmanHomogeneous.eventually_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q] fun z => r ^ alpha * phi z := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact h.2 r hr z hz

/-- The first position jet has homogeneous degree alpha minus three. -/
theorem IsBellmanHomogeneous.dx_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDx phi (bellmanPlaneDilation r q) = r ^ (alpha - 3) * bellmanDx phi q := by
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ ((r ^ alpha) • phi) q) (1, 0) at hh
  rw [bellmanDx_comp_dilation r phi q ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num))] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 hr.ne')
  calc
    r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDx phi q := hh
    _ = r ^ 3 * (r ^ (alpha - 3) * bellmanDx phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

/-- The first velocity jet has homogeneous degree alpha minus one. -/
theorem IsBellmanHomogeneous.dv_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDv phi (bellmanPlaneDilation r q) = r ^ (alpha - 1) * bellmanDv phi q := by
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ ((r ^ alpha) • phi) q) (0, 1) at hh
  rw [bellmanDv_comp_dilation r phi q ((h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num))] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ hr.ne'
  calc
    r * bellmanDv phi (bellmanPlaneDilation r q) = r ^ alpha * bellmanDv phi q := hh
    _ = r * (r ^ (alpha - 1) * bellmanDv phi q) := by
      have he : r * r ^ (alpha - 1) = r ^ alpha := by
        calc
          r * r ^ (alpha - 1) = r ^ 1 * r ^ (alpha - 1) := by
            simp
          _ = _ := (Real.rpow_add hr _ _).symm
          _ = r ^ alpha := by simp
      grind

/-- The second velocity jet has homogeneous degree alpha minus two. -/
theorem IsBellmanHomogeneous.dvv_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv phi (bellmanPlaneDilation r q) = r ^ (alpha - 2) * bellmanDvv phi q := by
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      (r ^ alpha) • bellmanDv phi := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (h.eventually_scaling hr hz).fderiv_eq
    change bellmanDv (fun z => phi (bellmanPlaneDilation r z)) z =
      (fderiv ℝ ((r ^ alpha) • phi) z) (0, 1) at hh
    rwa [fderiv_const_smul_field] at hh
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he.fderiv_eq
  change bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q = _ at hh
  rw [bellmanDvv_comp_dilation r hr phi h.1 q hq, fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDvv phi q := hh
    _ = r ^ 2 * (r ^ (alpha - 2) * bellmanDvv phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

/-- Normalize a punctured point on the literal kinetic unit sphere. -/
def bellmanUnitPoint (q : ℝ × ℝ) : ℝ × ℝ :=
  bellmanPlaneDilation (bellmanGauge q)⁻¹ q

/-- Every continuous homogeneous scalar function is bounded by its literal gauge degree. -/
theorem bellman_homogeneous_gauge_bound (beta : ℝ) (f : (ℝ × ℝ) → ℝ)
    (hc : ContinuousOn f bellmanPuncturedSet)
    (hs : ∀ r , 0 < r → ∀ q ∈ bellmanPuncturedSet,
      f (bellmanPlaneDilation r q) = r ^ beta * f q) :
    ∃ C , 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta := by
  have hsU : {q : ℝ × ℝ | bellmanGauge q = 1} ⊆ bellmanPuncturedSet :=
    fun q hq => BellmanSphere.ne_zero ⟨q, hq⟩
  obtain ⟨C, hC⟩ := bellmanSphere_isCompact.bddAbove_image (hc.mono hsU).abs
  refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
  -- The normalization has gauge one.
  have bellmanUnitPoint_gauge : bellmanGauge (bellmanUnitPoint q) = 1 := by
    rw [bellmanUnitPoint, bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq))]
    exact inv_mul_cancel₀ (bellmanGauge_pos q hq).ne'
  have hz := bellmanUnitPoint_gauge
  have he := hs (bellmanGauge q) (bellmanGauge_pos q hq) _ (hsU hz)
  -- Positive radial dilation recovers the original point.
  have bellmanUnitPoint_recover : bellmanPlaneDilation (bellmanGauge q) (bellmanUnitPoint q) = q := by
    rw [bellmanUnitPoint, bellmanPlaneDilation_comp,
      mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
    simp [bellmanPlaneDilation, one_pow]
  rw [bellmanUnitPoint_recover] at he
  rw [he, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bellmanGauge_pos q hq) beta)]
  exact (mul_le_mul_of_nonneg_left ((hC (mem_image_of_mem _ hz)).trans (le_max_left C 0)) (Real.rpow_nonneg (bellmanGauge_nonneg q) beta)).trans_eq
    (mul_comm _ _)

/-- The actual Bellman function and all three jets have their exact source gauge bounds. -/
theorem IsBellmanHomogeneous.origin_jet_bounds {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) :
    (∃ C , 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |phi q| ≤ C * bellmanGauge q ^ alpha) ∧
    (∃ C , 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDx phi q| ≤ C * bellmanGauge q ^ (alpha - 3)) ∧
    (∃ C , 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDv phi q| ≤ C * bellmanGauge q ^ (alpha - 1)) ∧
    (∃ C , 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDvv phi q| ≤ C * bellmanGauge q ^ (alpha - 2)) := ⟨bellman_homogeneous_gauge_bound alpha phi h.1.continuousOn h.2, bellman_homogeneous_gauge_bound (alpha - 3) (bellmanDx phi) h.dx_continuousOn
      (fun _ hr _ hq => h.dx_scaling hr hq), bellman_homogeneous_gauge_bound (alpha - 1) (bellmanDv phi)
      (h.directional_contDiffOn (0, 1)).continuousOn (fun _ hr _ hq => h.dv_scaling hr hq), bellman_homogeneous_gauge_bound (alpha - 2) (bellmanDvv phi) h.dvv_continuousOn
      (fun _ hr _ hq => h.dvv_scaling hr hq)⟩

/-- The position slice derivative is the literal position jet. -/
theorem bellman_hasDerivAt_first {f : (ℝ × ℝ) → ℝ} {X v : ℝ}
    (hf : DifferentiableAt ℝ f (X, v)) :
    HasDerivAt (fun Y => f (Y, v)) (bellmanDx f (X, v)) X := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt X
    ((hasDerivAt_id X).prodMk (hasDerivAt_const X v))
  simpa only [bellmanDx, Function.comp_def, id_eq] using hh

/-- The velocity slice derivative is the literal velocity jet. -/
theorem bellman_hasDerivAt_second {f : (ℝ × ℝ) → ℝ} {X v : ℝ}
    (hf : DifferentiableAt ℝ f (X, v)) :
    HasDerivAt (fun w => f (X, w)) (bellmanDv f (X, v)) v := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v X).prodMk (hasDerivAt_id v))
  simpa only [bellmanDv, Function.comp_def, id_eq] using hh

/-- The extension has zero origin value. -/
theorem bellmanOriginExtension_zero (phi : (ℝ × ℝ) → ℝ) :
    bellmanOriginExtension phi (0, 0) = 0 := ite_eq_left rfl

/-- The extension retains the given punctured function. -/
theorem bellmanOriginExtension_eqOn (phi : (ℝ × ℝ) → ℝ) :
    EqOn (bellmanOriginExtension phi) phi bellmanPuncturedSet :=
  fun _ hq => ite_eq_right hq

/-- Positive homogeneous degree forces continuity of the extension at the origin. -/
theorem IsBellmanHomogeneous.origin_extension_continuous {alpha : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) :
    Continuous (bellmanOriginExtension phi) := by
  obtain ⟨C, hC, hCb⟩ := h.origin_jet_bounds.1
  have hbound (q : ℝ × ℝ) :
      |bellmanOriginExtension phi q| ≤ C * bellmanGauge q ^ alpha := by
    by_cases hq : q = (0, 0)
    · rw [hq, bellmanOriginExtension_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (bellmanGauge_nonneg _) _)
    · rw [bellmanOriginExtension, ite_eq_right hq]
      exact hCb q hq
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q = (0, 0)
  · subst q
    rw [ContinuousAt, bellmanOriginExtension_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb : Tendsto (fun q => C * bellmanGauge q ^ alpha) (𝓝 (0, 0)) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × ℝ => C * bellmanGauge q ^ alpha) :=
        continuous_const.mul ((Real.continuous_rpow_const ha.le).comp bellmanGauge_continuous)
      have hh := hc.continuousAt.tendsto (x := (0, 0))
      simpa [bellmanGauge, bellmanGaugePower, Real.zero_rpow ha.ne',
        mul_zero] using hh
    apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
    simp_all
  · have he : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
      filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
      exact bellmanOriginExtension_eqOn phi hz
    exact (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).continuousAt.congr he.symm

/-- Off the origin the extension has the original local germ. -/
theorem barrierExtension_eventuallyEq (phi : (ℝ × ℝ) → ℝ) {q : ℝ × ℝ}
    (hq : q ≠ (0, 0)) : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact bellmanOriginExtension_eqOn phi hz

/-- A gauge at least one excludes the origin. -/
theorem barrier_gauge_one_ne_zero {q : ℝ × ℝ} (hq : 1 ≤ bellmanGauge q) : q ≠ (0, 0) := by
  intro he
  subst q
  norm_num [bellmanGauge, bellmanGaugePower] at hq

/-- Each coordinate is bounded by its exact gauge weight. -/
theorem bellmanGauge_coordinate_bounds (q : ℝ × ℝ) :
    |q.1| ≤ bellmanGauge q ^ 3 ∧ |q.2| ≤ bellmanGauge q := by
  have hr := bellmanGauge_nonneg q
  have he := bellmanGauge_pow_six q
  unfold bellmanGaugePower at he
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hr 3)).mp
    rw [sq_abs, ← pow_mul]
    norm_num only at *
    nlinarith [show 0 ≤ q.2 ^ 6 by positivity]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) hr (by decide : 6 ≠ 0)).mp
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ q.2 ^ 6)]
    nlinarith [sq_nonneg q.1]

/-- A reference-scale axis increment is controlled either by distant jets or a compact ball. -/
theorem barrier_reference_axis_increment (Phi : (ℝ × ℝ) → ℝ)
    (axis : ℝ → ℝ × ℝ)
    (haxisdist : ∀ t u, ‖axis t - axis u‖ ≤ |t - u|)
    (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hball : ∀ q, ‖q‖ ≤ 2 → |Phi q| ≤ B)
    (hderiv : ∀ t, 1 ≤ bellmanGauge (axis t) →
      ∃ g , HasDerivAt (Phi ∘ axis) g t ∧ |g| ≤ D)
    (x y : ℝ) (hxy : |y - x| ≤ 1) : |Phi (axis y) - Phi (axis x)| ≤ D + 2 * B := by
  by_cases hfar : ∀ t ∈ uIcc x y, 1 ≤ bellmanGauge (axis t)
  · have hd (t : ℝ) (ht : t ∈ uIcc x y) := hderiv t (hfar t ht)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).choose_spec.1.differentiableAt)
      (fun t ht => by
        rw [(hd t ht).choose_spec.1.deriv, Real.norm_eq_abs]
        exact (hd t ht).choose_spec.2)
      (convex_uIcc x y) (left_mem_uIcc) (right_mem_uIcc)
    rw [Real.norm_eq_abs] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hxy hD)).trans
      (by linarith)
  · push Not at hfar
    obtain ⟨t, ht, htg⟩ := hfar
    -- Gauge below one implies product norm at most one, using both kinetic weights.
    have barrier_small_gauge_norm : ‖(axis t)‖ ≤ 1 := by
      obtain ⟨hX, hv⟩ := bellmanGauge_coordinate_bounds (axis t)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpow : bellmanGauge (axis t) ^ 3 ≤ 1 := by
        simpa using pow_le_pow_left₀ (bellmanGauge_nonneg (axis t)) htg.le 3
      grind
    have htq := barrier_small_gauge_norm
    have hx : ‖axis x‖ ≤ 2 := by
      linarith only [((haxisdist x t).trans
        (by simpa [abs_sub_comm] using (abs_sub_left_of_mem_uIcc ht).trans hxy)), (norm_le_norm_add_norm_sub' (axis x) (axis t)), htq]
    have hy : ‖axis y‖ ≤ 2 := by
      have hdist := (haxisdist y t).trans ((abs_sub_right_of_mem_uIcc ht).trans hxy)
      have hh := norm_le_norm_add_norm_sub' (axis y) (axis t)
      linarith
    exact (abs_sub _ _).trans (by grind)

end KineticAleksandrovChallenge
