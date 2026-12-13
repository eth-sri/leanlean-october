module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.FundamentalMeasureEndpoint
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real
open MeasureTheory Set

variable (r : ℝ) (hr : 0 < r)

/-- Positive-time Lebesgue measure has infinite total mass. -/
theorem bellmanPositiveTimeVolume_univ : bellmanPositiveTimeVolume univ = ⊤ := by
  unfold bellmanPositiveTimeVolume
  calc
    _ = (volume.restrict (Ioi (0 : ℝ)))
        (Subtype.val '' (univ : Set BellmanPositiveTime)) := by
      convert! (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ))
        measurableSet_Ioi).comap_apply (volume.restrict (Ioi (0 : ℝ))) univ using 1
    _ = ⊤ := by
      simp only [image_univ, Subtype.range_val_subtype]
      change (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) = ⊤
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self, volume_Ioi]

/-- The time-integrated Gaussian density is strictly positive off its pole. -/
theorem bellmanFundamentalDensity_pos (q : BellmanPuncturedPlane) :
    0 < bellmanFundamentalDensity q := by
  have hf : Measurable (fun t : BellmanPositiveTime =>
      ENNReal.ofReal (bellmanGaussianKernel t q.val)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_bellmanGaussianKernel.comp
        (continuous_id.prodMk continuous_const)).measurable
  have hs : Function.support (fun t : BellmanPositiveTime =>
      ENNReal.ofReal (bellmanGaussianKernel t q.val)) = univ := by
    apply eq_univ_of_forall
    intro t
    exact (ENNReal.ofReal_pos.mpr (bellmanGaussianKernel_pos t q.val)).ne'
  apply (lintegral_pos_iff_support hf).mpr
  rw [hs, bellmanPositiveTimeVolume_univ]
  exact ENNReal.zero_lt_top

/-- Punctured-plane Lebesgue measure retains the infinite mass of the whole plane. -/
theorem bellmanPuncturedVolume_univ : bellmanPuncturedVolume univ = ⊤ := by
  unfold bellmanPuncturedVolume
  calc
    _ = (volume : Measure (ℝ × ℝ))
        (Subtype.val '' (univ : Set BellmanPuncturedPlane)) := by
      convert! (MeasurableEmbedding.subtype_coe
        (s := ({(0, 0)} : Set (ℝ × ℝ))ᶜ)
        isOpen_compl_singleton.measurableSet).comap_apply volume univ using 1
    _ = ⊤ := by
      simp only [image_univ, Subtype.range_val_subtype]
      change (volume : Measure (ℝ × ℝ)) ({(0, 0)}ᶜ) = ⊤
      have h := measure_add_measure_compl
        (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_singleton (0, 0))
      have h0 : (volume : Measure (ℝ × ℝ)) {(0, 0)} = 0 := by
        rw [Measure.volume_eq_prod]
        have hs : ({(0, 0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ {0} := by
          ext q
          simp only [mem_singleton_iff, mem_prod]
          exact Prod.ext_iff
        rw [hs, Measure.prod_prod, volume_singleton, zero_mul]
      have hu : (volume : Measure (ℝ × ℝ)) univ = ⊤ := by
        rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod,
          volume_univ, ENNReal.top_mul_top]
      rw [h0, zero_add, hu] at h
      exact h

/-- The actual fundamental measure is nonzero, without assuming a solution exists. -/
theorem bellmanFundamentalMeasure_ne_zero : bellmanFundamentalMeasure ≠ 0 := by
  intro h
  have hz : ∫⁻ q, bellmanFundamentalDensity q ∂bellmanPuncturedVolume = 0 := by
    have h0 := congrArg (fun μ : Measure BellmanPuncturedPlane => μ univ) h
    simpa only [bellmanFundamentalMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, Measure.coe_zero, Pi.zero_apply] using h0
  have hs : Function.support bellmanFundamentalDensity = univ := by
    apply eq_univ_of_forall
    intro q
    exact (bellmanFundamentalDensity_pos q).ne'
  have hp := (lintegral_pos_iff_support measurable_bellmanFundamentalDensity).mpr
    (show 0 < bellmanPuncturedVolume (Function.support bellmanFundamentalDensity) by
      rw [hs, bellmanPuncturedVolume_univ]; exact ENNReal.zero_lt_top)
  exact hp.ne' hz

section
open Measure
open scoped NNReal
/-- The multiplicatively invariant reference radial measure is literally ds/s. -/
def bellmanRadialHaar : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal s.val⁻¹)

/-- The reference measure is finite on compact subsets of the positive radial carrier. -/
instance bellmanRadialHaar_finiteOnCompacts : IsFiniteMeasureOnCompacts bellmanRadialHaar := by
  apply bellman_withDensity_finiteOnCompacts
  exact continuous_subtype_val.inv₀ (fun s => s.property.ne')

/-- The reference radial measure is sigma finite. -/
instance bellmanRadialHaar_sigmaFinite : SigmaFinite bellmanRadialHaar := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- The actual ds/s measure is invariant under every positive radial scaling. -/
theorem map_bellmanRadialHaar_radialScale :
    Measure.map (bellmanRadialScale r hr) bellmanRadialHaar = bellmanRadialHaar := by
  have hf : Measurable (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    fun_prop
  rw [bellmanRadialHaar, bellman_map_withDensity _ _ _ hf,
    map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
  have he : (fun s : BellmanPositiveTime =>
      ENNReal.ofReal ((bellmanRadialScale r hr).symm s).val⁻¹) =
      ENNReal.ofReal r • (fun s : BellmanPositiveTime => ENNReal.ofReal s.val⁻¹) := by
    funext s
    change ENNReal.ofReal (r⁻¹ * s.val)⁻¹ = ENNReal.ofReal r * ENNReal.ofReal s.val⁻¹
    rw [mul_inv_rev, inv_inv, ← ENNReal.ofReal_mul hr.le, mul_comm]
  rw [he, withDensity_smul _ hf, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  simp only [inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_smul]

/-- The ds/s measure in log radius. -/
def bellmanLogRadialHaar : Measure ℝ :=
  Measure.map bellmanLogRadiusHomeomorph bellmanRadialHaar

/-- The reference log-radius measure is finite on compact sets. -/
instance bellmanLogRadialHaar_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanLogRadialHaar where
  lt_top_of_isCompact K hK := by
    rw [bellmanLogRadialHaar, Measure.map_apply bellmanLogRadiusHomeomorph.measurable
      hK.measurableSet]
    have he : bellmanLogRadiusHomeomorph ⁻¹' K = bellmanLogRadiusHomeomorph.symm '' K := by
      ext q
      constructor
      · intro hq
        exact ⟨bellmanLogRadiusHomeomorph q, hq,
          bellmanLogRadiusHomeomorph.symm_apply_apply q⟩
      · rintro ⟨z, hz, rfl⟩
        change bellmanLogRadiusHomeomorph (bellmanLogRadiusHomeomorph.symm z) ∈ K
        rw [bellmanLogRadiusHomeomorph.apply_symm_apply]
        exact hz
    rw [he]
    exact (hK.image bellmanLogRadiusHomeomorph.symm.continuous).measure_lt_top

/-- Positive radial scaling gives actual translation invariance in log radius. -/
instance bellmanLogRadialHaar_addInvariant : IsAddLeftInvariant bellmanLogRadialHaar := by
  constructor
  intro a
  rw [bellmanLogRadialHaar,
    Measure.map_map (by fun_prop) bellmanLogRadiusHomeomorph.measurable]
  have he : (fun x : ℝ => a + x) ∘ bellmanLogRadiusHomeomorph =
      bellmanLogRadiusHomeomorph ∘ bellmanRadialScale (exp a) (exp_pos a) := by
    funext s
    change a + log s.val = log (exp a * s.val)
    rw [log_mul (exp_ne_zero a) s.property.ne', log_exp]
  rw [he, ← Measure.map_map bellmanLogRadiusHomeomorph.measurable
    (bellmanRadialScale (exp a) (exp_pos a)).measurable,
    map_bellmanRadialHaar_radialScale]

/-- The reference radial measure is nonzero. -/
theorem bellmanRadialHaar_ne_zero : bellmanRadialHaar ≠ 0 := by
  intro h
  have hac : bellmanPositiveTimeVolume ≪ bellmanRadialHaar :=
    withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun s =>
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr s.property)).ne')
  have hz : bellmanPositiveTimeVolume = 0 := by
    rw [h] at hac
    exact absolutelyContinuous_zero_iff.mp hac
  have hu := bellmanPositiveTimeVolume_univ
  rw [hz] at hu
  change (0 : ENNReal) = ⊤ at hu
  exact ENNReal.zero_ne_top hu

/-- The log-radius reference measure is nonzero. -/
theorem bellmanLogRadialHaar_ne_zero : bellmanLogRadialHaar ≠ 0 :=
  (Measure.map_ne_zero_iff bellmanLogRadiusHomeomorph.measurable.aemeasurable).mpr
    bellmanRadialHaar_ne_zero

/-- The finite Haar normalization factor of the literal log-radius reference measure. -/
def bellmanRadialHaarFactor : ℝ≥0 :=
  addHaarScalarFactor bellmanLogRadialHaar (volume : Measure ℝ)

/-- The actual log-radius reference measure is its finite Haar factor times volume. -/
theorem bellmanLogRadialHaar_eq_smul_volume :
    bellmanLogRadialHaar = bellmanRadialHaarFactor • (volume : Measure ℝ) :=
  isAddLeftInvariant_eq_smul bellmanLogRadialHaar volume

/-- The reference Haar factor is strictly positive, so normalization never divides by zero. -/
theorem bellmanRadialHaarFactor_ne_zero : bellmanRadialHaarFactor ≠ 0 := by
  intro h
  have he := bellmanLogRadialHaar_eq_smul_volume
  rw [h, zero_smul] at he
  exact bellmanLogRadialHaar_ne_zero he
end

/-- Product-plane Lebesgue measure has no point masses. -/
instance bellmanPlaneVolume_nullSingleton : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Removing the origin does not change ambient Lebesgue measure. -/
theorem map_bellmanPuncturedVolume_coe :
    Measure.map (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) bellmanPuncturedVolume =
      volume := by
  unfold bellmanPuncturedVolume
  have hm : MeasurableSet {q : ℝ × ℝ | q ≠ (0, 0)} :=
    isOpen_compl_singleton.measurableSet
  calc
    _ = (volume : Measure (ℝ × ℝ)).restrict {q | q ≠ (0, 0)} := by
      convert! map_comap_subtype_coe hm volume using 1
    _ = _ := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      simpa using
        (measure_singleton (μ := (volume : Measure (ℝ × ℝ))) (0, 0))

/-- The ambient dilation has determinant r to the fourth power. -/
theorem map_bellmanPlaneDilation_volume (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanPlaneDilation r) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (r⁻¹ ^ 4) • volume := by
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (fun x : ℝ => r ^ 3 * x) (fun v : ℝ => r * v))
    ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_volume_mul_left (pow_ne_zero 3 hr.ne'), map_volume_mul_left hr.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr 3)), abs_of_pos (inv_pos.mpr hr)]
  ring

/-- Positive kinetic dilation of the punctured plane is measurable. -/
theorem measurable_bellmanDilation :
    Measurable (bellmanDilation r hr) := by
  apply Continuous.measurable
  unfold bellmanDilation
  fun_prop

/-- Punctured-plane volume has the same determinant scaling as ambient volume. -/
theorem map_bellmanPuncturedVolume_dilation :
    Measure.map (bellmanDilation r hr) bellmanPuncturedVolume =
      ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  apply he.map_injective
  rw [Measure.map_map he.measurable (measurable_bellmanDilation r hr)]
  change Measure.map ((bellmanPlaneDilation r) ∘
    (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ)) bellmanPuncturedVolume = _
  rw [← Measure.map_map (by unfold bellmanPlaneDilation; fun_prop) he.measurable,
    map_bellmanPuncturedVolume_coe, map_bellmanPlaneDilation_volume r hr,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPuncturedVolume_coe]

/-- Positive kinetic dilation is a homeomorphism of the actual punctured plane. -/
def bellmanDilationHomeomorph (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun := bellmanDilation r hr
  invFun := bellmanDilation r⁻¹ (inv_pos.mpr hr)
  left_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r⁻¹ (bellmanPlaneDilation r q.val) = q.val
    rw [bellmanPlaneDilation_comp, inv_mul_cancel₀ hr.ne']
    simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.eta]
  right_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r (bellmanPlaneDilation r⁻¹ q.val) = q.val
    rw [bellmanPlaneDilation_comp, mul_inv_cancel₀ hr.ne']
    simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.eta]
  continuous_toFun := by unfold bellmanDilation; fun_prop
  continuous_invFun := by unfold bellmanDilation; fun_prop

/-- The degree-two mass scaling is proved for all measurable punctured-plane sets. -/
theorem bellmanFundamentalMeasure_densityDegree :
    HasBellmanDensityDegree 2 bellmanFundamentalMeasure := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have hm := D.measurableEmbedding.measurableSet_image.mpr hE
  have hi := D.injective.preimage_image E
  have hscale : ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalMeasure (D '' E) =
      ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E := by
    calc
      _ = ∫⁻ q in D '' E, bellmanFundamentalDensity q
          ∂(Measure.map D bellmanPuncturedVolume) := by
        rw [show Measure.map D bellmanPuncturedVolume =
          ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume from
            map_bellmanPuncturedVolume_dilation r hr, setLIntegral_smul_measure,
          bellmanFundamentalMeasure, withDensity_apply _ hm]
        rfl
      _ = ∫⁻ q in E, bellmanFundamentalDensity (D q) ∂bellmanPuncturedVolume := by
        rw [setLIntegral_map hm measurable_bellmanFundamentalDensity D.measurable, hi]
      _ = _ := by
        change (∫⁻ q in E, bellmanFundamentalDensity (bellmanDilation r hr q)
          ∂bellmanPuncturedVolume) = _
        simp only [bellmanFundamentalDensity_dilation]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          bellmanFundamentalMeasure, withDensity_apply _ hE]
  have hc : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    simp only [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 2) =
      ENNReal.ofReal (r ^ (4 - (2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    norm_num only [show (4 : ℝ) - 2 = 2 from by norm_num, rpow_two]
    congr 1
    field_simp
  calc
    _ = (ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4)) *
        bellmanFundamentalMeasure (D '' E) := by rw [hc, one_mul]; rfl
    _ = ENNReal.ofReal (r ^ 4) *
        (ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E) := by
      rw [mul_assoc, hscale]
    _ = _ := by rw [← mul_assoc, hp]

/-- Density degree gives the exact pushforward factor under kinetic dilation. -/
theorem HasBellmanDensityDegree.map_dilation {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanDilation r hr) μ = ENNReal.ofReal (r ^ (β - 4)) • μ := by
  let D := bellmanDilationHomeomorph r hr
  ext E hE
  change (Measure.map D μ) E = _
  rw [Measure.map_apply D.measurable hE, Measure.smul_apply, smul_eq_mul]
  have hpre : D ⁻¹' E = bellmanDilation r⁻¹ (inv_pos.mpr hr) '' E := by
    ext q
    constructor
    · intro hq
      exact ⟨D q, hq, D.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      change D (D.symm z) ∈ E
      rw [D.apply_symm_apply]
      exact hz
  rw [hpre, hμ r⁻¹ (inv_pos.mpr hr) E hE]
  have hp : (r⁻¹) ^ (4 - β) = r ^ (β - 4) := by
    rw [← rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hp]

/-- Kinetic dilation preserves the positive-position part of the punctured carrier. -/
theorem bellmanDilation_preimage_positive :
    bellmanDilation r hr ⁻¹' {q : BellmanPuncturedPlane | 0 < q.val.1} =
      {q : BellmanPuncturedPlane | 0 < q.val.1} := by
  ext q
  exact mul_pos_iff_of_pos_left (pow_pos hr 3)

/-- Density degree also gives the exact pushforward factor on the positive-position
restriction. -/
theorem HasBellmanDensityDegree.map_positive_restrict {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanDilation r hr) (μ.restrict {q | 0 < q.val.1}) =
      ENNReal.ofReal (r ^ (β - 4)) • μ.restrict {q | 0 < q.val.1} := by
  have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).measurableSet
  rw [← bellmanDilation_preimage_positive r hr,
    ← Measure.restrict_map (measurable_bellmanDilation r hr) hm,
    hμ.map_dilation r hr, Measure.restrict_smul, bellmanDilation_preimage_positive r hr]

/-- The source coordinate pullback has the same degree, acting only on its radial coordinate. -/
theorem HasBellmanDensityDegree.map_angularPullback {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ))
      (bellmanAngularPullback μ) =
      ENNReal.ofReal (r ^ (β - 4)) • bellmanAngularPullback μ := by
  let S := (bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)
  have he := isOpenEmbedding_bellmanAngularPoint.measurableEmbedding
  apply he.map_injective
  rw [Measure.map_map he.measurable S.measurable,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanAngularPullback]
  have hc : bellmanAngularPoint ∘ S = bellmanDilation r hr ∘ bellmanAngularPoint := by
    funext w
    exact (bellmanAngularPoint_dilation r hr w).symm
  rw [hc, ← Measure.map_map (measurable_bellmanDilation r hr) he.measurable,
    map_bellmanAngularPullback, hμ.map_positive_restrict r hr]

/-- Simultaneous reflection of position and velocity on the punctured plane. -/
def bellmanReflection : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨-q.val, by
    exact neg_ne_zero.mpr q.property⟩
  invFun q := ⟨-q.val, by
    exact neg_ne_zero.mpr q.property⟩
  left_inv q := by apply Subtype.ext; exact neg_neg _
  right_inv q := by apply Subtype.ext; exact neg_neg _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reflection commutes with every positive kinetic dilation. -/
theorem bellmanReflection_dilation (q : BellmanPuncturedPlane) :
    bellmanReflection (bellmanDilation r hr q) =
      bellmanDilation r hr (bellmanReflection q) := by
  apply Subtype.ext
  apply Prod.ext
  · change -(r ^ 3 * q.val.1) = r ^ 3 * (-q.val.1)
    ring
  · change -(r * q.val.2) = r * (-q.val.2)
    ring

/-- The first reflected test jet changes sign. -/
theorem bellman_reflected_fderiv (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (q e : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (-z)) q e = -fderiv ℝ φ (-q) e := by
  have hd := (hφ.differentiable (by simp) (-q)).hasFDerivAt.comp q
    ((hasFDerivAt_id q).neg)
  change fderiv ℝ (φ ∘ Neg.neg) q e = _
  rw [hd.fderiv]
  change fderiv ℝ φ (-q) (-e) = -fderiv ℝ φ (-q) e
  exact map_neg _ _

/-- The second velocity jet of a reflected test retains its sign. -/
theorem bellman_reflected_second_velocity (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (-w)) z (0, 1)) q (0, 1) =
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (-q) (0, 1) := by
  have hjet := bellman_contDiff_direction hφ (0, 1)
  have he : (fun z => fderiv ℝ (fun w => φ (-w)) z (0, 1)) =
      (fun z => -(fderiv ℝ φ (-z) (0, 1))) := by
    funext z
    exact bellman_reflected_fderiv φ hφ z (0, 1)
  let g := fun z => fderiv ℝ φ z (0, 1)
  have hd := ((hjet.differentiable (by simp) (-q)).hasFDerivAt.comp q
    ((hasFDerivAt_id q).neg)).neg
  rw [he]
  change fderiv ℝ (-(g ∘ Neg.neg)) q (0, 1) = _
  rw [hd.fderiv]
  change -(fderiv ℝ g (-q) (-(0, 1))) = fderiv ℝ g (-q) (0, 1)
  rw [map_neg, neg_neg]

/-- The exact weight which removes the radial density degree. -/
def bellmanRadialDegreeWeight (β : ℝ) (w : BellmanPositiveTime × ℝ) : ENNReal :=
  ENNReal.ofReal (w.1.val ^ (β - 4))

/-- The degree-removing radial weight is measurable. -/
theorem measurable_bellmanRadialDegreeWeight (β : ℝ) :
    Measurable (bellmanRadialDegreeWeight β) := by
  unfold bellmanRadialDegreeWeight
  fun_prop

/-- The exact degree weight at the inverse radial scaling. -/
theorem bellmanRadialDegreeWeight_inverse_scale (β r : ℝ) (hr : 0 < r)
    (w : BellmanPositiveTime × ℝ) :
    bellmanRadialDegreeWeight β
      (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w) =
      ENNReal.ofReal (r ^ (4 - β)) * bellmanRadialDegreeWeight β w := by
  change ENNReal.ofReal ((r⁻¹ * w.1.val) ^ (β - 4)) = _
  rw [mul_rpow (inv_nonneg.mpr hr.le) w.1.property.le,
    ENNReal.ofReal_mul (rpow_nonneg (inv_nonneg.mpr hr.le) _),
    bellmanRadialDegreeWeight]
  have hp : (r⁻¹) ^ (β - 4) = r ^ (4 - β) := by
    rw [← rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hp]

/-- The reciprocal degree factors multiply to one. -/
theorem bellmanRadial_degreeFactors_cancel (β r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (β - 4)) * ENNReal.ofReal (r ^ (4 - β)) = 1 := by
  rw [← ENNReal.ofReal_mul (rpow_nonneg hr.le _), ← rpow_add hr]
  simp

/-- Reweighting the actual homogeneous coordinate measure makes radial scaling invariant. -/
theorem HasBellmanDensityDegree.map_reweighted_angularPullback {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (r : ℝ) (hr : 0 < r) :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ))
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) =
      (bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β) := by
  rw [bellman_map_withDensity _ _ _ (measurable_bellmanRadialDegreeWeight β),
    hμ.map_angularPullback r hr, withDensity_smul_measure]
  have he : (fun w => bellmanRadialDegreeWeight β
      (((bellmanRadialScale r hr).prodCongr (Homeomorph.refl ℝ)).symm w)) =
      ENNReal.ofReal (r ^ (4 - β)) • bellmanRadialDegreeWeight β := by
    funext w
    exact bellmanRadialDegreeWeight_inverse_scale β r hr w
  rw [he, withDensity_smul _ (measurable_bellmanRadialDegreeWeight β), smul_smul,
    bellmanRadial_degreeFactors_cancel β r hr, one_smul]

/-- The literal reweighted homogeneous measure in log-radius/angular coordinates. -/
def bellmanLogAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) :
    Measure (ℝ × ℝ) :=
  Measure.map bellmanLogAngularHomeomorph
    ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β))

/-- Homogeneity gives first-coordinate translation invariance of the actual log-radius
measure. -/
theorem HasBellmanDensityDegree.logAngularMeasure_invariant {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ) (a : ℝ) :
    Measure.map (fun q : ℝ × ℝ => (a + q.1, q.2))
      (bellmanLogAngularMeasure β μ) = bellmanLogAngularMeasure β μ := by
  let S := (bellmanRadialScale (exp a) (exp_pos a)).prodCongr (Homeomorph.refl ℝ)
  rw [bellmanLogAngularMeasure,
    Measure.map_map (by fun_prop) bellmanLogAngularHomeomorph.measurable]
  have he : (fun q : ℝ × ℝ => (a + q.1, q.2)) ∘ bellmanLogAngularHomeomorph =
      bellmanLogAngularHomeomorph ∘ S := by
    funext w
    change (a + log w.1.val, w.2) = (log (exp a * w.1.val), w.2)
    rw [log_mul (exp_ne_zero a) w.1.property.ne', log_exp]
  rw [he, ← Measure.map_map bellmanLogAngularHomeomorph.measurable S.measurable,
    hμ.map_reweighted_angularPullback (exp a) (exp_pos a)]

/-- The pushforward homogeneity formula implies the source measurable-set density degree. -/
theorem bellman_densityDegree_of_map_dilation (β : ℝ) (μ : Measure BellmanPuncturedPlane)
    (hm : ∀ r : ℝ, ∀ hr : 0 < r, Measure.map (bellmanDilation r hr) μ =
      ENNReal.ofReal (r ^ (β - 4)) • μ) : HasBellmanDensityDegree β μ := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have hi := D.measurableEmbedding.measurableSet_image.mpr hE
  have he := congrArg (fun ν : Measure BellmanPuncturedPlane => ν (D '' E)) (hm r hr)
  change (Measure.map D μ) (D '' E) = _ at he
  rw [Measure.map_apply D.measurable hi, D.injective.preimage_image,
    Measure.smul_apply, smul_eq_mul] at he
  have hc := bellmanRadial_degreeFactors_cancel β r hr
  calc
    μ (bellmanDilation r hr '' E) =
        (ENNReal.ofReal (r ^ (4 - β)) * ENNReal.ofReal (r ^ (β - 4))) * μ (D '' E) := by
      rw [mul_comm (ENNReal.ofReal (r ^ (4 - β))), hc, one_mul]
      rfl
    _ = ENNReal.ofReal (r ^ (4 - β)) * μ E := by rw [mul_assoc, ← he]

/-- Simultaneous reflection preserves every source density degree. -/
theorem HasBellmanDensityDegree.reflect {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) :
    HasBellmanDensityDegree β (Measure.map bellmanReflection μ) := by
  apply bellman_densityDegree_of_map_dilation
  intro r hr
  have he : bellmanDilation r hr ∘ bellmanReflection =
      bellmanReflection ∘ bellmanDilation r hr := by
    funext q
    exact (bellmanReflection_dilation r hr q).symm
  rw [Measure.map_map (measurable_bellmanDilation r hr) bellmanReflection.measurable,
    he, ← Measure.map_map bellmanReflection.measurable (measurable_bellmanDilation r hr),
    hμ.map_dilation r hr, Measure.map_smul _ bellmanReflection.measurable.aemeasurable]

/-- Simultaneous reflection preserves the positive Radon property on the punctured plane. -/
theorem IsBellmanRadon.reflect {μ : Measure BellmanPuncturedPlane} (hμ : IsBellmanRadon μ) :
    IsBellmanRadon (Measure.map bellmanReflection μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  exact ⟨bellman_map_homeomorph_finiteOnCompacts bellmanReflection μ,
    Measure.InnerRegular.map bellmanReflection⟩

/-- Simultaneous position–velocity reflection preserves the stationary adjoint equation. -/
theorem IsBellmanStationaryAdjointPair.reflect {μ η : Measure BellmanPuncturedPlane}
    (hpair : IsBellmanStationaryAdjointPair μ η) :
    IsBellmanStationaryAdjointPair (Measure.map bellmanReflection μ)
      (Measure.map bellmanReflection η) := by
  intro φ hφ hc hs
  let ψ := fun q : ℝ × ℝ => φ (-q)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp contDiff_neg
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  have hsψ : tsupport ψ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} := by
    intro q hq hzero
    have hn := hs ((tsupport_comp_subset_preimage φ continuous_neg) hq)
    apply hn
    rw [hzero]
    simp only [Prod.neg_mk, neg_zero]
  have he := hpair ψ hψ hcψ hsψ
  rw [bellmanReflection.measurableEmbedding.integral_map,
    bellmanReflection.measurableEmbedding.integral_map]
  have htransport : (fun q : BellmanPuncturedPlane =>
      (bellmanReflection q).val.2 * fderiv ℝ φ (bellmanReflection q).val (1, 0)) =
      (fun q => q.val.2 * fderiv ℝ ψ q.val (1, 0)) := by
    funext q
    change (-q.val.2) * fderiv ℝ φ (-q.val) (1, 0) =
      q.val.2 * fderiv ℝ (fun z => φ (-z)) q.val (1, 0)
    rw [bellman_reflected_fderiv φ hφ]
    ring
  have hvv : (fun q : BellmanPuncturedPlane =>
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (bellmanReflection q).val (0, 1)) =
      (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (0, 1)) q.val (0, 1)) := by
    funext q
    exact (bellman_reflected_second_velocity φ hφ q.val).symm
  rwa [htransport, hvv]

/-- Reflection preserves the complete genuine homogeneous adjoint-pair condition. -/
theorem IsBellmanAdjointPair.reflect {R β : ℝ} {μ η : Measure BellmanPuncturedPlane}
    (hp : IsBellmanAdjointPair 1 R β μ η) :
    IsBellmanAdjointPair 1 R β (Measure.map bellmanReflection μ)
      (Measure.map bellmanReflection η) := by
  refine ⟨hp.1.reflect, hp.2.1.reflect, Or.inl ?_, ?_, ?_, hp.2.2.2.2.2.1.reflect,
    hp.2.2.2.2.2.2.1.reflect, hp.2.2.2.2.2.2.2.reflect⟩
  · intro he
    apply hp.left_ne_zero
    apply bellmanReflection.measurableEmbedding.map_injective
    simpa using he
  · have he := Measure.map_mono hp.2.2.2.1 bellmanReflection.measurable
    rwa [Measure.map_smul _ bellmanReflection.measurable.aemeasurable] at he
  · have he := Measure.map_mono hp.2.2.2.2.1 bellmanReflection.measurable
    rwa [Measure.map_smul _ bellmanReflection.measurable.aemeasurable] at he

/-- The actual reweighted log-coordinate measure remains finite on compact sets. -/
theorem bellmanLogAngularMeasure_finiteOnCompacts (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ) :
    IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) := by
  let : IsFiniteMeasureOnCompacts (bellmanAngularPullback μ) :=
    bellmanAngularPullback_finiteOnCompacts μ hμ
  have hw : Continuous (fun w : BellmanPositiveTime × ℝ => w.1.val ^ (β - 4)) := by
    apply Continuous.rpow_const
    · fun_prop
    · intro w
      exact Or.inl w.1.property.ne'
  let : IsFiniteMeasureOnCompacts
      ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β)) :=
    bellman_withDensity_finiteOnCompacts (bellmanAngularPullback μ) _ hw
  exact bellman_map_homeomorph_finiteOnCompacts bellmanLogAngularHomeomorph _

/-- Homogeneity alone produces a literal angular measure after passing to log radius. -/
theorem bellmanLogAngularMeasure_factorization (β : ℝ)
    (μ : Measure BellmanPuncturedPlane) (hμ : IsFiniteMeasureOnCompacts μ)
    (hd : HasBellmanDensityDegree β μ) :
    bellmanLogAngularMeasure β μ =
      (volume : Measure ℝ).prod (bellmanUnitSection (bellmanLogAngularMeasure β μ)) := by
  let : IsFiniteMeasureOnCompacts (bellmanLogAngularMeasure β μ) :=
    bellmanLogAngularMeasure_finiteOnCompacts β μ hμ
  exact bellman_translation_factorization _ hd.logAngularMeasure_invariant

end HypoellipticAleksandrov.KineticAleksandrov
