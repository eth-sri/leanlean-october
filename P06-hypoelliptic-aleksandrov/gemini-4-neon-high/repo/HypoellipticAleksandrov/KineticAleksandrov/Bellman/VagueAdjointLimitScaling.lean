module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.RadialMeasuresComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.MeasureDerivativePrimitive
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import Mathlib.Topology.Algebra.Module.Equiv
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationLogFactorization
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open MeasureTheory Set
/-- Positive subtype volume is nonzero, as witnessed by its real pushforward. -/
theorem bellmanPositiveTimeVolume_ne_zero : bellmanPositiveTimeVolume ≠ 0 := by
  intro hz
  have hm := map_bellmanPositiveTimeVolume_coe
  rw [hz, Measure.map_zero] at hm
  have he := congrArg (fun mu : Measure ℝ => mu (Icc 1 2)) hm
  have hi : Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc 1 2 :=
    inter_eq_left.mpr (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  norm_num [Measure.restrict_apply measurableSet_Icc, hi] at he

/-- The strictly positive radial density cannot annihilate positive radial volume. -/
theorem bellmanRadiusMeasure_ne_zero (alpha : ℝ) : bellmanRadiusMeasure alpha ≠ 0 := by
  intro hz
  have hae := (withDensity_eq_zero_iff
    (measurable_bellmanRadiusWeight alpha).aemeasurable).mp hz
  have hf : ∀ r : BellmanPositiveTime, bellmanRadiusWeight alpha r ≠ 0 := by
    intro r
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos r.property _))
  have hempty : (∅ : Set BellmanPositiveTime) ∈ ae bellmanPositiveTimeVolume := by
    filter_upwards [hae] with r hr
    exact (hf r hr).elim
  exact bellmanPositiveTimeVolume_ne_zero (by
    apply MeasureTheory.ae_eq_bot.mp
    exact Filter.empty_mem_iff_bot.mp hempty)

section
variable {lam Lam : ℝ} (alpha : ℝ) (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam))

/-- The radius marginal of the first projected measure is the original weighted radial volume. -/
theorem radialMu_radius_marginal [IsProbabilityMeasure pi] :
    Measure.map bellmanGaugeRadius (radialMu alpha pi) = bellmanRadiusMeasure alpha := by
  unfold radialMu
  rw [Measure.map_map continuous_bellmanGaugeRadius.measurable
    (continuous_sphereRadialPoint lam Lam).measurable]
  have he : bellmanGaugeRadius ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
      Prod.fst := by
    funext w
    exact Subtype.ext (sphereRadialPoint_gauge w)
  rw [he, Measure.map_fst_prod, measure_univ, one_smul]

/-- A probability on the sphere produces a genuinely nonzero first adjoint measure. -/
theorem radialMu_ne_zero [IsProbabilityMeasure pi] :
    radialMu alpha pi ≠ 0 := by
  intro hz
  have hm := radialMu_radius_marginal alpha pi
  rw [hz, Measure.map_zero] at hm
  exact bellmanRadiusMeasure_ne_zero alpha hm.symm

end

section
variable (alpha r : ℝ) (hr : 0 < r)

/-- Inverse radius scaling gives the exact inverse homogeneous weight. -/
theorem bellmanRadiusWeight_inverse_scale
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
theorem map_bellmanRadiusMeasure_radialScale :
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
end

end

section
open Set MeasureTheory
section
variable {lam Lam : ℝ} (alpha : ℝ)

/-- A compact punctured test pulls back to compact radial support uniformly over the sphere. -/
theorem bellman_radial_test_compactSupport
    (g : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport g) (hs : tsupport g ⊆ bellmanPuncturedSet)
    (weight : BellmanSphere × BellmanCoefficient lam Lam → ℝ) :
    HasCompactSupport (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) =>
      w.1.val ^ (1 - alpha) * (weight w.2 * g (sphereRadialPoint w).val)) := by
  obtain ⟨a, b, ha, _, hbounds⟩ := bellman_compact_test_gauge_bounds g hc hs
  have hK := (bellmanRadiusWindow_isCompact a b ha).prod
    (isCompact_univ : IsCompact (univ : Set (BellmanSphere × BellmanCoefficient lam Lam)))
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro w hw
    have hg : g (sphereRadialPoint w).val ≠ 0 := by
      intro hz
      exact hw (by simp only [hz, mul_zero])
    have hb := hbounds _ (subset_tsupport g hg)
    rw [sphereRadialPoint_gauge] at hb
    exact ⟨hb, trivial⟩
  · exact hK.isClosed

/-- Compact radial support proves integrability, including any continuous coefficient weight. -/
theorem bellman_radial_test_integrable
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (g : (ℝ × ℝ) → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ bellmanPuncturedSet)
    (weight : BellmanSphere × BellmanCoefficient lam Lam → ℝ) (hw : Continuous weight) :
    Integrable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) =>
      w.1.val ^ (1 - alpha) * (weight w.2 * g (sphereRadialPoint w).val))
      (bellmanPositiveTimeVolume.prod pi) := by
  have hr : Continuous (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => w.1.val ^ (1 - alpha)) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const
      (fun w => Or.inl w.1.property.ne')
  have hp : Continuous (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => (sphereRadialPoint w).val) :=
    continuous_subtype_val.comp (continuous_sphereRadialPoint lam Lam)
  have hcont := hr.mul ((hw.comp continuous_snd).mul (hg.comp hp))
  exact hcont.integrable_of_hasCompactSupport
    (bellman_radial_test_compactSupport alpha g hc hs weight)

/-- Integrating the first radial measure integrates the actual radial density before projection. -/
theorem integral_radialMu
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (f : BellmanPuncturedPlane → ℝ) (hf : Continuous f) :
    (∫ q, f q ∂radialMu alpha pi) =
      ∫ w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam),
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
  simp only [bellmanRadiusWeight,
    ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _), smul_eq_mul]

/-- Integrating the second radial measure also retains the literal coefficient weight. -/
theorem integral_radialEta
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi]
    (f : BellmanPuncturedPlane → ℝ) (hf : Continuous f) (hlam : 0 ≤ lam) :
    (∫ q, f q ∂radialEta alpha pi) =
      ∫ w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam),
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
  simp only [bellmanRadiusWeight, ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _),
    ENNReal.toReal_ofReal (hlam.trans w.2.2.property.1), smul_eq_mul]

end

/-- The transport and diffusion tests preserve compact support away from the origin. -/
theorem bellman_radial_stationary_test_properties (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) :
    (Continuous (fun q => q.2 * bellmanDx zeta q) ∧
      HasCompactSupport (fun q => q.2 * bellmanDx zeta q) ∧
      tsupport (fun q => q.2 * bellmanDx zeta q) ⊆ bellmanPuncturedSet) ∧
    (Continuous (bellmanDvv zeta) ∧ HasCompactSupport (bellmanDvv zeta) ∧
      tsupport (bellmanDvv zeta) ⊆ bellmanPuncturedSet) := by
  have hx := bellman_contDiff_direction hz (1, 0)
  have hv := bellman_contDiff_direction hz (0, 1)
  have hvv := bellman_contDiff_direction hv (0, 1)
  have hts : tsupport (fun q => q.2 * bellmanDx zeta q) ⊆ tsupport zeta :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (1, 0))
  have hrs : tsupport (bellmanDvv zeta) ⊆ tsupport zeta :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans (tsupport_fderiv_apply_subset ℝ (0, 1))
  exact ⟨⟨continuous_snd.mul hx.continuous,
    hc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hs⟩,
    ⟨hvv.continuous, hc.of_isClosed_subset (isClosed_tsupport _) hrs, hrs.trans hs⟩⟩

/-- Integrating the two dilated stationary tests gives exactly the operator of the lifted test. -/
theorem bellman_lift_operator_integral (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) (q : ℝ × ℝ)
    (hq : q ∈ bellmanPuncturedSet) (b : ℝ) :
    bellmanOperator b (lift alpha zeta) q =
      ∫ r : BellmanPositiveTime,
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
  have hiV' : Integrable (fun r : BellmanPositiveTime => r.val ^ (1 - alpha) *
      (b * bellmanDvv zeta (bellmanPlaneDilation r.val q))) bellmanPositiveTimeVolume :=
    hiV.congr (ae_of_all _ (fun r => by ring))
  rw [integral_add hiT hiV', bellmanOperator,
    bellman_lift_dx alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs q hq,
    bellman_lift_dvv alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs q hq]
  unfold lift
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    apply ae_of_all
    intro r
    dsimp only [bellmanPlaneDilation]
    have hp : r.val ^ (-1 - (alpha - 3)) = r.val ^ (1 - alpha) * r.val := by
      calc
        r.val ^ (-1 - (alpha - 3)) = r.val ^ ((1 - alpha) + 1) := by congr 1; ring
        _ = r.val ^ (1 - alpha) * r.val ^ (1 : ℝ) := Real.rpow_add r.property _ _
        _ = r.val ^ (1 - alpha) * r.val := by rw [Real.rpow_one]
    rw [hp]
    ring
  · apply integral_congr_ae
    exact ae_of_all _ (fun r => by rw [he]; ring)
end

section
variable (s : ℝ) (hs : 0 < s)

/-- Position rescaling as an actual continuous linear equivalence of the product plane. -/
def bellmanPositionEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (s * q.1, q.2)
  invFun q := (s⁻¹ * q.1, q.2)
  map_add' q z := by ext <;> simp [mul_add]
  map_smul' c q := by ext <;> simp [mul_left_comm]
  left_inv q := by ext <;> simp [hs.ne']
  right_inv q := by ext <;> simp [hs.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Position rescaling preserves the punctured plane. -/
theorem bellmanPositionEquiv_ne_zero (q : BellmanPuncturedPlane) :
    bellmanPositionEquiv s hs q.val ≠ (0, 0) := by
  intro h
  apply q.property
  have hx := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change s * q.val.1 = 0 at hx
  change q.val.2 = 0 at hv
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hs.ne') hv

/-- The position rescaling is a homeomorphism of the literal punctured carrier. -/
def bellmanPositionHomeomorph :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨bellmanPositionEquiv s hs q.val, bellmanPositionEquiv_ne_zero s hs q⟩
  invFun q := ⟨bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs) q.val,
    bellmanPositionEquiv_ne_zero s⁻¹ (inv_pos.mpr hs) q⟩
  left_inv q := by
    apply Subtype.ext
    change (s⁻¹ * (s * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  right_inv q := by
    apply Subtype.ext
    change (s * (s⁻¹ * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  continuous_toFun := by
    exact ((bellmanPositionEquiv s hs).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs)).continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Position rescaling commutes with every kinetic dilation. -/
theorem bellmanPositionHomeomorph_dilation
    (r : ℝ) (hr : 0 < r) (q : BellmanPuncturedPlane) :
    bellmanPositionHomeomorph s hs (bellmanDilation r hr q) =
      bellmanDilation r hr (bellmanPositionHomeomorph s hs q) := by
  apply Subtype.ext
  change (s * (r ^ 3 * q.val.1), r * q.val.2) =
    (r ^ 3 * (s * q.val.1), r * q.val.2)
  ext <;> ring

end

section
open MeasureTheory Set
/-- A homeomorphism preserves the literal Radon conditions used for Bellman pairs. -/
theorem IsBellmanRadon.map_homeomorph {μ : Measure BellmanPuncturedPlane}
    (hμ : IsBellmanRadon μ) (T : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane) :
    IsBellmanRadon (Measure.map T μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  refine ⟨?_, Measure.InnerRegular.map T⟩
  constructor
  intro K hK
  rw [Measure.map_apply T.measurable hK.measurableSet]
  have he : T ⁻¹' K = T.symm '' K := by
    ext q
    constructor
    · intro hq
      exact ⟨T q, hq, T.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      change T (T.symm z) ∈ K
      rw [T.apply_symm_apply]
      exact hz
  rw [he]
  exact (hK.image T.symm.continuous).measure_lt_top

/-- Finite scalar multiplication preserves the literal Radon conditions. -/
theorem IsBellmanRadon.smul {μ : Measure BellmanPuncturedPlane}
    (hμ : IsBellmanRadon μ) (c : ENNReal) (hc : c ≠ ⊤) : IsBellmanRadon (c • μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  exact ⟨IsFiniteMeasureOnCompacts.smul μ hc, inferInstance⟩

/-- Position rescaling preserves every density degree without changing its exponent. -/
theorem HasBellmanDensityDegree.map_position {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (s : ℝ) (hs : 0 < s) :
    HasBellmanDensityDegree β (Measure.map (bellmanPositionHomeomorph s hs) μ) := by
  intro r hr E hE
  let T := bellmanPositionHomeomorph s hs
  let D := bellmanDilationHomeomorph r hr
  have hcomm (q : BellmanPuncturedPlane) : T (D q) = D (T q) :=
    bellmanPositionHomeomorph_dilation s hs r hr q
  have hset : T ⁻¹' (D '' E) = D '' (T ⁻¹' E) := by
    ext q
    constructor
    · rintro ⟨z, hz, he⟩
      refine ⟨T.symm z, by simpa using hz, ?_⟩
      apply T.injective
      rw [hcomm, T.apply_symm_apply]
      exact he
    · rintro ⟨z, hz, rfl⟩
      exact ⟨T z, hz, (hcomm z).symm⟩
  change μ.map T (D '' E) = ENNReal.ofReal (r ^ (4 - β)) * μ.map T E
  rw [Measure.map_apply T.measurable (D.measurableEmbedding.measurableSet_image.mpr hE),
    hset, Measure.map_apply T.measurable hE]
  exact hμ r hr (T ⁻¹' E) (T.measurable hE)

/-- Scalar multiplication preserves every density degree. -/
theorem HasBellmanDensityDegree.smul {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) (c : ENNReal) :
    HasBellmanDensityDegree β (c • μ) := by
  intro r hr E hE
  simp only [Measure.smul_apply, smul_eq_mul, hμ r hr E hE]
  ring

section
variable (s : ℝ) (hs : 0 < s)

/-- The position derivative acquires exactly the position-rescaling factor. -/
theorem bellmanPositionEquiv_fderiv_position
    (φ : ℝ × ℝ → ℝ) (hφ : Differentiable ℝ φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (1, 0) =
      s * fderiv ℝ φ (bellmanPositionEquiv s hs q) (1, 0) := by
  let T := bellmanPositionEquiv s hs
  have h := ((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ T) q (1, 0) = _
  rw [h, ContinuousLinearMap.comp_apply]
  have he : T (1, 0) = s • (1, 0) := by
    change (s * 1, (0 : ℝ)) = (s * 1, s * 0)
    simp
  change fderiv ℝ φ (T q) (T (1, 0)) = _
  rw [he, map_smul, smul_eq_mul]

/-- Velocity differentiation is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity
    (φ : ℝ × ℝ → ℝ) (hφ : Differentiable ℝ φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (0, 1) =
      fderiv ℝ φ (bellmanPositionEquiv s hs q) (0, 1) := by
  let T := bellmanPositionEquiv s hs
  have h := ((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ T) q (0, 1) = _
  rw [h, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (T q) (s * 0, 1) = _
  simp only [mul_zero]
  rfl

/-- The second velocity derivative is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity_twice
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (bellmanPositionEquiv s hs w)) z (0, 1))
      q (0, 1) =
    fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (bellmanPositionEquiv s hs q) (0, 1) := by
  simp only [bellmanPositionEquiv_fderiv_velocity s hs φ (hφ.differentiable (by simp))]
  exact bellmanPositionEquiv_fderiv_velocity s hs _
    ((bellman_contDiff_direction hφ (0, 1)).differentiable (by simp)) q

end

/-- The adjoint identity is preserved by the literal normalization of both measures. -/
theorem IsBellmanStationaryAdjointPair.map_position {μ η : Measure BellmanPuncturedPlane}
    (hp : IsBellmanStationaryAdjointPair μ η) (s : ℝ) (hs : 0 < s) :
    IsBellmanStationaryAdjointPair (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  intro φ hφ hc haway
  let T := bellmanPositionEquiv s hs
  let H := bellmanPositionHomeomorph s hs
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q => φ (T q)) :=
    hφ.comp T.contDiff
  have hccomp := hc.comp_homeomorph T.toHomeomorph
  have hscomp : tsupport (fun q => φ (T q)) ⊆ {q | q ≠ (0, 0)} := by
    intro q hq hzero
    have h := tsupport_comp_subset_preimage φ T.continuous hq
    have hn := haway h
    apply hn
    rw [hzero]
    exact T.map_zero
  have h := hp (fun q => φ (T q)) hcomp hccomp hscomp
  dsimp only [T] at h
  simp only [bellmanPositionEquiv_fderiv_position s hs φ (hφ.differentiable (by simp)),
    bellmanPositionEquiv_fderiv_velocity_twice s hs φ hφ] at h
  have hfactor : (∫ q : BellmanPuncturedPlane,
      q.val.2 * (s * fderiv ℝ φ (T q.val) (1, 0)) ∂μ) =
      s * ∫ q : BellmanPuncturedPlane, q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext q
    ring
  rw [hfactor] at h
  rw [H.measurableEmbedding.integral_map,
    integral_smul_measure, H.measurableEmbedding.integral_map,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
  change (∫ q : BellmanPuncturedPlane, q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ) +
    s⁻¹ * (∫ q : BellmanPuncturedPlane,
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (T q.val) (0, 1) ∂η) = 0
  have hm := congrArg (fun a : ℝ => s⁻¹ * a) h
  simpa only [mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, mul_zero] using hm

/-- Division by a positive position scale gives the literal finite measure multiplier. -/
theorem bellman_ofReal_div (a s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal (a / s) = ENNReal.ofReal s⁻¹ * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  ring

/-- Literal position rescaling transports unnormalized adjoint pairs with both bounds divided. -/
theorem IsBellmanAdjointPair.rescale_position {lam Lam β : ℝ}
    {μ η : Measure BellmanPuncturedPlane} (hp : IsBellmanAdjointPair lam Lam β μ η)
    (s : ℝ) (hs : 0 < s) :
    IsBellmanAdjointPair (lam / s) (Lam / s) β
      (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  let H := bellmanPositionHomeomorph s hs
  rcases hp with ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩
  have hμne : μ ≠ 0 :=
    IsBellmanAdjointPair.left_ne_zero ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩
  refine ⟨hμ.map_homeomorph H,
    (hη.map_homeomorph H).smul _ ENNReal.ofReal_ne_top,
    Or.inl ((Measure.map_ne_zero_iff H.measurable.aemeasurable).mpr hμne), ?_, ?_,
    hstat.map_position s hs, hdμ.map_position s hs, (hdη.map_position s hs).smul _⟩
  · rw [bellman_ofReal_div lam s hs, ← smul_smul]
    apply smul_le_smul_left
    have h := Measure.map_mono hlo H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h
  · rw [bellman_ofReal_div Lam s hs, ← smul_smul]
    apply smul_le_smul_left
    have h := Measure.map_mono hhi H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h

/-- The full admissible-degree set depends only on the ellipticity ratio. -/
theorem bellman_degrees_normalize (lam Lam : ℝ) (hlam : 0 < lam)
    (_hLam : lam ≤ Lam) :
    bellmanDegrees lam Lam = bellmanAdmissibleDegrees (Lam / lam) := by
  ext β
  rw [mem_bellmanAdmissibleDegrees_iff]
  constructor
  · rintro ⟨μ, η, hp⟩
    refine ⟨Measure.map (bellmanPositionHomeomorph lam hlam) μ,
      ENNReal.ofReal lam⁻¹ • Measure.map (bellmanPositionHomeomorph lam hlam) η, ?_⟩
    simpa only [div_self hlam.ne'] using hp.rescale_position lam hlam
  · rintro ⟨μ, η, hp⟩
    refine ⟨Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) μ,
      ENNReal.ofReal (lam⁻¹)⁻¹ •
        Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) η, ?_⟩
    have hlow : (1 : ℝ) / lam⁻¹ = lam := by simp
    have hhigh : (Lam / lam) / lam⁻¹ = Lam := by
      simp [div_inv_eq_mul, hlam.ne']
    simpa only [hlow, hhigh] using hp.rescale_position lam⁻¹ (inv_pos.mpr hlam)
end

section
open Set Filter Topology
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
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, bellmanOperator, bellmanDx]
  ring

/-- The Bellman operator has degree alpha minus two on a C² homogeneous function. -/
theorem bellman_homogeneous_operator_scaling {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}
    (h : IsBellmanHomogeneous alpha phi) (r : ℝ) (hr : 0 < r)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) (b : ℝ) :
    bellmanOperator b phi (bellmanPlaneDilation r q) =
      r ^ (alpha - 2) * bellmanOperator b phi q := by
  have he : (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      fun z => r ^ alpha * phi z := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    exact h.2 r hr z hz
  have hj : r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r q) =
      r ^ alpha * bellmanOperator b phi q := by
    rw [← bellmanOperator_comp_dilation r hr phi h.1 q hq b,
      bellman_operator_germ_eq he b, bellman_operator_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanOperator b phi q := hj
    _ = r ^ 2 * (r ^ (alpha - 2) * bellmanOperator b phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring
end

section
open Set
section
variable (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet)

/-- Normalizing a punctured point by its literal gauge puts it on the source sphere. -/
def bellmanSpherePoint : BellmanSphere :=
  ⟨bellmanPlaneDilation (bellmanGauge q)⁻¹ q, by
    rw [bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq)),
      inv_mul_cancel₀ (bellmanGauge_pos q hq).ne']⟩

/-- Dilating the normalized sphere point by its gauge recovers the original point. -/
theorem bellmanSpherePoint_reconstruct :
    bellmanPlaneDilation (bellmanGauge q) (bellmanSpherePoint q hq).val = q := by
  rw [bellmanSpherePoint, bellmanPlaneDilation_comp,
    mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
  simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.mk.eta]

end

/-- Positivity on the compact sphere and diffusion interval gives the global homogeneous bound. -/
theorem positive_bellman_image_lower_bound (lam Lam : ℝ) (_hlam : 0 < lam)
    (hLam : lam ≤ Lam) (alpha : ℝ) (phi : (ℝ × ℝ) → ℝ)
    (hhom : IsBellmanHomogeneous alpha phi)
    (hpos : ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
      0 < bellmanOperator b.val phi z.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
      c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q := by
  let : Nonempty (BellmanCoefficient lam Lam) := bellmanCoefficient_nonempty lam Lam hLam
  have hc := hhom.image_continuous (lam := lam) (Lam := Lam)
  obtain ⟨w0, _, hmin⟩ := (isCompact_univ : IsCompact
    (univ : Set (BellmanSphere × BellmanCoefficient lam Lam))).exists_isMinOn
      univ_nonempty hc.continuousOn
  refine ⟨bellmanOperator w0.2.val phi w0.1.val, hpos w0.1 w0.2, ?_⟩
  intro q hq b hb
  let z := bellmanSpherePoint q hq
  have hminq := hmin (show (z, (⟨b, hb⟩ : BellmanCoefficient lam Lam)) ∈ univ from trivial)
  have hs := bellman_homogeneous_operator_scaling hhom (bellmanGauge q)
    (bellmanGauge_pos q hq) z.val z.ne_zero b
  rw [bellmanSpherePoint_reconstruct q hq] at hs
  rw [hs, mul_comm]
  exact mul_le_mul_of_nonneg_left hminq (Real.rpow_nonneg (bellmanGauge_nonneg q) _)
end

section
open MeasureTheory
/-- Multiplying both measures preserves the literal weak equation. -/
theorem IsBellmanStationaryAdjointPair.smul {mu eta : Measure BellmanPuncturedPlane}
    (h : IsBellmanStationaryAdjointPair mu eta) (c : ENNReal) :
    IsBellmanStationaryAdjointPair (c • mu) (c • eta) := by
  intro phi hphi hc hs
  rw [integral_smul_measure, integral_smul_measure, ← smul_add, h phi hphi hc hs, smul_zero]

/-- Positive finite common scaling preserves every source condition of an admissible pair. -/
theorem IsBellmanAdjointPair.smul {lam Lam beta : ℝ}
    {mu eta : Measure BellmanPuncturedPlane} (h : IsBellmanAdjointPair lam Lam beta mu eta)
    (c : ℝ) (hc : 0 < c) :
    IsBellmanAdjointPair lam Lam beta (ENNReal.ofReal c • mu) (ENNReal.ofReal c • eta) := by
  rcases h with ⟨hm, he, hn, hlo, hhi, hstat, hdm, hde⟩
  refine ⟨hm.smul _ ENNReal.ofReal_ne_top, he.smul _ ENNReal.ofReal_ne_top, ?_, ?_, ?_,
    hstat.smul _, hdm.smul _, hde.smul _⟩
  · have hcn : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
    rcases hn with hn | hn
    · exact Or.inl (fun hz => hn ((Measure.ennreal_smul_eq_zero.mp hz).resolve_left hcn))
    · exact Or.inr (fun hz => hn ((Measure.ennreal_smul_eq_zero.mp hz).resolve_left hcn))
  · simpa only [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hlo
  · simpa only [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hhi
end

end HypoellipticAleksandrov.KineticAleksandrov
