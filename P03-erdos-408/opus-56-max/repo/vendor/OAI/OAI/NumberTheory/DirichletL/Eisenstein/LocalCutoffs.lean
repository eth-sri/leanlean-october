module

public import OAI.NumberTheory.DirichletL.GaussSum.BranchScaling

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Finset Complex ShortDraftLatticeCount Set

open scoped Topology SchwartzMap ContDiff

namespace CubicEisenstein

section

open scoped LineDeriv

structure PositiveChartCutoff where
  func : EuclideanSpatial → ℝ
  smooth : ContDiff ℝ ∞ func
  compact : HasCompactSupport func
  positive : tsupport func ⊆ {p | 0 < p 2}

lemma kernelChartCutoff_exists (p : EuclideanSpatial) (hp : 0<p 2) :
    ∃χ : PositiveChartCutoff, χ.func p=1 ∧ Set.range χ.func ⊆ Set.Icc 0 1 ∧
      Set.InjOn (integralOrbitProjection globalKubotaKernel ∘ euclideanToHyperbolic)
        (tsupport χ.func) := by
  obtain ⟨U,hU,hw,hUinj⟩ :=
    kernelQuotient_localHomeomorph.isLocallyInjective (euclideanToHyperbolic p)
  have hn : {q : EuclideanSpatial | 0<q 2} ∩ euclideanToHyperbolic ⁻¹' U ∈ 𝓝 p :=
    inter_mem ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hp)
      ((euclideanToHyperbolic_contMDiffAt p hp).continuousAt (hU.mem_nhds hw))
  obtain ⟨χ,hχ,hcomp,hsmooth,hrange,hvalue⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hn
  refine ⟨⟨χ,hsmooth,hcomp,fun q hq => (hχ hq).1⟩,hvalue,hrange,?_⟩
  intro q hq r hr heq
  simpa only [hyperbolicEuclideanCoordinates_toHyperbolic _ (hχ hq).1,
    hyperbolicEuclideanCoordinates_toHyperbolic _ (hχ hr).1] using congrArg hyperbolicEuclideanCoordinates (hUinj (hχ hq).2 (hχ hr).2 heq)

section
variable (χ : PositiveChartCutoff) (f : kernelSmoothTests)

def kernelLocalizedField
    (p)  := χ.func p • kernelTestField f p

lemma kernelLocalizedField_compact :
    HasCompactSupport (kernelLocalizedField χ f) := χ.compact.smul_right

lemma kernelLocalizedField_tsupport :
    tsupport (kernelLocalizedField χ f) ⊆ tsupport χ.func := tsupport_smul_subset_left _ _

lemma kernelLocalizedField_smooth :
    ContDiff ℝ ∞ (kernelLocalizedField χ f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p 2
  · exact χ.smooth.contDiffAt.smul (kernelTestField_contDiffAt f p hp)
  · have hn : p ∉ tsupport χ.func := fun h => hp (χ.positive h)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hn
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [hz] with q hq
    simp only [kernelLocalizedField,hq,Pi.zero_apply,zero_smul]

def kernelLocalizedSchwartz  :=
  (kernelLocalizedField_compact χ f).toSchwartzMap (kernelLocalizedField_smooth χ f)

def kernelLocalizedH1 : EuclideanH1 := by
  let g := kernelLocalizedSchwartz χ f
  let v := WithLp.toLp 2 (fun j => (∂_{euclideanCoordinateVector j} g).toLp 2 volume)
  refine ⟨WithLp.toLp 2 (g.toLp 2 volume,v),?_⟩
  change (g.toLp 2 volume,v)∈euclideanWeakGradientGraph
  exact schwartz_mem_euclideanWeakGradientGraph g

lemma kernelLocalizedH1_embedding :
    euclideanH1Embedding (kernelLocalizedH1 χ f)=
      (kernelLocalizedSchwartz χ f).toLp 2 volume := rfl

lemma kernelLocalizedH1_gradient (j) :
    euclideanH1Gradient (kernelLocalizedH1 χ f) j=
      (∂_{euclideanCoordinateVector j} (kernelLocalizedSchwartz χ f)).toLp 2 volume := rfl

lemma kernelLocalizedField_fderiv
    (p) (hp : 0 < p 2) (u) :
    fderiv ℝ (kernelLocalizedField χ f) p u=
      χ.func p • fderiv ℝ (kernelTestField f) p u+
        fderiv ℝ χ.func p u • kernelTestField f p := by
  change fderiv ℝ (χ.func • kernelTestField f) p u=_
  rw [fderiv_smul (χ.smooth.differentiable (by simp)).differentiableAt
    ((kernelTestField_contDiffAt f p hp).differentiableAt (by simp))]
  rfl

end

lemma complex_norm_add_sq_le (z w : ℂ) :
    ‖z+w‖^2 ≤ 2*‖z‖^2+2*‖w‖^2 := by
  nlinarith [sq_nonneg (‖z‖-‖w‖), norm_add_le z w, norm_nonneg (z+w)]

end

def kernelEuclideanProjection : EuclideanSpatial → KernelQuotient :=
  integralOrbitProjection globalKubotaKernel ∘ euclideanToHyperbolic

section
variable (S : Set EuclideanSpatial)

lemma euclideanToHyperbolic_measurePreserving_on
    (hS : MeasurableSet S) (_hpos : S⊆euclideanUpperHalf) :
    MeasurePreserving euclideanToHyperbolic (hyperbolicEuclideanVolume.restrict S)
      (hyperbolicVolume.restrict (hyperbolicEuclideanCoordinates ⁻¹' S)) := by
  refine ⟨euclideanToHyperbolic_measurable,?_⟩
  rw [hyperbolicVolume,Measure.restrict_map euclideanToHyperbolic_measurable (hyperbolicEuclideanCoordinates_continuous.measurable hS),
    Measure.restrict_congr_set (show euclideanToHyperbolic ⁻¹' hyperbolicEuclideanCoordinates ⁻¹' S =ᵐ[hyperbolicEuclideanVolume]S by
        filter_upwards [hyperbolicEuclideanVolume_ae_positive] with p hp
        simp only [Set.mem_preimage,hyperbolicEuclideanCoordinates_toHyperbolic p hp])]

lemma euclideanToHyperbolic_image_positive
    (hpos : S⊆euclideanUpperHalf) :
    euclideanToHyperbolic '' S=hyperbolicEuclideanCoordinates ⁻¹' S := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa only [Set.mem_preimage,hyperbolicEuclideanCoordinates_toHyperbolic p (hpos hp)] using hp
  · intro hw
    exact ⟨hyperbolicEuclideanCoordinates w,hw,euclideanToHyperbolic_coordinates w⟩

section
variable (hS : MeasurableSet S) (hpos : S⊆euclideanUpperHalf) (hinj : Set.InjOn kernelEuclideanProjection S)
include hS hpos hinj

lemma kernelEuclideanProjection_measurePreserving_on :
    MeasurePreserving kernelEuclideanProjection (hyperbolicEuclideanVolume.restrict S)
      ((integralQuotientVolume globalKubotaKernel).restrict (kernelEuclideanProjection '' S)) := by
  have hcomp := (kernelProjection_measurePreserving_on _ (hyperbolicEuclideanCoordinates_continuous.measurable hS) (by
      intro u hu v hv heq
      have hh' := congrArg euclideanToHyperbolic (hinj hu hv (by simpa only [kernelEuclideanProjection,Function.comp_apply,
            euclideanToHyperbolic_coordinates] using heq))
      simpa only [euclideanToHyperbolic_coordinates] using hh')).comp
    (euclideanToHyperbolic_measurePreserving_on S hS hpos)
  rwa [show integralOrbitProjection globalKubotaKernel '' hyperbolicEuclideanCoordinates ⁻¹' S =kernelEuclideanProjection '' S by
      rw [←euclideanToHyperbolic_image_positive S hpos,Set.image_image]
      rfl] at hcomp

section
variable (g : KernelQuotient → ℝ)

lemma kernelEuclideanProjection_integral
    (hg : AEStronglyMeasurable g (integralQuotientVolume globalKubotaKernel)) :
    ∫p in S,g (kernelEuclideanProjection p)∂hyperbolicEuclideanVolume =
      ∫q in kernelEuclideanProjection '' S,g q∂integralQuotientVolume globalKubotaKernel := by
  have hm := kernelEuclideanProjection_measurePreserving_on S hS hpos hinj
  have hh := hg.mono_measure (Measure.restrict_le_self (s := kernelEuclideanProjection '' S))
  rw [←hm.map_eq] at hh ⊢
  exact (integral_map hm.measurable.aemeasurable hh).symm

lemma kernelEuclideanProjection_integral_le
    (hg : Integrable g (integralQuotientVolume globalKubotaKernel)) (hgn : ∀q,0≤g q) :
    ∫p in S,g (kernelEuclideanProjection p)∂hyperbolicEuclideanVolume ≤
      ∫q,g q∂integralQuotientVolume globalKubotaKernel := by
  rw [kernelEuclideanProjection_integral S hS hpos hinj g hg.aestronglyMeasurable]
  exact setIntegral_le_integral hg (Eventually.of_forall hgn)

end

end

end

lemma kernelSmoothTestsToL2_norm_sq (f) :
    ‖kernelSmoothTestsToL2 f‖^2=
      ∫q,‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel := by
  calc
    _=_ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = _ := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(kernelSmoothTests_memLp f).coeFn_toLp] with q hq
      change inner ℝ (((kernelSmoothTests_memLp f).toLp f.1) q)
        (((kernelSmoothTests_memLp f).toLp f.1) q)=_
      rw [hq,real_inner_self_eq_norm_sq]

variable (S : Set EuclideanSpatial) (hS : MeasurableSet S) (hpos : S⊆euclideanUpperHalf)
include hS hpos

lemma euclideanVolume_le_heightCube_hyperbolic (b : ℝ) (hb : 0≤b)
    (hheight : ∀p∈S,p 2≤b) :
    volume.restrict S≤ENNReal.ofReal (b^3) • hyperbolicEuclideanVolume.restrict S := by
  have hw : hyperbolicEuclideanVolume.restrict S=(volume.restrict S).withDensity hyperbolicDensity := by
    rw [hyperbolicEuclideanVolume,MeasureTheory.restrict_withDensity hS,
      Measure.restrict_restrict hS,Set.inter_eq_left.mpr hpos]
  rw [hw]
  simpa only [MeasureTheory.withDensity_one,MeasureTheory.withDensity_smul _ hyperbolicDensity_measurable] using
    MeasureTheory.withDensity_mono (show 1≤ᵐ[volume.restrict S] ENNReal.ofReal (b^3) • hyperbolicDensity by
        filter_upwards [ae_restrict_mem hS] with p hp
        have ht : 0<p 2 := hpos hp
        have hreal : 1≤b^3*(p 2 ^3)⁻¹ := by
          calc
            1=_ := (mul_inv_cancel₀ (pow_ne_zero _ ht.ne')).symm
            _ ≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (hheight p hp) 3) (by positivity)
        change 1≤ENNReal.ofReal (b^3)*ENNReal.ofReal ((p 2 ^3)⁻¹)
        rw [←ENNReal.ofReal_mul (pow_nonneg hb 3)]
        simpa  using ENNReal.ofReal_le_ofReal hreal)

lemma kernelEuclideanProjection_volume_integral_le
    (hinj : Set.InjOn kernelEuclideanProjection S) (b : ℝ) (hb : 0≤b)
    (hheight : ∀p∈S,p 2≤b) (g : KernelQuotient→ℝ)
    (hg : Integrable g (integralQuotientVolume globalKubotaKernel)) (hgn : ∀q,0≤g q) :
    ∫p in S,g (kernelEuclideanProjection p) ≤
      b^3*∫q,g q∂integralQuotientVolume globalKubotaKernel := by
  have hh := integral_mono_measure
    (euclideanVolume_le_heightCube_hyperbolic S hS hpos b hb hheight)
    (Eventually.of_forall (fun p => hgn _))
    (((kernelEuclideanProjection_measurePreserving_on S hS hpos hinj).integrable_comp_of_integrable hg.integrableOn).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hb 3)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (kernelEuclideanProjection_integral_le S hS hpos hinj g hg hgn) (pow_nonneg hb 3))
