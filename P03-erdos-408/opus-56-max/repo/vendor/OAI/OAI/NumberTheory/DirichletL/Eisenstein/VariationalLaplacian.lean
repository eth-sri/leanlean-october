module

public import OAI.NumberTheory.DirichletL.CubicSieve.PaddedPassage

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal RingOfIntegers Set

open scoped ContDiff

section
variable (χ : PositiveChartCutoff)

def kernelLiftedCutoff (w)  :=
  χ.func (hyperbolicEuclideanCoordinates w)

lemma kernelLiftedCutoff_continuous : Continuous (kernelLiftedCutoff χ) :=
  χ.smooth.continuous.comp hyperbolicEuclideanCoordinates_continuous

lemma kernelLiftedCutoff_compact : HasCompactSupport (kernelLiftedCutoff χ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (χ.compact.image_of_continuousOn (fun p hp =>
      (euclideanToHyperbolic_contMDiffAt p (χ.positive hp)).continuousAt.continuousWithinAt))
  intro w hw
  refine ⟨hyperbolicEuclideanCoordinates w,?_,euclideanToHyperbolic_coordinates w⟩
  exact subset_tsupport χ.func hw

lemma kernelLiftedCutoff_bounded :
    ∃C,∀w,‖kernelLiftedCutoff χ w‖≤C := by
  obtain ⟨w,hw⟩ := (kernelLiftedCutoff_continuous χ).norm.exists_forall_ge_of_hasCompactSupport
    (kernelLiftedCutoff_compact χ).norm
  exact ⟨_,hw⟩

section
variable (g : KernelGradientL2)

lemma kernelCutoffGradient_memLp :
    MemLp (fun w => kernelLiftedCutoff χ w • g w) 2 KernelFundamentalVolume := by
  obtain ⟨C,hC⟩ := kernelLiftedCutoff_bounded χ
  refine (Lp.memLp g).of_le_mul (c := C) ((kernelLiftedCutoff_continuous χ).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)) (Eventually.of_forall (fun w => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg (g w))

def kernelCutoffGradient : KernelGradientL2 :=
  (kernelCutoffGradient_memLp χ g).toLp (fun w => kernelLiftedCutoff χ w • g w)

lemma kernelCutoffGradient_coe :
    kernelCutoffGradient χ g =ᵐ[KernelFundamentalVolume]
      fun w => kernelLiftedCutoff χ w • g w := (kernelCutoffGradient_memLp χ g).coeFn_toLp

end

def kernelCutoffGradientLinear : KernelGradientL2 →ₗ[ℂ] KernelGradientL2 where
  toFun := kernelCutoffGradient χ
  map_add' g h := by
    apply Lp.ext
    filter_upwards [kernelCutoffGradient_coe χ (g+h),kernelCutoffGradient_coe χ g,
      kernelCutoffGradient_coe χ h,Lp.coeFn_add g h,
      Lp.coeFn_add (kernelCutoffGradient χ g) (kernelCutoffGradient χ h)] with w hgh hg hh ha ha'
    simp only [hgh,ha',ha,Pi.add_apply,hg,hh,smul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [kernelCutoffGradient_coe χ (c•g),kernelCutoffGradient_coe χ g,
      Lp.coeFn_smul c g,Lp.coeFn_smul c (kernelCutoffGradient χ g)] with w hcg hg ha ha'
    simp only [RingHom.id_apply,hcg,ha',ha,Pi.smul_apply,hg]
    exact smul_comm _ _ _

def kernelCutoffGradientCLM : KernelGradientL2 →L[ℂ] KernelGradientL2 :=
  (kernelCutoffGradientLinear χ).mkContinuousOfExistsBound (by
      obtain ⟨C,hC⟩ := kernelLiftedCutoff_bounded χ
      refine ⟨C,fun g => ?_⟩
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [kernelCutoffGradient_coe χ g] with w hw
      change ‖kernelCutoffGradient χ g w‖≤_
      rw [hw,norm_smul]
      exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _))

lemma kernelCutoffGradient_norm_sq (g) :
    ‖kernelCutoffGradientCLM χ g‖^2=
      ∫w, kernelLiftedCutoff χ w ^2*‖g w‖^2∂KernelFundamentalVolume := by
  calc
    _=_ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫w,inner ℝ (kernelCutoffGradient χ g w) (kernelCutoffGradient χ g w)∂KernelFundamentalVolume := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [kernelCutoffGradient_coe χ g] with w hw
      rw [hw,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

lemma kernelCutoffGradient_core_norm_sq (f) :
    ‖kernelCutoffGradientCLM χ (kernelGradientToL2 f)‖^2=
      ∫w, kernelLiftedCutoff χ w ^2*kernelTestEnergyDensity f w∂KernelFundamentalVolume := by
  rw [kernelCutoffGradient_norm_sq]
  apply integral_congr_ae
  filter_upwards [kernelGradientToL2_coe f] with w hw
  rw [hw,kernelGradientAt_norm_sq]

end

section

open scoped ENNReal

lemma kernelLocalizedDensity_nonneg (χ) (f)
    (p) : 0≤kernelLocalizedDensity χ f p := by
  unfold kernelLocalizedDensity
  positivity

lemma hyperbolicVolume_le_densityBound (S) (hS : MeasurableSet S)
    (hpos : S⊆euclideanUpperHalf) (H : ℝ)
    (hH : ∀p∈S,(p 2 ^3)⁻¹≤H) :
    hyperbolicEuclideanVolume.restrict S≤ENNReal.ofReal H • volume.restrict S := by
  rw [hyperbolicEuclideanVolume,MeasureTheory.restrict_withDensity hS,
    Measure.restrict_restrict hS,Set.inter_eq_left.mpr hpos]
  simpa  using MeasureTheory.withDensity_mono (show hyperbolicDensity≤ᵐ[volume.restrict S] fun _ => ENNReal.ofReal H by
      filter_upwards [ae_restrict_mem hS] with p hp
      exact ENNReal.ofReal_le_ofReal (hH p hp))

instance hyperbolicVolume_finiteOnCompacts : IsFiniteMeasureOnCompacts hyperbolicVolume where
  lt_top_of_isCompact K hK := by
    let S := hyperbolicEuclideanCoordinates '' K
    have hSK : IsCompact S := hK.image hyperbolicEuclideanCoordinates_continuous
    have hS : MeasurableSet S := hSK.measurableSet
    have hpos : S⊆euclideanUpperHalf := by
      rintro p ⟨w,hw,rfl⟩
      exact hyperbolicHeight_pos w
    have hrho : ContinuousOn (fun p : EuclideanSpatial => ((p 2)^3)⁻¹) S :=
      (by fun_prop : Continuous (fun p : EuclideanSpatial => (p 2)^3)).continuousOn.inv₀
        (fun p hp => pow_ne_zero _ (ne_of_gt (hpos hp)))
    obtain ⟨H,hH⟩ := hSK.bddAbove_image hrho
    have hb := hyperbolicVolume_le_densityBound S hS hpos H (fun p hp => hH ⟨p,hp,rfl⟩)
    have hm : hyperbolicEuclideanVolume S< (∞ : ℝ≥0∞) := by
      have hbu := Measure.le_iff.mp hb Set.univ MeasurableSet.univ
      simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Measure.smul_apply,
        smul_eq_mul] at hbu
      exact hbu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSK.measure_lt_top)
    have heq : euclideanToHyperbolic ⁻¹' K=ᵐ[hyperbolicEuclideanVolume]S := by
      filter_upwards [hyperbolicEuclideanVolume_ae_positive] with p hp
      apply propext
      constructor
      · intro h
        exact ⟨euclideanToHyperbolic p,h,hyperbolicEuclideanCoordinates_toHyperbolic p hp⟩
      · rintro ⟨w,hw,rfl⟩
        simpa only [Set.mem_preimage,euclideanToHyperbolic_coordinates] using hw
    rw [hyperbolicVolume,Measure.map_apply euclideanToHyperbolic_measurable hK.measurableSet,
      measure_congr heq]
    exact hm

section
variable (χ : PositiveChartCutoff)

section
variable (f : kernelSmoothTests)

lemma kernelLiftedCutoffEnergy_integrable :
    Integrable (fun w => kernelLiftedCutoff χ w ^2*kernelTestEnergyDensity f w) hyperbolicVolume :=
  by
      have hs : HasCompactSupport (fun w => (OAI.CubicEisenstein.kernelLiftedCutoff χ) w ^2) :=
        (kernelLiftedCutoff_compact χ).comp_left (g := fun x : ℝ => x^2) (by simp)
      exact (((kernelLiftedCutoff_continuous χ).pow 2).mul (kernelTestEnergyDensity_continuous f)).integrable_of_hasCompactSupport hs.mul_right

lemma kernelLiftedCutoffEnergy_integral :
    ∫w, kernelLiftedCutoff χ w ^2*kernelTestEnergyDensity f w∂hyperbolicVolume =
      ∫p, χ.func p ^2*kernelTestEnergyDensity f (euclideanToHyperbolic p)∂hyperbolicEuclideanVolume := by
  rw [hyperbolicVolume,integral_map euclideanToHyperbolic_measurable.aemeasurable
    (kernelLiftedCutoffEnergy_integrable χ f).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hyperbolicEuclideanVolume_ae_positive] with p hp
  simp only [kernelLiftedCutoff,hyperbolicEuclideanCoordinates_toHyperbolic p hp]

end

lemma kernelEnergyCutoffGradient_eq_zero
    (hinj : Set.InjOn kernelEuclideanProjection (tsupport χ.func)) (u)
    (hu : kernelEnergyMass u=0) : kernelCutoffGradientCLM χ (kernelEnergyGradient u)=0 := by
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀f : kernelSmoothTests, ‖kernelCutoffGradientCLM χ (kernelGradientToL2 f)‖^2≤ C*(‖kernelLocalizedH1 χ f‖^2+‖kernelSmoothTestsToL2 f‖^2) by
      obtain ⟨d,hd⟩ := χ.compact.bddAbove_image (show Continuous (fun p : EuclideanSpatial => ∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2) by
          apply continuous_finsetSum
          intro j hj
          exact ((χ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).continuousOn
      obtain ⟨r,hr⟩ := χ.compact.bddAbove_image ((by fun_prop : Continuous (fun p : EuclideanSpatial => p 2 ^3)).continuousOn.inv₀
            (fun p hp => pow_ne_zero _ (ne_of_gt (χ.positive hp))))
      obtain ⟨b,hb⟩ := χ.compact.bddAbove_image (f := fun p => p 2) (by fun_prop)
      let D := max 0 d
      let H := max 0 r
      let B := max 0 b
      have hD : 0≤D := le_max_left _ _
      have hH : 0≤H := le_max_left _ _
      have hheight : ∀p∈tsupport χ.func,p 2≤B := fun p hp =>
        (hb ⟨p,hp,rfl⟩).trans (le_max_right _ _)
      have hderiv : ∀p∈tsupport χ.func,
          ∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤D := fun p hp =>
        (hd ⟨p,hp,rfl⟩).trans (le_max_right _ _)
      have hdensity : ∀p∈tsupport χ.func,(p 2 ^3)⁻¹≤H := fun p hp =>
        (hr ⟨p,hp,rfl⟩).trans (le_max_right _ _)
      refine ⟨2*B^2*(H+D),by positivity,fun f => ?_⟩
      refine (show ‖kernelCutoffGradientCLM χ (kernelGradientToL2 f)‖^2≤ 2*B^2*(H*‖kernelLocalizedH1 χ f‖^2+D*‖kernelSmoothTestsToL2 f‖^2) by
          let S := tsupport χ.func
          have hS : MeasurableSet S := χ.compact.measurableSet
          have hpos := χ.positive
          have hmeasure := hyperbolicVolume_le_densityBound S hS hpos H hdensity
          have hloc := (((kernelLocalizedDensity_integrable χ f).integrableOn).smul_measure
              (c := ENNReal.ofReal H) ENNReal.ofReal_ne_top).mono_measure hmeasure
          have hmass : IntegrableOn (fun p => ‖kernelTestField f p‖^2) S hyperbolicEuclideanVolume := (kernelEuclideanProjection_measurePreserving_on S hS hpos hinj).integrable_comp_of_integrable
              ((kernelSmoothTests_memLp f).norm.integrable_sq.integrableOn)
          have hlocBound : ∫p in S,kernelLocalizedDensity χ f p∂hyperbolicEuclideanVolume ≤
              H*‖kernelLocalizedH1 χ f‖^2 := by
            have hh := integral_mono_measure hmeasure
              (Eventually.of_forall (kernelLocalizedDensity_nonneg χ f))
              (((kernelLocalizedDensity_integrable χ f).integrableOn).smul_measure
                (c := ENNReal.ofReal H) ENNReal.ofReal_ne_top)
            rw [integral_smul_measure,ENNReal.toReal_ofReal hH] at hh
            rw [kernelLocalizedH1_norm_sq]
            exact hh.trans (mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (kernelLocalizedDensity_integrable χ f)
                (Eventually.of_forall (kernelLocalizedDensity_nonneg χ f))) hH)
          rw [kernelCutoffGradient_core_norm_sq]
          calc
            _ ≤ ∫w, kernelLiftedCutoff χ w ^2*kernelTestEnergyDensity f w∂hyperbolicVolume :=
              setIntegral_le_integral (kernelLiftedCutoffEnergy_integrable χ f)
                (Eventually.of_forall (fun w => mul_nonneg (sq_nonneg _) (kernelTestEnergyDensity_nonneg f w)))
            _ = ∫p in S, χ.func p ^2*kernelTestEnergyDensity f (euclideanToHyperbolic p)∂hyperbolicEuclideanVolume := by
              rw [kernelLiftedCutoffEnergy_integral]
              apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
              intro p hp
              have hz := (notMem_tsupport_iff_eventuallyEq.mp hp).self_of_nhds
              simp only [hz,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_mul]
            _ ≤ ∫p in S, 2*B^2*kernelLocalizedDensity χ f p+2*B^2*D*‖kernelTestField f p‖^2
                ∂hyperbolicEuclideanVolume := by
              apply setIntegral_mono_on (by
                  exact (((kernelLiftedCutoffEnergy_integrable χ f).comp_measurable euclideanToHyperbolic_measurable).congr (show (fun p => kernelLiftedCutoff χ (euclideanToHyperbolic p) ^2* kernelTestEnergyDensity f (euclideanToHyperbolic p))=ᵐ[hyperbolicEuclideanVolume] fun p => χ.func p ^2*kernelTestEnergyDensity f (euclideanToHyperbolic p) by
                      filter_upwards [hyperbolicEuclideanVolume_ae_positive] with p hp
                      simp only [kernelLiftedCutoff,hyperbolicEuclideanCoordinates_toHyperbolic p hp])).integrableOn) ((hloc.const_mul _).add (hmass.const_mul _)) hS
              intro p hp
              refine (show χ.func p ^2*kernelTestEnergyDensity f (euclideanToHyperbolic p)≤ 2* p 2 ^2*kernelLocalizedDensity χ f p+ 2* p 2 ^2*(∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2)*‖kernelTestField f p‖^2 by
                  have hp := (hpos hp)
                  have hc := hyperbolicEuclideanCoordinates_toHyperbolic p hp
                  rw [kernelTestEnergyDensity_eq_partials,show hyperbolicHeight (euclideanToHyperbolic p)=p 2 from congrArg (fun q => q 2) hc]
                  simp only [kernelTestPartial,hc]
                  have hh := mul_le_mul_of_nonneg_left (show χ.func p ^2* ∑j : Fin 3,‖fderiv ℝ (kernelTestField f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤ 2* ∑j : Fin 3,‖fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 + 2*(∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2)*‖kernelTestField f p‖^2 by
                      simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
                      apply Finset.sum_le_sum
                      intro j hj
                      have he' : χ.func p • fderiv ℝ (kernelTestField f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)=
                          fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)-
                          fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j) • kernelTestField f p := by rw [kernelLocalizedField_fderiv χ f p hp (EuclideanSpace.basisFun (Fin 3) ℝ j)]; abel
                      have hb := complex_norm_add_sq_le
                        (fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j))
                        (- (fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j) • kernelTestField f p))
                      rw [←sub_eq_add_neg,←he'] at hb
                      simpa only [norm_smul,norm_neg,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] using hb) (sq_nonneg (p 2))
                  unfold kernelLocalizedDensity
                  nlinarith).trans ?_
              simp only [Pi.add_apply]
              gcongr
              · exact kernelLocalizedDensity_nonneg _ _ _
              · exact (hpos hp).le
              · exact hheight p hp
              · exact (hpos hp).le
              · exact hheight p hp
              · exact hderiv p hp
            _ = 2*B^2*(∫p in S,kernelLocalizedDensity χ f p∂hyperbolicEuclideanVolume +
                D* ∫p in S,‖kernelTestField f p‖^2∂hyperbolicEuclideanVolume) := by
              rw [integral_add (hloc.const_mul _) (hmass.const_mul _),integral_const_mul,integral_const_mul]
              ring
            _ ≤ _ := by
              gcongr
              rw [kernelSmoothTestsToL2_norm_sq]
              exact kernelEuclideanProjection_integral_le S hS hpos hinj _
                (kernelSmoothTests_memLp f).norm.integrable_sq (fun _ => sq_nonneg _)).trans ?_
      rw [mul_assoc (2*B^2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
  have hh : ‖kernelCutoffGradientCLM χ (kernelEnergyGradient u)‖^2≤
      C*(‖kernelEnergyLocalize χ u‖^2+‖kernelEnergyMass u‖^2) :=
    kernelEnergyGraphCore_dense.induction_on u (isClosed_le (by fun_prop) (by fun_prop))
      (fun f => by simpa only [kernelEnergyGradient_core,kernelEnergyMass_core,
        kernelEnergyLocalize_core χ hinj] using hbound f)
  rw [show kernelEnergyLocalize χ u=0 by
      apply euclideanH1Embedding_eq_zero
      rw [congrFun (show (fun v => euclideanH1Embedding (kernelEnergyLocalize χ v))= fun v => kernelL2Localize χ (kernelEnergyMass v) from kernelEnergyGraphCore_dense.equalizer (by fun_prop) (by fun_prop) (by
              funext f
              simp only [Function.comp_apply,kernelEnergyLocalize_core χ hinj,
                kernelLocalizedH1_embedding,kernelEnergyMass_core,kernelL2Localize_core χ hinj])) u,hu,map_zero],hu] at hh
  exact norm_eq_zero.mp (by simpa using hh)

end

theorem kernelEnergyMass_eq_zero (u) (hu : kernelEnergyMass u=0) : u=0 := by
  have hgrad : kernelEnergyGradient u=0 :=
    by
        let Cutoff := {χ : PositiveChartCutoff // Set.InjOn kernelEuclideanProjection (tsupport χ.func)}
        let U : Cutoff→Set HyperbolicSpace := fun χ => {w | kernelLiftedCutoff χ.1 w≠0}
        obtain ⟨r,hr,hcov⟩ := isLindelof_univ.elim_countable_subcover U (fun χ =>
              isOpen_ne.preimage (kernelLiftedCutoff_continuous χ.1)) (by
            intro w hw
            obtain ⟨χ,hχ,hrange,hinj⟩ :=
              kernelChartCutoff_exists (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)
            refine Set.mem_iUnion.mpr ⟨⟨χ,hinj⟩,?_⟩
            change χ.func (hyperbolicEuclideanCoordinates w)≠0
            positivity)
        let : Countable r := hr.to_subtype
        have heach (χ : Cutoff) : ∀ᵐw∂KernelFundamentalVolume,kernelLiftedCutoff χ.1 w • (OAI.CubicEisenstein.kernelEnergyGradient u) w=0 := by
          have hzero := (fun χ hinj => kernelEnergyCutoffGradient_eq_zero χ hinj u hu) χ.1 χ.2
          change kernelCutoffGradient χ.1 (OAI.CubicEisenstein.kernelEnergyGradient u)=0 at hzero
          filter_upwards [kernelCutoffGradient_coe χ.1 (OAI.CubicEisenstein.kernelEnergyGradient u),
            Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin 3)) (p := 2) («μ» := KernelFundamentalVolume)]
            with w hw hz
          rw [hzero] at hw
          exact hw.symm.trans hz
        apply Lp.ext
        filter_upwards [show ∀ᵐw∂KernelFundamentalVolume,∀χ : r,kernelLiftedCutoff χ.1.1 w • (OAI.CubicEisenstein.kernelEnergyGradient u) w=0 from ae_all_iff.mpr (fun χ => heach χ.1),
          Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin 3)) (p := 2) («μ» := KernelFundamentalVolume)]
          with w hw hz
        obtain ⟨χ,hχ⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ w))
        obtain ⟨hχr,hχw⟩ := Set.mem_iUnion.mp hχ
        have hsm := hw ⟨χ,hχr⟩
        exact ((smul_eq_zero.mp hsm).resolve_left hχw).trans hz.symm
  apply norm_eq_zero.mp
  have hn := kernelEnergyGraph_norm_sq u
  simp only [hu,hgrad,norm_zero,zero_pow (by decide : 2≠0),add_zero] at hn
  nlinarith

theorem kernelEnergyMass_injective : Function.Injective kernelEnergyMass := by
  intro u v huv
  apply sub_eq_zero.mp
  apply kernelEnergyMass_eq_zero
  rw [map_sub,huv,sub_self]

end

lemma kernelEnergyGraph_inner (u v) :
    inner ℂ u v=inner ℂ (kernelEnergyMass u) (kernelEnergyMass v)+
      inner ℂ (kernelEnergyGradient u) (kernelEnergyGradient v) := rfl

def kernelVariationalSolution : KernelQuotientL2 →L[ℂ] KernelEnergyGraph :=
  kernelEnergyMass.adjoint

section
variable (F : KernelQuotientL2)

lemma kernelVariationalSolution_equation (v) :
    inner ℂ (kernelEnergyMass (kernelVariationalSolution F)) (kernelEnergyMass v)+
      inner ℂ (kernelEnergyGradient (kernelVariationalSolution F)) (kernelEnergyGradient v)=
        inner ℂ F (kernelEnergyMass v) := by
  rw [←kernelEnergyGraph_inner]
  exact kernelEnergyMass.adjoint_inner_left v F

lemma kernelVariationalSolution_unique (u)
    (hu : ∀v,
      inner ℂ (kernelEnergyMass u) (kernelEnergyMass v)+
        inner ℂ (kernelEnergyGradient u) (kernelEnergyGradient v)=inner ℂ F (kernelEnergyMass v)) :
    u=kernelVariationalSolution F := by
  apply ext_inner_right ℂ
  intro v
  rw [kernelEnergyGraph_inner,kernelEnergyGraph_inner]
  exact (hu v).trans (kernelVariationalSolution_equation F v).symm

end

def kernelVariationalResolvent  :=
  kernelEnergyMass.comp kernelVariationalSolution

lemma kernelVariationalResolvent_injective : Function.Injective kernelVariationalResolvent := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  exact inner_self_eq_zero.mp (congrFun (show inner ℂ F = fun _ => 0 from kernelEnergyMass_dense.equalizer (by fun_prop) continuous_const (by
        funext v
        change inner ℂ F (kernelEnergyMass v)=0
        rw [←kernelEnergyMass.adjoint_inner_left]
        change inner ℂ (kernelVariationalSolution F) v=0
        rw [show kernelVariationalSolution F=0 from kernelEnergyMass_injective (by
              rwa [map_zero]),inner_zero_left])) F)

def kernelLaplacianEquation  :=
  kernelVariationalResolvent.comp (ContinuousLinearMap.fst ℂ KernelQuotientL2 KernelQuotientL2 +
    ContinuousLinearMap.snd ℂ KernelQuotientL2 KernelQuotientL2)-
      ContinuousLinearMap.fst ℂ KernelQuotientL2 KernelQuotientL2

def kernelLaplacianGraph  :=
  kernelLaplacianEquation.ker

lemma mem_kernelLaplacianGraph (u f) :
    (u,f)∈kernelLaplacianGraph ↔ kernelVariationalResolvent (u+f)=u := by
  exact sub_eq_zero

def kernelEnergyLaplacian : KernelQuotientL2 →ₗ.[ℂ] KernelQuotientL2 :=
  kernelLaplacianGraph.toLinearPMap

lemma kernelEnergyLaplacian_graph : kernelEnergyLaplacian.graph=kernelLaplacianGraph :=
  Submodule.toLinearPMap_graph_eq _ (by
      intro x hx hz
      have hh := (mem_kernelLaplacianGraph x.1 x.2).mp hx
      rw [hz,zero_add] at hh
      apply kernelVariationalResolvent_injective
      rwa [map_zero])

lemma kernelEnergyLaplacian_resolvent_relation (u) :
    kernelVariationalResolvent (kernelEnergyLaplacian u+u)=u := by
  have hh := kernelEnergyLaplacian.mem_graph u
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hh
  simpa only [add_comm] using hh
