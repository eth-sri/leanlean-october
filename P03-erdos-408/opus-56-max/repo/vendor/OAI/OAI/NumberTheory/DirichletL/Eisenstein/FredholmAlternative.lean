module

public import OAI.NumberTheory.DirichletL.CubicSieve.ClosedRecursion

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal Set

namespace CubicEisenstein

section

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

section
variable (T : E→L[ℂ]F)

omit [CompleteSpace E] in
lemma ker_orthogonal_restriction_injective :
    Function.Injective (T.domRestrict T.kerᗮ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  apply Subtype.ext
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact T.ker.inner_right_of_mem_orthogonal hu u.2

lemma ker_orthogonal_restriction_range :
    Set.range (T.domRestrict T.kerᗮ)=Set.range T := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  apply Set.Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    simp
  · rintro _ ⟨u,rfl⟩
    refine ⟨⟨u-T.ker.starProjection u,T.ker.sub_starProjection_mem_orthogonal u⟩,?_⟩
    change T (u-T.ker.starProjection u)=T u
    rw [map_sub]
    have hz : T _=0 := T.ker.starProjection_apply_mem u
    grind

lemma ker_orthogonal_restriction_antilipschitz (K : E→L[ℂ]G)
    (hK : IsCompactOperator K) (A B)
    (hest : ∀u,‖u‖^2≤A*‖T u‖^2+B*‖K u‖^2) :
    ∃D,AntilipschitzWith D (T.domRestrict T.kerᗮ) := by
  let : CompleteSpace T.kerᗮ := T.ker.isClosed_orthogonal.completeSpace_coe
  apply antilipschitz_of_injective_compact_estimate (T.domRestrict T.kerᗮ)
    (K.domRestrict T.kerᗮ) (hK.comp_clm T.kerᗮ.subtypeL) A B
      (fun u => hest u) (ker_orthogonal_restriction_injective T)

end

lemma selfAdjoint_range_eq_ker_orthogonal (T : E→L[ℂ]E) (hT : IsSelfAdjoint T)
    (hrange : IsClosed (Set.range T)) : T.range=T.kerᗮ := by
  have hh := T.orthogonal_ker
  rw [hT.adjoint_eq, hrange.submodule_topologicalClosure_eq] at hh
  exact hh.symm

end

section

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma selfAdjoint_fredholm_of_compact_estimate (T : E→L[ℂ]E) (hT : IsSelfAdjoint T)
    (K : E→L[ℂ]G) (hK : IsCompactOperator K) (A B)
    (hest : ∀u,‖u‖^2≤A*‖T u‖^2+B*‖K u‖^2) : T.IsFredholm := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let : FiniteDimensional ℂ T.ker := by
      let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
      exact FiniteDimensional.of_isCompactOperator_id (show IsCompactOperator (ContinuousLinearMap.id ℂ T.ker) by
          apply compact_of_norm_le_compact _ _ (show IsCompactOperator (K.comp T.ker.subtypeL) from hK.comp_clm T.ker.subtypeL)
          refine ⟨Real.sqrt (max B 0),fun u => ?_⟩
          have hh := hest u
          rw [show T u=0 from u.2,norm_zero,zero_pow (by decide),mul_zero,zero_add] at hh
          have hh' : ‖u‖^2≤max B 0*‖K _‖^2 :=
            hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          change ‖u‖≤Real.sqrt (max B 0)*‖K u‖
          apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
          grind)
  let : T.kerᗮ.CoFG :=
    (T.kerᗮ.quotientEquivOfIsCompl T.ker T.ker.isCompl_orthogonal.symm).symm.finiteDimensional
  let : T.range.CoFG := (selfAdjoint_range_eq_ker_orthogonal T hT (by
      let : CompleteSpace T.kerᗮ := T.ker.isClosed_orthogonal.completeSpace_coe
      obtain ⟨D,hD⟩ := ker_orthogonal_restriction_antilipschitz T K hK A B hest
      rw [←ker_orthogonal_restriction_range T]
      exact hD.isClosed_range (T.domRestrict T.kerᗮ).uniformContinuous)).symm ▸ inferInstance
  obtain ⟨D,hD⟩ := ker_orthogonal_restriction_antilipschitz T K hK A B hest
  let : CompleteSpace T.kerᗮ := T.ker.isClosed_orthogonal.completeSpace_coe
  exact (ContinuousLinearMap.isFredholm_domRestrict_iff T.ker.isClosed_orthogonal).mp (by
      apply (hD.isClosedEmbedding (T.domRestrict T.kerᗮ).uniformContinuous).isFredholm
      rw [show (T.domRestrict T.kerᗮ).range=T.range by
          apply SetLike.coe_injective
          exact ker_orthogonal_restriction_range T]
      infer_instance)

end

def kernelSpectralFormOperator (z : ℂ)  :=
  ContinuousLinearMap.id ℂ KernelEnergyGraph-
    (z+1)• kernelEnergyMass.adjoint.comp kernelEnergyMass

lemma kernelSpectralFormOperator_inner (z) (u) :
    inner ℂ u (kernelSpectralFormOperator z u)=
      (‖kernelEnergyGradient u‖^2:ℝ) -z* (‖kernelEnergyMass u‖^2:ℝ) := by
  change inner ℂ u (u-(z+1)•kernelEnergyMass.adjoint (kernelEnergyMass u))=_
  rw [inner_sub_right,inner_smul_right u (kernelEnergyMass.adjoint (kernelEnergyMass u)) (z + 1),kernelEnergyMass.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,kernelEnergyGraph_norm_sq,Complex.ofReal_add]
  ring

lemma kernelSpectralFormOperator_selfAdjoint (spectralParam : ℝ) :
    IsSelfAdjoint (kernelSpectralFormOperator (spectralParam:ℂ)) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro u
  change (starRingEnd ℂ) (inner ℂ (kernelSpectralFormOperator spectralParam u) u)=
    inner ℂ (kernelSpectralFormOperator spectralParam u) u
  rw [show inner ℂ (kernelSpectralFormOperator (spectralParam:ℂ) u) u= (‖kernelEnergyGradient u‖^2-spectralParam*‖kernelEnergyMass u‖^2 :ℝ) by
      rw [←inner_conj_symm,kernelSpectralFormOperator_inner]
      simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul],Complex.conj_ofReal]

lemma scalar_compact_energy_estimate (m g n t k spectralParam C : ℝ)
    (_hn : 0≤n) (_ht : 0≤t) (hspectralParam : 0≤spectralParam) (hspectralParamone : spectralParam<1) (hC : 0≤C)
    (hspace : n^2=m^2+g^2) (hcore : m^2≤g^2+C*k^2)
    (hform : g^2-spectralParam*m^2≤n*t) :
    n^2≤ 4/(1-spectralParam)^2 *t^2+ 4*C/(1-spectralParam) *k^2 := by
  have hd := sub_pos.mpr hspectralParamone
  have hlow' := mul_le_mul_of_nonneg_left (show (1-spectralParam)/2*n^2≤n*t+C*k^2 by
      nlinarith [mul_nonneg (show 0≤1+spectralParam by linarith) (sub_nonneg.mpr hcore),
        mul_nonneg hd.le (mul_nonneg hC (sq_nonneg k))]) (show 0≤4*(1-spectralParam) by positivity)
  have hsq : (1-spectralParam)^2*n^2≤4*t^2+4*(1-spectralParam)*C*k^2 := by
    nlinarith [sq_nonneg ((1-spectralParam)*n-2*t)]
  rw [show 4/(1-spectralParam)^2 *t^2+ 4*C/(1-spectralParam) *k^2= (4*t^2+4*(1-spectralParam)*C*k^2)/(1-spectralParam)^2 by grind]
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by nlinarith)

section
variable (z : ℂ)

lemma kernelSpectralFormOperator_solution_graph (F)
    (v) (hv : kernelSpectralFormOperator z v=kernelVariationalSolution F) :
    (kernelEnergyMass v,F+z•kernelEnergyMass v)∈kernelEnergyLaplacian.graph := by
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph, show kernelEnergyMass v+(F+z•kernelEnergyMass v)=F+(z+1)•kernelEnergyMass v by
      rw [add_smul,one_smul]
      abel]
  change kernelEnergyMass (kernelEnergyMass.adjoint (F+(z+1)•kernelEnergyMass v))=kernelEnergyMass v
  rw [show kernelEnergyMass.adjoint (F+(z+1)•kernelEnergyMass v)=v by
      rw [map_add,map_smul]
      exact (sub_eq_iff_eq_add.mp hv).symm]

lemma kernelSpectralFormOperator_of_domain (u) :
    kernelSpectralFormOperator z (kernelVariationalSolution (kernelEnergyLaplacian u+u))=
      kernelVariationalSolution (kernelEnergyLaplacian u-z• u) := by
  change kernelVariationalSolution (kernelEnergyLaplacian u+u)-
    (z+1)•kernelVariationalSolution (kernelEnergyMass (kernelVariationalSolution (kernelEnergyLaplacian u+u)))=_
  rw [show kernelEnergyMass (kernelVariationalSolution (kernelEnergyLaplacian u+u))=u from kernelEnergyLaplacian_resolvent_relation u,←map_smul,←map_sub]
  congr 1
  rw [add_smul,one_smul]
  abel

end

theorem kernelSpectralFormOperator_isFredholm (spectralParam : ℝ)
    (hzero : 0≤spectralParam) (hone : spectralParam<1) :
    (kernelSpectralFormOperator spectralParam).IsFredholm := by
  obtain ⟨K,hK,C,hC,hcompact,hcoercive⟩ := show ∃K : Set KernelQuotient,∃hK : IsCompact K,∃C : ℝ,0≤C ∧ IsCompactOperator (kernelEnergyMassRestriction K hK.measurableSet) ∧ ∀u : KernelEnergyGraph,‖kernelEnergyMass u‖^2≤‖kernelEnergyGradient u‖^2+ C*‖kernelEnergyMassRestriction K hK.measurableSet u‖^2 by
      obtain ⟨K,hK,C,hC,hlow⟩ := kernelBarrierPotential_lower 2 3 (by norm_num) (by norm_num)
      refine ⟨K,hK,C,hC,by
          obtain ⟨t,C,hC,hbound⟩ := show ∃t : Finset KernelGoodCutoff,∃C : ℝ,0≤C ∧ ∀f : kernelSmoothTests, ∫q in K,‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel ≤ C*‖kernelEnergyChartFamily t (kernelEnergyGraphCore f)‖^2 by
              obtain ⟨t,ht⟩ := kernelCompact_finite_chart_cover K hK
              choose C hC hbound using fun χ : t => show ∃C : ℝ,0≤C ∧ ∀f : kernelSmoothTests, ∫q in kernelChartCoreImage χ.1.1,‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel ≤ C*‖kernelL2Localize χ.1.1 (kernelSmoothTestsToL2 f)‖^2 by
                  obtain ⟨r,hr⟩ := χ.1.1.compact.bddAbove_image ((by fun_prop : Continuous (fun p : EuclideanSpatial => p 2 ^3)).continuousOn.inv₀
                        (fun p hp => pow_ne_zero _ (ne_of_gt (χ.1.1.positive hp))))
                  refine ⟨4*max 0 r,by positivity,fun f => ?_⟩
                  have hinj := χ.1.2
                  let S := kernelChartCore χ.1.1
                  have hS : MeasurableSet S := (kernelChartCore_open χ.1.1).measurableSet
                  have hpos : S⊆euclideanUpperHalf := (kernelChartCore_subset χ.1.1).trans χ.1.1.positive
                  have hi : Set.InjOn kernelEuclideanProjection S := hinj.mono (kernelChartCore_subset χ.1.1)
                  have hm := hyperbolicVolume_le_densityBound S hS hpos (Max.max 0 r)
                    (fun p hp => (fun p hp => (hr ⟨p,hp,rfl⟩).trans (le_max_right _ _)) p (kernelChartCore_subset χ.1.1 hp))
                  have hloc : Integrable (fun p => ‖kernelLocalizedField χ.1.1 f p‖^2) volume := by
                    exact ((kernelLocalizedSchwartz χ.1.1 f).memLp 2 volume).norm.integrable_sq
                  have hlocHyp : IntegrableOn (fun p => ‖kernelLocalizedField χ.1.1 f p‖^2) S hyperbolicEuclideanVolume :=
                    (hloc.integrableOn.smul_measure (c := ENNReal.ofReal (Max.max 0 r)) ENNReal.ofReal_ne_top).mono_measure hm
                  have hmass : IntegrableOn (fun p => ‖kernelTestField f p‖^2) S hyperbolicEuclideanVolume :=
                    (kernelEuclideanProjection_measurePreserving_on S hS hpos hi).integrable_comp_of_integrable
                      (kernelSmoothTests_memLp f).norm.integrable_sq.integrableOn
                  rw [kernelL2Localize_core χ.1.1 hinj,schwartz_toL2_norm_sq]
                  have hEq := kernelEuclideanProjection_integral S hS hpos hi
                    (fun q => ‖f.1 q‖^2) (kernelSmoothTests_memLp f).norm.integrable_sq.aestronglyMeasurable
                  change ∫q in kernelEuclideanProjection '' S,‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel ≤
                    4* Max.max 0 r * ∫p,‖kernelLocalizedField χ.1.1 f p‖^2
                  rw [←hEq]
                  calc
                    _ ≤ ∫p in S,4*‖kernelLocalizedField χ.1.1 f p‖^2∂hyperbolicEuclideanVolume := by
                      apply setIntegral_mono_on hmass (hlocHyp.const_mul 4) hS
                      intro p hp
                      have hc : 1/2 <χ.1.1.func p := hp
                      rw [kernelLocalizedField,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
                      have hn := sq_nonneg ‖kernelTestField f p‖
                      have hx : 1≤4* χ.1.1.func p ^2 := by nlinarith
                      nlinarith
                    _ = 4* ∫p in S,‖kernelLocalizedField χ.1.1 f p‖^2∂hyperbolicEuclideanVolume := integral_const_mul _ _
                    _ ≤ 4*(Max.max 0 r * ∫p in S,‖kernelLocalizedField χ.1.1 f p‖^2) := by
                      apply mul_le_mul_of_nonneg_left _ (by norm_num)
                      have hh := integral_mono_measure hm
                        (Eventually.of_forall (fun p => sq_nonneg ‖kernelLocalizedField χ.1.1 f p‖))
                        (hloc.integrableOn.smul_measure (c := ENNReal.ofReal (Max.max 0 r)) ENNReal.ofReal_ne_top)
                      simpa only [integral_smul_measure,ENNReal.toReal_ofReal (le_max_left _ _),smul_eq_mul] using hh
                    _ ≤ _ := by
                      rw [←mul_assoc]
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact setIntegral_le_integral hloc (Eventually.of_forall (fun p => sq_nonneg ‖kernelLocalizedField χ.1.1 f p‖))
              refine ⟨t,∑χ,C χ,Finset.sum_nonneg (fun χ hχ => hC χ),fun f => ?_⟩
              calc
                _ ≤ _ :=
                  integral_le_finite_cover _ K hK.measurableSet _
                    (fun χ => (kernelChartCoreImage_open χ.1.1).measurableSet) (show K⊆⋃χ : t,kernelChartCoreImage χ.1.1 by
                        intro q hq
                        obtain ⟨χ,hχ,hqχ⟩ := Set.mem_iUnion₂.mp (ht hq)
                        exact Set.mem_iUnion.mpr ⟨⟨χ,hχ⟩,hqχ⟩) _
                    (kernelSmoothTests_memLp f).norm.integrable_sq (fun _ => sq_nonneg _)
                _ ≤ _ :=
                  Finset.sum_le_sum (fun χ hχ => hbound χ f)
                _ = _ := by
                  simp only [kernelEnergyChartFamily_core_apply]
                _ ≤ _ := show ∑i,C i*‖((OAI.CubicEisenstein.kernelEnergyChartFamily t) (OAI.CubicEisenstein.kernelEnergyGraphCore f)) i‖^2 ≤(∑i,C i)*‖((OAI.CubicEisenstein.kernelEnergyChartFamily t) (OAI.CubicEisenstein.kernelEnergyGraphCore f))‖^2 by
                    rw [Finset.sum_mul]
                    apply Finset.sum_le_sum
                    intro i hi
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ((OAI.CubicEisenstein.kernelEnergyChartFamily t) (OAI.CubicEisenstein.kernelEnergyGraphCore f)) i) 2) (hC i)
          apply compact_of_norm_le_compact _ (kernelEnergyChartFamily t)
            (compact_finite_pi _ (fun χ => by
                  let family : Set kernelSmoothTests := {f | ‖kernelEnergyGraphCore f‖≤2}
                  let C := closure ((fun f => kernelL2Localize χ.1.1 (kernelSmoothTestsToL2 f)) '' family)
                  have hc := kernelLocalizedNative_family_precompact χ.1.1 χ.1.2 family 4 (by norm_num) (by
                    intro f hf
                    rw [←kernelEnergyGraphCore_norm_sq]
                    change ‖kernelEnergyGraphCore f‖≤2 at hf
                    nlinarith [norm_nonneg (kernelEnergyGraphCore f)])
                  let T := kernelEnergyLocalizeL2 χ.1.1
                  have hclosed : IsClosed (T ⁻¹' C) := hc.isClosed.preimage T.continuous
                  refine ⟨C,hc,?_⟩
                  exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num)) (show Metric.ball 0 2⊆T ⁻¹' C by
                      intro u hu
                      exact (show closure (kernelEnergyGraphCore '' kernelEnergyGraphCore ⁻¹' Metric.ball (0 : KernelEnergyGraph) 2)⊆T ⁻¹' C by
                          apply hclosed.closure_subset_iff.mpr
                          rintro _ ⟨f,hf,rfl⟩
                          change kernelL2Localize χ.1.1 (kernelEnergyMass (kernelEnergyGraphCore f))∈C
                          rw [kernelEnergyMass_core]
                          apply subset_closure
                          refine ⟨f,?_,rfl⟩
                          exact le_of_lt (by simpa only [Set.mem_preimage,Metric.mem_ball,dist_zero_right] using hf)) (kernelEnergyGraphCore_dense.subset_closure_image_preimage_of_isOpen
                        Metric.isOpen_ball hu))))
          refine ⟨Real.sqrt C,fun u => ?_⟩
          have he : (Real.sqrt C*‖kernelEnergyChartFamily t u‖)^2=C*‖kernelEnergyChartFamily t u‖^2 := by
            rw [mul_pow,Real.sq_sqrt hC]
          nlinarith [norm_nonneg (kernelEnergyMassRestriction K hK.measurableSet u), (show ∀u : KernelEnergyGraph, ‖kernelEnergyMassRestriction K hK.measurableSet u‖^2≤ C*‖kernelEnergyChartFamily t u‖^2 by
              intro u
              exact kernelEnergyGraphCore_dense.induction_on u
                (isClosed_le (by fun_prop)
                  (by fun_prop))
                (fun f => by
                  change ‖kernelMassRestrictionCLM K hK.measurableSet
                    (kernelEnergyMass (kernelEnergyGraphCore f))‖^2≤_
                  rw [kernelEnergyMass_core,kernelMassRestriction_smooth_norm_sq]
                  exact hbound f)) u, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg (kernelEnergyChartFamily t u))],?_⟩
      apply kernel_compact_coercivity_extend
      intro f
      exact (kernel_mass_le_weighted_mass_add_core K hK.measurableSet C
        _ (kernelBarrierPotential_continuous 2 3 (by norm_num) (by norm_num))
        hlow f).trans (add_le_add (kernel_ground_state_inequality (kernelQuotientBarrier 2 3) _
            (kernelQuotientBarrier_contMDiff 2 3 (by norm_num) (by norm_num))
            (fun q => lt_of_lt_of_le zero_lt_one (kernelQuotientBarrier_one_le 2 3 (by norm_num) (by norm_num) q))
            (kernelBarrierPotential_continuous 2 3 (by norm_num) (by norm_num))
            (kernelBarrierPotential_equation 2 3 (by norm_num) (by norm_num)) f) le_rfl)
  exact selfAdjoint_fredholm_of_compact_estimate _
    (kernelSpectralFormOperator_selfAdjoint spectralParam)
    _ hcompact
    (4/(1-spectralParam)^2) (4*C/(1-spectralParam))
    (by
        intro u
        apply scalar_compact_energy_estimate ‖kernelEnergyMass u‖ ‖kernelEnergyGradient u‖
          ‖u‖ ‖kernelSpectralFormOperator (spectralParam:ℂ) u‖ ‖kernelEnergyMassRestriction K hK.measurableSet u‖ spectralParam C
          (norm_nonneg _) (norm_nonneg _) hzero hone hC (kernelEnergyGraph_norm_sq u) (hcoercive u)
        have hh := re_inner_le_norm (𝕜 := ℂ) u (kernelSpectralFormOperator (spectralParam:ℂ) u)
        rw [kernelSpectralFormOperator_inner] at hh
        simpa only [RCLike.re_to_complex,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero] using hh)

theorem kernel_theta_spectral_fredholm :
    (kernelSpectralFormOperator (8/9)).IsFredholm := by
  convert kernelSpectralFormOperator_isFredholm (8/9) (by norm_num) (by norm_num) using 1
  norm_num
