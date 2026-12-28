module

public import OAI.NumberTheory.DirichletL.Eisenstein.AffineCuspFourier

@[expose] public noncomputable section

namespace OAI

open AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical ContDiff

namespace CubicEisenstein

def ramifiedOmegaUnit : Eisˣ := (omega_primitive.isUnit (by decide)).unit

lemma ramifiedOmegaUnit_val : ramifiedOmegaUnit =omega :=
  (omega_primitive.isUnit (by decide)).unit_spec

section
variable (t : Eisˣ)

section
variable (l : Fin 3)

lemma onceCusp_q_as_scale :
    onceCuspScale (t*ramifiedOmegaUnit^l.val)=onceCuspScale t*omega^l.val := by
  simp only [onceCuspScale,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
  ring

lemma onceCusp_q_congr_scale :
    3 ∣onceCuspScale t*omega^l.val-onceCuspScale t := by
  obtain ⟨b,hb⟩:=halfPrimary_omega_pow l.val
  rw [show onceCuspScale t*omega^l.val-onceCuspScale t= onceCuspScale t*(omega-1) *b by grind]
  exact (onceCusp_scale_lambda t).mul_right b

section
variable (h : Eis)

lemma onceCusp_q_dvd_frequency
    (hfreq: 3 ∣h-onceCuspScale t) : onceCuspScale t*omega^l.val∣h := by
  simpa  using dvd_add ((show onceCuspScale t*omega^l.val∣(3:Eis) by
      rw [←onceCusp_q_as_scale]
      exact ⟨onceCuspComplement _,(onceCusp_scale_complement _).symm⟩).trans (show 3∣h-onceCuspScale t*omega^l.val by
      convert dvd_sub hfreq (onceCusp_q_congr_scale t l) using 1
      ring)) (dvd_refl (onceCuspScale t*omega^l.val))

lemma onceCusp_period_congruence (j)
    (hfreq: 3 ∣h-onceCuspScale t) :
    3 ∣h+ramifiedAffineParameter j 1*(onceCuspScale t*omega^l.val) := by
  convert dvd_add (show 3∣h-onceCuspScale t*omega^l.val by
      convert dvd_sub hfreq (onceCusp_q_congr_scale t l) using 1
      ring) ((show (3:Eis)∣ramifiedTraceLambda*(onceCuspScale t*omega^l.val) by
          refine ⟨-t*omega^l.val,?_⟩
          unfold onceCuspScale
          linear_combination t*omega^l.val*ramifiedTraceLambda_square).mul_left j) using 1 ; simp only [ramifiedAffineParameter,Nat.cast_one] ;ring

end

end

section
variable (h : Eis) (hfreq : (3:Eis)∣h-onceCuspScale t) (l : Fin 3)

def onceCuspFrequencyQuotient  :=
  Classical.choose (onceCusp_q_dvd_frequency t l h hfreq)

lemma onceCuspFrequencyQuotient_spec :
    h= onceCuspScale t*omega^l.val *onceCuspFrequencyQuotient t h hfreq l :=
  Classical.choose_spec (onceCusp_q_dvd_frequency t l h hfreq)

end

end

section
variable (u t : Eisˣ)

section
variable (l : Fin 3)

def onceCuspRayUnit  := u⁻¹^2*t*ramifiedOmegaUnit^l.val

def onceCuspRayIndex  :=
  Classical.choose (unit_eq_sign_omega (onceCuspRayUnit u t l))

lemma onceCuspRayIndex_spec :
    ↑u⁻¹ ^2*(onceCuspScale t*omega^l.val)=omega^(onceCuspRayIndex u t l).val*ramifiedTraceLambda ∨
      ↑u⁻¹ ^2*(onceCuspScale t*omega^l.val)=-(omega^(onceCuspRayIndex u t l).val*ramifiedTraceLambda) := by
  have he: ↑u⁻¹ ^2*(onceCuspScale t*omega^l.val)=
      onceCuspRayUnit u t l *ramifiedTraceLambda:=by
    simp only [onceCuspRayUnit,onceCuspScale,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
    ring
  have hh:=Classical.choose_spec (unit_eq_sign_omega (onceCuspRayUnit u t l))
  change onceCuspRayUnit u t l =omega^(onceCuspRayIndex u t l).val ∨
    onceCuspRayUnit u t l =- omega^(onceCuspRayIndex u t l).val at hh
  grind

end

def onceCuspGaussSeries (h:Eis) (hfreq: 3 ∣h-onceCuspScale t) (s)  :=
  ∑l:Fin 3,if 3 ∣onceCuspFrequencyQuotient t h hfreq l+
    ramifiedAffineParameter (onceCuspRayIndex u t l).val 1 then
      3 * 3 ^(-s)*ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (onceCuspScale t*omega^l.val))*
        unramifiedCubicGaussSeries s
          (3*(↑u⁻¹ ^2*(onceCuspScale t*omega^l.val))^2*onceCuspFrequencyQuotient t h hfreq l) else 0

end

section

open scoped MatrixGroups Manifold

lemma hyperbolicAction_contMDiff (g : SL(2,ℂ)) :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞
      (fun w : HyperbolicSpace=>g•w) := by
  intro w
  rw [contMDiffAt_iff]
  refine ⟨(continuous_hyperbolic_action g).continuousAt,?_⟩
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.preimage_id_eq,Set.range_id,
    hyperbolicSpatial_chartAt,hyperbolicSpatialChart_apply,Function.comp_def,id_eq] using ((mobiusSpatial_contDiffAt g _ (hyperbolicSpatialCoordinates_positive w)).congr_of_eventuallyEq (by
        filter_upwards [hyperbolicSpatialChart.open_target.mem_nhds (hyperbolicSpatialChart.map_source (Set.mem_univ _))] with p hpt
        rw [mobiusSpatial_coordinates_global]
        exact congrArg (mobiusSpatial g) (hyperbolicSpatialChart.right_inv hpt))).contDiffWithinAt (s:=Set.univ)

lemma kernel_contMDiff_of_lift (f : KernelQuotient→ℂ)
    (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞
      (fun w =>f (integralOrbitProjection globalKubotaKernel w))) :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f := by
  intro q
  have hq : q∈(kernelQuotientChart q).source := mem_chart_source SpatialCoordinates q
  have hp : kernelQuotientChart q q∈hyperbolicSpatialChart.target :=
    ((kernelQuotientChart q).map_source hq).1
  have he : (fun p=>f ((kernelQuotientChart q).symm p))=
      fun p=>f (integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm p)) := by
    simp
  have hdc : ContDiffAt ℝ ∞ (fun p=>f ((kernelQuotientChart q).symm p))
      (kernelQuotientChart q q) := by
    rw [he]
    exact ((hf (hyperbolicSpatialChart.symm (kernelQuotientChart q q))).comp _
          ((show ContMDiffOn 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞ hyperbolicSpatialChart.symm hyperbolicSpatialChart.target by
              simpa only [hyperbolicSpatial_chartAt] using
                contMDiffOn_chart_symm (I:=𝓘(ℝ,SpatialCoordinates)) (n:=∞) (x:=q.out)).contMDiffAt (hyperbolicSpatialChart.open_target.mem_nhds hp))).contDiffAt
  rw [contMDiffAt_iff]
  refine ⟨by
      apply (hdc.continuousAt.comp
            ((kernelQuotientChart q).continuousOn.continuousAt
              ((kernelQuotientChart q).open_source.mem_nhds hq))).congr
      filter_upwards [(kernelQuotientChart q).open_source.mem_nhds hq] with r hr
      exact congrArg f ((kernelQuotientChart q).left_inv hr),?_⟩
  have hh := hdc.contDiffWithinAt (s:=Set.univ)
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.range_id,
    kernelSpatial_chartAt,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Function.comp_def,id_eq] using hh

variable (M : CubicKubota.levelTwo)

def kernelSourceTest (f : kernelSmoothTests) : kernelSmoothTests :=
  ⟨fun q=>f.1 (kernelSourceAction M q),by
      apply kernel_contMDiff_of_lift
      exact (f.2.1.comp kernelProjection_contMDiff).comp (hyperbolicAction_contMDiff _),
    f.2.2.comp_homeomorph (kernelSourceHomeomorph M)⟩

def kernelSourceTestLinear : kernelSmoothTests→ₗ[ℂ]kernelSmoothTests where
  toFun := kernelSourceTest M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable (f : kernelSmoothTests)

lemma kernelSourceTest_field :
    kernelTestField (kernelSourceTest M f)=kernelTestField f ∘ euclideanAction (sourceComplexMatrix M) := by
  funext p
  change f.1 (integralOrbitProjection globalKubotaKernel
      (sourceComplexMatrix M•euclideanToHyperbolic p))=
    f.1 (integralOrbitProjection globalKubotaKernel
      (euclideanToHyperbolic (euclideanAction (sourceComplexMatrix M) p)))
  rw [euclideanAction,euclideanToHyperbolic_coordinates]

lemma kernelSourceTest_energyDensity
    (w) :
    kernelTestEnergyDensity (kernelSourceTest M f) w=
      kernelTestEnergyDensity f (sourceComplexMatrix M•w) := by
  have hp := hyperbolicHeight_pos w
  unfold kernelTestEnergyDensity euclideanScalarDirichletDensity
  rw [kernelSourceTest_field,show hyperbolicEuclideanCoordinates (sourceComplexMatrix M•w)= euclideanAction (sourceComplexMatrix M) (hyperbolicEuclideanCoordinates w) by rw [euclideanAction,euclideanToHyperbolic_coordinates]]
  exact congrArg₂ (fun a b=>a+b) (hyperbolic_cotangent_energy_comp (sourceComplexMatrix M)
        (fun p=>(kernelTestField f p).re) (hyperbolicEuclideanCoordinates w) hp
        ((kernelTestField_re_contDiffAt f _ (euclideanAction_positive _ _)).differentiableAt (by simp))) (hyperbolic_cotangent_energy_comp (sourceComplexMatrix M)
        (fun p=>(kernelTestField f p).im) (hyperbolicEuclideanCoordinates w) hp
        ((kernelTestField_im_contDiffAt f _ (euclideanAction_positive _ _)).differentiableAt (by simp)))

lemma kernelSourceTest_quotientDensity
    (q) :
    kernelQuotientEnergyDensity (kernelSourceTest M f) q=
      kernelQuotientEnergyDensity f (kernelSourceAction M q) := by
  induction q using Quotient.inductionOn with
  | _ w => exact kernelSourceTest_energyDensity M f w

lemma kernelSourceTest_energy :
    kernelDirichletEnergy (kernelSourceTest M f)=kernelDirichletEnergy f := by
  unfold kernelDirichletEnergy
  simp_rw [kernelSourceTest_quotientDensity]
  exact (kernelSourceAction_measurePreserving M).integral_comp
    (kernelSourceHomeomorph M).measurableEmbedding _

lemma kernelSourceTest_mass :
    kernelSmoothTestsToL2 (kernelSourceTest M f)=kernelSourcePullback M (kernelSmoothTestsToL2 f) := by
  apply Lp.ext
  have hbase := (kernelSourceAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp
    (kernelSmoothTests_memLp f).coeFn_toLp
  filter_upwards [(kernelSmoothTests_memLp (kernelSourceTest M f)).coeFn_toLp,
    kernelSourcePullback_ae_eq M (kernelSmoothTestsToL2 f),hbase] with q hnew hpull hbase
  exact hnew.trans (hpull.trans hbase).symm

lemma kernelSourceTest_graph_norm :
    ‖kernelEnergyGraphCore (kernelSourceTest M f)‖=‖kernelEnergyGraphCore f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [kernelEnergyGraphCore_norm_sq,kernelEnergyGraphCore_norm_sq,
    kernelSourceTest_energy,kernelSourceTest_mass,LinearIsometry.norm_map]

end

def kernelSourceEnergyPullback : KernelEnergyGraph→ₗᵢ[ℂ]KernelEnergyGraph :=
  (kernelEnergyGraphCore.comp (kernelSourceTestLinear M)).extendOfIsometry
    kernelEnergyGraphCore_dense (kernelSourceTest_graph_norm M)

lemma kernelSourceEnergyPullback_core (f) :
    kernelSourceEnergyPullback M (kernelEnergyGraphCore f)=kernelEnergyGraphCore (kernelSourceTest M f) :=
  LinearMap.extendOfIsometry_eq (kernelEnergyGraphCore.comp (kernelSourceTestLinear M))
    kernelEnergyGraphCore_dense (kernelSourceTest_graph_norm M) f

lemma kernelSourceEnergyPullback_mass (u) :
    kernelEnergyMass (kernelSourceEnergyPullback M u)=kernelSourcePullback M (kernelEnergyMass u) := by
  apply congrFun (kernelEnergyGraphCore_dense.equalizer
    (kernelEnergyMass.continuous.comp (kernelSourceEnergyPullback M).continuous)
    ((kernelSourcePullback M).continuous.comp kernelEnergyMass.continuous) ?_) u
  funext f
  change kernelEnergyMass (kernelSourceEnergyPullback M (kernelEnergyGraphCore f))=
    kernelSourcePullback M (kernelEnergyMass (kernelEnergyGraphCore f))
  rw [kernelSourceEnergyPullback_core,kernelEnergyMass_core,kernelEnergyMass_core,kernelSourceTest_mass]

end

variable (M : CubicKubota.levelTwo)

lemma kernelSourceEnergyPullback_surjective :
    Function.Surjective (kernelSourceEnergyPullback M) :=
  fun u=>⟨kernelSourceEnergyPullback M⁻¹ u,by
      apply kernelEnergyMass_injective
      rw [kernelSourceEnergyPullback_mass,kernelSourceEnergyPullback_mass,
        kernelSourcePullback_comp,inv_mul_cancel,kernelSourcePullback_one]⟩

variable (F : KernelQuotientL2)

theorem kernelSource_variationalSolution :
    kernelSourceEnergyPullback M (kernelVariationalSolution F)=
      kernelVariationalSolution (kernelSourcePullback M F) := by
  apply kernelVariationalSolution_unique
  intro v
  obtain ⟨w,rfl⟩ := kernelSourceEnergyPullback_surjective M v
  rw [←kernelEnergyGraph_inner,LinearIsometry.inner_map_map,
    kernelSourceEnergyPullback_mass,LinearIsometry.inner_map_map,kernelEnergyGraph_inner]
  exact kernelVariationalSolution_equation F w

theorem kernelSource_variationalResolvent :
    kernelVariationalResolvent (kernelSourcePullback M F)=
      kernelSourcePullback M (kernelVariationalResolvent F) := by
  change kernelEnergyMass (kernelVariationalSolution (kernelSourcePullback M F))=
    kernelSourcePullback M (kernelEnergyMass (kernelVariationalSolution F))
  rw [←kernelSource_variationalSolution,kernelSourceEnergyPullback_mass]

theorem kernelSource_eigenvector
    (eigenvalue : ℂ) (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelSourcePullback M F,eigenvalue • kernelSourcePullback M F)∈kernelEnergyLaplacian.graph := by
  simpa  using show (kernelSourcePullback M F,kernelSourcePullback M (eigenvalue • F))∈kernelEnergyLaplacian.graph by
      rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hF ⊢
      rw [←map_add,kernelSource_variationalResolvent,hF]

end CubicEisenstein

section

open scoped MatrixGroups

namespace CubicKubota

section
variable (p : Eis)

def cubeCuspHeightWeight (j:Fin 4) : ℂ :=
  (Ideal.absNorm (Ideal.span {p}) ^((2*(j.val:ℝ)-3)/3) :ℝ)

lemma cubeCuspHeightWeight_zero :
    cubeCuspHeightWeight p 0=(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹ := by
  unfold cubeCuspHeightWeight
  generalize Ideal.absNorm (Ideal.span {p}) = n
  norm_num [Real.rpow_neg_one]

lemma cubeCuspHeightWeight_three :
    cubeCuspHeightWeight p 3= Ideal.absNorm (Ideal.span {p}) := by
  unfold cubeCuspHeightWeight
  generalize Ideal.absNorm (Ideal.span {p}) = n
  norm_num

end

theorem actualCubeCuspPhaseSum_height (A:levelTwo) (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (hA:lambda^2∣ (A:SL(2,Eis)) 0 0 -1) :
    actualCubeCuspPhaseSum A p hp hprimary (cubeCuspHeightWeight p)=
      (Ideal.absNorm (Ideal.span {p}):ℂ)^2 := by
  have hq: Ideal.absNorm (Ideal.span {p}) ≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _).mpr (finite_quotient_span hp.ne_zero)
  by_cases hc:p∣ (A:SL(2,Eis)) 1 0
  · rw [actualCubeCuspPhaseSum_dvd A p hp hprimary hA hc,
      cubeCuspHeightWeight_zero]
    field_simp
  · rw [actualCubeCuspPhaseSum_coprime A p hp hprimary hA ((hp.coprime_iff_not_dvd.mpr hc).symm),
      cubeCuspHeightWeight_zero,cubeCuspHeightWeight_three]
    field_simp
    ; ring

end CubicKubota

namespace CubicEisenstein

variable (p : Eis)

def cubeDilationRoot : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (eisEmbedding p^3) (by decide : 0<2))

lemma cubeDilationRoot_sq : cubeDilationRoot p^2=eisEmbedding p^3 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (eisEmbedding p^3) (by decide))

lemma cubeDilationRoot_ne_zero (hp:p≠0) : cubeDilationRoot p≠0 := by
  intro h
  have hs:=cubeDilationRoot_sq p
  rw [h,zero_pow (by decide)] at hs
  exact pow_ne_zero 3 (eisEmbedding_ne_zero hp) hs.symm

variable (hp : p≠0)

section
variable (q : Eis)

def cubeAverageMatrix  :=
  complexDiagonal (cubeDilationRoot p)⁻¹ (inv_ne_zero (cubeDilationRoot_ne_zero p hp)) *
    complexTranslation (3*eisEmbedding q)

lemma cubeAverageMatrix_entries :
    cubeAverageMatrix p hp q =
      !![(cubeDilationRoot p)⁻¹,(cubeDilationRoot p)⁻¹*(3*eisEmbedding q);0,cubeDilationRoot p] := by
  unfold cubeAverageMatrix
  rw [Matrix.SpecialLinearGroup.coe_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [complexDiagonal, complexTranslation, Matrix.mul_apply, Fin.sum_univ_two]

lemma cubeAverageMatrix_add_multiple (n) :
    cubeAverageMatrix p hp (q+p^3*n)=
      complexTranslation (3*eisEmbedding n)*cubeAverageMatrix p hp q := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, cubeAverageMatrix_entries]
  apply Matrix.ext
  intro i j
  have hz := cubeDilationRoot_ne_zero p hp
  have he := cubeDilationRoot_sq p
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, complexTranslation,
      map_add, map_mul, map_pow]
  grind

end

section
variable (F : HyperbolicSpace→ℂ)

def cubeAverage (w)  :=
  (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
    ∑' r:Eis⧸Ideal.span {p^3},
      F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) • w)

lemma cubeAverage_summand_congr
    (hF:∀n:Eis,∀w:HyperbolicSpace,F (complexTranslation (3*eisEmbedding n) • w)=F w)
    (a b) (hab:p^3∣a-b) (w) :
    F (cubeAverageMatrix p hp a • w)=F (cubeAverageMatrix p hp b • w) := by
  obtain ⟨n,hn⟩:=hab
  rw [show a=b+p^3*n by linear_combination hn,cubeAverageMatrix_add_multiple,mul_smul,hF]

end

lemma cubeAverageMatrix_action (q)
    (z) (v) (hv:0<v) :
    cubeAverageMatrix p hp q • upperPoint z v hv =
      upperPoint ((z+3*eisEmbedding q)/eisEmbedding p^3)
        (v/‖eisEmbedding p‖^3) (div_pos hv (pow_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) 3)) := by
  rw [cubeAverageMatrix,mul_smul,complexTranslation_action,complexDiagonal_action]
  apply upperPoint_congr
  · rw [inv_pow,cubeDilationRoot_sq]
    ring
  · rw [Complex.normSq_eq_norm_sq,norm_inv,inv_pow,show ‖cubeDilationRoot p‖^2=‖eisEmbedding p‖^3 by rw [←norm_pow,cubeDilationRoot_sq,norm_pow]]
    ring

end CubicEisenstein

end

open scoped MatrixGroups

namespace CubicEisenstein

def integralCoverMap {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K) :
    IntegralOrbitQuotient H→IntegralOrbitQuotient K :=
  Quotient.map' id (by
    rintro w u ⟨M,hM⟩
    exact ⟨Subgroup.inclusion hHK M,hM⟩)

section
variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)

lemma integralCoverMap_projection (w) :
    integralCoverMap hHK (integralOrbitProjection H w)=integralOrbitProjection K w := rfl

lemma integralCoverMap_measurable :
    Measurable (integralCoverMap hHK) := by
  apply measurable_from_quotient.mpr
  exact measurable_integralOrbitProjection K

lemma integralCoverMap_continuous :
    Continuous (integralCoverMap hHK) := continuous_id.quotient_map' _

end

abbrev IntegralCoverCosets (H K : Subgroup (SL(2,ActualEisensteinCubic.O))) := K ⧸ H.subgroupOf K

section
variable (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))

section
variable (q : IntegralCoverCosets H K)

def integralCoverRep  := q.out

def integralCoverSheet  :=
  (fun w=>integralCoverRep H K q • w) ⁻¹' hyperbolicFundamentalSet K

end

def integralCoverDomain  :=
  ⋃q : IntegralCoverCosets H K,integralCoverSheet H K q

lemma integralCoverSheet_measurable (q) :
    MeasurableSet (integralCoverSheet H K q) :=
  (measurable_const_smul (integralCoverRep H K q)) (hyperbolicFundamentalSet_measurable K)

end

lemma fundamental_reduction_unique (K : Subgroup (SL(2,ActualEisensteinCubic.O))) (hK : K≤CubicKubota.levelThree)
    (r s : K) (w) (hr : r•w∈hyperbolicFundamentalSet K)
    (hs : s•w∈hyperbolicFundamentalSet K) : r=s := inv_mul_eq_one.mp (subgroup_action_free K hK _ w (by rw [mul_smul,show s•w=r•w by
      simpa only [mul_smul,inv_smul_smul] using hyperbolicFundamentalSet_orbit_unique K (r•w) hr (s*r⁻¹)
            (by simpa only [mul_smul,inv_smul_smul] using hs),inv_smul_smul]))

lemma integralCoverSheet_pairwiseDisjoint (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))
    (hK : K≤CubicKubota.levelThree) : Pairwise (fun q r=>Disjoint (integralCoverSheet H K q) (integralCoverSheet H K r)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro w hwq hwr
  apply hqr
  exact Quotient.out_injective (fundamental_reduction_unique K hK _
        _ w hwq hwr)

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
include hHK

section
variable (q : IntegralCoverCosets H K) (h : H)

lemma integralCoverRep_mul_projection :
    (integralCoverRep H K q*Subgroup.inclusion hHK h : K) =q := by
  rw [QuotientGroup.mk_mul_of_mem _ (show Subgroup.inclusion hHK h∈H.subgroupOf K from h.property)]
  exact QuotientGroup.out_eq' q

lemma integralCoverSheet_membership (w) :
    h•w∈integralCoverSheet H K q ↔
      (integralCoverRep H K q*Subgroup.inclusion hHK h)•w∈hyperbolicFundamentalSet K := (Iff.rfl).trans
    (show OAI.CubicEisenstein.integralCoverRep H K q • h • w ∈ OAI.CubicEisenstein.hyperbolicFundamentalSet K ↔ (OAI.CubicEisenstein.integralCoverRep H K q * (Subgroup.inclusion hHK) h) • w ∈ OAI.CubicEisenstein.hyperbolicFundamentalSet K by rw [(show Subgroup.inclusion hHK h •w=h•w from rfl).symm, mul_smul])

end

theorem integralCoverDomain_isFundamentalDomain (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] :
    IsFundamentalDomain H (integralCoverDomain H K) hyperbolicVolume := by
  apply IsFundamentalDomain.mk' (show MeasurableSet (integralCoverDomain H K) by
      let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
      exact MeasurableSet.iUnion (integralCoverSheet_measurable H K)).nullMeasurableSet
  intro w
  obtain ⟨h,hh⟩ := show ∃h : H,h•w∈integralCoverDomain H K by
      obtain ⟨k,hk⟩ := hyperbolicFundamentalSet_covers K w
      let q : IntegralCoverCosets H K := k
      let r := integralCoverRep H K q
      let h : H := ⟨r⁻¹*k,show r⁻¹*k∈H.subgroupOf K from QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
      refine ⟨h,Set.mem_iUnion.mpr ⟨q,?_⟩⟩
      apply (integralCoverSheet_membership hHK q h w).mpr
      rwa [show Subgroup.inclusion hHK h=r⁻¹*k from rfl,mul_inv_cancel_left]
  exact ⟨h,hh,fun g hg=>by
      obtain ⟨q1,hq1⟩ := Set.mem_iUnion.mp hg
      obtain ⟨q2,hq2⟩ := Set.mem_iUnion.mp hh
      have he : integralCoverRep H K q1*Subgroup.inclusion hHK g=
          integralCoverRep H K q2*Subgroup.inclusion hHK h := by
        apply fundamental_reduction_unique K hK _ _ w
        · exact (integralCoverSheet_membership hHK q1 g w).mp hq1
        · exact (integralCoverSheet_membership hHK q2 h w).mp hq2
      have hqeq : q1=q2 := by
        have hproj := congrArg (fun k : K=>(k : IntegralCoverCosets H K)) he
        rw [integralCoverRep_mul_projection hHK q1 g,
          integralCoverRep_mul_projection hHK q2 h] at hproj
        exact hproj
      subst q2
      exact (Subgroup.inclusion_injective hHK) (mul_left_cancel he)⟩
