module

public import OAI.NumberTheory.DirichletL.Eisenstein.AffineCuspFourier

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology FourierTransform
open Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CubicEisenstein

section
open scoped MatrixGroups
open CubicJacobiGlobal

def ramifiedOmegaUnit : Eisˣ := omega_primitive.isUnit (by decide) |>.unit

lemma ramifiedOmegaUnit_val : (ramifiedOmegaUnit:Eis)=omega :=
  omega_primitive.isUnit (by decide) |>.unit_spec

section
variable (t:Eisˣ)

section
variable (l:Fin 3)

lemma onceCusp_q_as_scale :
    onceCuspScale (t*ramifiedOmegaUnit^l.val)=onceCuspScale t*omega^l.val := by
  simp only [onceCuspScale,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
  ring

lemma onceCusp_q_congr_scale :
    (3:Eis)∣onceCuspScale t*omega^l.val-onceCuspScale t := by
  obtain ⟨b,hb⟩:=halfPrimary_omega_pow l.val
  rw [show onceCuspScale t*omega^l.val-onceCuspScale t=
      onceCuspScale t*(omega-1)*b by
    linear_combination onceCuspScale t*hb]
  exact onceCusp_scale_lambda t |>.mul_right b

lemma onceCusp_q_dvd_three :
    onceCuspScale t*omega^l.val∣(3:Eis) := by
  rw [←onceCusp_q_as_scale]
  exact ⟨onceCuspComplement _,onceCusp_scale_complement _ |>.symm⟩

lemma onceCusp_q_trace_dvd :
    (3:Eis)∣ramifiedTraceLambda*(onceCuspScale t*omega^l.val) := by
  refine ⟨-(t:Eis)*omega^l.val,?_⟩
  unfold onceCuspScale
  linear_combination (t:Eis)*omega^l.val*ramifiedTraceLambda_square

variable (h:Eis) (j:ℕ) (hfreq:(3:Eis)∣h-onceCuspScale t)
include hfreq

lemma onceCusp_q_dvd_frequency : onceCuspScale t*omega^l.val∣h := by
  have hd:(3:Eis)∣h-onceCuspScale t*omega^l.val:=by
    convert dvd_sub hfreq <| onceCusp_q_congr_scale t l using 1 ;ring
  have hh :=
    onceCusp_q_dvd_three t l |>.trans hd
  simpa using dvd_add hh <| dvd_refl <| onceCuspScale t*omega^l.val

lemma onceCusp_period_congruence :
    (3:Eis)∣h+ramifiedAffineParameter j 1*(onceCuspScale t*omega^l.val) := by
  have hd:(3:Eis)∣h-onceCuspScale t*omega^l.val:=by
    convert dvd_sub hfreq <| onceCusp_q_congr_scale t l using 1 ;ring
  convert dvd_add hd <| onceCusp_q_trace_dvd t l |>.mul_left (j:Eis) using 1 ; simp only [ramifiedAffineParameter,Nat.cast_one] ;ring

end

variable (h:Eis) (hfreq:(3:Eis)∣h-onceCuspScale t) (l:Fin 3)

def onceCuspFrequencyQuotient : Eis :=
  Classical.choose <| onceCusp_q_dvd_frequency t l h hfreq

lemma onceCuspFrequencyQuotient_spec :
    h=onceCuspScale t*omega^l.val*onceCuspFrequencyQuotient t h hfreq l :=
  Classical.choose_spec <| onceCusp_q_dvd_frequency t l h hfreq

end

variable (u t:Eisˣ)

section
variable (l:Fin 3)

def onceCuspRayUnit : Eisˣ := u⁻¹^2*t*ramifiedOmegaUnit^l.val

def onceCuspRayIndex : Fin 3 :=
  Classical.choose <| unit_eq_sign_omega <| onceCuspRayUnit u t l

lemma onceCuspRayIndex_spec :
    (↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=omega^(onceCuspRayIndex u t l).val*ramifiedTraceLambda ∨
      (↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=-(omega^(onceCuspRayIndex u t l).val*ramifiedTraceLambda) := by
  have he:(↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)=
      (onceCuspRayUnit u t l:Eis)*ramifiedTraceLambda:=by
    simp only [onceCuspRayUnit,onceCuspScale,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
    ring
  have hh:=Classical.choose_spec <| unit_eq_sign_omega <| onceCuspRayUnit u t l
  change (onceCuspRayUnit u t l:Eis)=omega^(onceCuspRayIndex u t l).val ∨
    (onceCuspRayUnit u t l:Eis)=-(omega^(onceCuspRayIndex u t l).val) at hh
  grind

end

variable (h:Eis) (hfreq:(3:Eis)∣h-onceCuspScale t)

def onceCuspGaussSeries (s:ℂ) : ℂ :=
  ∑l:Fin 3,if (3:Eis)∣onceCuspFrequencyQuotient t h hfreq l+
    ramifiedAffineParameter (onceCuspRayIndex u t l).val 1 then
      (3:ℂ)*(3:ℂ)^(-s)*ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (onceCuspScale t*omega^l.val))*
        unramifiedCubicGaussSeries s
          (3*((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val))^2*onceCuspFrequencyQuotient t h hfreq l) else 0

theorem onceCusp_eisenstein_fourier (v:ℝ) (hv:0<v) (s:ℂ) (hs:2<s.re) :
    (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*upperSection z v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      (v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v)*onceCuspGaussSeries u t h hfreq s := by
  rw [diagonal_once_eisenstein_fourier u t (fun l=>onceCuspRayIndex u t l |>.val) h
    (onceCuspFrequencyQuotient t h hfreq) (onceCuspRayIndex_spec u t)
      (onceCuspFrequencyQuotient_spec t h hfreq)
        (onceCusp_period_congruence t · h _ hfreq) v hv s hs,
    onceCuspGaussSeries,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs <;>ring

end

section
open scoped MatrixGroups Manifold

lemma hyperbolicAction_contMDiff (g : SL(2,ℂ)) :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞
      fun w : HyperbolicSpace=>g•w := by
  intro w
  rw [contMDiffAt_iff]
  refine ⟨continuous_hyperbolic_action g |>.continuousAt,?_⟩
  have he : (fun p : SpatialCoordinates=>hyperbolicSpatialCoordinates
      <| g•hyperbolicSpatialChart.symm p)=ᶠ[𝓝 (hyperbolicSpatialCoordinates w)]mobiusSpatial g := by
    filter_upwards [hyperbolicSpatialChart.open_target.mem_nhds (hyperbolicSpatialChart.map_source <| Set.mem_univ _)] with p hpt
    rw [mobiusSpatial_coordinates_global]
    exact congrArg (mobiusSpatial g) <| hyperbolicSpatialChart.right_inv hpt
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.preimage_id_eq,Set.range_id,
    hyperbolicSpatial_chartAt,hyperbolicSpatialChart_apply,Function.comp_def,id_eq] using (mobiusSpatial_contDiffAt g _ (hyperbolicSpatialCoordinates_positive w) |>.congr_of_eventuallyEq he |>.contDiffWithinAt (s:=Set.univ))

lemma kernel_contMDiff_of_lift (f : KernelQuotient→ℂ)
    (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞
      fun w : HyperbolicSpace=>f <| integralOrbitProjection globalKubotaKernel w) :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f := by
  intro q
  have hq := mem_chart_source SpatialCoordinates q
  have hs : ContMDiffOn 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞
      hyperbolicSpatialChart.symm hyperbolicSpatialChart.target := by
    simpa only [hyperbolicSpatial_chartAt] using
      (contMDiffOn_chart_symm (I:=𝓘(ℝ,SpatialCoordinates)) (n:=∞) (x:=q.out))
  have hd := hf (hyperbolicSpatialChart.symm <| kernelQuotientChart q q) |>.comp _
    <| hs.contMDiffAt <| hyperbolicSpatialChart.open_target.mem_nhds (kernelQuotientChart q |>.map_source hq).1
  have hdc : ContDiffAt ℝ ∞ (fun p=>f <| kernelQuotientChart q |>.symm p)
      <| kernelQuotientChart q q := by
    rw [show (fun p=>f <| kernelQuotientChart q |>.symm p)=
      (fun p=>f <| integralOrbitProjection globalKubotaKernel <| hyperbolicSpatialChart.symm p) by
      funext p
      rw [kernelQuotientChart_symm]]
    exact hd.contDiffAt
  have hc : ContinuousAt f q := by
    apply hdc.continuousAt.comp
      (kernelQuotientChart q |>.continuousOn.continuousAt
        <| kernelQuotientChart q |>.open_source.mem_nhds hq) |>.congr
    filter_upwards [(kernelQuotientChart q).open_source.mem_nhds hq] with r hr
    exact congrArg f <| kernelQuotientChart q |>.left_inv hr
  rw [contMDiffAt_iff]
  refine ⟨hc,?_⟩
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.range_id,
    kernelSpatial_chartAt,chartAt_self_eq,OpenPartialHomeomorph.refl_apply,Function.comp_def,id_eq] using (hdc.contDiffWithinAt (s:=Set.univ))

variable (M : CubicKubota.levelTwo)

lemma kernelSource_comp_contMDiff (f : KernelQuotient→ℂ)
    (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ fun q=>f <| kernelSourceAction M q := by
  apply kernel_contMDiff_of_lift
  exact hf.comp kernelProjection_contMDiff |>.comp <| hyperbolicAction_contMDiff <| sourceComplexMatrix M

def kernelSourceTest (f : kernelSmoothTests) : kernelSmoothTests :=
  ⟨fun q=>f.1 <| kernelSourceAction M q,kernelSource_comp_contMDiff M f.1 f.2.1,
    f.2.2.comp_homeomorph <| kernelSourceHomeomorph M⟩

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
      <| sourceComplexMatrix M•euclideanToHyperbolic p)=
    f.1 (integralOrbitProjection globalKubotaKernel
      <| euclideanToHyperbolic <| euclideanAction (sourceComplexMatrix M) p)
  rw [euclideanAction,euclideanToHyperbolic_coordinates]

lemma kernelSourceTest_energyDensity (w : HyperbolicSpace) :
    kernelTestEnergyDensity (kernelSourceTest M f) w=
      kernelTestEnergyDensity f (sourceComplexMatrix M•w) := by
  have hp := hyperbolicHeight_pos w
  have he : hyperbolicEuclideanCoordinates (sourceComplexMatrix M•w)=
      euclideanAction (sourceComplexMatrix M) (hyperbolicEuclideanCoordinates w) := by
    rw [euclideanAction,euclideanToHyperbolic_coordinates]
  have hR := hyperbolic_cotangent_energy_comp (sourceComplexMatrix M)
    (fun p =>kernelTestField f p |>.re) (hyperbolicEuclideanCoordinates w) hp
    <| kernelTestField_re_contDiffAt f _ (euclideanAction_positive _ _) |>.differentiableAt <| by simp
  have hI := hyperbolic_cotangent_energy_comp (sourceComplexMatrix M)
    (fun p =>kernelTestField f p |>.im) (hyperbolicEuclideanCoordinates w) hp
    <| kernelTestField_im_contDiffAt f _ (euclideanAction_positive _ _) |>.differentiableAt <| by simp
  unfold kernelTestEnergyDensity euclideanScalarDirichletDensity
  rw [kernelSourceTest_field,he]
  apply congrArg₂ <;> assumption

lemma kernelSourceTest_quotientDensity (q : KernelQuotient) :
    kernelQuotientEnergyDensity (kernelSourceTest M f) q=
      kernelQuotientEnergyDensity f (kernelSourceAction M q) := by
  induction q using Quotient.inductionOn with
  | _ w => exact kernelSourceTest_energyDensity M f w

lemma kernelSourceTest_energy :
    kernelDirichletEnergy (kernelSourceTest M f)=kernelDirichletEnergy f := by
  unfold kernelDirichletEnergy
  simp_rw [kernelSourceTest_quotientDensity]
  exact kernelSourceAction_measurePreserving M |>.integral_comp
    (kernelSourceHomeomorph M).measurableEmbedding _

lemma kernelSourceTest_mass :
    kernelSmoothTestsToL2 (kernelSourceTest M f)=kernelSourcePullback M (kernelSmoothTestsToL2 f) := rfl

lemma kernelSourceTest_graph_norm :
    ‖kernelEnergyGraphCore <| kernelSourceTest M f‖=‖kernelEnergyGraphCore f‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [kernelEnergyGraphCore_norm_sq,kernelEnergyGraphCore_norm_sq,
    kernelSourceTest_energy,kernelSourceTest_mass,LinearIsometry.norm_map]

end

def kernelSourceEnergyPullback : KernelEnergyGraph→ₗᵢ[ℂ]KernelEnergyGraph :=
  kernelEnergyGraphCore.comp (kernelSourceTestLinear M) |>.extendOfIsometry
    kernelEnergyGraphCore_dense <| kernelSourceTest_graph_norm M

lemma kernelSourceEnergyPullback_core (f : kernelSmoothTests) :
    kernelSourceEnergyPullback M (kernelEnergyGraphCore f)=kernelEnergyGraphCore (kernelSourceTest M f) :=
  LinearMap.extendOfIsometry_eq (kernelEnergyGraphCore.comp <| kernelSourceTestLinear M)
    kernelEnergyGraphCore_dense (kernelSourceTest_graph_norm M) f

lemma kernelSourceEnergyPullback_mass (u : KernelEnergyGraph) :
    kernelEnergyMass (kernelSourceEnergyPullback M u)=kernelSourcePullback M (kernelEnergyMass u) := by
  apply congrFun (kernelEnergyGraphCore_dense.equalizer
    (kernelEnergyMass.continuous.comp (kernelSourceEnergyPullback M).continuous)
    (kernelSourcePullback M |>.continuous.comp kernelEnergyMass.continuous) ?_) u
  funext f
  change kernelEnergyMass (kernelSourceEnergyPullback M <| kernelEnergyGraphCore f)=
    kernelSourcePullback M (kernelEnergyMass <| kernelEnergyGraphCore f)
  rw [kernelSourceEnergyPullback_core,kernelEnergyMass_core,kernelEnergyMass_core,kernelSourceTest_mass]

end
open scoped MatrixGroups InnerProductSpace

variable (M : CubicKubota.levelTwo)

lemma kernelSourceEnergyPullback_inverse (u : KernelEnergyGraph) :
    kernelSourceEnergyPullback M (kernelSourceEnergyPullback M⁻¹ u)=u := by
  apply kernelEnergyMass_injective
  rw [kernelSourceEnergyPullback_mass,kernelSourceEnergyPullback_mass,
    kernelSourcePullback_comp,inv_mul_cancel,kernelSourcePullback_one]

lemma kernelSourceEnergyPullback_surjective :
    Function.Surjective <| kernelSourceEnergyPullback M :=
  fun u=>⟨kernelSourceEnergyPullback M⁻¹ u,kernelSourceEnergyPullback_inverse M u⟩

theorem kernelSource_variationalSolution (F : KernelQuotientL2) :
    kernelSourceEnergyPullback M (kernelVariationalSolution F)=
      kernelVariationalSolution (kernelSourcePullback M F) := by
  apply kernelVariationalSolution_unique
  intro v
  obtain ⟨w,rfl⟩ := kernelSourceEnergyPullback_surjective M v
  rw [←kernelEnergyGraph_inner,LinearIsometry.inner_map_map,
    kernelSourceEnergyPullback_mass,LinearIsometry.inner_map_map,kernelEnergyGraph_inner]
  exact kernelVariationalSolution_equation F w

theorem kernelSource_variationalResolvent (F : KernelQuotientL2) :
    kernelVariationalResolvent (kernelSourcePullback M F)=
      kernelSourcePullback M (kernelVariationalResolvent F) := by
  change kernelEnergyMass (kernelVariationalSolution <| kernelSourcePullback M F)=
    kernelSourcePullback M (kernelEnergyMass <| kernelVariationalSolution F)
  rw [←kernelSource_variationalSolution,kernelSourceEnergyPullback_mass]

theorem kernelSource_operatorGraph
    (F G : KernelQuotientL2) (hFG : (F,G)∈kernelEnergyLaplacian.graph) :
    (kernelSourcePullback M F,kernelSourcePullback M G)∈kernelEnergyLaplacian.graph := by
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hFG ⊢
  rw [←map_add,kernelSource_variationalResolvent,hFG]

theorem kernelSource_eigenvector (F : KernelQuotientL2)
    (eigenvalue : ℂ) (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelSourcePullback M F,eigenvalue • kernelSourcePullback M F)∈kernelEnergyLaplacian.graph := by
  simpa only [map_smul] using kernelSource_operatorGraph M F (eigenvalue • F) hF

end CubicEisenstein

section
open scoped MatrixGroups

namespace CubicKubota
open CubicEisenstein CubicJacobiGlobal

section
variable (p:Eis)

def cubeCuspHeightWeight (j:Fin 4) : ℂ :=
  ((𝒩 ⟮p⟯^((2*(j.val:ℝ)-3)/3)):ℝ)

lemma cubeCuspHeightWeight_zero :
    cubeCuspHeightWeight p 0=(Ideal.absNorm ⟮p⟯:ℂ)⁻¹ := by
  unfold cubeCuspHeightWeight
  generalize Ideal.absNorm ⟮p⟯ = n
  norm_num [Real.rpow_neg_one]

lemma cubeCuspHeightWeight_three :
    cubeCuspHeightWeight p 3=(Ideal.absNorm ⟮p⟯:ℂ) := by
  unfold cubeCuspHeightWeight
  generalize Ideal.absNorm ⟮p⟯ = n
  norm_num

end

variable (A:levelTwo) (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1)
  (hA:lambda^2∣(A:SL(2,Eis)) 0 0-1)
include hA

theorem actualCubeCuspPhaseSum_height :
    actualCubeCuspPhaseSum A p hp hprimary (cubeCuspHeightWeight p)=
      (Ideal.absNorm ⟮p⟯:ℂ)^2 := by
  have hq:(Ideal.absNorm ⟮p⟯:ℂ)≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _ |>.mpr <| finite_quotient_span hp.ne_zero)
  by_cases hc:p∣(A:SL(2,Eis)) 1 0
  · rw [actualCubeCuspPhaseSum_dvd A p hp hprimary hA hc,
      cubeCuspHeightWeight_zero]
    field_simp
  · rw [actualCubeCuspPhaseSum_coprime A p hp hprimary hA (hp.coprime_iff_not_dvd.mpr hc).symm,
      cubeCuspHeightWeight_zero,cubeCuspHeightWeight_three]
    field_simp
    ; ring

theorem actualCubeCuspPhaseSum_normalized :
    (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3 *
      actualCubeCuspPhaseSum A p hp hprimary (cubeCuspHeightWeight p)=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹ := by
  have hq:(Ideal.absNorm ⟮p⟯:ℂ)≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _ |>.mpr <| finite_quotient_span hp.ne_zero)
  rw [actualCubeCuspPhaseSum_height A p hp hprimary hA]
  field_simp

end CubicKubota

namespace CubicEisenstein

section
open CubicJacobiGlobal CubicKubota

variable (p:Eis)

def cubeDilationRoot : ℂ :=
  Classical.choose <| IsAlgClosed.exists_pow_nat_eq (eisEmbedding p^3) (by decide : 0<2)

lemma cubeDilationRoot_sq : cubeDilationRoot p^2=eisEmbedding p^3 :=
  Classical.choose_spec <| IsAlgClosed.exists_pow_nat_eq (eisEmbedding p^3) (by decide : 0<2)

variable (hp:p≠0)
include hp

lemma cubeDilationRoot_ne_zero : cubeDilationRoot p≠0 := by
  intro h
  have hs:=cubeDilationRoot_sq p
  rw [h,zero_pow <| by decide] at hs
  exact pow_ne_zero 3 (eisEmbedding_ne_zero hp) hs.symm

def cubeAverageMatrix (q:Eis) : SL(2,ℂ) :=
  complexDiagonal (cubeDilationRoot p)⁻¹ (inv_ne_zero <| cubeDilationRoot_ne_zero p hp) *
    complexTranslation (3*eisEmbedding q)

lemma cubeAverageMatrix_entries (q:Eis) :
    (cubeAverageMatrix p hp q : Matrix (Fin 2) (Fin 2) ℂ)=
      !![(cubeDilationRoot p)⁻¹,(cubeDilationRoot p)⁻¹*(3*eisEmbedding q);0,cubeDilationRoot p] := by
  unfold cubeAverageMatrix
  rw [Matrix.SpecialLinearGroup.coe_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [complexDiagonal, complexTranslation, Matrix.mul_apply, Fin.sum_univ_two]

lemma cubeAverageMatrix_add_multiple (q n:Eis) :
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
  rw [← he]
  field_simp

lemma cubeAverageMatrix_translate_one (q t:Eis)
    (ht:3*t=1-p^3) :
    cubeAverageMatrix p hp q*complexTranslation 1=
      complexTranslation 1*cubeAverageMatrix p hp (q+t) := by
  have ht':3*eisEmbedding t=1-eisEmbedding p^3:=by
    simpa only [map_mul,map_sub,map_one,map_ofNat,map_pow] using congrArg eisEmbedding ht
  have hz:=cubeDilationRoot_ne_zero p hp
  have he:=cubeDilationRoot_sq p
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, cubeAverageMatrix_entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, complexTranslation, map_add]
  field_simp
  linear_combination -ht'-he

variable (F:HyperbolicSpace→ℂ)

def cubeAverage (w:HyperbolicSpace) : ℂ :=
  (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3 *
    ∑' r:Eis⧸⟮p^3⟯,
      F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) • w)

lemma cubeAverage_summand_congr
    (hF:∀n:Eis,∀w:HyperbolicSpace,F (complexTranslation (3*eisEmbedding n) • w)=F w)
    (a b:Eis) (hab:p^3∣a-b) (w:HyperbolicSpace) :
    F (cubeAverageMatrix p hp a • w)=F (cubeAverageMatrix p hp b • w) := by
  obtain ⟨n,hn⟩:=hab
  rw [show a=b+p^3*n by linear_combination hn,cubeAverageMatrix_add_multiple,mul_smul,hF]

end
open CubicJacobiGlobal CubicKubota

variable (p:Eis) (hp:p≠0)

lemma cubeAverageMatrix_action (q:Eis)
    (z:ℂ) (v:ℝ) (hv:0<v) :
    cubeAverageMatrix p hp q • upperPoint z v hv =
      upperPoint ((z+3*eisEmbedding q)/eisEmbedding p^3)
        (v/‖eisEmbedding p‖^3) (div_pos hv <| pow_pos (norm_pos_iff.mpr <| eisEmbedding_ne_zero hp) 3) := by
  rw [cubeAverageMatrix,mul_smul,complexTranslation_action,complexDiagonal_action]
  apply upperPoint_congr
  · rw [inv_pow,cubeDilationRoot_sq]
    ring
  · rw [Complex.normSq_eq_norm_sq,norm_inv,inv_pow,show ‖cubeDilationRoot p‖^2=‖eisEmbedding p‖^3 by
        rw [←norm_pow,cubeDilationRoot_sq,norm_pow]]
    ring

theorem cubeAverage_period_one (hprimary:lambda^2∣p-1)
    (F:HyperbolicSpace→ℂ)
    (hF:∀n:Eis,∀w:HyperbolicSpace,F (complexTranslation (3*eisEmbedding n) • w)=F w)
    (hF1:∀w:HyperbolicSpace,F (complexTranslation 1 • w)=F w)
    (w:HyperbolicSpace) :
    cubeAverage p hp F (complexTranslation 1 • w)=cubeAverage p hp F w := by
  have hd:(3:Eis)∣1-p^3:=by
    simpa only [neg_sub] using dvd_neg.mpr <| three_dvd_primary_sub_one p hprimary |>.trans <| sub_one_dvd_pow_sub_one p 3
  obtain ⟨t,ht⟩:=hd
  let a:(Eis⧸⟮p^3⟯)≃(Eis⧸⟮p^3⟯):=
    { toFun:=fun r=>r+Ideal.Quotient.mk _ t
      invFun:=fun r=>r-Ideal.Quotient.mk _ t
      left_inv:=fun r=>add_sub_cancel_right r _
      right_inv:=fun r=>sub_add_cancel r _ }
  let f (r:Eis⧸⟮p^3⟯):=
    F <| cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) • w
  have hpoint (r:Eis⧸⟮p^3⟯):
      F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
        (complexTranslation 1 • w))=f (a r) := by
    rw [←mul_smul,cubeAverageMatrix_translate_one p hp _ t ht.symm,mul_smul,hF1]
    apply cubeAverage_summand_congr p hp F hF
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
    rw [map_add,GaussianShiftedPartition.representative_spec,
      GaussianShiftedPartition.representative_spec]
    rfl
  unfold cubeAverage
  congr 1
  exact Eq.trans (tsum_congr hpoint) <| a.tsum_eq f

end CubicEisenstein

end
open scoped MatrixGroups Pointwise

namespace CubicEisenstein

section
variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)

def integralCoverMap :
    IntegralOrbitQuotient H→IntegralOrbitQuotient K :=
  Quotient.map' id <| by
    rintro w u ⟨M,hM⟩
    exact ⟨Subgroup.inclusion hHK M,hM⟩

lemma integralCoverMap_projection (w : HyperbolicSpace) :
    integralCoverMap hHK (integralOrbitProjection H w)=integralOrbitProjection K w := rfl

lemma integralCoverMap_measurable :
    Measurable <| integralCoverMap hHK := by
  exact measurable_integralOrbitProjection K

lemma integralCoverMap_continuous :
    Continuous <| integralCoverMap hHK := continuous_id.quotient_map' _

end

section
variable (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))

abbrev IntegralCoverCosets := K ⧸ H.subgroupOf K

section
variable (q : IntegralCoverCosets H K)

def integralCoverRep : K := q.out

def integralCoverSheet : Set HyperbolicSpace :=
  (fun w=>integralCoverRep H K q • w) ⁻¹' hyperbolicFundamentalSet K

end

def integralCoverDomain : Set HyperbolicSpace :=
  ⋃q : IntegralCoverCosets H K,integralCoverSheet H K q

lemma integralCoverSheet_measurable (q : IntegralCoverCosets H K) :
    MeasurableSet <| integralCoverSheet H K q :=
  (measurable_const_smul <| integralCoverRep H K q) <| hyperbolicFundamentalSet_measurable K

lemma integralCoverDomain_measurable [H.IsFiniteRelIndex K] :
    MeasurableSet <| integralCoverDomain H K := by
  exact MeasurableSet.iUnion <| integralCoverSheet_measurable H K

end

lemma fundamental_reduction_unique (K : Subgroup (SL(2,ActualEisensteinCubic.O))) (hK : K≤CubicKubota.levelThree)
    (r s : K) (w : HyperbolicSpace) (hr : r•w∈hyperbolicFundamentalSet K)
    (hs : s•w∈hyperbolicFundamentalSet K) : r=s := by
  have he : s•w=r•w := by
    simpa only [mul_smul,inv_smul_smul] using (hyperbolicFundamentalSet_orbit_unique K (r•w) hr (s*r⁻¹)
      <| by simpa only [mul_smul,inv_smul_smul] using hs)
  exact inv_mul_eq_one.mp <| subgroup_action_free K hK _ w <| by rw [mul_smul,he,inv_smul_smul]

lemma integralCoverSheet_pairwiseDisjoint (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))
    (hK : K≤CubicKubota.levelThree) : Pairwise fun q r=>Disjoint (integralCoverSheet H K q) <| integralCoverSheet H K r := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro w hwq hwr
  have he := fundamental_reduction_unique K hK (integralCoverRep H K q)
    (integralCoverRep H K r) w hwq hwr
  apply hqr
  exact Quotient.out_injective he

section
variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)

lemma integralCoverRep_mul_projection (q : IntegralCoverCosets H K) (h : H) :
    ((integralCoverRep H K q*Subgroup.inclusion hHK h : K) : IntegralCoverCosets H K)=q := by
  rw [QuotientGroup.mk_mul_of_mem _ <| show Subgroup.inclusion hHK h∈H.subgroupOf K from h.property]
  exact QuotientGroup.out_eq' q

lemma integralCover_inclusion_smul (h : H) (w : HyperbolicSpace) :
    Subgroup.inclusion hHK h•w=h•w := rfl

end

private lemma mul_smul_mem_set_iff {G X : Type*} [Monoid G] [MulAction G X]
    (a b : G) (w v : X) (hv : v = b • w) (S : Set X) :
    a • v ∈ S ↔ (a * b) • w ∈ S := by
  rw [hv, mul_smul]

private lemma mem_integralCoverSheet (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))
    (q : IntegralCoverCosets H K) (w : HyperbolicSpace) :
    w ∈ integralCoverSheet H K q ↔
      integralCoverRep H K q • w ∈ hyperbolicFundamentalSet K := Iff.rfl

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
include hHK

lemma integralCoverSheet_membership (q : IntegralCoverCosets H K) (h : H) (w : HyperbolicSpace) :
    h•w∈integralCoverSheet H K q ↔
      (integralCoverRep H K q*Subgroup.inclusion hHK h)•w∈hyperbolicFundamentalSet K := mem_integralCoverSheet H K q (h • w) |>.trans
    <| mul_smul_mem_set_iff (integralCoverRep H K q) (Subgroup.inclusion hHK h)
      w (h • w) (integralCover_inclusion_smul hHK h w).symm <| hyperbolicFundamentalSet K

lemma integralCoverDomain_covers (w : HyperbolicSpace) :
    ∃h : H,h•w∈integralCoverDomain H K := by
  obtain ⟨k,hk⟩ := hyperbolicFundamentalSet_covers K w
  let q : IntegralCoverCosets H K := k
  let r := integralCoverRep H K q
  have hr :=
    QuotientGroup.eq.mp <| QuotientGroup.out_eq' q
  let h : H := ⟨((r⁻¹*k:K):SL(2,ActualEisensteinCubic.O)),hr⟩
  have hin : Subgroup.inclusion hHK h=r⁻¹*k := rfl
  refine ⟨h,Set.mem_iUnion.mpr ⟨q,?_⟩⟩
  apply integralCoverSheet_membership hHK q h w |>.mpr
  rw [hin,mul_inv_cancel_left]
  exact hk

lemma integralCoverDomain_unique (hK : K≤CubicKubota.levelThree) (w : HyperbolicSpace)
    (h1 h2 : H) (hh1 : h1•w∈integralCoverDomain H K)
    (hh2 : h2•w∈integralCoverDomain H K) : h1=h2 := by
  obtain ⟨q1,hq1⟩ := Set.mem_iUnion.mp hh1
  obtain ⟨q2,hq2⟩ := Set.mem_iUnion.mp hh2
  have he : integralCoverRep H K q1*Subgroup.inclusion hHK h1=
      integralCoverRep H K q2*Subgroup.inclusion hHK h2 := by
    apply fundamental_reduction_unique K hK _ _ w
    · exact integralCoverSheet_membership hHK q1 h1 w |>.mp hq1
    · exact integralCoverSheet_membership hHK q2 h2 w |>.mp hq2
  have hqeq : q1=q2 := by
    have hproj := congrArg (fun k : K=>(k : IntegralCoverCosets H K)) he
    rw [integralCoverRep_mul_projection hHK q1 h1,
      integralCoverRep_mul_projection hHK q2 h2] at hproj
    exact hproj
  subst q2
  exact Subgroup.inclusion_injective hHK <| mul_left_cancel he

theorem integralCoverDomain_isFundamentalDomain (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] :
    IsFundamentalDomain H (integralCoverDomain H K) hyperbolicVolume := by
  apply IsFundamentalDomain.mk' (integralCoverDomain_measurable H K).nullMeasurableSet
  intro w
  obtain ⟨h,hh⟩ := integralCoverDomain_covers hHK w
  exact ⟨h,hh,fun g hg=>integralCoverDomain_unique hHK hK w g h hg hh⟩

end CubicEisenstein

end OAI

namespace OAI.CubicEisenstein
open MeasureTheory
open scoped Topology Classical
open ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section
open scoped MatrixGroups Pointwise ENNReal InnerProductSpace

lemma integralCoverSheet_measure (H K : Subgroup (SL(2,ActualEisensteinCubic.O))) (q : IntegralCoverCosets H K)
    (S : Set <| IntegralOrbitQuotient K) (hS : MeasurableSet S) :
    hyperbolicVolume ((integralOrbitProjection K) ⁻¹' S ∩ integralCoverSheet H K q)=
      integralQuotientVolume K S := by
  have he : (integralOrbitProjection K) ⁻¹' S ∩ integralCoverSheet H K q=
      (integralCoverRep H K q • ·) ⁻¹'
        ((integralOrbitProjection K) ⁻¹' S ∩ hyperbolicFundamentalSet K) := by
    ext w
    change integralOrbitProjection K w∈S ∧ integralCoverRep H K q•w∈hyperbolicFundamentalSet K ↔
      integralOrbitProjection K (integralCoverRep H K q•w)∈S ∧
        integralCoverRep H K q•w∈hyperbolicFundamentalSet K
    rw [integralSubgroup_smul,integralOrbitProjection_eq]
  rw [he,measure_preimage_smul,
    integralQuotientVolume,Measure.map_apply (measurable_integralOrbitProjection K) hS,
    Measure.restrict_apply <| measurable_integralOrbitProjection K hS]

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
  (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
include hK

theorem integralCoverMap_measure :
    Measure.map (integralCoverMap hHK) (integralQuotientVolume H)=
      (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  rw [←integralQuotientVolume_independent H (hHK.trans hK) (integralCoverDomain H K)
    <| integralCoverDomain_isFundamentalDomain hHK hK,
    Measure.map_map (integralCoverMap_measurable hHK) <| measurable_integralOrbitProjection H]
  change Measure.map (integralOrbitProjection K) (hyperbolicVolume.restrict <| integralCoverDomain H K)=_
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_integralOrbitProjection K) hS,
    Measure.restrict_apply <| measurable_integralOrbitProjection K hS,Measure.smul_apply,smul_eq_mul,
    integralCoverDomain,Set.inter_iUnion, measure_iUnion]
  · simp_rw [integralCoverSheet_measure H K _ S hS]
    rw [tsum_fintype]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
    rw [Subgroup.relIndex,Subgroup.index,Nat.card_eq_fintype_card]
  · intro q r hqr
    exact integralCoverSheet_pairwiseDisjoint H K hK hqr |>.mono Set.inter_subset_right Set.inter_subset_right
  · intro q
    exact measurable_integralOrbitProjection K hS |>.inter <| integralCoverSheet_measurable H K q

lemma integralCoverMap_measurePreserving :
    MeasurePreserving (integralCoverMap hHK) (integralQuotientVolume H)
      <| (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K :=
  ⟨integralCoverMap_measurable hHK,integralCoverMap_measure hHK hK⟩

end

section
open scoped MatrixGroups Pointwise ENNReal InnerProductSpace InnerProduct

section

abbrev IntegralQuotientL2 (H : Subgroup (SL(2,ActualEisensteinCubic.O))) :=
  Lp ℂ 2 <| integralQuotientVolume H

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
  (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]

def integralCoverPullback :
    IntegralQuotientL2 K→L[ℂ]IntegralQuotientL2 H :=
  Lp.compMeasurePreservingₗᵢ ℂ (integralCoverMap hHK)
    (integralCoverMap_measurePreserving hHK hK) |>.toContinuousLinearMap.comp
      <| dominatedComplexL2 (by simp : (H.relIndex K:ℝ≥0∞)≠⊤) le_rfl

theorem integralCoverPullback_ae (F : IntegralQuotientL2 K) :
    integralCoverPullback hHK hK F=ᵐ[integralQuotientVolume H]
      fun q=>F <| integralCoverMap hHK q := by
  have hm := integralCoverMap_measurePreserving hHK hK
  exact Lp.coeFn_compMeasurePreserving _ hm |>.trans
    <| hm.quasiMeasurePreserving.ae_eq_comp <| dominatedComplexL2_ae
      (by simp : (H.relIndex K:ℝ≥0∞)≠⊤)
      (le_rfl : (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K≤
        (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K) F

theorem integralCoverPullback_norm_le (F : IntegralQuotientL2 K) :
    ‖integralCoverPullback hHK hK F‖≤(H.relIndex K:ℝ)^((1:ℝ)/2)*‖F‖ := by
  change ‖Lp.compMeasurePreserving (integralCoverMap hHK)
    (integralCoverMap_measurePreserving hHK hK)
    <| dominatedComplexL2 (by simp : (H.relIndex K:ℝ≥0∞)≠⊤) le_rfl F‖≤_
  rw [Lp.norm_compMeasurePreserving]
  simpa only [ENNReal.toReal_natCast] using dominatedComplexL2_norm_le
    (by simp : (H.relIndex K:ℝ≥0∞)≠⊤)
    (le_rfl : (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K≤
      (H.relIndex K:ℝ≥0∞) • integralQuotientVolume K) F

def integralCoverTrace :
    IntegralQuotientL2 H→L[ℂ]IntegralQuotientL2 K :=
  ContinuousLinearMap.adjoint <| integralCoverPullback hHK hK

theorem integralCoverTrace_pairing
    (F : IntegralQuotientL2 K) (G : IntegralQuotientL2 H) :
    ⟪F,integralCoverTrace hHK hK G⟫_ℂ=⟪integralCoverPullback hHK hK F,G⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem integralCoverPullback_opNorm_le :
    ‖integralCoverPullback hHK hK‖≤(H.relIndex K:ℝ)^((1:ℝ)/2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ <| Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact integralCoverPullback_norm_le hHK hK

theorem integralCoverTrace_opNorm_le :
    ‖integralCoverTrace hHK hK‖≤(H.relIndex K:ℝ)^((1:ℝ)/2) := by
  rw [integralCoverTrace,ContinuousLinearMap.adjoint.norm_map]
  exact integralCoverPullback_opNorm_le hHK hK

end

variable (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))

def integralCoverFiberPoint
    (q : IntegralCoverCosets H K) (w : HyperbolicSpace) : IntegralOrbitQuotient H :=
  Quotient.liftOn' q (fun r : K=>integralOrbitProjection H <| r⁻¹•w) <| by
    intro a b hab
    have hh : b⁻¹*a∈H.subgroupOf K := by
      have h : a⁻¹*b∈H.subgroupOf K := QuotientGroup.leftRel_apply.mp hab
      simpa only [mul_inv_rev,inv_inv] using H.subgroupOf K |>.inv_mem h
    apply Quotient.sound
    refine ⟨⟨((b⁻¹*a:K):SL(2,ActualEisensteinCubic.O)),hh⟩,?_⟩
    change (b⁻¹*a)•(a⁻¹•w)=b⁻¹•w
    simp only [mul_smul,smul_inv_smul]

lemma integralCoverFiberPoint_mk (r : K) (w : HyperbolicSpace) :
    integralCoverFiberPoint H K r w=integralOrbitProjection H (r⁻¹•w) := rfl

section
variable (q : IntegralCoverCosets H K)

lemma integralCoverFiberPoint_rep (w : HyperbolicSpace) :
    integralCoverFiberPoint H K q w=
      integralOrbitProjection H ((integralCoverRep H K q)⁻¹•w) := by
  conv_lhs => rw [←QuotientGroup.out_eq' q]
  rfl

lemma integralCoverFiberPoint_smul (k : K) (w : HyperbolicSpace) :
    integralCoverFiberPoint H K (k•q) (k•w)=integralCoverFiberPoint H K q w := by
  induction q using Quotient.inductionOn with
  | _ r =>
    change integralOrbitProjection H ((k*r)⁻¹•(k•w))=integralOrbitProjection H (r⁻¹•w)
    rw [mul_inv_rev,mul_smul,inv_smul_smul]

lemma integralCoverFiberPoint_measurable : Measurable <| integralCoverFiberPoint H K q := by
  rw [funext <| integralCoverFiberPoint_rep H K q]
  exact measurable_integralOrbitProjection H |>.comp <| measurable_const_smul _

end

variable [H.IsFiniteRelIndex K] (f : IntegralOrbitQuotient H→ℂ)

def integralCoverTraceLift (w : HyperbolicSpace) : ℂ :=
  letI : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  ∑q : IntegralCoverCosets H K,f (integralCoverFiberPoint H K q w)

lemma integralCoverTraceLift_smul (k : K) (w : HyperbolicSpace) :
    integralCoverTraceLift H K f (k•w)=integralCoverTraceLift H K f w := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  unfold integralCoverTraceLift
  rw [←MulAction.bijective k |>.sum_comp fun q=>f <| integralCoverFiberPoint H K q <| k•w]
  simp only [integralCoverFiberPoint_smul]

def integralCoverTraceFunction : IntegralOrbitQuotient K→ℂ :=
  Quotient.lift (integralCoverTraceLift H K f) <| by
    rintro w u ⟨k,rfl⟩
    exact integralCoverTraceLift_smul H K f k w |>.symm

lemma integralCoverTraceFunction_measurable (hf : Measurable f) :
    Measurable <| integralCoverTraceFunction H K f := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  apply measurable_from_quotient.mpr
  change Measurable <| integralCoverTraceLift H K f
  unfold integralCoverTraceLift
  exact Finset.measurable_sum Finset.univ fun q _=>hf.comp <| integralCoverFiberPoint_measurable H K q

end

section
open scoped MatrixGroups Pointwise ENNReal

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))} (e : H≃*J) (g : SL(2,ℂ))

def IntegralCoverIntertwines : Prop :=
  ∀h : H,g*integralComplexMatrix (h:SL(2,ActualEisensteinCubic.O))=
    integralComplexMatrix (e h:SL(2,ActualEisensteinCubic.O))*g

variable (he : IntegralCoverIntertwines e g)
include he

lemma integralCoverIntertwines_action
    (h : H) (w : HyperbolicSpace) : g•(h•w)=e h•(g•w) := by
  rw [integralSubgroup_smul,integralSubgroup_smul,←mul_smul,he, mul_smul]

lemma integralCoverIntertwines_inverse :
    IntegralCoverIntertwines e.symm g⁻¹ := by
  intro j
  have hh := he <| e.symm j
  rw [e.apply_symm_apply] at hh
  have hh' := congrArg (g⁻¹*·*g⁻¹) hh
  simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,mul_inv_cancel,mul_one] using hh'.symm

def integralConjugateMap :
    IntegralOrbitQuotient H→IntegralOrbitQuotient J :=
  Quotient.map' (fun w=>g•w) <| by
    rintro w u ⟨h,rfl⟩
    exact ⟨e h,integralCoverIntertwines_action e g he h w |>.symm⟩

lemma integralConjugateMap_projection (w : HyperbolicSpace) :
    integralConjugateMap e g he (integralOrbitProjection H w)=
      integralOrbitProjection J (g•w) := rfl

lemma integralConjugateMap_measurable :
    Measurable <| integralConjugateMap e g he := by
  exact measurable_integralOrbitProjection J |>.comp <| measurable_const_smul g

lemma integralConjugateMap_continuous :
    Continuous <| integralConjugateMap e g he :=
  continuous_hyperbolic_action g |>.quotient_map' _

lemma integralConjugateMap_inverse (q : IntegralOrbitQuotient H) :
    integralConjugateMap e.symm g⁻¹ (integralCoverIntertwines_inverse e g he)
      (integralConjugateMap e g he q)=q := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change integralOrbitProjection H (g⁻¹•(g•w))=integralOrbitProjection H w
    rw [inv_smul_smul]

def integralConjugateHomeomorph :
    IntegralOrbitQuotient H≃ₜIntegralOrbitQuotient J where
  toFun := integralConjugateMap e g he
  invFun := integralConjugateMap e.symm g⁻¹ <| integralCoverIntertwines_inverse e g he
  left_inv := integralConjugateMap_inverse e g he
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ w =>
      change integralOrbitProjection J (g•(g⁻¹•w))=integralOrbitProjection J w
      rw [smul_inv_smul]
  continuous_toFun := integralConjugateMap_continuous e g he
  continuous_invFun := integralConjugateMap_continuous e.symm g⁻¹ _

variable (hH : H≤CubicKubota.levelThree)
include hH

lemma integralConjugate_fundamentalDomain :
    IsFundamentalDomain J ((g•·) '' hyperbolicFundamentalSet H)
      hyperbolicVolume := by
  apply hyperbolicFundamentalSet_isFundamentalDomain H hH |>.image_of_equiv
    (MulAction.toPerm g)
    (show Measure.QuasiMeasurePreserving (MulAction.toPerm g).symm
      hyperbolicVolume hyperbolicVolume from
      (measurePreserving_smul g⁻¹ hyperbolicVolume).quasiMeasurePreserving)
    e.symm.toEquiv
  intro j w
  change g•(e.symm j•w)=j•(g•w)
  simpa only [e.apply_symm_apply] using integralCoverIntertwines_action e g he (e.symm j) w

variable (hJ : J≤CubicKubota.levelThree)
include hJ

theorem integralConjugateMap_measurePreserving :
    MeasurePreserving (integralConjugateMap e g he) (integralQuotientVolume H)
      <| integralQuotientVolume J := by
  refine ⟨integralConjugateMap_measurable e g he,?_⟩
  have hmap := measurePreserving_smul g hyperbolicVolume |>.restrict_image_emb
    (measurableEmbedding_const_smul g) <| hyperbolicFundamentalSet H
  change Measure.map (integralConjugateMap e g he)
    (Measure.map (integralOrbitProjection H) <| hyperbolicVolume.restrict <| hyperbolicFundamentalSet H)=_
  rw [Measure.map_map (integralConjugateMap_measurable e g he) <| measurable_integralOrbitProjection H]
  change Measure.map (integralOrbitProjection J ∘ (g•·))
    (hyperbolicVolume.restrict <| hyperbolicFundamentalSet H)=_
  rw [←Measure.map_map (measurable_integralOrbitProjection J) <| measurable_const_smul g,hmap.map_eq]
  exact integralQuotientVolume_independent J hJ _ <| integralConjugate_fundamentalDomain e g he hH

def integralConjugatePullback :
    Lp ℂ 2 (integralQuotientVolume J)→ₗᵢ[ℂ]Lp ℂ 2 (integralQuotientVolume H) :=
  Lp.compMeasurePreservingₗᵢ ℂ (integralConjugateMap e g he)
    <| integralConjugateMap_measurePreserving e g he hH hJ

theorem integralConjugatePullback_ae (F : Lp ℂ 2 <| integralQuotientVolume J) :
    integralConjugatePullback e g he hH hJ F=ᵐ[integralQuotientVolume H]
      fun q=>F <| integralConjugateMap e g he q :=
  Lp.coeFn_compMeasurePreserving F <| integralConjugateMap_measurePreserving e g he hH hJ

end

section
open scoped MatrixGroups
open CubicKubota EisensteinCuspModThree

lemma scaled_cusp_periodic_upper
    (F : HyperbolicSpace→ℂ) (v : ℝ) (hv : 0<v)
    (hp : ∀n : ActualEisensteinCubic.O,∀z : ℂ,
      F (upperPoint (3*(z+3*eisEmbedding n)) v hv)=F (upperPoint (3*z) v hv))
    (T : SL(2,ActualEisensteinCubic.O)) (hT : T 1 0=0) (n : ActualEisensteinCubic.O) (z : ℂ) :
    F (integralComplexMatrix T • upperPoint (3*(z+3*eisEmbedding n)) v hv)=
      F (integralComplexMatrix T • upperPoint (3*z) v hv) := by
  rw [integral_upper_triangular_action T hT,integral_upper_triangular_action T hT]
  have hleft : eisEmbedding (T 0 0)^2*(3*(z+3*eisEmbedding n))+
      eisEmbedding (T 0 0*T 0 1)=
      3*(eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)/3+
        3*eisEmbedding (T 0 0^2*n)) := by
    simp only [map_mul,map_pow]
    ring
  grind

variable (M : SL(2,ActualEisensteinCubic.O)) (v : ℝ) (hv : 0<v)

theorem sourceCusp_scaled_periodic (n : ActualEisensteinCubic.O) (z : ℂ) :
    cubicSourceResidualFunction (integralComplexMatrix M •
      upperPoint (3*(z+3*eisEmbedding n)) v hv)=
    cubicSourceResidualFunction (integralComplexMatrix M • upperPoint (3*z) v hv) := by
  obtain ⟨G,j,T,hT,_,_,hM⟩ := three_cusp_decomposition M
  have he (w : HyperbolicSpace) : cubicSourceResidualFunction (integralComplexMatrix M • w)=
      levelTwoComplexCharacter G*cubicSourceResidualFunction
        (integralComplexMatrix (cuspRepresentative j) • (integralComplexMatrix T • w)) := by
    rw [hM,map_mul,map_mul,mul_smul,mul_smul,cubicSourceResidualFunction_automorphy]
  exact Eq.trans
    (he _)
    (Eq.trans
      (congrArg (levelTwoComplexCharacter G*·)
        <| scaled_cusp_periodic_upper
          (fun w=>cubicSourceResidualFunction <| integralComplexMatrix (cuspRepresentative j) • w)
          v hv (sourceCuspRepresentative_periodic j v hv) T hT n z)
      (he _).symm)

lemma sourceCusp_scaled_continuous :
    Continuous fun z : ℂ=>cubicSourceResidualFunction
      <| integralComplexMatrix M • upperPoint (3*z) v hv := by
  let c : ℂ→UpperCoordinates := fun z=>⟨(3*z,v),hv⟩
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_id |>.prodMk continuous_const
  have ht := continuous_translatedUpperCoordinates (integralComplexMatrix M) |>.comp hc
  exact cubicSourceResidualFunction_continuous.comp <| by
    simpa only [Function.comp_def,c] using ht

end
open scoped MatrixGroups

theorem period_integral_eisenstein_affine (f : ℂ→ℂ) (hf : Measurable f)
    (hp : ∀n : ActualEisensteinCubic.O,∀z : ℂ,f (z+3*eisEmbedding n)=f z) (b : ActualEisensteinCubic.O) (hb : b≠0) (c : ℂ) :
    (∫z in periodDomain,f (eisEmbedding b*z+c))=∫z in periodDomain,f z := by
  rw [period_integral_eisenstein_mul (fun z=>f <| z+c) (hf.comp (continuous_id.add continuous_const).measurable) (by
    intro n z
    rw [show z+3*eisEmbedding n+c=z+c+3*eisEmbedding n by ring,hp]) b hb]
  simpa only [add_comm] using period_integral_translation f hp c

variable (T : SL(2,ℂ)) (hT : T 1 0=0)
include hT

lemma complex_upper_triangular_bottom_ne_zero : T 1 1≠0 := by
  have hdet : T 0 0*T 1 1=1 := by
    simpa only [Matrix.det_fin_two,hT,mul_zero,sub_zero] using T.property
  intro hz
  rw [hz,mul_zero] at hdet
  exact zero_ne_one hdet

lemma complex_upper_triangular_action (z : ℂ) (v : ℝ) (hv : 0<v) :
    T • upperPoint z v hv=
      upperPoint ((T 0 0*z+T 0 1)/T 1 1) (v/‖T 1 1‖^2)
        (div_pos hv <| sq_pos_of_ne_zero <| norm_ne_zero_iff.mpr
          <| complex_upper_triangular_bottom_ne_zero T hT) := by
  have hd := complex_upper_triangular_bottom_ne_zero T hT
  have hs : star (T 1 1)≠0 := by
    intro hz
    apply hd
    simpa only [star_star,star_zero] using congrArg star hz
  have hprod : T 1 1*star (T 1 1)=((‖T 1 1‖^2:ℝ):ℂ) := by
    simpa only [Complex.star_def,Complex.normSq_eq_norm_sq] using Complex.mul_conj <| T 1 1
  rw [mobius_upperPoint]
  apply upperPoint_congr
  · simp only [hT,zero_mul,zero_add,star_zero,mul_zero,add_zero,norm_zero]
    norm_num only [zero_pow,mul_zero,add_zero]
    grind
  · simp_all

end OAI.CubicEisenstein
