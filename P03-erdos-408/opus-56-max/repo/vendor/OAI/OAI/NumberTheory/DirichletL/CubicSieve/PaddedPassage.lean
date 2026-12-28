module

public import OAI.NumberTheory.DirichletL.Eisenstein.LocalCutoffs
public import OAI.NumberTheory.DirichletL.MeanSquare.HarmonicAggregation

@[expose] public noncomputable section

namespace OAI

open AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal RingOfIntegers Set

open scoped Topology SchwartzMap

namespace SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

variable (R : ℝ)

def firstFrequencyDisk : Finset O :=
  (ShortDraftLatticeCount.rowNormBall ⌈R⌉₊).filter (fun h=>‖eisEmbedding h‖^2≤R)

lemma mem_firstFrequencyDisk (h:O) :
    h∈firstFrequencyDisk R ↔ ‖eisEmbedding h‖^2≤R := by
  constructor
  · exact fun hh=>(Finset.mem_filter.mp hh).2
  · intro hh
    apply Finset.mem_filter.mpr
    refine ⟨?_,hh⟩
    apply ShortDraftLatticeCount.mem_rowNormBall_of_absNorm_le
    rw [eisEmbedding_norm_sq_eq_absNorm_span] at hh
    exact_mod_cast hh.trans (Nat.le_ceil R)

end SecondPassArithmetic

namespace CubicEisenstein

open scoped LineDeriv

lemma euclideanCoordinateVector_eq_basis (j) :
    euclideanCoordinateVector j=EuclideanSpace.basisFun (Fin 3) ℝ j := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

lemma schwartz_toL2_norm_sq (g : 𝓢(EuclideanSpatial,ℂ)) :
    ‖g.toLp 2 volume‖^2=∫p,‖g p‖^2 := by
  calc
    _=_ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = _ := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [g.coeFn_toLp 2 volume] with p hp
      rw [hp,real_inner_self_eq_norm_sq]

section
variable (χ : PositiveChartCutoff) (f : kernelSmoothTests)

section
variable (p : EuclideanSpatial)

def kernelLocalizedDensity  :=
  ‖kernelLocalizedField χ f p‖^2+∑j : Fin 3,‖fderiv ℝ (kernelLocalizedField χ f) p
    (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2

lemma kernelLocalizedDensity_eq_schwartz :
    kernelLocalizedDensity χ f p=‖kernelLocalizedSchwartz χ f p‖^2+
      ∑j : Fin 3,‖(∂_{euclideanCoordinateVector j} (kernelLocalizedSchwartz χ f)) p‖^2 := by
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,euclideanCoordinateVector_eq_basis,
    fun χ f => rfl]
  rfl

end

lemma kernelLocalizedDensity_integrable :
    Integrable (kernelLocalizedDensity χ f) volume := by
  change Integrable (fun p => kernelLocalizedDensity χ f p) volume
  simp_rw [kernelLocalizedDensity_eq_schwartz]
  exact ((kernelLocalizedSchwartz χ f).memLp 2 volume).norm.integrable_sq.add
    (integrable_finsetSum _ (fun j _ =>
      ((∂_{euclideanCoordinateVector j} (kernelLocalizedSchwartz χ f)).memLp 2 volume).norm.integrable_sq))

lemma kernelLocalizedH1_norm_sq :
    ‖kernelLocalizedH1 χ f‖^2=∫p,kernelLocalizedDensity χ f p := by
  rw [euclideanH1_norm_sq,kernelLocalizedH1_embedding,PiLp.norm_sq_eq_of_L2]
  simp_rw [kernelLocalizedH1_gradient,schwartz_toL2_norm_sq,kernelLocalizedDensity_eq_schwartz]
  rw [integral_add (((kernelLocalizedSchwartz χ f).memLp 2 volume).norm.integrable_sq)
    (integrable_finsetSum _ (fun j _ =>
      ((∂_{euclideanCoordinateVector j} (kernelLocalizedSchwartz χ f)).memLp 2 volume).norm.integrable_sq)),
    integral_finsetSum _ (fun j _ =>
      ((∂_{euclideanCoordinateVector j} (kernelLocalizedSchwartz χ f)).memLp 2 volume).norm.integrable_sq)]

section
variable (p : EuclideanSpatial)

lemma kernelLocalizedDensity_zero (hp : p∉tsupport χ.func) : kernelLocalizedDensity χ f p=0 := by
  have hz : kernelLocalizedField χ f=ᶠ[𝓝 p]0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    simp only [kernelLocalizedField,hq,Pi.zero_apply,zero_smul]
  simp only [kernelLocalizedDensity,hz.self_of_nhds,hz.fderiv_eq,fderiv_zero,
    Pi.zero_apply,_root_.zero_apply,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero]

lemma kernelLocalizedDensity_le (hp : 0<p 2) (M D A)
    (hM : χ.func p ^2≤M)
    (hD : ∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤D)
    (hA : χ.func p ^2≤A* p 2 ^2) :
    kernelLocalizedDensity χ f p≤
      (M+2*D)*‖kernelTestField f p‖^2+
        2*A*kernelTestEnergyDensity f (euclideanToHyperbolic p) := by
  have he := show p 2 ^2* ∑j : Fin 3,‖fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤ 2* χ.func p ^2*kernelTestEnergyDensity f (euclideanToHyperbolic p)+ 2* p 2 ^2*(∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2)*‖kernelTestField f p‖^2 by
      rw [show kernelTestEnergyDensity f (euclideanToHyperbolic p)= p 2 ^2*∑j : Fin 3,‖fderiv ℝ (kernelTestField f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 by
          rw [kernelTestEnergyDensity_eq_partials]
          have hc := hyperbolicEuclideanCoordinates_toHyperbolic p hp
          simp only [show hyperbolicHeight (euclideanToHyperbolic p)=p 2 from congrArg (fun q => q 2) hc,kernelTestPartial,hc]]
      simpa only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
        mul_add,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left (show ∑j : Fin 3,‖fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤ ∑j : Fin 3,(2* χ.func p ^2*‖fderiv ℝ (kernelTestField f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2+ 2*‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2* ‖kernelTestField f p‖^2) by
            apply Finset.sum_le_sum
            intro j hj
            rw [kernelLocalizedField_fderiv χ f p hp]
            simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] using
              complex_norm_add_sq_le
                (χ.func p • fderiv ℝ (kernelTestField f) p (EuclideanSpace.basisFun (Fin 3) ℝ j))
                (fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j) • kernelTestField f p)) (sq_nonneg (p 2))
  have hs := le_of_mul_le_mul_left (show p 2 ^2* ∑j : Fin 3,‖fderiv ℝ (kernelLocalizedField χ f) p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤ p 2 ^2*(2*A*kernelTestEnergyDensity f (euclideanToHyperbolic p)+ 2*D*‖kernelTestField f p‖^2) by
      refine he.trans ?_
      calc
        _ ≤ 2*(A* p 2 ^2)*kernelTestEnergyDensity f (euclideanToHyperbolic p)+
            2* p 2 ^2*D*‖kernelTestField f p‖^2 := by
          gcongr
          · exact kernelTestEnergyDensity_nonneg _ _
        _ = _ := by ring) (sq_pos_of_pos hp)
  have hm : ‖kernelLocalizedField χ f p‖^2≤M*‖kernelTestField f p‖^2 := by
    simp only [kernelLocalizedField,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    gcongr
  unfold kernelLocalizedDensity
  nlinarith

end

end

lemma kernelEuclideanProjection_volume_integrable (S)
    (hS : MeasurableSet S) (hpos : S⊆euclideanUpperHalf)
    (hinj : Set.InjOn kernelEuclideanProjection S) (b : ℝ) (hb : 0≤b)
    (hheight : ∀p∈S,p 2≤b) (g : KernelQuotient→ℝ)
    (hg : Integrable g (integralQuotientVolume globalKubotaKernel)) :
    IntegrableOn (fun p => g (kernelEuclideanProjection p)) S volume := (((kernelEuclideanProjection_measurePreserving_on S hS hpos hinj).integrable_comp_of_integrable hg.integrableOn).smul_measure
        (c := ENNReal.ofReal (b^3)) ENNReal.ofReal_ne_top).mono_measure (euclideanVolume_le_heightCube_hyperbolic S hS hpos b hb hheight)

variable (χ : PositiveChartCutoff)

theorem kernelLocalizedH1_bounded
    (hinj : Set.InjOn kernelEuclideanProjection (tsupport χ.func)) :
    ∃C,0≤C ∧ ∀f,
      ‖kernelLocalizedH1 χ f‖^2≤C*(‖kernelSmoothTestsToL2 f‖^2+kernelDirichletEnergy f) := by
  obtain ⟨m,hm⟩ := χ.compact.bddAbove_image (χ.smooth.continuous.pow 2).continuousOn
  obtain ⟨d,hd⟩ := χ.compact.bddAbove_image (show Continuous (fun p : EuclideanSpatial => ∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2) by
      apply continuous_finsetSum
      intro j hj
      exact ((χ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).continuousOn
  obtain ⟨a,ha⟩ := χ.compact.bddAbove_image (show ContinuousOn (fun p : EuclideanSpatial => χ.func p ^2/ p 2 ^2) (tsupport χ.func) from (χ.smooth.continuous.pow 2).continuousOn.div (by fun_prop)
        (fun p hp => pow_ne_zero _ (ne_of_gt (χ.positive hp))))
  obtain ⟨b,hb⟩ := χ.compact.bddAbove_image (f := fun p : EuclideanSpatial => p 2) (by fun_prop)
  let M := max 0 m
  let D := max 0 d
  let A := max 0 a
  let B := max 0 b
  have hM0 : 0≤M := le_max_left _ _
  have hD0 : 0≤D := le_max_left _ _
  have hA0 : 0≤A := le_max_left _ _
  have hB0 : 0≤B := le_max_left _ _
  have hheight : ∀p∈tsupport χ.func,p 2≤B := fun p hp =>
    (hb ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have hM : ∀p∈tsupport χ.func, χ.func p ^2≤M := fun p hp =>
    (hm ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have hD : ∀p∈tsupport χ.func,
      ∑j : Fin 3,‖fderiv ℝ χ.func p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 ≤D := fun p hp =>
    (hd ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have hA : ∀p∈tsupport χ.func, χ.func p ^2≤A* p 2 ^2 := fun p hp =>
    (div_le_iff₀ (sq_pos_of_pos (χ.positive hp))).mp
      ((ha ⟨p,hp,rfl⟩).trans (le_max_right _ _))
  refine ⟨B^3*(M+2*D+2*A),by positivity,fun f => ?_⟩
  refine (show ‖kernelLocalizedH1 χ f‖^2≤B^3*((M+2*D)*‖kernelSmoothTestsToL2 f‖^2+ 2*A*kernelDirichletEnergy f) by
      let G : KernelQuotient→ℝ := fun q =>
        (M+2*D)*‖f.1 q‖^2+2*A*kernelQuotientEnergyDensity f q
      have hG : Integrable G (integralQuotientVolume globalKubotaKernel) :=
        (((kernelSmoothTests_memLp f).norm.integrable_sq).const_mul _).add
          ((kernelQuotientEnergyDensity_integrable f).const_mul _)
      have hS := χ.compact.measurableSet
      rw [kernelLocalizedH1_norm_sq]
      calc
        _ =
            _ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (kernelLocalizedDensity_zero χ f)).symm
        _ ≤ _ := by
          apply setIntegral_mono_on (kernelLocalizedDensity_integrable χ f).integrableOn (kernelEuclideanProjection_volume_integrable _ hS χ.positive
                hinj B hB0 hheight G hG) hS
          intro p hp
          exact kernelLocalizedDensity_le χ f p (χ.positive hp) M D A (hM p hp) (hD p hp) (hA p hp)
        _ ≤ _ :=
          kernelEuclideanProjection_volume_integral_le (tsupport χ.func) hS χ.positive hinj
            B hB0 hheight G hG (by
                intro q
                positivity [kernelQuotientEnergyDensity_nonneg f q])
        _ = _ := by
          rw [integral_add (((kernelSmoothTests_memLp f).norm.integrable_sq).const_mul _)
            ((kernelQuotientEnergyDensity_integrable f).const_mul _),integral_const_mul,integral_const_mul,
            ←kernelSmoothTestsToL2_norm_sq]
          rfl).trans ?_
  rw [mul_assoc (B^3) (M+2*D+2*A)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB0 3)
  have hm0 := sq_nonneg ‖kernelSmoothTestsToL2 f‖
  have he0 := show 0≤kernelDirichletEnergy f from integral_nonneg (kernelQuotientEnergyDensity_nonneg f)
  nlinarith

def kernelLocalizedSchwartzLinear :
    kernelSmoothTests →ₗ[ℂ] 𝓢(EuclideanSpatial,ℂ) where
  toFun := kernelLocalizedSchwartz χ
  map_add' f g := by
    ext p
    change χ.func p • (kernelTestField f p+kernelTestField g p)=_
    exact smul_add _ _ _
  map_smul' c f := by
    ext p
    change χ.func p • (c • kernelTestField f p)=c • (χ.func p • kernelTestField f p)
    exact smul_comm _ _ _

def kernelLocalizedH1Linear : kernelSmoothTests →ₗ[ℂ] EuclideanH1 where
  toFun := kernelLocalizedH1 χ
  map_add' f g := by
    apply euclideanH1Embedding_injective
    simp only [map_add,kernelLocalizedH1_embedding]
    rw [show kernelLocalizedSchwartz χ (f+g)=kernelLocalizedSchwartz χ f+kernelLocalizedSchwartz χ g
      from (kernelLocalizedSchwartzLinear χ).map_add f g]
    rfl
  map_smul' c f := by
    apply euclideanH1Embedding_injective
    simp only [map_smul,kernelLocalizedH1_embedding,RingHom.id_apply]
    rw [show kernelLocalizedSchwartz χ (c•f)=c•kernelLocalizedSchwartz χ f
      from (kernelLocalizedSchwartzLinear χ).map_smul c f]
    rfl

end CubicEisenstein

namespace CubicEisenstein

abbrev KernelEnergyAmbient := WithLp 2 (KernelQuotientL2 × KernelGradientL2)

def kernelEnergyCore : kernelSmoothTests →ₗ[ℂ] KernelEnergyAmbient :=
  (WithLp.linearEquiv 2 ℂ (KernelQuotientL2 × KernelGradientL2)).symm.toLinearMap.comp
    (kernelSmoothTestsToL2.prod kernelGradientLinear)

def kernelEnergyGraphSubmodule  :=
  (LinearMap.range kernelEnergyCore).topologicalClosure

abbrev KernelEnergyGraph := kernelEnergyGraphSubmodule

instance kernelEnergyGraph_complete : CompleteSpace KernelEnergyGraph :=
  (LinearMap.range kernelEnergyCore).isClosed_topologicalClosure.completeSpace_coe

def kernelEnergyGraphCore : kernelSmoothTests →ₗ[ℂ] KernelEnergyGraph :=
  kernelEnergyCore.codRestrict kernelEnergyGraphSubmodule
    (fun f => (LinearMap.range kernelEnergyCore).le_topologicalClosure ⟨f,rfl⟩)

lemma kernelEnergyGraphCore_dense : DenseRange kernelEnergyGraphCore := by
  rw [DenseRange,Subtype.dense_iff,←Set.range_comp]
  rfl

def kernelEnergyMass : KernelEnergyGraph →L[ℂ] KernelQuotientL2 :=
  (ContinuousLinearMap.fst ℂ KernelQuotientL2 KernelGradientL2).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ KernelQuotientL2 KernelGradientL2).toContinuousLinearMap.comp
      kernelEnergyGraphSubmodule.subtypeL)

def kernelEnergyGradient : KernelEnergyGraph →L[ℂ] KernelGradientL2 :=
  (ContinuousLinearMap.snd ℂ KernelQuotientL2 KernelGradientL2).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ KernelQuotientL2 KernelGradientL2).toContinuousLinearMap.comp
      kernelEnergyGraphSubmodule.subtypeL)

section
variable (f : kernelSmoothTests)

lemma kernelEnergyMass_core :
    kernelEnergyMass (kernelEnergyGraphCore f)=kernelSmoothTestsToL2 f := rfl

lemma kernelEnergyGradient_core :
    kernelEnergyGradient (kernelEnergyGraphCore f)=kernelGradientToL2 f := rfl

end

lemma kernelEnergyGraph_norm_sq (u) :
    ‖u‖^2=‖kernelEnergyMass u‖^2+‖kernelEnergyGradient u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.1

lemma kernelEnergyGraphCore_norm_sq (f) :
    ‖kernelEnergyGraphCore f‖^2=‖kernelSmoothTestsToL2 f‖^2+kernelDirichletEnergy f := by
  rw [kernelEnergyGraph_norm_sq,kernelEnergyMass_core,kernelEnergyGradient_core,
    kernelGradientToL2_norm_sq]

lemma kernelEnergyMass_dense : DenseRange kernelEnergyMass := by
  apply kernelSmoothTestsToL2_dense.mono
  rintro _ ⟨f,rfl⟩
  exact ⟨kernelEnergyGraphCore f,rfl⟩

variable (χ : PositiveChartCutoff)

def kernelEnergyLocalize : KernelEnergyGraph →L[ℂ] EuclideanH1 :=
  (kernelLocalizedH1Linear χ).extendOfNorm kernelEnergyGraphCore

lemma kernelEnergyLocalize_core
    (hinj : Set.InjOn kernelEuclideanProjection (tsupport χ.func)) (f) :
    kernelEnergyLocalize χ (kernelEnergyGraphCore f)=kernelLocalizedH1 χ f :=
  LinearMap.extendOfNorm_eq kernelEnergyGraphCore_dense (by
      obtain ⟨C,hC,hbound⟩ := kernelLocalizedH1_bounded χ hinj
      refine ⟨Real.sqrt C,fun f => ?_⟩
      have hh := hbound f
      rw [←kernelEnergyGraphCore_norm_sq] at hh
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).mp
      rwa [mul_pow,Real.sq_sqrt hC]) f

def kernelLocalizedL2Linear  :=
  euclideanH1Embedding.toLinearMap.comp (kernelLocalizedH1Linear χ)

lemma kernelLocalizedL2Linear_apply (f) :
    kernelLocalizedL2Linear χ f=(kernelLocalizedSchwartz χ f).toLp 2 volume := rfl

def kernelL2Localize : KernelQuotientL2 →L[ℂ] EuclideanL2 :=
  (kernelLocalizedL2Linear χ).extendOfNorm kernelSmoothTestsToL2

lemma kernelL2Localize_core
    (hinj : Set.InjOn kernelEuclideanProjection (tsupport χ.func)) (f) :
    kernelL2Localize χ (kernelSmoothTestsToL2 f)=(kernelLocalizedSchwartz χ f).toLp 2 volume :=
  LinearMap.extendOfNorm_eq kernelSmoothTestsToL2_dense (by
      obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀f : kernelSmoothTests, ‖kernelLocalizedL2Linear χ f‖^2≤C*‖kernelSmoothTestsToL2 f‖^2 by
          obtain ⟨m,hm⟩ := χ.compact.bddAbove_image (χ.smooth.continuous.pow 2).continuousOn
          obtain ⟨b,hb⟩ := χ.compact.bddAbove_image (f := fun p : EuclideanSpatial => p 2) (by fun_prop)
          let M := max 0 m
          let B := max 0 b
          have hB0 : 0≤B := le_max_left _ _
          have hheight : ∀p∈tsupport χ.func,p 2≤B := fun p hp =>
            (hb ⟨p,hp,rfl⟩).trans (le_max_right _ _)
          refine ⟨B^3*M,by positivity,fun f => ?_⟩
          let G : KernelQuotient→ℝ := fun q => M*‖f.1 q‖^2
          have hG := ((kernelSmoothTests_memLp f).norm.integrable_sq).const_mul M
          have hS := χ.compact.measurableSet
          rw [kernelLocalizedL2Linear_apply,schwartz_toL2_norm_sq]
          calc
            ∫p,‖kernelLocalizedSchwartz χ f p‖^2 =
                ∫p in tsupport χ.func,‖kernelLocalizedSchwartz χ f p‖^2 := by
              apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
              intro p hp
              change ‖χ.func p • kernelTestField f p‖^2=0
              simp only [(notMem_tsupport_iff_eventuallyEq.mp hp).self_of_nhds,Pi.zero_apply,zero_smul,norm_zero,zero_pow (by decide : 2≠0)]
            _ ≤ _ := by
              apply setIntegral_mono_on (((kernelLocalizedSchwartz χ f).memLp 2 volume).norm.integrable_sq).integrableOn (kernelEuclideanProjection_volume_integrable _ hS χ.positive
                    hinj B hB0 hheight G hG) hS
              intro p hp
              change ‖χ.func p • kernelTestField f p‖^2≤M*‖kernelTestField f p‖^2
              simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
              exact mul_le_mul_of_nonneg_right ((fun p hp =>
                    (hm ⟨p,hp,rfl⟩).trans (le_max_right _ _)) p hp) (sq_nonneg _)
            _ ≤ _ :=
              kernelEuclideanProjection_volume_integral_le (tsupport χ.func) hS χ.positive hinj
                B hB0 hheight G hG (fun q => mul_nonneg (le_max_left _ _) (sq_nonneg _))
            _ = _ := by
              rw [integral_const_mul,←kernelSmoothTestsToL2_norm_sq,mul_assoc]
      refine ⟨Real.sqrt C,fun f => ?_⟩
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt hC]
      exact hbound f) f
