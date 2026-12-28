module

public import OAI.NumberTheory.DirichletL.CubicSieve.RowCaps

@[expose] public noncomputable section

namespace OAI

open AddChar Filter Asymptotics MeasureTheory Real Finset ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped ContDiff

namespace CubicEisenstein

section

open scoped Manifold

instance hyperbolicSpatialChartedSpace : ChartedSpace SpatialCoordinates HyperbolicSpace :=
  hyperbolicSpatialChart.singletonChartedSpace hyperbolicSpatialChart_source

instance hyperbolicSpatialIsManifold : IsManifold 𝓘(ℝ,SpatialCoordinates) ∞ HyperbolicSpace :=
  hyperbolicSpatialChart.isManifold_singleton hyperbolicSpatialChart_source

lemma kernelLocalLift_source_out (q) : q∈(kernelLocalLift q.out).source := by
  have h := kernelQuotient_localHomeomorph.apply_self_mem_localInverseAt_source (x := q.out)
  rwa [show integralOrbitProjection globalKubotaKernel q.out=q from Quotient.out_eq q] at h

instance kernelSpatialChartedSpace : ChartedSpace SpatialCoordinates KernelQuotient where
  atlas := Set.range kernelQuotientChart
  chartAt := kernelQuotientChart
  mem_chart_source q := ⟨kernelLocalLift_source_out q,Set.mem_univ _⟩
  chart_mem_atlas q := ⟨q,rfl⟩

instance kernelSpatialIsManifold : IsManifold 𝓘(ℝ,SpatialCoordinates) ∞ KernelQuotient := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q,rfl⟩ ⟨r,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq] using
    (by
        intro p hp
        have hp' : p∈hyperbolicSpatialChart.target := hp.1.1
        have hq' : integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm p)∈
            (kernelLocalLift r.out).source := by
          rw [← kernelQuotientChart_symm q p]
          exact hp.2.1
        have he : (fun p => ((kernelQuotientChart q).symm.trans (kernelQuotientChart r)) p)=
            kernelCoordinateTransition r.out := by
          funext y
          change hyperbolicSpatialChart (kernelLocalLift r.out ((kernelQuotientChart q).symm y))=_
          rw [kernelQuotientChart_symm]
          rfl
        change ((kernelQuotientChart q).symm.trans (kernelQuotientChart r) : SpatialCoordinates→SpatialCoordinates)=_ at he
        rw [he]
        exact (kernelCoordinateTransition_contDiffAt r.out p hp' hq').contDiffWithinAt)

@[simp] lemma hyperbolicSpatial_chartAt (w : HyperbolicSpace) :
    chartAt SpatialCoordinates w=hyperbolicSpatialChart := rfl

@[simp] lemma kernelSpatial_chartAt (q : KernelQuotient) :
    chartAt SpatialCoordinates q=kernelQuotientChart q := rfl

lemma kernelProjection_contMDiff : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,SpatialCoordinates) ∞
    (integralOrbitProjection globalKubotaKernel) := by
  intro w
  rw [contMDiffAt_iff]
  refine ⟨(continuous_integralOrbitProjection globalKubotaKernel).continuousAt,?_⟩
  have hp : hyperbolicSpatialCoordinates w∈hyperbolicSpatialChart.target :=
    hyperbolicSpatialChart.map_source (Set.mem_univ _)
  have hq : integralOrbitProjection globalKubotaKernel
      (hyperbolicSpatialChart.symm (hyperbolicSpatialCoordinates w))∈
      (kernelLocalLift (integralOrbitProjection globalKubotaKernel w).out).source := by
    have hleft := hyperbolicSpatialChart.left_inv (Set.mem_univ w)
    change hyperbolicSpatialChart.symm (hyperbolicSpatialCoordinates w)=w at hleft
    rw [hleft]
    exact kernelLocalLift_source_out _
  have h : ContDiffWithinAt ℝ ∞
      (kernelCoordinateTransition (integralOrbitProjection globalKubotaKernel w).out) Set.univ
      (hyperbolicSpatialCoordinates w) :=
    (kernelCoordinateTransition_contDiffAt _ _ hp hq).contDiffWithinAt
  unfold kernelCoordinateTransition at h
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,Set.range_id,
    kernelSpatial_chartAt,hyperbolicSpatial_chartAt,kernelCoordinateTransition,
    kernelQuotientChart,OpenPartialHomeomorph.trans_apply,Function.comp_def,
    hyperbolicSpatialChart_apply,id_eq] using h

end

section

open scoped Manifold ENNReal

def kernelSmoothTests : Submodule ℂ (KernelQuotient→ℂ) where
  carrier f := ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f ∧ HasCompactSupport f
  zero_mem' := ⟨contMDiff_const,HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' c f hf := by
    have hc : ContDiff ℝ ∞ (fun z : ℂ => c*z) := contDiff_const.mul contDiff_id
    exact ⟨hc.contMDiff.comp hf.1,hf.2.smul_left⟩

lemma kernelSmoothTests_memLp (f : kernelSmoothTests) :
    MemLp f.1 2 (integralQuotientVolume globalKubotaKernel) :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

def kernelSmoothTestsToL2 : kernelSmoothTests→ₗ[ℂ]KernelQuotientL2 where
  toFun f := (kernelSmoothTests_memLp f).toLp f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kernelL2_smooth_compact_approx (f : KernelQuotientL2) (ε) (hε : 0<ε) :
    ∃g : kernelSmoothTests,
      eLpNorm ((f : KernelQuotient→ℂ)-g.1) 2 (integralQuotientVolume globalKubotaKernel)≤
        ENNReal.ofReal ε := by
  obtain ⟨g,hgK,hfg,hgc,hgLp⟩ := show ∃g : IntegralOrbitQuotient globalKubotaKernel → ℂ, HasCompactSupport g ∧ eLpNorm ((f : _ → ℂ)-g) 2 (integralQuotientVolume globalKubotaKernel)≤ ENNReal.ofReal (ε/2) ∧ Continuous g ∧ MemLp g 2 (integralQuotientVolume globalKubotaKernel) from (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (by positivity)
  let mass : ℝ≥0∞ := integralQuotientVolume globalKubotaKernel Set.univ ^ (2:ℝ≥0∞).toReal⁻¹
  let deltaLoss : ℝ := ε/(2*(mass.toReal+1))
  have hδ : 0<deltaLoss := by positivity
  obtain ⟨k,hkg,hksupp⟩ := hgc.exists_contMDiff_approx 𝓘(ℝ,SpatialCoordinates) ⊤
    (ε := fun _ => deltaLoss) continuous_const (fun _ => hδ)
  let kt : kernelSmoothTests := ⟨k,k.contMDiff,show HasCompactSupport k from HasCompactSupport.of_support_subset_isCompact hgK (hksupp.trans (subset_tsupport g))⟩
  refine ⟨kt,?_⟩
  rw [show f-kt.1= f-g +(g-k) by grind]
  calc
    _ ≤ _ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := add_le_add hfg (by
        calc
          _ ≤ _ := eLpNorm_le_of_ae_bound (hgc.sub k.contMDiff.continuous).aestronglyMeasurable (show ∀ᵐ q ∂integralQuotientVolume globalKubotaKernel,‖g q-k q‖≤deltaLoss from Filter.Eventually.of_forall fun q => by
                simpa only [dist_eq_norm,norm_sub_rev] using (hkg q).le)
          _ = ENNReal.ofReal (mass.toReal*deltaLoss) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (show mass.toReal*deltaLoss≤ε/2 by
              have he : deltaLoss*(2*(mass.toReal+1))=ε := by grind
              linarith))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; simp

lemma kernelSmoothTestsToL2_dense : DenseRange kernelSmoothTestsToL2 := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨g,hg⟩ := kernelL2_smooth_compact_approx f (ε/2) (by positivity)
  refine ⟨g,?_⟩
  have he : ‖f-kernelSmoothTestsToL2 g‖=
      (eLpNorm ((f : KernelQuotient→ℂ)-g.1) 2 (integralQuotientVolume globalKubotaKernel)).toReal := by
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    exact (Lp.coeFn_sub _ _).trans ((Filter.EventuallyEq.refl _ _).sub
      (kernelSmoothTests_memLp g).coeFn_toLp)
  rw [dist_eq_norm,he]
  exact lt_of_le_of_lt ((ENNReal.toReal_mono (by simp) hg).trans_eq (ENNReal.toReal_ofReal (by positivity)))
    (by linarith)

end

lemma hyperbolicSpatialChart_symm_eq {p }
    (hp : p∈hyperbolicSpatialChart.target) :
    hyperbolicSpatialChart.symm p=upperPoint (spatialHorizontal p) (p 2)
      (hyperbolicSpatialChart_target_positive hp) := by
  simpa only [show hyperbolicSpatialCoordinates (hyperbolicSpatialChart.symm p)=p from hyperbolicSpatialChart.right_inv hp,spatialHorizontal] using (hyperbolicSpatialCoordinates_reconstruct (hyperbolicSpatialChart.symm p)).symm

end CubicEisenstein

namespace InitialMeanSquare

section

open SecondPassArithmetic

lemma normCharacter_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (a) :
    ‖normCharacter χ a‖≤1 := χ.norm_le_one _

end

end InitialMeanSquare

namespace SecondPassArithmetic

theorem descent_normLogBin_small_power (ε) (hε : 0<ε) (H) (hH : 1≤H) :
    normLogBin H+1 ≤(1+1/ε)*H^ε := by
  have hb : normLogBin H ≤Real.log H := Nat.floor_le (Real.log_nonneg hH)
  have hl := Real.log_le_rpow_div (show 0<H by linarith).le hε
  have hp := Real.one_le_rpow hH hε.le
  grind

open FirstPassCubeLabels (primeProduct aLabel squarefreeLabel b0Label j2Label)

open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [∀ i,(Ideal.span {p i}).IsMaximal]

section
variable (x : CubeCoordinates ι)

def cubeProductIdeal : Ideal O :=
  Ideal.span {primeProduct p x.support x.leftExponent}*
    Ideal.span {primeProduct p x.support x.rightExponent}

def cubeParityKey : Ideal O × Ideal O :=
  (Ideal.span {squarefreeLabel p x.support (fun i => x.leftExponent i+x.rightExponent i)},
   Ideal.span {(b0Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit*
     j2Label p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit)})

def cubeDivisorKey : Fin 3 → Ideal O :=
  ![Ideal.span {primeProduct p x.support x.leftExponent},
    Ideal.span {aLabel p x.support x.leftBit},Ideal.span {aLabel p x.support x.rightBit}]

omit [∀ i, (span {p i}).IsMaximal] in
theorem cubeParityKey_product :
    cubeProductIdeal p x=(cubeParityKey p x).2^2*(cubeParityKey p x).1 := by
  have h' := congrArg (fun z => (Ideal.span {z})) (FirstPassCubeLabels.cube_pair_product_decomposition p x.support
        x.leftExponent x.rightExponent x.leftBit x.rightBit x.support_pos)
  simp only [cubeProductIdeal,cubeParityKey,pow_two,←Ideal.span_singleton_mul_span_singleton] at h' ⊢
  convert h' using 1 ; congr 1 ; ring

omit [∀ i, (span {p i}).IsMaximal] in
theorem cubeDivisorKey_dvd (i) :
    cubeDivisorKey p x i ∣ cubeProductIdeal p x := by
  have hA1 := span_dvd_of_element_dvd
    (aLabel_dvd_primeProduct p x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.support_pos)
  have hA2 := span_dvd_of_element_dvd
    (aLabel_dvd_primeProduct p x.support (fun i => x.leftExponent i+x.rightExponent i) x.rightBit x.support_pos)
  rw [primeProduct_add,←Ideal.span_singleton_mul_span_singleton] at hA1 hA2
  fin_cases i
  · exact dvd_mul_right _ _
  · exact hA1
  · exact hA2

end

variable (hp : ∀ i,p i≠0)

include hp

omit [∀ i, (span {p i}).IsMaximal] in
theorem cubeParityKey_ne_zero (x) :
    (cubeParityKey p x).1≠0 ∧ (cubeParityKey p x).2≠0 := by
  constructor
  · exact (Ideal.span_singleton_eq_bot.not).mpr (primeProduct_ne_zero p hp _ _)
  · exact (Ideal.span_singleton_eq_bot.not).mpr
      (mul_ne_zero (primeProduct_ne_zero p hp _ _) (primeProduct_ne_zero p hp _ _))

variable (hinj : Function.Injective (fun i => Ideal.span {p i}))

include hinj

theorem cubeDivisorKey_injective_on_product {x y }
    (hx : x.Admissible) (hy : y.Admissible)
    (hprod : cubeProductIdeal p x=cubeProductIdeal p y)
    (hk : cubeDivisorKey p x=cubeDivisorKey p y) : x=y := by
  have h1 := congrFun hk 0
  have hA1 := congrFun hk 1
  have hA2 := congrFun hk 2
  change Ideal.span {primeProduct p x.support x.leftExponent}=
    Ideal.span {primeProduct p y.support y.leftExponent} at h1
  change Ideal.span {aLabel p x.support x.leftBit}=Ideal.span {aLabel p y.support y.leftBit} at hA1
  change Ideal.span {aLabel p x.support x.rightBit}=Ideal.span {aLabel p y.support y.rightBit} at hA2
  rw [CubeCoordinates.aLabel_left p x hx,CubeCoordinates.aLabel_left p y hy,
    FiniteGaussPhase.span_finset_prod,FiniteGaussPhase.span_finset_prod] at hA1
  rw [CubeCoordinates.aLabel_right p x hx,CubeCoordinates.aLabel_right p y hy,
    FiniteGaussPhase.span_finset_prod,FiniteGaussPhase.span_finset_prod] at hA2
  exact CubeCoordinates.ext (Finsupp.ext (congrFun (primeProduct_span_exponents_eq p hinj x.support y.support
        x.leftExponent y.leftExponent x.left_off y.left_off h1))) (Finsupp.ext (congrFun (primeProduct_span_exponents_eq p hinj x.support y.support
              x.rightExponent y.rightExponent x.right_off y.right_off (by
                  apply mul_left_cancel₀ ((Ideal.span_singleton_eq_bot.not).mpr (primeProduct_ne_zero p hp x.support x.leftExponent))
                  simpa only [cubeProductIdeal,h1] using hprod))))
    (FirstCauchyArithmetic.family_product_injective _ hinj hA1)
    (FirstCauchyArithmetic.family_product_injective _ hinj hA2)

theorem cubeParityKey_fiber_card (s : Finset (CubeCoordinates ι)) (q)
    (hq1 : q.1≠0) (hq2 : q.2≠0) (hs : ∀ x∈s,x.Admissible)
    (hk : ∀ x∈s,cubeParityKey p x=q) :
    s.card≤(idealDivisors (q.2^2*q.1)).card^3 := by
  let D := idealDivisors (q.2^2*q.1)
  let encode (x : s) : Fin 3 → D := fun i => ⟨cubeDivisorKey p x.val i,by
    apply (mem_idealDivisors (by positivity)).mpr
    grind [cubeDivisorKey_dvd, cubeParityKey_product]⟩
  simpa  using Fintype.card_le_of_injective encode (by
      intro x y he
      apply Subtype.ext
      apply cubeDivisorKey_injective_on_product p hp hinj (hs _ x.property) (hs _ y.property)
      · simp only [cubeParityKey_product,hk _ x.property,hk _ y.property]
      · funext i
        exact congrArg Subtype.val (congrFun he i))
