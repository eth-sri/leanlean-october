module

public import OAI.NumberTheory.DirichletL.Eisenstein.VariationalLaplacian
public import OAI.NumberTheory.DirichletL.CubicSieve.ReopenedFibers

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace CubicEisenstein

lemma compact_of_norm_le_compact {E F G }
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E→L[ℂ]F) (g : E→L[ℂ]G) (hg : IsCompactOperator g)
    (hbound : ∃C : ℝ,∀x,‖f x‖≤C*‖g x‖) : IsCompactOperator f := by
  let S := (LinearMap.range g.toLinearMap).topologicalClosure
  have hmem := fun x => (LinearMap.range g.toLinearMap).le_topologicalClosure ⟨x,rfl⟩
  let e : E→L[ℂ]S := g.codRestrict S hmem
  let q : S→L[ℂ]F := f.toLinearMap.extendOfNorm e.toLinearMap
  rw [show f=q.comp e by
      ext x
      exact (LinearMap.extendOfNorm_eq (show DenseRange e by
          rw [DenseRange,Subtype.dense_iff,←Set.range_comp]
          exact Set.Subset.rfl) hbound x).symm]
  exact (hg.codRestrict hmem ((LinearMap.range g.toLinearMap).isClosed_topologicalClosure)).clm_comp q

lemma compact_finite_pi {E G ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : ι→E→L[ℂ]G) (hT : ∀i,IsCompactOperator (T i)) :
    IsCompactOperator (ContinuousLinearMap.pi T) := by
  let K : ι→Set G := fun i => closure (T i '' Metric.ball 0 1)
  refine ⟨Set.pi Set.univ K,isCompact_univ_pi (fun i => (hT i).isCompact_closure_image_ball 1),?_⟩
  apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ)<1))
  intro x hx
  exact fun i hi => subset_closure ⟨x,hx,rfl⟩

section
variable (χ : PositiveChartCutoff)

def kernelChartCore  :=
  {p | 1/2 <χ.func p}

def kernelChartCoreImage  :=
  kernelEuclideanProjection '' kernelChartCore χ

lemma kernelChartCore_open : IsOpen (kernelChartCore χ) :=
  isOpen_lt continuous_const χ.smooth.continuous

lemma kernelChartCore_subset : kernelChartCore χ⊆tsupport χ.func := by
  intro p hp
  apply subset_tsupport
  change χ.func p≠0
  have hh : (1/2 : ℝ)<χ.func p := hp
  linarith

lemma kernelChartCoreImage_open : IsOpen (kernelChartCoreImage χ) := by
  rw [show kernelChartCoreImage χ=integralOrbitProjection globalKubotaKernel '' hyperbolicEuclideanCoordinates ⁻¹' kernelChartCore χ by
      rw [←euclideanToHyperbolic_image_positive _ ((kernelChartCore_subset χ).trans χ.positive),Set.image_image]
      rfl]
  exact (integralOrbitProjection_openQuotient globalKubotaKernel
    globalKubotaKernel_le_levelThree).isOpenMap _
      ((kernelChartCore_open χ).preimage hyperbolicEuclideanCoordinates_continuous)

end

abbrev KernelGoodCutoff := {χ : PositiveChartCutoff //
  Set.InjOn kernelEuclideanProjection (tsupport χ.func)}

section
variable (K : Set KernelQuotient)

lemma kernelCompact_finite_chart_cover (hK : IsCompact K) :
    ∃t : Finset KernelGoodCutoff,K⊆⋃χ∈t,kernelChartCoreImage χ.1 := by
  exact hK.elim_finite_subcover (fun χ : KernelGoodCutoff => kernelChartCoreImage χ.1)
    (fun χ => kernelChartCoreImage_open χ.1)
    (Set.subset_univ K |>.trans (by
        intro q hq
        obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
        obtain ⟨χ,hχ,hrange,hinj⟩ := kernelChartCutoff_exists
          (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)
        refine Set.mem_iUnion.mpr ⟨⟨χ,hinj⟩,hyperbolicEuclideanCoordinates w,?_,?_⟩
        · change 1/2 <χ.func (hyperbolicEuclideanCoordinates w)
          linarith
        · simp only [kernelEuclideanProjection,Function.comp_apply,euclideanToHyperbolic_coordinates]
          rfl))

section
variable (hK : MeasurableSet K)

section
variable (f : KernelQuotientL2)

def kernelMassRestriction : KernelQuotientL2 :=
  ((Lp.memLp f).indicator hK).toLp (K.indicator f)

lemma kernelMassRestriction_coe :
    kernelMassRestriction K hK f =ᵐ[integralQuotientVolume globalKubotaKernel]
      K.indicator f := ((Lp.memLp f).indicator hK).coeFn_toLp

end

def kernelMassRestrictionLinear :
    KernelQuotientL2→ₗ[ℂ]KernelQuotientL2 where
  toFun := kernelMassRestriction K hK
  map_add' f g := by
    apply Lp.ext
    filter_upwards [kernelMassRestriction_coe K hK (f+g),kernelMassRestriction_coe K hK f,
      kernelMassRestriction_coe K hK g,Lp.coeFn_add f g,
      Lp.coeFn_add (kernelMassRestriction K hK f) (kernelMassRestriction K hK g)] with q hfg hf hg ha hb
    rw [hfg,hb,Pi.add_apply,hf,hg]
    by_cases hq : q∈K
    · simp only [Set.indicator_of_mem hq,ha,Pi.add_apply]
    · simp only [Set.indicator_of_notMem hq,add_zero]
  map_smul' c f := by
    change kernelMassRestriction K hK (c•f)=c•kernelMassRestriction K hK f
    apply Lp.ext
    filter_upwards [kernelMassRestriction_coe K hK (c•f),kernelMassRestriction_coe K hK f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (kernelMassRestriction K hK f)] with q hcf hf ha hb
    rw [hcf,hb,Pi.smul_apply,hf]
    by_cases hq : q∈K
    · simp only [Set.indicator_of_mem hq,ha,Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hq,smul_zero]

def kernelMassRestrictionCLM :
    KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  (kernelMassRestrictionLinear K hK).mkContinuous 1 (by
    intro f
    change ‖kernelMassRestriction K hK f‖≤1*‖f‖
    simpa only [one_mul] using (by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [kernelMassRestriction_coe K hK f] with q hq
        rw [hq]
        by_cases hm : q∈K
        · simp only [Set.indicator_of_mem hm,le_refl]
        · simp only [Set.indicator_of_notMem hm,norm_zero,norm_nonneg]))

lemma kernelMassRestriction_norm_sq
    (f) :
    ‖kernelMassRestrictionCLM K hK f‖^2=
      ∫q in K,‖f q‖^2∂integralQuotientVolume globalKubotaKernel := by
  rw [←integral_indicator hK]
  calc
    _ = _ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫q,inner ℝ (kernelMassRestriction K hK f q) (kernelMassRestriction K hK f q)
        ∂integralQuotientVolume globalKubotaKernel := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [kernelMassRestriction_coe K hK f] with q hq
      rw [hq,real_inner_self_eq_norm_sq]
      by_cases hqK : q∈K
      · simp only [Set.indicator_of_mem hqK]
      · simp only [Set.indicator_of_notMem hqK,norm_zero,zero_pow (by decide : 2≠0)]

lemma kernelMassRestriction_smooth_norm_sq
    (f) :
    ‖kernelMassRestrictionCLM K hK (kernelSmoothTestsToL2 f)‖^2=
      ∫q in K,‖f.1 q‖^2∂integralQuotientVolume globalKubotaKernel := by
  rw [kernelMassRestriction_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (kernelSmoothTests_memLp f).coeFn_toLp] with q hq
  change ‖((kernelSmoothTests_memLp f).toLp f.1) q‖^2=‖f.1 q‖^2
  grind

def kernelEnergyMassRestriction  :=
  (kernelMassRestrictionCLM K hK).comp kernelEnergyMass

end

end

lemma integral_le_finite_cover {X ι } [MeasurableSpace X] [Fintype ι]
    (ν : Measure X) (K : Set X) (hK : MeasurableSet K) (U : ι→Set X)
    (hU : ∀i,MeasurableSet (U i)) (hcover : K⊆⋃i,U i)
    (g : X→ℝ) (hg : Integrable g ν) (hn : ∀x,0≤g x) :
    ∫x in K,g x∂ν ≤∑i,∫x in U i,g x∂ν := by
  have hi := fun i => hg.indicator (hU i)
  calc
    _ = _ := (integral_indicator hK).symm
    _ ≤ ∫x,∑i,(U i).indicator g x∂ν := by
      apply integral_mono (hg.indicator hK) (integrable_finsetSum _ (fun i himem => hi i))
      intro x
      have hnon : ∀i,0≤(U i).indicator g x := fun i => Set.indicator_nonneg (fun y hy => hn y) x
      by_cases hx : x∈K
      · rw [Set.indicator_of_mem hx]
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hx)
        calc
          _=_ := (Set.indicator_of_mem hi g).symm
          _ ≤ _ := Finset.single_le_sum (fun j hj => hnon j) (Finset.mem_univ i)
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg (fun i hi => hnon i)
    _ = _ := by
      rw [integral_finsetSum _ (fun i himem => hi i)]
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_indicator (hU i)

variable (t : Finset KernelGoodCutoff)

def kernelEnergyChartFamily :
    KernelEnergyGraph→L[ℂ] t→EuclideanL2 :=
  ContinuousLinearMap.pi (fun χ => kernelEnergyLocalizeL2 χ.1.1)

lemma kernelEnergyChartFamily_core_apply
    (f) (χ) :
    kernelEnergyChartFamily t (kernelEnergyGraphCore f) χ=
      kernelL2Localize χ.1.1 (kernelSmoothTestsToL2 f) := by
  change kernelL2Localize χ.1.1 (kernelEnergyMass (kernelEnergyGraphCore f))=_
  rw [kernelEnergyMass_core]

end CubicEisenstein

namespace CanonicalRowCompletion

section

open CompletedGauss (actualSextic)

section
variable (w : Ideal ActualEisensteinCubic.O → ℂ)

def primeValueHom : Ideal ActualEisensteinCubic.O →*₀ ℂ where
  toFun I := if I=0 then 0 else ((UniqueFactorizationMonoid.normalizedFactors I).map w).prod
  map_zero' := by simp
  map_one' := by
    rw [ite_eq_right one_ne_zero,UniqueFactorizationMonoid.normalizedFactors_one]
    rfl
  map_mul' I J := by
    by_cases hI : I=0
    · grind
    by_cases hJ : J=0
    · grind
    simp only [ite_eq_right hI,ite_eq_right hJ,ite_eq_right (mul_ne_zero hI hJ),
      UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,Multiset.map_add,Multiset.prod_add]

theorem primeValueHom_prime (P) (hP : Prime P) :
    primeValueHom w P = w P := by
  change (if P=0 then 0 else _) = w P
  rw [ite_eq_right hP.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible]
  simp

theorem primeValueHom_norm_le_one (hw : ∀ P,‖w P‖≤1)
    (I) : ‖primeValueHom w I‖≤1 := by
  by_cases hI : I=0
  · rw [hI,map_zero,norm_zero]
    exact zero_le_one
  change ‖if I=0 then 0 else _‖≤1
  rw [ite_eq_right hI]
  have hprod (s : Multiset (Ideal ActualEisensteinCubic.O)) : ‖(s.map w).prod‖≤1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons P s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw P)).trans ih
  exact hprod _

end

def principalIdealHom : ActualEisensteinCubic.O →*₀ Ideal ActualEisensteinCubic.O where
  toFun n := Ideal.span {n}
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := (Ideal.span_singleton_mul_span_singleton a b).symm

section
variable (x : ActualEisensteinCubic.O)

section
variable (P : Ideal ActualEisensteinCubic.O)

def localRowValue  :=
  if h : P.IsMaximal ∧ lambda∉P then
    letI : P.IsMaximal := h.1
    actualSextic P h.2 (Ideal.Quotient.mk P x)
  else 0

theorem localRowValue_good [P.IsMaximal] (hg : lambda∉P) :
    localRowValue x P = actualSextic P hg (Ideal.Quotient.mk P x) := by
  simp only [localRowValue,dite_eq_left (show P.IsMaximal ∧ lambda∉P from ⟨inferInstance,hg⟩)]

end

def idealRowHom  := primeValueHom (localRowValue x)

end

def rowTwist (Ψ) (m f z)  :=
  Ψ * (idealRowHom (m^6*f^4*z)).toMonoidHom.comp principalIdealHom.toMonoidHom

section
variable (x : ActualEisensteinCubic.O)

theorem idealRowHom_prime (P : Ideal ActualEisensteinCubic.O) [P.IsMaximal] (hg : lambda∉P) :
    idealRowHom x P = actualSextic P hg (Ideal.Quotient.mk P x) := by
  rw [idealRowHom,primeValueHom_prime _ P
    (Ideal.prime_of_isPrime (NeZero.ne P) inferInstance),localRowValue_good]

theorem idealRowHom_norm (I) : ‖idealRowHom x I‖≤1 :=
  primeValueHom_norm_le_one _ (by
      intro P
      unfold localRowValue
      split_ifs with h
      · let : P.IsMaximal := h.1
        let : Fintype (ActualEisensteinCubic.O⧸P) := Fintype.ofFinite _
        exact FiniteRayExpansion.norm_char_le_one _ _
      · simp) I

end

theorem rowTwist_norm (Ψ) (hΨ : ∀n,‖Ψ n‖≤1) (m f z n) :
    ‖rowTwist Ψ m f z n‖≤1 := by
  change ‖Ψ n * idealRowHom (m^6*f^4*z) (Ideal.span {n})‖≤1
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hΨ n)).trans (idealRowHom_norm _ _)

variable {ι : Type*} (p : ι → ActualEisensteinCubic.O) [∀i,(Ideal.span {p i}).IsMaximal] (hg : ∀i,lambda∉Ideal.span {p i}) (S : Finset ι)

theorem idealRowHom_product (x) :
    idealRowHom x (Ideal.span {∏i∈S,p i}) =
      finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S x := by
  rw [FiniteGaussPhase.span_finset_prod,map_prod]
  simp only [finiteSquarefreeRow]
  grind [idealRowHom_prime]

theorem rowTwist_product (Ψ) (m f z) :
    rowTwist Ψ m f z (∏i∈S,p i) =
      Ψ (∏i∈S,p i)*rowCoprimeMask (fun i=>Ideal.span {p i}) S m*
        finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S f^4*
        finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S z := by
  change Ψ _ * idealRowHom _ (Ideal.span {∏i∈S,p i}) = _
  rw [idealRowHom_product p hg S,finiteSquarefreeRow_mul,finiteSquarefreeRow_mul,
    FirstPassCubeLabels.row_pow,FirstPassCubeLabels.row_pow,FirstPassCubeLabels.row_sixth]
  ring

end

open CompletedGauss hiding O

open SecondPassArithmetic hiding O

section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → ActualEisensteinCubic.O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀i,lambda∉Ideal.span {p i})

theorem columnWeight_finset (hpr : ∀i,lambda^2∣p i-1)
    (S) (Ψ) (m f z) (H) :
    columnWeight (rowTwist Ψ m f z) (Ideal.span {∏i∈S,p i}) * H S =
      canonicalSourceCoefficient p hp hcop hg Ψ m f H S *
        finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S z := by
  rw [columnWeight, show squarefreeGaussCoefficient (Ideal.span {∏i∈S,p i}) = MixedCrossSeparation.columnCoefficient p hp hcop hg S by
      have h := squarefreeGaussCoefficient_eq_canonicalProductCoefficient
        (fun i:S=>p i.val) (fun i=>hp i.val)
        (MixedCrossSeparation.columnPrimeCoprime p hcop S) (fun i=>hg i.val)
        (fun i=>hpr i.val)
      simpa only [Finset.prod_coe_sort,MixedCrossSeparation.columnCoefficient] using h,
    primaryGenerator_span _ (Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)) (by
        have h := product_primary (fun i:S=>p i.val) (fun i=>hpr i.val)
        simpa only [Finset.prod_coe_sort] using h),rowTwist_product p hg S]
  simp only [canonicalSourceCoefficient]
  ring
