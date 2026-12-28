module

public import DOZZ.GMC.Construction.GMCGeneralTiltRawCutoff
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.FactorsThrough
public import DOZZ.GMC.Construction.CircleAverageL2Limit
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace

open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

noncomputable section

/-- The rational lower rectangle used to determine finite measures on the plane. -/
def gmcLowerBox (i : ℚ × ℚ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ))

/-- Rational lower boxes are measurable in the standard Borel structure on the plane. -/
theorem gmcLowerBox_measurableSet (i : ℚ × ℚ) : MeasurableSet (gmcLowerBox i) := by
  change MeasurableSet
    (Complex.measurableEquivRealProd ⁻¹' _)
  measurability

/-- One-dimensional continuous ramps for rational lower intervals. -/
def gmcLowerApprox (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (n : ℝ) * (x - q)))

/-- The rational lower-interval ramps are continuous. -/
theorem gmcLowerApprox_continuous (q : ℚ) (n : ℕ) :
    Continuous (gmcLowerApprox q n) := by
  change Continuous fun x : ℝ => max ..
  fun_prop

/-- The rational lower-interval ramps take values in `[0,1]`. -/
theorem gmcLowerApprox_bounds (q : ℚ) (n : ℕ) (x : ℝ) :
    0 ≤ gmcLowerApprox q n x ∧ gmcLowerApprox q n x ≤ 1 := ⟨le_max_left _ _, max_le_iff.mpr (by simp)⟩

/-- Pointwise convergence of the rational lower-interval ramps. -/
theorem gmcLowerApprox_tendsto (q : ℚ) (x : ℝ) :
    Tendsto (fun n  => gmcLowerApprox q n x) atTop
      (𝓝 (if x ≤ q then 1 else 0)) := by
  by_cases hx : x ≤ q
  · have heq n : gmcLowerApprox q n x = 1 := by
      have harg : 1 ≤ 1 - n * (x - q) := by nlinarith
      grind [gmcLowerApprox]
    simp [hx, heq]
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - q))
    have heventually : (fun _  => (0 : ℝ)) =ᶠ[atTop] fun n => gmcLowerApprox q n x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : _ < (n : ℝ) := lt_of_lt_of_le hN (by gcongr)
      have hprod : 1 ≤ (n : ℝ) * (x - (q : ℝ)) := by
        have := (div_lt_iff₀ (by linarith)).mp hNn
        nlinarith
      simp_all [gmcLowerApprox]
    have hT  :=
      Tendsto.congr' heventually tendsto_const_nhds
    grind

/-- The pointwise product form of the lower-box approximant. -/
def gmcLowerBoxApproxFun (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ :=
  gmcLowerApprox i.1 n z.re * gmcLowerApprox i.2 n z.im

/-- Continuity of the pointwise lower-box approximant. -/
theorem gmcLowerBoxApproxFun_continuous (i : ℚ × ℚ) (n : ℕ) :
    Continuous (gmcLowerBoxApproxFun i n) := ((gmcLowerApprox_continuous i.1 n).comp Complex.continuous_re).mul
                                         ((gmcLowerApprox_continuous i.2 n).comp Complex.continuous_im)

/-- Bounds for the continuous lower-box approximants. -/
theorem gmcLowerBoxApprox_bounds (i : ℚ × ℚ) (n : ℕ) (z : ℂ) :
    0 ≤ gmcLowerBoxApproxFun i n z ∧ gmcLowerBoxApproxFun i n z ≤ 1 := by
  have h₁ := gmcLowerApprox_bounds i.1 n z.re
  have h₂ := gmcLowerApprox_bounds i.2 n z.im
  exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by linarith)⟩

/-- Continuous bounded approximants to a rational lower box. They converge pointwise to its
indicator and stay between zero and one. -/
def gmcLowerBoxApprox (i : ℚ × ℚ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨gmcLowerBoxApproxFun i n, gmcLowerBoxApproxFun_continuous i n⟩
    1 (by
      intro z w
      have hz := gmcLowerBoxApprox_bounds i n z
      have hw := gmcLowerBoxApprox_bounds i n w
      change dist (gmcLowerBoxApproxFun i n z) (gmcLowerBoxApproxFun i n w) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)

/-- Pointwise convergence of the continuous lower-box approximants. -/
theorem gmcLowerBoxApprox_tendsto (i : ℚ × ℚ) (z : ℂ) :
    Tendsto (fun n : ℕ => gmcLowerBoxApprox i n z) atTop
      (𝓝 ((gmcLowerBox i).indicator (fun _ => 1) z)) := by
  convert  (gmcLowerApprox_tendsto i.1 z.re).mul (gmcLowerApprox_tendsto i.2 z.im)  using 1
  · rfl
  · by_cases hr : z.re ≤ i.1 <;> by_cases hi : z.im ≤ i.2 <;>
      simp [gmcLowerBox, Complex.measurableEquivRealProd_apply, Set.indicator, hr, hi]

/-- Under any finite measure, the integrals of the lower-box approximants converge to its box
mass. -/
theorem gmcLowerBoxApprox_integral_tendsto (i : ℚ × ℚ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n  => ∫ z, gmcLowerBoxApprox i n z ∂μ) atTop
      (𝓝 (μ.real (gmcLowerBox i))) := by
  have hs : MeasurableSet (gmcLowerBox i) := by
    change MeasurableSet
      (Complex.measurableEquivRealProd ⁻¹' _)
    measurability
  have hdomconv := tendsto_integral_of_dominated_convergence
    _
    (fun n => (gmcLowerBoxApprox i n).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1 : Integrable _ μ) (by
      intro n
      filter_upwards [] with z
      have hz := gmcLowerBoxApprox_bounds i n z
      change |gmcLowerBoxApproxFun ..| ≤ 1
      grind) (ae_of_all _ (gmcLowerBoxApprox_tendsto i))
  simp_all

/-- Coordinates that determine a finite measure on the plane. `none` records its total mass. -/
def gmcFiniteMeasureEval (μ : FiniteMeasure ℂ) : Option (ℚ × ℚ) → ℝ≥0∞ :=
  fun i => (μ : Measure ℂ) (match i with | none => Set.univ | some j => gmcLowerBox j)

def gmcRatLowerIntervals : Set (Set ℝ) :=
  ⋃ q : ℚ, {Set.Iic (q : ℝ)}

theorem gmcRatLowerIntervals_spanning : IsCountablySpanning gmcRatLowerIntervals := by
  refine ⟨fun n => Set.Iic n, ?_, ?_⟩
  · intro n
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton _⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    grind

def gmcRatLowerRectangles : Set (Set (ℝ × ℝ)) :=
  Set.image2 (fun s t : Set ℝ => s ×ˢ t) gmcRatLowerIntervals gmcRatLowerIntervals

theorem gmcRatLowerRectangles_pi : IsPiSystem gmcRatLowerRectangles :=
  (Real.isPiSystem_Iic_rat).prod Real.isPiSystem_Iic_rat

def gmcLowerBoxFamily : Set (Set ℂ) :=
  {s | ∃ t ∈ gmcRatLowerRectangles, Complex.measurableEquivRealProd ⁻¹' t = s}

theorem gmcLowerBoxFamily_generate : generateFrom gmcLowerBoxFamily = borel ℂ := by
  calc
    _ =
        MeasurableSpace.comap Complex.measurableEquivRealProd
          (generateFrom gmcRatLowerRectangles) := by
            rw [MeasurableSpace.comap_generateFrom]
            rfl
    _ = MeasurableSpace.comap Complex.measurableEquivRealProd (borel (ℝ × ℝ)) := by
          grind [gmcRatLowerRectangles, gmcRatLowerIntervals, Real.borel_eq_generateFrom_Iic_rat.symm, BorelSpace.measurable_eq, generateFrom_eq_prod, gmcRatLowerIntervals_spanning]
    _ = _ := by
          grind [BorelSpace.measurable_eq, Complex.measurableEquivRealProd.measurableEmbedding.comap_eq]

def gmcBasisSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => gmcLowerBox i

def gmcBasisFamily : Set (Set ℂ) := Set.range gmcBasisSet

theorem gmcBasisFamily_eq :
    gmcBasisFamily = insert Set.univ gmcLowerBoxFamily := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => simp [gmcBasisSet]
    | some i =>
      right
      exact ⟨Set.Iic _ ×ˢ Set.Iic _, Set.mem_image2_of_mem
                                                 (Set.mem_iUnion.mpr ⟨i.1, Set.mem_singleton _⟩)
                                                 (Set.mem_iUnion.mpr ⟨i.2, Set.mem_singleton _⟩), rfl⟩
  · intro hs
    rcases hs with hs | hs
    · tauto
    · obtain ⟨i, hi⟩ :=  show ∃ i , gmcLowerBox i = s by
          rcases hs with ⟨t, ht, rfl⟩
          rcases Set.mem_image2.mp ht with ⟨a, ha, b, hb, rfl⟩
          rcases Set.mem_iUnion.mp ha with ⟨p, hp⟩
          rcases Set.mem_iUnion.mp hb with ⟨q, hq⟩
          subst a
          subst b
          tauto 
      exact ⟨some i, hi⟩

theorem gmcBasisFamily_generate : generateFrom gmcBasisFamily = borel ℂ := by
  simp [gmcBasisFamily_eq, ← gmcLowerBoxFamily_generate]

/-- The finite-measure Giry sigma algebra is generated by total mass and lower-box masses. -/
theorem gmcFiniteMeasure_sigma_eq :
    (inferInstance : MeasurableSpace (FiniteMeasure ℂ)) =
      MeasurableSpace.comap gmcFiniteMeasureEval MeasurableSpace.pi := by
  classical
  let mFin : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mBasis  :=
    MeasurableSpace.comap gmcFiniteMeasureEval MeasurableSpace.pi
  have hle₁ : mFin ≤ mBasis := (show @Measurable _ _ mBasis _
                           _ by
                             apply Measurable.measure_of_isPiSystem (μ := fun μ : FiniteMeasure ℂ => (μ : Measure ℂ))
                               (hgen := gmcBasisFamily_generate.symm)
                               (hpi :=  by
                                 rw [gmcBasisFamily_eq]
                                 exact IsPiSystem.insert_univ (gmcRatLowerRectangles_pi.comap Complex.measurableEquivRealProd) )
                             · intro s hs
                               rcases hs with ⟨i, rfl⟩
                               exact (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl : @Measurable _ _ mBasis MeasurableSpace.pi
                                   gmcFiniteMeasureEval)
                             · exact (measurable_pi_apply none).comp (Measurable.of_comap_le le_rfl : @Measurable _ _ mBasis MeasurableSpace.pi
                                 gmcFiniteMeasureEval)).comap_le
  have hle₂ : mBasis ≤ mFin := (show @Measurable _ _ mFin MeasurableSpace.pi
      gmcFiniteMeasureEval by
      apply Measurable.of_comap_le
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro i
      rw [MeasurableSpace.comap_comp]
      exact ((MeasureTheory.Measure.measurable_coe (by
           cases i with
           | none => measurability
           | some j =>
             change MeasurableSet
               (Complex.measurableEquivRealProd ⁻¹'
                 _)
             measurability)).comp
          measurable_subtype_coe ).comap_le).comap_le
  grind

/-- The joint coordinate map remembers both a test-field configuration and a finite measure. -/
def gmcJointFiniteEval :
    ((TestFn → ℝ) × FiniteMeasure ℂ) →
      (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) :=
  fun p => (p.1, gmcFiniteMeasureEval p.2)

/-- A measurable functional of a field and a finite measure depends measurably on the field and
the countable determining coordinates of that measure. -/
theorem gmc_measurable_function_factors_through_finite_eval
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable  fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2 ) :
    ∃ G ,
      Measurable G ∧
      (fun p  => H p.1 p.2) =
        fun p => G (gmcJointFiniteEval p) := by
  let mQ : MeasurableSpace (TestFn → ℝ) := MeasurableSpace.pi
  let mFM : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mCoord : MeasurableSpace (Option (ℚ × ℚ) → ℝ≥0∞) := MeasurableSpace.pi
  let mTarget  := mQ.prod mCoord
  have hSigma :
      MeasurableSpace.comap gmcJointFiniteEval mTarget = mQ.prod mFM := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod, show mFM = MeasurableSpace.comap gmcFiniteMeasureEval mCoord from gmcFiniteMeasure_sigma_eq, MeasurableSpace.comap_comp]
    rfl
  have hInput : Measurable
       fun p : (TestFn → ℝ) × FiniteMeasure ℂ => (p.1, (p.2 : Measure ℂ))  := Measurable.prodMk measurable_fst
                                                                          (measurable_subtype_coe.comp measurable_snd)
  have hPull  :=
    hH.comp hInput
  have hPull' : @Measurable _ _
      (MeasurableSpace.comap gmcJointFiniteEval mTarget) _
       fun p => H p.1 p.2  := by
    rw [hSigma]
    assumption
  obtain ⟨G, hG, hGfactor⟩ := hPull'.exists_eq_measurable_comp
  tauto

/-- Every coordinate of an `IsGMCOf` finite measure has a measurable field-space proxy. -/
theorem equatorGFF_GMC_finiteEval_field_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ E : (TestFn → ℝ) →  Option (ℚ × ℚ) → ℝ≥0∞ ,
      Measurable E ∧
      (fun ω => gmcFiniteMeasureEval ⟨M ω, hM.1 ω⟩) =ᵐ[P]
        fun ω => E  fun f => X ω f  := by
  have hfinite  := hM.1
  let eval : Ω → TestFn → ℝ := fun ω => X ω
  have hcoord (i : Option (ℚ × ℚ)) : ∃ g , Measurable g ∧
        (fun ω => gmcFiniteMeasureEval ⟨M ω, hfinite ω⟩ i) =ᵐ[P]
          fun ω => g (eval ω) := by
    cases i with
    | some j =>
      obtain ⟨g, hg, hEq⟩ :=
         show ∃ g : (TestFn → ℝ) → ℝ, Measurable g ∧ (fun ω => (M ω _).toReal) =ᵐ[P]  fun ω => g _  by
          obtain ⟨gΩ, hgΩ, hEq⟩ :=  show ∃ g : Ω → ℝ, Measurable[equatorGFFRawDistributionSigma X] g ∧ (fun ω => (M ω (gmcLowerBox j)).toReal) =ᵐ[P] g by
              choose g hgmeas hgae using  fun n => equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf hX γ (gmcLowerBoxApprox j n) hM 
              let gLim (ω : Ω) := limUnder atTop fun n => g n ω
              have hgLim : Measurable[equatorGFFRawDistributionSigma X] gLim := by
                let  := equatorGFFRawDistributionSigma X
                exact (StronglyMeasurable.limUnder 
                   fun n => (hgmeas n).stronglyMeasurable ).measurable
              have hEq : (fun ω => (M ω (gmcLowerBox j)).toReal) =ᵐ[P] gLim := by
                filter_upwards [ ae_all_iff.mpr hgae ] with ω hω
                exact (show Tendsto .. by
                    exact  Filter.Tendsto.congr' (Filter.Eventually.of_forall hω)
                      (gmcLowerBoxApprox_integral_tendsto ..) ).limUnder_eq.symm
              grind 
          let eval : Ω → TestFn → ℝ := fun ω => X ω
          have hgComap : Measurable[(MeasurableSpace.pi).comap eval] gΩ := by
            assumption
          obtain ⟨g, hg, hFactor⟩ := hgComap.exists_eq_measurable_comp
          refine ⟨g, hg, ?_⟩
          filter_upwards [hEq] with ω hω
          rw [hFactor] at hω
          assumption 
      let gE (q : _) := ENNReal.ofReal (max 0 (g q))
      refine ⟨gE, by fun_prop, ?_⟩
      filter_upwards [hEq] with ω hω
      have hnonneg : 0 ≤ g (eval ω) := by
        rw [← show (M ω (gmcLowerBox j)).toReal = g (eval ω) by assumption]
        positivity
      exact (ENNReal.ofReal_toReal (@MeasureTheory.measure_ne_top ℂ _ _ (hfinite ω) _)).symm.trans (by grind)
    | none =>
      obtain ⟨gΩ, hgΩ, hInt⟩ :=
        equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf hX γ (1 : BoundedContinuousFunction ℂ ℝ) hM
      obtain ⟨g, hg, hFactor⟩ := (show Measurable[(MeasurableSpace.pi).comap eval] gΩ by assumption).exists_eq_measurable_comp
      let gE (q : _) := ENNReal.ofReal (max 0 (g q))
      have hMassEq : (fun ω => (M ω Set.univ).toReal) =ᵐ[P]
          fun ω => g (eval ω) := by
        aesop
      refine ⟨gE, by fun_prop, ?_⟩
      filter_upwards [hMassEq] with ω hω
      have hmass  :=
        @MeasureTheory.measure_ne_top ℂ _ _ (hfinite ω) Set.univ
      have hnonneg : 0 ≤ g (eval ω) := by
        rw [← hω]
        positivity
      exact (ENNReal.ofReal_toReal hmass).symm.trans (by grind)

  choose g hg hEq using hcoord
  let E (q : TestFn → ℝ) (i : Option (ℚ × ℚ)) := g i q
  have hE : Measurable E := by
    fun_prop
  have hAE : (fun ω => gmcFiniteMeasureEval ⟨M ω, hfinite ω⟩) =ᵐ[P]
      fun ω => E (eval ω) := by
    filter_upwards [ae_all_iff.mpr hEq] with ω hω
    grind
  grind

/-- Pulling a measurable field/finite-measure functional back along an `IsGMCOf` limit gives a
measurable function of the field, up to almost-sure equality. -/
theorem equatorGFF_GMC_function_field_proxy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun p : (TestFn → ℝ) × Measure ℂ => H p.1 p.2)) :
    ∃ h : (TestFn → ℝ) → ℝ≥0∞, Measurable h ∧
      (fun ω => H (fun f => X ω f) (M ω)) =ᵐ[P]
        fun ω => h (fun f => X ω f) := by
  obtain ⟨G, hG, hGfactor⟩ := gmc_measurable_function_factors_through_finite_eval H hH
  obtain ⟨E, hE, hEae⟩ := equatorGFF_GMC_finiteEval_field_proxy P X hX γ M hM
  let eval : Ω → TestFn → ℝ := fun ω => X ω
  let h (q : TestFn → ℝ) := G (q, E q)
  have hh : Measurable h := by
    fun_prop
  have hEq : (fun ω => H (eval ω) (M ω)) =ᵐ[P]
      fun ω => h (eval ω) := by
    filter_upwards [hEae] with ω hω
    have hfact := congrFun hGfactor (eval ω, ⟨M ω, hM.1 ω⟩)
    have hfact' : H (eval ω) (M ω) =
        G (eval ω, gmcFiniteMeasureEval ⟨M ω, hM.1 ω⟩) := by
      assumption
    grind
  grind

end

end DOZZ.Proofs

end
