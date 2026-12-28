module

public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.MetricSpace.Thickening
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.Moments.InversionKernelLaw
public import Mathlib.Analysis.SpecificLimits.Basic
public import DOZZ.GMC.Assembly.CircleIntensity
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import DOZZ.GMC.Assembly.CutoffCauchy
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

section

open Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Assembly

/-- Countable continuous tests on an open chart with mass-control cutoffs. -/
structure ChartTestSystem (U : Set ℂ) where
  K : ℕ → Set ℂ
  compact : ∀ n, IsCompact (K n)
  subset : ∀ n, K n ⊆ U
  mono : ∀ n, K n ⊆ K (n + 1)
  cofinal : ∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n
  test : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ
  test_compact : ∀ i, HasCompactSupport (test i : ℂ → ℝ)
  test_support : ∀ i, tsupport (test i : ℂ → ℝ) ⊆ K i.1
  dense : ∀ n (g : C(ℂ, ℝ)), HasCompactSupport g → tsupport g ⊆ K n →
    ∀ δ : ℝ, 0 < δ → ∃ m, ∀ x, ‖test (n, m) x - g x‖ < δ
  mass : ℕ → BoundedContinuousFunction ℂ ℝ
  mass_nonneg : ∀ n x, 0 ≤ mass n x
  mass_le_one : ∀ n x, mass n x ≤ 1
  mass_eq_one : ∀ n, ∀ x ∈ K n, mass n x = 1
  mass_compact : ∀ n, HasCompactSupport (mass n : ℂ → ℝ)
  mass_support : ∀ n, tsupport (mass n : ℂ → ℝ) ⊆ U

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

namespace ChartTestSystem

variable {U : Set ℂ}

/-- Index of all tests: dense tests and mass-control cutoffs. -/
abbrev Index := (ℕ × ℕ) ⊕ ℕ

/-- All tests of the system. -/
def allTest (T : ChartTestSystem U) : Index → BoundedContinuousFunction ℂ ℝ
  | .inl i => T.test i
  | .inr n => T.mass n

/-- A compact chart carrying each test. -/
def chart (T : ChartTestSystem U) : Index → Set ℂ
  | .inl i => T.K i.1
  | .inr n => tsupport (T.mass n : ℂ → ℝ)

theorem chart_compact (T : ChartTestSystem U) (i : Index) : IsCompact (T.chart i) := by
  cases i with
  | inl i => exact T.compact i.1
  | inr n => exact T.mass_compact n

theorem chart_subset (T : ChartTestSystem U) (i : Index) : T.chart i ⊆ U := by
  cases i with
  | inl i => exact T.subset i.1
  | inr n => exact T.mass_support n

theorem allTest_eq_zero (T : ChartTestSystem U) (i : Index) (x : ℂ) (hx : x ∉ T.chart i) :
    T.allTest i x = 0 := by
  cases i with
  | inl i => exact image_eq_zero_of_notMem_tsupport fun h => hx (T.test_support i h)
  | inr n => exact image_eq_zero_of_notMem_tsupport hx

theorem abs_allTest_le (T : ChartTestSystem U) (i : Index) (x : ℂ) :
    |T.allTest i x| ≤ ‖T.allTest i‖ := by
  rw [← Real.norm_eq_abs]
  exact (T.allTest i).norm_coe_le_norm x

theorem K_subset_tsupport_mass (T : ChartTestSystem U) (n : ℕ) :
    T.K n ⊆ tsupport (T.mass n) := by
  intro x hx
  apply subset_tsupport
  simp [T.mass_eq_one n x hx]

end ChartTestSystem

/-- The admissible cutoff integral is bounded in expectation by the test bound times the chart
reference mass. -/
theorem lintegral_ofReal_abs_admissibleCutoffIntegral_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ)
    (hr : Real.exp (-r) ≤ ε₀) (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f) (hfL : ∀ x, |f x| ≤ L)
    (hfK : ∀ x ∉ K, f x = 0) :
    ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y g r f ω| ∂P ≤
      ENNReal.ofReal L * logRegularizationReference U dens K := by
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_chartMass_le hY K g r hr L (f := fun x => |f x|) (continuous_abs.measurable.comp hf) hfL)
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  rw [← lintegral_cutoff_integrand_eq_chartMass (P := P) (U := U) (dens := dens) (Y := Y) (f := fun x => |f x|) K g r ω (fun x => abs_nonneg _) (fun x hx => by grind)]
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Fast cutoff sequence built from Cauchy thresholds. -/
def fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (j : ℕ) : ℝ :=
  c + j + ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1), |R (e i) k|

theorem le_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (c : ℝ) (hc : 0 ≤ c) (i k j : ℕ) (hik : i ≤ k) (hkj : k ≤ j) :
    R (e i) k ≤ fastCutoff R e c j := by
  unfold fastCutoff
  have hinner : |R (e i) k| ≤ ∑ i' ∈ Finset.range (k + 1), |R ..| :=
    Finset.single_le_sum (f := fun i' => |R ..|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by linarith))
  have houter : ∑ i' ∈ Finset.range _, |R _ k| ≤
      ∑ k' ∈ Finset.range (j + 1), ∑ i' ∈ Finset.range _, |R ..| :=
    Finset.single_le_sum (f := fun k' => ∑ i' ∈ Finset.range (k' + 1), |R (e i') k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by linarith))
  grind

theorem const_le_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (j : ℕ) : c ≤ fastCutoff R e c j := by
  unfold fastCutoff
  grind [Finset.sum_nonneg]

theorem tendsto_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fastCutoff R e c) atTop atTop :=
  tendsto_atTop_mono (by
      intro j
      unfold fastCutoff
      grind [Finset.sum_nonneg]) tendsto_natCast_atTop_atTop

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Samples along which every test converges on the fast sequence and every unit chart mass is
finite. -/
def realizationGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (T : ChartTestSystem U) (γ : ℝ) (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) : Set Ω :=
  {ω | (∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ
      (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)) ∧
    ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤}

theorem realizationGoodSet_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index) (c : ℝ) :
    MeasurableSet (realizationGoodSet P U dens Y T γ R e c) := by
  have h2 : MeasurableSet {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} := by
    rw [show {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
        chartUnitMass .. ≠ ⊤} =
        ⋂ j , ⋂ i ,
          {ω | chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} by ext ω; simp]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      (wickEventMass_measurable hY γ _ MeasurableSet.univ measurable_const) (measurableSet_singleton _).compl
  exact (show MeasurableSet {ω | ∀ i : ℕ, ∃ L , Tendsto (fun j => admissibleCutoffIntegral P U
      dens Y γ (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)} by
      rw [show {ω | ∀ i : ℕ, ∃ L , Tendsto ..} = ⋂ i , {ω | ∃ L ,
            Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j)
              (T.allTest (e i)) ω) atTop (𝓝 L)} by ext ω; simp]
      exact MeasurableSet.iInter fun i => StronglyMeasurable.measurableSet_exists_tendsto
        fun j => (admissibleCutoffIntegral_measurable _ (by fun_prop) hY γ).stronglyMeasurable).inter h2

theorem ae_mem_realizationGoodSet
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ)
    (hR : ∀ i k r s, R i k ≤ r → R i k ≤ s →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
          ENNReal.ofReal ((1 / 2) ^ k))
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) (hcut : Real.exp (-c) ≤ ε₀) :
    ∀ᵐ ω ∂P, ω ∈ realizationGoodSet P U dens Y T γ R e c := by
  have h2 : ∀ᵐ ω ∂P, ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_lt_top (wickEventMass_measurable hY γ _ MeasurableSet.univ measurable_const) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_measure_ne_top hY (T.chart_compact i) (T.chart_subset i))) (lintegral_chartMass_le hY _ γ (fastCutoff R e c j) (le_trans (Real.exp_le_exp.mpr (by grind [const_le_fastCutoff])) hcut) 1 measurable_const fun _ => le_rfl))] with ω hω
    grind
  filter_upwards [  by
      apply ae_forall_tendsto_of_summable_lintegral_abs_increments P  fun i j => admissibleCutoffIntegral_measurable _ (T.allTest (e i)).continuous.measurable hY γ 
      intro i
      set t := T.allTest _
      have hcutj j : Real.exp (-fastCutoff R e c j) ≤ ε₀ :=
        le_trans (Real.exp_le_exp.mpr (by grind [const_le_fastCutoff])) hcut
      set B : ℝ≥0∞ := 2 * (ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)))
        with hBdef
      have hBfin : B ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_measure_ne_top hY (T.chart_compact _) (T.chart_subset _)))
      have hterm j : ∫⁻ ω, ENNReal.ofReal
          |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j.succ) t ω -
            admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) t ω| ∂P ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ j) + Set.indicator {j  | j < i} (fun _ => B) j := by
        by_cases hj : i ≤ j
        · refine le_trans (hR (e i) j _ _ (le_fastCutoff R e c hc i j (j + 1) hj (by omega))
            (le_fastCutoff R e c hc i j j hj le_rfl)).le le_self_add
        · rw [Set.indicator_of_mem (by
    grind)]
          refine le_trans ?_ le_add_self
          have hmeas k : Measurable (admissibleCutoffIntegral P U dens Y γ
              (fastCutoff R e c k) t) :=
            admissibleCutoffIntegral_measurable _ t.continuous.measurable hY γ
          have hbound k := lintegral_ofReal_abs_admissibleCutoffIntegral_le P U dens ε₀ Y hY
            _ γ _ (hcutj k) ‖t‖ t t.continuous.measurable (T.abs_allTest_le _)
            (T.allTest_eq_zero _)
          exact (LE.le.trans_eq (by
          apply lintegral_mono
          intro ω
          beta_reduce
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          apply ENNReal.ofReal_le_ofReal <;> grind) (lintegral_add_left (by fun_prop) _)).trans ((add_le_add (hbound j.succ) (hbound j)).trans_eq (by ring))
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
      rw [ENNReal.tsum_add]
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · rw [← ENNReal.ofReal_tsum_of_nonneg  fun j => by positivity 
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        simp
      · rw [tsum_eq_sum (s := Finset.range i) fun j hj => by
         simp_all]
        simp_all  , h2] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- On the good set, a continuous test supported in an exhausting compact differs from a nearby
dense test by at most `δ` times the mass-control cutoff integral. -/
theorem abs_admissibleCutoffIntegral_sub_le_mass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ r : ℝ)
    (ω : Ω) (n : ℕ)
    (hω : chartUnitMass P U dens (T.chart (.inr n)) Y γ r ω ≠ ⊤)
    (g h : ℂ → ℝ) (hg : Measurable g) (hh : Measurable h) (Lg Lh : ℝ)
    (hgL : ∀ x, |g x| ≤ Lg) (hhL : ∀ x, |h x| ≤ Lh)
    (hgK : ∀ x ∉ T.K n, g x = 0) (hhK : ∀ x ∉ T.K n, h x = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : ∀ x, |g x - h x| ≤ δ) :
    |admissibleCutoffIntegral P U dens Y γ r g ω - admissibleCutoffIntegral P U dens Y γ r h ω| ≤
      δ * admissibleCutoffIntegral P U dens Y γ r (T.mass n) ω := by
  set S := T.chart _
  have hKS  := T.K_subset_tsupport_mass n
  have hgS : ∀ x ∉ S, _ := fun x hx => hgK x fun h' => hx (hKS h')
  have hhS : ∀ x ∉ S, _ := fun x hx => hhK x fun h' => hx (hKS h')
  have hχS : ∀ x ∉ S, (T.mass n : _) x = 0 := T.allTest_eq_zero _
  have hχL : ∀ x, |(_ : ℂ → ℝ) x| ≤ 1 := fun x => by
    rw [abs_le]; constructor <;> linarith [T.mass_nonneg n x, T.mass_le_one n x]
  have hdiffm : Measurable  fun x => _ - h x  := hg.sub hh
  have hdiffL : ∀ x, |_ - _| ≤ Lg + Lh := fun x =>
    (abs_sub ..).trans (add_le_add (hgL x) (hhL x))
  have hdiffS : ∀ x ∉ S, g x - h x = 0 := fun x hx => by grind
  have hsplit : admissibleCutoffIntegral P U dens Y γ r g ω =
      admissibleCutoffIntegral P U dens Y γ r (fun x => g x - h x) ω +
        admissibleCutoffIntegral P U dens Y γ r h ω := by
    rw [← admissibleCutoffIntegral_add hY S γ _ r ω Lh hω hdiffm hh hdiffL hhL hdiffS hhS]
    simp
  have hband x : |g x - h x| ≤ δ * (T.mass n : ℂ → ℝ) x := by
    by_cases hx : x ∈ T.K n
    · simp_all [T.mass_eq_one n x hx]
    · rw [hgK x hx, hhK x hx, sub_zero, abs_zero]
      exact mul_nonneg hδ (T.mass_nonneg ..)
  have hδχm  := (T.mass n).continuous.measurable.const_mul δ
  have hδχL : ∀ x, |δ * (_ : ℂ → ℝ) x| ≤ δ := fun x => by
    rw [abs_mul, abs_of_nonneg hδ]
    bound
  have hnegL : ∀ x, |-δ * (T.mass n : _) x| ≤ δ := fun x => by
    grind
  have hup := admissibleCutoffIntegral_mono hY S γ _ r ω δ hω hdiffm hδχm hdiffL hδχL hdiffS fun x hx => by grind fun x => (le_abs_self _).trans (hband x)
  have hlow := admissibleCutoffIntegral_mono hY S γ δ r ω _ hω (by fun_prop) hdiffm hnegL hdiffL fun x hx => by grind hdiffS fun x => by
     grind
  rw [admissibleCutoffIntegral_smul] at hup hlow
  grind

end DOZZ.Assembly

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal CompactlySupported

namespace DOZZ.Assembly

open DOZZ.Proofs

open Classical in
/-- Extension by zero of a compactly supported continuous test on a chart. -/
def extendFromChart (U : Set ℂ) (g : C_c(U, ℝ)) : ℂ → ℝ :=
  fun x => if h : x ∈ U then g ⟨x, h⟩ else 0

section Extend

variable {U : Set ℂ}

theorem extendFromChart_of_notMem (g : C_c(U, ℝ)) (x : ℂ) (hx : x ∉ U) :
    extendFromChart U g x = 0 := by
  simp [extendFromChart, hx]

theorem isCompact_image_tsupport (g : C_c(U, ℝ)) :
    IsCompact (Subtype.val '' tsupport g) :=
  g.hasCompactSupport.image continuous_subtype_val

theorem support_extendFromChart_subset (g : C_c(U, ℝ)) :
    Function.support (extendFromChart U g) ⊆ Subtype.val '' tsupport g := by
  intro x hx
  by_cases hxU : x ∈ U
  · refine ⟨⟨x, hxU⟩, subset_tsupport _ ?_, rfl⟩
    simp_all [extendFromChart]
  · exact absurd (extendFromChart_of_notMem g x hxU) hx

theorem tsupport_extendFromChart_subset (g : C_c(U, ℝ)) :
    tsupport (extendFromChart U g) ⊆ Subtype.val '' tsupport g :=
  closure_minimal (support_extendFromChart_subset g) (isCompact_image_tsupport g).isClosed

theorem hasCompactSupport_extendFromChart (g : C_c(U, ℝ)) :
    HasCompactSupport (extendFromChart U g) :=
  (isCompact_image_tsupport g).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_extendFromChart_subset g)

theorem tsupport_extendFromChart_subset_chart (g : C_c(U, ℝ)) :
    tsupport (extendFromChart U g) ⊆ U :=
  (tsupport_extendFromChart_subset g).trans (by simp)

theorem continuous_extendFromChart (hU : IsOpen U) (g : C_c(U, ℝ)) :
    Continuous (extendFromChart U g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hcomp : extendFromChart U g ∘ Subtype.val = g := funext (by
        intro y
        simp [extendFromChart])
    have h : ContinuousAt (extendFromChart U g ∘ Subtype.val) ⟨x, hx⟩ := by
      rw [hcomp]; fun_prop
    exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isCompact_image_tsupport g).isClosed.isOpen_compl.mem_nhds fun h =>
                            hx (Subtype.coe_image_subset _ _ h)] with y hy
    exact (Function.notMem_support.mp fun h => hy (support_extendFromChart_subset g h)).symm

theorem extendFromChart_add (g₁ g₂ : C_c(U, ℝ)) :
    extendFromChart U (g₁ + g₂) = fun x => extendFromChart U g₁ x + extendFromChart U g₂ x := by
  funext x
  by_cases hx : x ∈ U
  · simp [extendFromChart, hx]
  simp [extendFromChart, hx]

theorem extendFromChart_smul (c : ℝ) (g : C_c(U, ℝ)) :
    extendFromChart U (c • g) = fun x => c * extendFromChart U g x := by
  funext x
  by_cases hx : x ∈ U
  · simp [extendFromChart]
  · simp [extendFromChart]

theorem extendFromChart_nonneg (g : C_c(U, ℝ)) (hg : 0 ≤ g) (x : ℂ) :
    0 ≤ extendFromChart U g x := by
  by_cases hx : x ∈ U
  · simp only [extendFromChart, hx, dite_true]; apply hg <;> assumption
  simp [extendFromChart, hx]

end Extend

/-- Limits of cutoff integrals along the fast sequence. -/
def realizationLimit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index) (c : ℝ)
    (ω : Ω) (f : ℂ → ℝ) : ℝ :=
  limUnder atTop (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω)

theorem tendsto_realizationLimit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω) atTop
      (𝓝 (realizationLimit P U dens Y γ R e c ω f)) :=
  tendsto_nhds_limUnder (by
      obtain ⟨n, hn⟩ := T.cofinal _ hfc hfU
      have hgK : ∀ x ∉ _, _ := fun x hx => image_eq_zero_of_notMem_tsupport
        fun h => hx (hn h)
      obtain ⟨Lg, hLg⟩ := hf.bounded_above_of_compact_support hfc
      have hgL : ∀ x, |f x| ≤ Lg := fun x => by simp_all
      -- convergence of the mass-control cutoff
      obtain ⟨i₀, hi₀⟩ := he (.inr n)
      obtain ⟨Lχ, hLχ⟩ := hω.1 i₀
      rw [hi₀] at hLχ
      have hχconv : Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ _
          (T.mass n) ω) atTop _ := hLχ
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hχconv).exists_norm_le
      have hBj j : admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) (T.mass n) ω ≤
          B := (le_abs_self _).trans (by bound)
      have hB0  := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε hε
      set δ : ℝ := ε / (4 * (B + 1)) with hδdef
      have hδ : 0 < δ := by positivity
      obtain ⟨m, hm⟩ := T.dense n ⟨f, hf⟩ hfc hn δ hδ
      set h := T.test _
      obtain ⟨i₁, hi₁⟩ := he (.inl (n, m))
      obtain ⟨Lh, hLh⟩ := hω.1 i₁
      rw [hi₁] at hLh
      have hhconv : Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ _
          h ω) atTop _ := hLh
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hhconv.cauchySeq (ε / 2) (by linarith)
      refine ⟨N, fun a ha b hb => ?_⟩
      have hhK : ∀ x ∉ T.K n, (h : _) x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
        fun h' => hx (T.test_support _ h')
      have hclose : ∀ x, |f x - _| ≤ δ := fun x => by
        have := hm x
        rw [Real.norm_eq_abs, abs_sub_comm] at this
        exact this.le
      have happrox j : |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) h ω| ≤ δ * B := by
        refine (abs_admissibleCutoffIntegral_sub_le_mass P U dens ε₀ Y hY T γ _ ω n (hω.2 j _)
          f h hf.measurable h.continuous.measurable Lg _ hgL (T.abs_allTest_le (.inl (n, m)))
          hgK hhK δ hδ.le hclose).trans ?_
        simp_all
      have hδB : δ * B < ε / 4 := by
        rw [hδdef]
        have h4 : 0 < 4 * (B + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ h4 (by norm_num)]
        nlinarith
      grind [Real.dist_eq])

theorem realizationLimit_add
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f₁ f₂ : ℂ → ℝ) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₁c : HasCompactSupport f₁) (hf₂c : HasCompactSupport f₂)
    (hf₁U : tsupport f₁ ⊆ U) (hf₂U : tsupport f₂ ⊆ U) :
    realizationLimit P U dens Y γ R e c ω (fun x => f₁ x + f₂ x) =
      realizationLimit P U dens Y γ R e c ω f₁ + realizationLimit P U dens Y γ R e c ω f₂ := by
  obtain ⟨n, hn⟩ := T.cofinal _ (hf₁c.union hf₂c)
    (union_subset hf₁U hf₂U)
  obtain ⟨L₁, hL₁⟩ := hf₁.bounded_above_of_compact_support hf₁c
  obtain ⟨L₂, hL₂⟩ := hf₂.bounded_above_of_compact_support hf₂c
  have hlin j  :=
    admissibleCutoffIntegral_add hY _ γ L₁ _ ω L₂ (hω.2 j (.inl (n, 0))) hf₁.measurable hf₂.measurable (fun x => by simp_all) (fun x => by simp_all) (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn (Or.inl h))) fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn (Or.inr h))
  have hsum := tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω
    (fun x => f₁ x + f₂ x) (hf₁.add hf₂) (hf₁c.add hf₂c) ((tsupport_add f₁ f₂).trans (union_subset hf₁U hf₂U))
  rw [funext hlin] at hsum
  exact tendsto_nhds_unique hsum ((tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f₁ hf₁ hf₁c hf₁U).add (tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f₂ hf₂ hf₂c hf₂U))

theorem realizationLimit_smul
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (a : ℝ) (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    realizationLimit P U dens Y γ R e c ω (fun x => a * f x) =
      a * realizationLimit P U dens Y γ R e c ω f := by
  have hsmul := tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω
    (fun x => a * f x) (continuous_const.mul hf) hfc.mul_left ((tsupport_mul_subset_right ).trans hfU)
  simp only [admissibleCutoffIntegral_smul] at hsmul
  exact tendsto_nhds_unique hsmul ((tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU).const_mul a)

theorem realizationLimit_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (hf0 : ∀ x, 0 ≤ f x) :
    0 ≤ realizationLimit P U dens Y γ R e c ω f := by
  refine ge_of_tendsto (tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU)
    (Eventually.of_forall fun j => ?_)
  exact integral_nonneg fun x => mul_nonneg (hf0 x) (by positivity)

/-- The positive linear limit functional of a sample on continuous tests compactly supported in
the chart; it vanishes off the good set. -/
def realizationFunctional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω) : C_c(U, ℝ) →ₚ[ℝ] ℝ := by
  classical
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · exact PositiveLinearMap.mk₀
      { toFun := fun g => realizationLimit P U dens Y γ R e c ω (extendFromChart U g)
        map_add' := fun g₁ g₂ => by
          rw [extendFromChart_add]
          exact realizationLimit_add P U dens ε₀ Y hY T γ R e he c ω hω _ _
            (continuous_extendFromChart hU g₁) (continuous_extendFromChart hU g₂)
            (hasCompactSupport_extendFromChart g₁) (hasCompactSupport_extendFromChart g₂)
            (tsupport_extendFromChart_subset_chart g₁) (tsupport_extendFromChart_subset_chart g₂)
        map_smul' := fun a g => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [extendFromChart_smul]
          exact realizationLimit_smul P U dens ε₀ Y hY T γ R e he c ω hω a _
            (continuous_extendFromChart hU g) (hasCompactSupport_extendFromChart g)
            (tsupport_extendFromChart_subset_chart g) }
      (fun g hg => realizationLimit_nonneg P U dens ε₀ Y hY T γ R e he c ω hω _
        (continuous_extendFromChart hU g) (hasCompactSupport_extendFromChart g)
        (tsupport_extendFromChart_subset_chart g) (extendFromChart_nonneg g hg))
  · exact 0

/-- The realized random measure: the push-forward of the Riesz measure of the limit functional
on the good set, and zero elsewhere. -/
def realizationMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω) : Measure ℂ := by
  classical
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  exact if ω ∈ realizationGoodSet P U dens Y T γ R e c then
    Measure.map Subtype.val
      (RealRMK.rieszMeasure (realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω))
  else 0

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal CompactlySupported

namespace DOZZ.Assembly

open DOZZ.Proofs

section Props

variable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ)

theorem realizationMeasure_of_mem (ω : Ω) (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c) :
    letI : LocallyCompactSpace U := hU.locallyCompactSpace
    realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω = Measure.map Subtype.val
      (RealRMK.rieszMeasure (realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω)) := by
  simp [realizationMeasure, hω]

theorem realizationMeasure_of_notMem (ω : Ω) (hω : ω ∉ realizationGoodSet P U dens Y T γ R e c) :
    realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω = 0 := by
  simp [realizationMeasure, hω]

/-- The realized measure is carried by the chart. -/
theorem realizationMeasure_compl (ω : Ω) :
    realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω Uᶜ = 0 := by
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · rw [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
      Measure.map_apply measurable_subtype_coe hU.isClosed_compl.measurableSet]
    simp
  · rw [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω, Measure.coe_zero,
      Pi.zero_apply]

/-- The realized measure is finite on compact subsets of the chart. -/
theorem realizationMeasure_lt_top_of_isCompact (ω : Ω) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ U) : realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω K < ⊤ := by
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · rw [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
      Measure.map_apply measurable_subtype_coe hK.measurableSet]
    exact (show IsCompact _ by
        simp_all [Subtype.isCompact_iff, inter_eq_right.mpr hKU]).measure_lt_top
  · rw [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω, Measure.coe_zero,
      Pi.zero_apply]
    simp

/-- On the good set, integrals of continuous tests with compact support in the chart are the
cutoff limits. -/
theorem integral_realizationMeasure (ω : Ω) (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω =
      realizationLimit P U dens Y γ R e c ω f := by
  let  := hU.locallyCompactSpace
  rw [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
  have hcomp : IsCompact ((Subtype.val : U → ℂ) ⁻¹' tsupport f) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hfU]
    assumption
  have hsupp : HasCompactSupport (f ∘ (Subtype.val : U → ℂ)) := by
    refine hcomp.of_isClosed_subset (isClosed_tsupport _) ?_
    exact closure_minimal (fun y hy => subset_tsupport f hy)
      ((isClosed_tsupport f).preimage continuous_subtype_val)
  let g : C_c(U, ℝ) := ⟨⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩, hsupp⟩
  have hint := RealRMK.integral_rieszMeasure
    (realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω) g
  have hext : extendFromChart U g = f := by
    funext x
    by_cases hx : x ∈ U
    · simp_all [extendFromChart, g]
    · rw [extendFromChart_of_notMem g x hx]
      exact (image_eq_zero_of_notMem_tsupport fun h => hx (hfU h)).symm
  rw [show ∀ (g : C_c(U, ℝ)), realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω g = realizationLimit .. by
      intro g
      simp only [realizationFunctional, hω, dite_true]
      rfl, hext] at hint
  assumption

end Props

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal CompactlySupported

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Every measure of an open set with nonempty complement is the supremum of its continuous
ramp integrals. -/
theorem measure_isOpen_eq_iSup_openRamp (μ : Measure ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hVc : Vᶜ.Nonempty) :
    μ V = ⨆ k , ∫⁻ x, ENNReal.ofReal (openRamp V k x) ∂μ := by
  have hrampMeas k : Measurable  fun x => ENNReal.ofReal (openRamp V k x)  :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← lintegral_iSup hrampMeas fun k m hkm x =>
   ENNReal.ofReal_le_ofReal (openRamp_mono V x hkm)]
  have hlim x  :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun k m hkm =>
      ENNReal.ofReal_le_ofReal (openRamp_mono V x hkm)) (openRamp_tendsto V x hV hVc)
  simp [hlim, lintegral_indicator_const hV.measurableSet]

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ)

include hY he in
/-- Cutoff limits of a continuous test supported in the chart are measurable on the good set. -/
theorem measurable_indicator_realizationLimit (f : ℂ → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    Measurable ((realizationGoodSet P U dens Y T γ R e c).indicator
       fun ω => realizationLimit P U dens Y γ R e c ω f ) := by
  refine measurable_of_tendsto_metrizable (f := fun j => (realizationGoodSet P U dens Y T γ R e c
    ).indicator (admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f))
    (fun j => (admissibleCutoffIntegral_measurable _ hf.measurable hY γ).indicator (realizationGoodSet_measurable P U dens ε₀ Y hY ..)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · grind [Set.indicator_of_mem, tendsto_realizationLimit]
  simp_all

/-- On the good set, nonnegative continuous tests supported in the chart integrate to their
cutoff limits in the extended sense. -/
theorem lintegral_realizationMeasure (ω : Ω) (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω =
      ENNReal.ofReal (realizationLimit P U dens Y γ R e c ω f) := by
  set μ := realizationMeasure P U hU dens ε₀ Y hY T γ R e he ..
  have hfin : μ _ < ⊤ :=
    realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω _ hfc hfU
  obtain ⟨L, hL⟩ := hf.bounded_above_of_compact_support hfc
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport f) (subset_tsupport f)]
      have : IsFiniteMeasure (μ.restrict (tsupport f)) := ⟨by
        simp_all⟩
      exact Integrable.of_bound hf.aestronglyMeasurable L (ae_of_all _ hL)) (ae_of_all _ hf0),
    integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU]

/-- The mass of an open set whose closure lies in an exhausting compact is measurable. -/
theorem measurable_realizationMeasure_isOpen (n : ℕ) (V : Set ℂ) (hV : IsOpen V)
    (hVK : closure V ⊆ T.K n) :
    Measurable  fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω V  := by
  have hramp k : Continuous (openRamp V k) ∧ HasCompactSupport (openRamp V k) ∧
      tsupport (openRamp V k) ⊆ U := by
    have hsupp : tsupport (openRamp V k) ⊆ T.K n := by
      refine (closure_mono ?_).trans ((closure_mono subset_closure).trans
        ((T.compact n).isClosed.closure_subset_iff.mpr hVK))
      intro x hx
      by_contra hxV
      apply hx
      grind [openRamp_apply, Metric.infDist_zero_of_mem]
    exact ⟨by fun_prop, (T.compact n).of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans (T.subset n)⟩
  rw [show (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω V) = fun ω =>
      ⨆ k , ENNReal.ofReal ((realizationGoodSet P U dens Y T γ R e c).indicator
        (fun ω => realizationLimit P U dens Y γ R e c ω (openRamp V k)) ω) by
      funext ω
      by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
      · rw [measure_isOpen_eq_iSup_openRamp _ V hV (by
            by_contra h
            rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
            subst h
            exact NormedSpace.unbounded_univ ℝ ℂ ((T.compact n).isBounded.subset (subset_closure.trans hVK)))]
        grind [Set.indicator_of_mem, lintegral_realizationMeasure, openRamp_nonneg]
      · rw [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω]
        simp [Set.indicator_of_notMem hω]]
  exact Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
    (measurable_indicator_realizationLimit P U dens ε₀ Y hY T γ R e he c _ (by fun_prop)
      (hramp k).2.1 (hramp k).2.2)

omit [IsProbabilityMeasure P] in
include hU in
/-- The interiors of the exhausting compacts exhaust the chart. -/
theorem iUnion_interior_K :  ⋃ n, interior (T.K n)  = U := by
  apply subset_antisymm
  · exact iUnion_subset fun n => interior_subset.trans (T.subset n)
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := T.cofinal (Metric.closedBall x (δ / 2)) (isCompact_closedBall ..)
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
    exact mem_iUnion.mpr ⟨n, interior_maximal (Metric.ball_subset_closedBall.trans hn) Metric.isOpen_ball
                          (Metric.mem_ball_self (by linarith))⟩

/-- The realized random measure is measurable. -/
theorem measurable_realizationMeasure :
    Measurable  fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω  := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmono : Monotone  fun n => A ∩ _  := fun n m hnm =>
    inter_subset_inter_right _ (interior_mono (monotone_nat_of_le_succ T.mono hnm))
  rw [show (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω A) = fun ω =>
      ⨆ n, (realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω).restrict
        (interior (T.K n)) A by
      funext ω
      rw [← measure_inter_conull 
        (realizationMeasure_compl P U hU dens ε₀ Y hY T γ R e he c ω), show A ∩ U = ⋃ n, A ∩ interior _ by rw [← inter_iUnion, iUnion_interior_K U hU T],
        hmono.measure_iUnion]
      simp_rw [Measure.restrict_apply hA]]
  exact Measurable.iSup fun n => (Measure.measurable_coe hA).comp
    (by
      have hcl  :=
        (closure_mono interior_subset).trans (T.compact n).isClosed.closure_subset
      have hfin : ∀ ω, IsFiniteMeasure _ := fun ω => ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono interior_subset)
          (realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω _ (T.compact n)
            (T.subset n))⟩
      refine Measurable.measure_of_isPiSystem (S := {s  | IsOpen s})
        (BorelSpace.measurable_eq.trans rfl) isPiSystem_isOpen ?_ ?_
      · intro s hs
        have hs' : IsOpen s := hs
        simp_rw [Measure.restrict_apply hs'.measurableSet]
        exact measurable_realizationMeasure_isOpen P U hU dens ε₀ Y hY T γ R e he c n _
          (hs'.inter isOpen_interior) ((closure_mono inter_subset_right).trans hcl)
      · simp_rw [Measure.restrict_apply_univ]
        exact measurable_realizationMeasure_isOpen P U hU dens ε₀ Y hY T γ R e he c n _
          isOpen_interior hcl)

end Measurable

end DOZZ.Assembly

end

section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set

open scoped Distributions ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Convergence in expected absolute value implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_lintegral_ofReal_abs {Ω ι : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (P : Measure Ω) (F : ι → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ i, AEStronglyMeasurable (F i) P) (hG : AEStronglyMeasurable G P)
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P) l (𝓝 0)) :
    TendstoInMeasure P F l G := by
  apply tendstoInMeasure_of_tendsto_eLpNorm  one_ne_zero
  have heq : (fun i => eLpNorm (F i - G) 1 P) =
      fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P := by
    funext i
    rw [eLpNorm_one_eq_lintegral_enorm (by fun_prop)]
    simp [Real.enorm_eq_ofReal_abs]
  grind

section Exists

variable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ChartTestSystem.Index → ℕ → ℝ)
    (hR : ∀ i k r s, R i k ≤ r → R i k ≤ s →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    (e : ℕ → ChartTestSystem.Index) (he : Function.Surjective e) (c : ℝ) (hc : 0 ≤ c)
    (hcut : Real.exp (-c) ≤ ε₀)

include hγ hγ2 hR hc hcut in
/-- Cutoff integrals of a continuous test with compact support in the chart converge in `L¹(P)`
to its integral against the realized measure. -/
theorem tendsto_lintegral_abs_sub_realizationMeasure (f : ℂ → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω| ∂P) atTop (𝓝 0) := by
  obtain ⟨Lf, hLf⟩ := hf.bounded_above_of_compact_support hfc
  have hFm r  :=
    admissibleCutoffIntegral_measurable r hf.measurable hY γ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · simp_all
  obtain ⟨R₀, hR₀⟩ := admissibleCutoffIntegral_L1_uniform_cauchy hY _ hfc hfU Lf (ENNReal.toReal_pos hε.ne' hεtop) isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩)
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω|) atTop
      (𝓝 (ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
        ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω|)) := by
    filter_upwards [(ae_mem_realizationGoodSet P U dens ε₀ Y hY T γ R hR e c hc hcut)] with ω hω
    rw [integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU)))
  exact (Eq.trans_le (by
apply lintegral_congr_ae
filter_upwards [hlim] with ω hω
exact hω.liminf_eq.symm) (lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp
(by fun_prop))).trans (by
          apply liminf_le_of_frequently_le'
          apply Eventually.frequently
          filter_upwards [(tendsto_fastCutoff R e c hc).eventually (eventually_ge_atTop R₀)]
            with j hj
          have h := hR₀ r _ hr hj γ rfl f hf.measurable (fun x => by simp_all) fun x => image_eq_zero_of_notMem_tsupport
          grind [ENNReal.ofReal_toReal])

include hγ hγ2 hR hc hcut in
/-- The realized random measure is an admissible GMC version. -/
theorem realizationMeasure_isAdmissibleGMCVersion :
    IsAdmissibleGMCVersion P U dens Y γ
       fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω  := by
  refine ⟨measurable_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c,
    realizationMeasure_compl P U hU dens ε₀ Y hY T γ R e he c,
    fun ω K => realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω K, ?_⟩
  intro f hfc hfU
  apply tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (fun r =>
    (admissibleCutoffIntegral_measurable r f.continuous.measurable hY γ).aestronglyMeasurable) (by
      refine (measurable_indicator_realizationLimit P U dens ε₀ Y hY T γ R e he c f f.continuous
        hfc hfU).aestronglyMeasurable.congr ?_
      filter_upwards [ ae_mem_realizationGoodSet P U dens ε₀ Y hY T γ R hR e c hc hcut ] with ω hω
      grind [Set.indicator_of_mem, integral_realizationMeasure, f.continuous])
  exact tendsto_lintegral_abs_sub_realizationMeasure P U hU dens ε₀ Y hY T γ hγ hγ2 R hR e he c
    hc hcut f f.continuous hfc hfU

end Exists

end DOZZ.Assembly

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- The GMC construction from an admissible regularization gives a measurable admissible version
carried by the chart for every `0 < γ < 2`. -/
theorem admissibleLogRegularization_GMC_exists
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ M , IsAdmissibleGMCVersion P U dens Y γ M := by
  have  := admissibleLogRegularization_isProbabilityMeasure P hY
  have hU  := hY.openChart
  obtain ⟨T⟩ :=  show Nonempty (ChartTestSystem U) by
      obtain ⟨K, hKc, hKU, hKmono, -, hcof, f, hf, hdense⟩ :=
        DOZZ.Proofs.exists_countable_dense_admissible_tests hU
      have hmass n : ∃ χ : C(ℂ, ℝ), EqOn χ 1 (K n) ∧ HasCompactSupport χ ∧
          (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ U := by
        obtain ⟨δ, hδ, hδU⟩ := (hKc n).exists_cthickening_subset_open hU (hKU n)
        obtain ⟨χ, hχ1, hχ0, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact (hKc n)
          (Metric.isOpen_thickening  ).isClosed_compl
          (disjoint_compl_right_iff_subset.mpr (Metric.self_subset_thickening hδ _))
        refine ⟨χ, hχ1, hχc, hχI, ?_⟩
        have hsupp : Function.support χ ⊆ Metric.thickening δ (K n) := by
          intro x hx
          by_contra hxt
          exact hx (hχ0 hxt)
        exact (closure_mono hsupp).trans
          ((Metric.closure_thickening_subset_cthickening ..).trans hδU)
      choose χ hχ1 hχc hχI hχU using hmass
      exact ⟨{
        K := K
        compact := hKc
        subset := hKU
        mono := hKmono
        cofinal := hcof
        test := f
        test_compact := fun i => (hf i.1 i.2).1
        test_support := fun i => (hf i.1 i.2).2.1
        dense := hdense
        mass := fun n => BoundedContinuousFunction.ofNormedAddCommGroup (χ n) (by fun_prop) 1
          fun x => by
           grind [Real.norm_eq_abs]
        mass_nonneg := fun n x => (hχI n x).1
        mass_le_one := fun n x => (hχI n x).2
        mass_eq_one := fun n x hx => hχ1 n hx
        mass_compact := hχc
        mass_support := hχU }⟩ 
  obtain ⟨R, hR⟩ :=  show ∃ R : ChartTestSystem.Index → ℕ → ℝ, ∀ i k r s, R .. ≤ r → R .. ≤ s → ∫⁻ ω, ENNReal.ofReal _ ∂P < ENNReal.ofReal _ by
      have h (i : ChartTestSystem.Index) : ∀ k : ℕ, ∃ R , ∀ r s, R ≤ r → R ≤ s →
          ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
            admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
              ENNReal.ofReal ((1 / 2) ^ k) := by
        intro k
        obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy (ε := (1 / 2) ^ k) hY (T.chart i) (T.chart_compact i) (T.chart_subset i) ‖T.allTest i‖ (by positivity) isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩)
        exact ⟨R, fun r s hr hs => hR r s hr hs γ rfl _ (by fun_prop)
          (T.abs_allTest_le i) (T.allTest_eq_zero i)⟩
      choose R hR using h
      exact ⟨R, hR⟩ 
  obtain ⟨e, he⟩ := exists_surjective_nat ChartTestSystem.Index
  exact ⟨_, realizationMeasure_isAdmissibleGMCVersion P U hU dens ε₀ Y hY T γ hγ hγ2 R hR e he
    |Real.log ε₀| (abs_nonneg _) ((Real.exp_le_exp.mpr (by grind)).trans_eq (Real.exp_log hY.cutoffPositive))⟩

end DOZZ.Proofs

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set

open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- For every equator GFF and every `0 < γ < 2`, there are a circle-average process and a finite
random measure satisfying the `IsGMCOf` predicate. See [KRV, (circleav), (Meps1) and (law)]. -/
theorem equatorGFF_circle_average_GMC_exists
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ Xc , ∃ M ,
      IsCircleAverage P X Xc ∧ IsGMCOf P X γ M := by
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness hX
  obtain ⟨M, hM⟩ := admissibleLogRegularization_GMC_exists P Set.univ circleDensity 1
    _ (circleRegularization_admissible hX hXc) γ hγ hγ2
  grind [admissibleCircleVersion_to_IsGMCOf]

end DOZZ.Proofs

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal

namespace DOZZ.Assembly

/-- Cutoffs at which the interleaved regularization uses the second family. -/
def secondScale (ε : ℝ) : Prop :=
  Odd ⌊Real.log (1 / ε)⌋ ∧ ∀ k : ℕ, Real.log (1 / ε) ≠ k

open Classical in
/-- The interleaved regularization. -/
def interleavedRegularization {Ω : Type*} (Y Z : Ω → ℝ → ℂ → ℝ) :
    Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => if secondScale ε then Z ω ε x else Y ω ε x

theorem log_one_div_exp_neg (r : ℝ) : Real.log (1 / Real.exp (-r)) = r := by
  simp

theorem not_secondScale_exp_neg_nat (k : ℕ) : ¬ secondScale (Real.exp (-k)) := by
  rintro ⟨-, h⟩
  simp_all

theorem interleaved_of_not_secondScale {Ω : Type*} (Y Z : Ω → ℝ → ℂ → ℝ) (ε : ℝ)
    (h : ¬ secondScale ε) (ω : Ω) (x : ℂ) :
    interleavedRegularization Y Z ω ε x = Y ω ε x := by
  simp [interleavedRegularization, h]

theorem interleaved_of_secondScale {Ω : Type*} (Y Z : Ω → ℝ → ℂ → ℝ) (ε : ℝ)
    (h : secondScale ε) (ω : Ω) (x : ℂ) :
    interleavedRegularization Y Z ω ε x = Z ω ε x := by
  simp [interleavedRegularization, h]

theorem interleaved_exp_neg_nat {Ω : Type*} (Y Z : Ω → ℝ → ℂ → ℝ) (k : ℕ) (ω : Ω) (x : ℂ) :
    interleavedRegularization Y Z ω (Real.exp (-k)) x = Y ω (Real.exp (-k)) x :=
  interleaved_of_not_secondScale Y Z _ (not_secondScale_exp_neg_nat k) ω x

theorem gaussianCovariance_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → ℝ) : gaussianCovariance P A B = gaussianCovariance P B A := by
  unfold gaussianCovariance
  grind

end DOZZ.Assembly

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set

open scoped Distributions ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

theorem admissibleCutoffIntegral_interleaved_nat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y Z : Ω → ℝ → ℂ → ℝ) (γ : ℝ) (k : ℕ)
    (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens (interleavedRegularization Y Z) γ k f ω =
      admissibleCutoffIntegral P U dens Y γ k f ω := by
  simp [admissibleCutoffIntegral, interleaved_exp_neg_nat]

theorem admissibleCutoffIntegral_interleaved_odd_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y Z : Ω → ℝ → ℂ → ℝ) (γ : ℝ) (j : ℕ)
    (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens (interleavedRegularization Y Z) γ (2 * j + 3 / 2) f ω =
      admissibleCutoffIntegral P U dens Z γ (2 * j + 3 / 2) f ω := by
  unfold admissibleCutoffIntegral
  simp only [interleaved_of_secondScale Y Z _ (show secondScale (Real.exp (-(2 * j + 3 / 2))) by
      rw [secondScale, log_one_div_exp_neg]
      constructor
      · have hfloor : ⌊2 * (j : ℝ) + 3 / 2⌋ = 2 * (j : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          grind
        grind
      · intro k hk
        have h2 : (2 : ℝ) * (k - 2 * j) = 3 := by linarith
        have h2' : (2 : ℤ) * (k - 2 * j) = 3 := by exact_mod_cast h2
        omega)]

/-- An admissible GMC version is the `L¹` limit of the cutoff integrals of every continuous test
with compact support in the chart. -/
theorem admissibleGMCVersion_lintegral_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ R , ∀ r, R ≤ r → ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      ∫ x, f x ∂M ω| ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy hY _ hfc hfU ‖f‖ hε isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩)
  refine ⟨R, fun r hr => ?_⟩
  apply lintegral_abs_sub_limit_le_of_uniform_l1_cauchy _ (fun r => admissibleCutoffIntegral_measurable r f.continuous.measurable hY γ) (hM.2.2.2 f hfc hfU) R
  intro s hs
  exact (hR r s hr hs γ rfl f f.continuous.measurable
    (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
    fun x => image_eq_zero_of_notMem_tsupport).le

end DOZZ.Assembly

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- Compatible admissible regularizations on one chart have the same GMC limit almost surely. -/
theorem admissibleLogRegularization_GMC_unique_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M N : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (hN : IsAdmissibleGMCVersion P U dens Z γ N) :
    ∀ᵐ ω ∂P, M ω = N ω := by
  have  := admissibleLogRegularization_isProbabilityMeasure P hY
  have hU  := hY.openChart
  obtain ⟨K, hKc, hKU, -, -, hcof, f, hf, hdense⟩ :=
    DOZZ.Proofs.exists_countable_dense_admissible_tests hU
  filter_upwards [(ae_all_iff.mpr fun nm => (show ∀ f : BoundedContinuousFunction ℂ ℝ, HasCompactSupport f →
      tsupport f ⊆ U →
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] fun ω => ∫ x, f x ∂N ω by
      intro f hfc hfU
      have hMf  :=
        (hM.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
          (admissibleCutoffIntegral_measurable r f.continuous.measurable hY γ).aestronglyMeasurable
      filter_upwards [((lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
             (continuous_abs.measurable.comp_aemeasurable (hMf.aemeasurable.sub ((hN.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
                                                                                   (admissibleCutoffIntegral_measurable r f.continuous.measurable hZ γ).aestronglyMeasurable).aemeasurable)))).mp
             (by
          apply le_antisymm _ zero_le
          apply ENNReal.le_of_forall_pos_le_add
          intro δ hδ _
          rw [zero_add]
          set ε : ℝ := δ / 3 with hεdef
          have hε : 0 < ε := by positivity
          obtain ⟨RY, hRY⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₀ Y hY γ hγ hγ2 M
            hM f hfc hfU ε hε
          obtain ⟨RZ, hRZ⟩ := admissibleGMCVersion_lintegral_abs_sub_le P U dens ε₁ Z hZ γ hγ hγ2 N
            hN f hfc hfU ε hε
          obtain ⟨RW, hRW⟩ := admissibleCutoffIntegral_L1_uniform_cauchy (P := P) (dens := dens) (ε₀ := min ε₀ ε₁) (Y := interleavedRegularization Y Z) (by
              classical
              obtain ⟨hjoint, hcovYZ, hcoarseYZ, hoffYZ, hfixYZ⟩ := hYZ
              set W := interleavedRegularization Y Z with hWdef
              have hnat (k : ℕ) (ω : Ω) (x : ℂ) : W ω (Real.exp (-(k : ℝ))) x = Y ω (Real.exp (-(k : ℝ))) x :=
                interleaved_of_not_secondScale Y Z _ (not_secondScale_exp_neg_nat k) ω x
              refine
                { measurableAtScale := ?_
                  openChart := hY.openChart
                  densityContinuous := hY.densityContinuous
                  densityPositive := hY.densityPositive
                  cutoffPositive := lt_min hY.cutoffPositive hZ.cutoffPositive
                  gaussian := ?_
                  covarianceBound := ?_
                  coarseVarianceBound := ?_
                  coarseMixedBound := ?_
                  offDiagonalLimit := ?_
                  fixedCoarseLimit := ?_ }
              · intro ε
                by_cases h : secondScale ε
                · simp only [W, interleavedRegularization, h, ite_true]
                  exact hZ.measurableAtScale ε
                · simp only [W, interleavedRegularization, h, ite_false]
                  exact hY.measurableAtScale ε
              · intro n q hq
                have h := hjoint n (fun i => (decide (¬ secondScale (q i).1), (q i).1, (q i).2)) hq
                convert h using 2 with ω
                funext i
                by_cases hs : secondScale (q i).1
                · simp [W, interleavedRegularization]
                simp [W, interleavedRegularization]
              · intro K hK hKU
                obtain ⟨CY, hCY, hY'⟩ := hY.covarianceBound K hK hKU
                obtain ⟨CZ, hCZ, hZ'⟩ := hZ.covarianceBound K hK hKU
                obtain ⟨CX, hCX, hX'⟩ := hcovYZ K hK hKU
                refine ⟨max CY (max CZ CX), le_max_of_le_left hCY, ?_⟩
                intro ε δ hε hεc hδ hδc x hx y hy
                have hεY : ε ≤ ε₀ := hεc.trans (by simp)
                have hεZ : ε ≤ ε₁ := hεc.trans (by simp)
                have hδY : δ ≤ ε₀ := hδc.trans (by simp)
                have hδZ : δ ≤ ε₁ := hδc.trans (by simp)
                have hCY' : CY ≤ max CY (max CZ CX) := le_max_left _ _
                have hCZ' : CZ ≤ max CY (max CZ CX) := le_trans (le_max_left _ _) (le_max_right _ _)
                have hCX' : CX ≤ max CY (max CZ CX) := le_trans (le_max_right _ _) (le_max_right _ _)
                by_cases hsε : secondScale ε <;> by_cases hsδ : secondScale δ
                · simp only [W, interleavedRegularization, hsε, hsδ, ite_true]
                  grind
                · simp only [W, interleavedRegularization, hsε, hsδ, ite_true, ite_false]
                  rw [gaussianCovariance_comm, norm_sub_rev, max_comm ε δ]
                  exact (hX' δ ε hδ hδY hε hεZ y hy x hx).trans hCX'
                · simp only [W, interleavedRegularization, hsε, hsδ, ite_true, ite_false]
                  exact (hX' ε δ hε hεY hδ hδZ x hx y hy).trans hCX'
                · simp only [W, interleavedRegularization, hsε, hsδ, ite_false]
                  exact (hY' ε δ hε hεY hδ hδY x hx y hy).trans hCY'
              · intro K hK hKU
                obtain ⟨C, hC, hvar⟩ := hY.coarseVarianceBound K hK hKU
                refine ⟨C, hC, fun k hk x hx => ?_⟩
                simp only [hnat]
                grind [min_le_left]
              · intro K hK hKU
                obtain ⟨CY, hCY, hY'⟩ := hY.coarseMixedBound K hK hKU
                obtain ⟨CX, hCX, hX'⟩ := hcoarseYZ K hK hKU
                refine ⟨max CY CX, le_max_of_le_left hCY, fun k hk ε hε hεk x hx => ?_⟩
                simp only [hnat]
                by_cases hs : secondScale ε
                · simp only [W, interleavedRegularization, hs, ite_true]
                  exact (hX' k (hk.trans (by simp)) ε hε
                    (le_min (hεk.trans (hk.trans (by simp))) hεk) x hx).trans (by simp)
                · simp only [W, interleavedRegularization, hs, ite_false]
                  exact (hY' k (hk.trans (by simp)) ε hε hεk x hx).trans (by simp)
              · obtain ⟨H, hH, hlim⟩ := hY.offDiagonalLimit
                refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
                obtain ⟨δ₁, hδ₁, h₁⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
                obtain ⟨δ₂, hδ₂, h₂⟩ := hoffYZ K hK hKU s hs (η / 2) (half_pos hη)
                refine ⟨min δ₁ δ₂, by positivity, fun ε ε' hε hεc hε' hε'c x hx y hy hxy => ?_⟩
                have hε1 : ε ≤ min δ₁ ε₀ := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
                  ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
                have hε'1 : ε' ≤ min δ₁ ε₀ := le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_left _ _))
                  ((hε'c.trans (min_le_right _ _)).trans (min_le_left _ _))
                have hε2 : ε ≤ min δ₂ (min ε₀ ε₁) := le_min ((hεc.trans (min_le_left _ _)).trans
                  (min_le_right _ _)) (hεc.trans (min_le_right _ _))
                have hε'2 : ε' ≤ min δ₂ (min ε₀ ε₁) := le_min ((hε'c.trans (min_le_left _ _)).trans
                  (min_le_right _ _)) (hε'c.trans (min_le_right _ _))
                have hYY := h₁ ε ε' hε hε1 hε' hε'1 x hx y hy hxy
                have hyx : s ≤ ‖y - x‖ := by rwa [norm_sub_rev]
                by_cases hsε : secondScale ε <;> by_cases hsε' : secondScale ε'
                · simp only [W, interleavedRegularization, hsε, hsε', ite_true]
                  have h := (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).2
                  exact ((abs_sub_le _ _ _).trans_lt (add_lt_add h hYY)).trans_eq (by ring)
                · simp only [W, interleavedRegularization, hsε, hsε', ite_true, ite_false]
                  have h := (h₂ ε' ε hε' hε'2 hε hε2 y hy x hx hyx).1
                  rw [gaussianCovariance_comm P fun ω => Y ω ε' y, gaussianCovariance_comm P (fun ω => Y ω ε' y) fun ω => Y ω ε x] at h
                  rw [gaussianCovariance_comm P fun ω => Z ω ε x]
                  calc _ < η / 2 + η / 2 := (abs_sub_le _ _ _).trans_lt (by
                          refine add_lt_add ?_ hYY
                          rwa [gaussianCovariance_comm P fun ω => Z ω ε x] at h)
                    _ = η := by ring
                · simp only [W, interleavedRegularization, hsε, hsε', ite_true, ite_false]
                  have h := (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).1
                  exact ((abs_sub_le _ _ _).trans_lt (add_lt_add h hYY)).trans_eq (by ring)
                · simp only [W, interleavedRegularization, hsε, hsε', ite_false]
                  exact hYY.trans (by linarith)
              · obtain ⟨κ, hκ⟩ := hY.fixedCoarseLimit
                refine ⟨κ, fun K hK hKU k hk η hη => ?_⟩
                obtain ⟨δ₁, hδ₁, h₁⟩ := hκ K hK hKU k (hk.trans (min_le_left _ _)) (η / 2) (half_pos hη)
                obtain ⟨δ₂, hδ₂, h₂⟩ := hfixYZ K hK hKU k hk (η / 2) (half_pos hη)
                refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεc x hx y hy => ?_⟩
                have hε1 : ε ≤ min δ₁ ε₀ := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
                  ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
                have hε2 : ε ≤ min δ₂ (min ε₀ ε₁) := le_min ((hεc.trans (min_le_left _ _)).trans
                  (min_le_right _ _)) (hεc.trans (min_le_right _ _))
                have hYk := h₁ ε hε hε1 x hx y hy
                simp only [hnat]
                by_cases hs : secondScale ε
                · simp only [W, interleavedRegularization, hs, ite_true]
                  have h := h₂ ε hε hε2 x hx y hy
                  exact ((abs_sub_le _ _ _).trans_lt (add_lt_add h hYk)).trans_eq (by ring)
                · simp only [W, interleavedRegularization, hs, ite_false]
                  exact hYk.trans (by linarith)) (tsupport f) hfc hfU ‖f‖ hε isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩)
          obtain ⟨j, hj⟩ := exists_nat_ge (max RY (max RZ RW))
          set r : ℝ := ((2 * j : ℕ) : ℝ) with hrdef
          set s : ℝ := 2 * j + 3 / 2 with hsdef
          have hjr : max RY (max RZ RW) ≤ r := by
            grind
          have hjs : max RY (max RZ RW) ≤ s := by
            linarith
          have hYmeas := admissibleCutoffIntegral_measurable r f.continuous.measurable hY γ
          calc ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂M ω - ∫ x, f x ∂N ω| ∂P ≤ ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε) := (lintegral_ofReal_abs_sub_le_add hMf.aemeasurable hYmeas.aemeasurable).trans (by
                  refine add_le_add (by
                      have h := hRY r ((le_max_left _ _).trans hjr)
                      grind) ?_
                  exact (lintegral_ofReal_abs_sub_le_add hYmeas.aemeasurable (admissibleCutoffIntegral_measurable s f.continuous.measurable hZ γ).aemeasurable).trans (add_le_add (by
                      have h := (hRW r s (((le_max_right _ _).trans (le_max_right _ _)).trans hjr) (((le_max_right _ _).trans (le_max_right _ _)).trans hjs) γ rfl f f.continuous.measurable (fun x => by
                                                       rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x) fun x =>
                                                 image_eq_zero_of_notMem_tsupport).le
                      simp only [hrdef, admissibleCutoffIntegral_interleaved_nat, hsdef,
                        admissibleCutoffIntegral_interleaved_odd_half] at h
                      assumption) (hRZ s (((le_max_left _ _).trans (le_max_right _ _)).trans hjs))))
            _ = δ := by
                rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add hε.le (by positivity),
                  hεdef, show (δ : ℝ) / 3 + ((δ : ℝ) / 3 + (δ : ℝ) / 3) = (δ : ℝ) by ring]
                exact ENNReal.ofReal_coe_nnreal))] with ω hω
      have h' : |∫ x, f x ∂M ω - ∫ x, f x ∂N ω| = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg _)
      grind) (f nm) (hf nm.1 nm.2).1 (hf nm.1 nm.2).2.2)] with ω hω
  exact DOZZ.Proofs.admissible_countable_tests_determine_chart_measures hU (hM.2.1 ω) (hN.2.1 ω) (fun L hL => hM.2.2.1 ω L hL) (fun L hL => hN.2.2.1 ω L hL) hKc hKU hcof f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense fun n m => hω (n, m)

end DOZZ.Proofs

end
