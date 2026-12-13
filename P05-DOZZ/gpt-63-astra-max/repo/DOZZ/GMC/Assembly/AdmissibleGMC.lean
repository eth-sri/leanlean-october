/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.CircleUniformL1
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

section

/-! Chart test systems and almost sure limits of admissible cutoff integrals along a fast cutoff sequence, for every continuous test with compact support in the chart. -/

/-! ### Chart test systems

A countable system of continuous tests on an open planar chart.

A compact exhaustion of the chart carries countably many compactly supported continuous tests,
uniformly dense among the continuous tests supported in each exhausting set, together with
continuous mass-control cutoffs equal to one on each exhausting set. -/

open Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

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

/-- Every open chart carries a countable test system. -/
theorem exists_chartTestSystem (U : Set ℂ) (hU : IsOpen U) : Nonempty (ChartTestSystem U) := by
  obtain ⟨K, hKc, hKU, hKmono, -, hcof, f, hf, hdense⟩ :=
    DOZZ.Proofs.exists_countable_dense_admissible_tests U hU
  have hmass : ∀ n, ∃ χ : C(ℂ, ℝ), EqOn χ 1 (K n) ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ tsupport χ ⊆ U := by
    intro n
    obtain ⟨δ, hδ, hδU⟩ := (hKc n).exists_cthickening_subset_open hU (hKU n)
    obtain ⟨χ, hχ1, hχ0, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact (hKc n)
      (Metric.isOpen_thickening).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (Metric.self_subset_thickening hδ _))
    refine ⟨χ, hχ1, hχc, hχI, ?_⟩
    exact (closure_mono (by
      intro x hx
      by_contra hxt
      exact hx (hχ0 hxt))).trans
      ((Metric.closure_thickening_subset_cthickening δ _).trans hδU)
  choose χ hχ1 hχc hχI hχU using hmass
  exact ⟨{
    K := K
    compact := hKc
    subset := hKU
    mono := hKmono
    cofinal := hcof
    test := f
    test_compact := fun i => (hf _ _).1
    test_support := fun i => (hf _ _).2.1
    dense := hdense
    mass := fun n => BoundedContinuousFunction.ofNormedAddCommGroup _ (χ n).continuous 1
      (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hχI n x).1, (hχI n x).2])
    mass_nonneg := fun n x => (hχI n x).1
    mass_le_one := fun n x => (hχI n x).2
    mass_eq_one := fun n x hx => hχ1 n hx
    mass_compact := hχc
    mass_support := hχU }⟩

end DOZZ.Assembly

/-! ### Fast cutoff sequences

Almost sure limits of admissible cutoff integrals along a fast cutoff sequence.

For one subcritical charge, every test of a chart test system is `L¹` Cauchy in the cutoff. A
cutoff sequence growing fast enough makes the expected increments summable for every test, so
almost surely all tests converge along it simultaneously. Uniform density and the mass-control
cutoffs then give convergence for every continuous test supported in the chart. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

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
  | inl i => exact T.compact _
  | inr n => exact T.mass_compact n

theorem chart_subset (T : ChartTestSystem U) (i : Index) : T.chart i ⊆ U := by
  cases i with
  | inl i => exact T.subset _
  | inr n => exact T.mass_support n

theorem allTest_eq_zero (T : ChartTestSystem U) (i : Index) (x : ℂ) (hx : x ∉ T.chart i) :
    T.allTest i x = 0 := by
  cases i with
  | inl i => exact image_eq_zero_of_notMem_tsupport (fun h => hx (T.test_support i h))
  | inr n => exact image_eq_zero_of_notMem_tsupport hx

theorem abs_allTest_le (T : ChartTestSystem U) (i : Index) (x : ℂ) :
    |T.allTest i x| ≤ ‖T.allTest i‖ := by
  exact (T.allTest i).norm_coe_le_norm x

theorem K_subset_tsupport_mass (T : ChartTestSystem U) (n : ℕ) :
    T.K n ⊆ tsupport (T.mass n) := by
  intro x hx
  apply subset_tsupport
  rw [Function.mem_support, T.mass_eq_one n x hx]
  exact one_ne_zero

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
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_chartMass_le P U dens ε₀ Y hY K g r hr L
    (fun x => |f x|) (continuous_abs.measurable.comp hf) hfL)
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  rw [← lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r (fun x => |f x|)
    (fun x => abs_nonneg _) (fun x hx => by rw [hfK x hx, abs_zero]) ω]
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
  have hinner :=
    Finset.single_le_sum (f := fun i' => |R (e i') k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show i < k + 1 by omega))
  have houter :=
    Finset.single_le_sum (f := fun k' => ∑ i' ∈ Finset.range (k' + 1), |R (e i') k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show k < j + 1 by omega))
  grind

theorem const_le_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (j : ℕ) : c ≤ fastCutoff R e c j := by
  unfold fastCutoff
  have h1 : 0 ≤ ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1), |R (e i) k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem nat_le_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    j ≤ fastCutoff R e c j := by
  unfold fastCutoff
  have h1 : 0 ≤ ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1), |R (e i) k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem tendsto_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fastCutoff R e c) atTop atTop :=
  tendsto_atTop_mono (nat_le_fastCutoff R e c hc) tendsto_natCast_atTop_atTop

/-- Each test of a chart system has cutoff `L¹` Cauchy thresholds at every geometric accuracy. -/
theorem exists_test_cauchy_thresholds
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ R : ChartTestSystem.Index → ℕ → ℝ, ∀ i k r s, R i k ≤ r → R i k ≤ s →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  have h : ∀ i : ChartTestSystem.Index, ∀ k : ℕ, ∃ R : ℝ, ∀ r s, R ≤ r → R ≤ s →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro i k
    obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY (T.chart i)
      (T.chart_compact i) (T.chart_subset i) {γ} isCompact_singleton
      (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖T.allTest i‖ ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨R, fun r s hr hs => hR r s hr hs γ rfl _ (T.allTest i).continuous.measurable
      (T.abs_allTest_le i) (T.allTest_eq_zero i)⟩
  choose R hR using h
  exact ⟨R, hR⟩

end DOZZ.Assembly

/-! ### The good set

The full-measure good set of the fast cutoff sequence.

Along the fast cutoff sequence the expected increments of every test are summable, so almost
surely every test converges; the unit chart masses are finite almost surely. On this good set,
uniform density and the mass-control cutoffs give convergence for every continuous test with
compact support in the chart. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Along the fast cutoff sequence, almost surely every test converges. -/
theorem ae_tendsto_allTest_fastCutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ)
    (hR : ∀ i k r s, R i k ≤ r → R i k ≤ s →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r (T.allTest i) ω -
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) (hcut : Real.exp (-c) ≤ ε₀) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ
      (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L) := by
  apply ae_forall_tendsto_of_summable_lintegral_abs_increments P
    _
    (fun i j => admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ _
      (T.allTest (e i)).continuous.measurable)
  intro i
  set t := T.allTest (e i)
  have hcutj (j : ℕ) : Real.exp (-fastCutoff R e c j) ≤ ε₀ :=
    le_trans (Real.exp_le_exp.mpr (by linarith [const_le_fastCutoff R e c j])) hcut
  set B : ℝ≥0∞ := 2 * (ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)))
    with hBdef
  have hterm (j : ℕ) : ∫⁻ ω, ENNReal.ofReal
      |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j.succ) t ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) t ω| ∂P ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ j) + Set.indicator {j : ℕ | j < i} (fun _ => B) j := by
    by_cases hj : i ≤ j
    · refine le_trans (hR _ j _ _ (le_fastCutoff R e c hc i j _ hj (by omega))
        (le_fastCutoff R e c hc i j j hj le_rfl)).le le_self_add
    · rw [Set.indicator_of_mem (show j ∈ {j : ℕ | j < i} from by
        simp only [Set.mem_ofPred_eq]; omega)]
      refine le_trans ?_ le_add_self
      have hmeas (k : ℕ) : Measurable (admissibleCutoffIntegral P U dens Y γ
          (fastCutoff R e c k) t) :=
        admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ _ t.continuous.measurable
      have hbound (k : ℕ) := lintegral_ofReal_abs_admissibleCutoffIntegral_le P U dens ε₀ Y hY
        (T.chart (e i)) γ _ (hcutj k) ‖t‖ t t.continuous.measurable (T.abs_allTest_le _)
        (T.allTest_eq_zero _)
      calc _ ≤ ∫⁻ ω, (ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ
              (fastCutoff R e c j.succ) t ω| + ENNReal.ofReal |admissibleCutoffIntegral P U dens Y
              γ (fastCutoff R e c j) t ω|) ∂P := by
            apply lintegral_mono
            intro ω
            beta_reduce
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
        _ = _ := lintegral_add_left (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (hmeas j.succ))) _
        _ ≤ ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)) +
            ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)) :=
            add_le_add (hbound j.succ) (hbound j)
      apply le_of_eq
      ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  · rw [tsum_eq_sum (s := Finset.range i) (fun j hj => by
      rw [Set.indicator_of_notMem (show j ∉ {j : ℕ | j < i} from by
        simpa using hj)])]
    exact ENNReal.sum_ne_top.mpr fun j _ => by
      by_cases hj : j < i
      · rw [Set.indicator_of_mem (show j ∈ {j : ℕ | j < i} from hj)]; exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY
        (T.chart (e i)) (T.chart_compact _) (T.chart_subset _)))
      · rw [Set.indicator_of_notMem (show j ∉ {j : ℕ | j < i} from hj)]; exact ENNReal.zero_ne_top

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
  have h1 : MeasurableSet {ω | ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U
      dens Y γ (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)} := by
    have heq : {ω | ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ
        (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)} = ⋂ i : ℕ, {ω | ∃ L : ℝ,
          Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j)
            (T.allTest (e i)) ω) atTop (𝓝 L)} := by
      ext ω; simp
    exact heq ▸ MeasurableSet.iInter fun i => StronglyMeasurable.measurableSet_exists_tendsto
      (fun j => (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ _
        (T.allTest (e i)).continuous.measurable).stronglyMeasurable)
  have h2 : MeasurableSet {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} := by
    have heq : {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
        chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} =
        ⋂ j : ℕ, ⋂ i : ChartTestSystem.Index,
          {ω | chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} := by
      ext ω; simp
    exact heq ▸ MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      (wickEventMass_measurable P U dens ε₀ Y hY _ γ _ Set.univ MeasurableSet.univ _
        measurable_const) (measurableSet_singleton (⊤)).compl
  exact h1.inter h2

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
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) (hcut : Real.exp (-c) ≤ ε₀) :
    ∀ᵐ ω ∂P, ω ∈ realizationGoodSet P U dens Y T γ R e c := by
  have h2 : ∀ᵐ ω ∂P, ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro i
    exact chartUnitMass_ne_top_ae P U dens ε₀ Y hY _ (T.chart_compact i)
      (T.chart_subset i) γ _
      (le_trans (Real.exp_le_exp.mpr (by linarith [const_le_fastCutoff R e c j])) hcut)
  filter_upwards [(ae_tendsto_allTest_fastCutoff P U dens ε₀ Y hY T γ R hR e c hc hcut), h2] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩

end DOZZ.Assembly

/-! ### Limits of all continuous tests

On the good set, every continuous test with compact support in the chart converges along
the fast cutoff sequence.

A continuous test supported in an exhausting compact is uniformly within `δ` of a dense test;
the difference is dominated by `δ` times the mass-control cutoff, whose cutoff integrals stay
bounded. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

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
  set S := T.chart (.inr n)
  have hKS : T.K n ⊆ S := T.K_subset_tsupport_mass n
  have hgS : ∀ x ∉ S, g x = 0 := fun x hx => hgK x (fun h' => hx (hKS h'))
  have hhS : ∀ x ∉ S, h x = 0 := fun x hx => hhK x (fun h' => hx (hKS h'))
  have hχm : Measurable (T.mass n) := (T.mass n).continuous.measurable
  have hχS : ∀ x ∉ S, (T.mass n) x = 0 := T.allTest_eq_zero _
  have hχL : ∀ x, |(T.mass n) x| ≤ 1 := fun x => by
    rw [abs_le]; constructor <;> linarith [T.mass_nonneg n x, T.mass_le_one n x]
  have hdiffm : Measurable (fun x => g x - h x) := hg.sub hh
  have hdiffL : ∀ x, |g x - h x| ≤ Lg + Lh := fun x =>
    (abs_sub _ _).trans (add_le_add (hgL x) (hhL x))
  have hdiffS : ∀ x ∉ S, g x - h x = 0 := fun x hx => by grind
  have hsplit : admissibleCutoffIntegral P U dens Y γ r g ω =
      admissibleCutoffIntegral P U dens Y γ r (fun x => g x - h x) ω +
        admissibleCutoffIntegral P U dens Y γ r h ω := by
    rw [← admissibleCutoffIntegral_add P U dens ε₀ Y hY S γ r ω hω (Lg + Lh) Lh _ h hdiffm hh
      hdiffL hhL hdiffS hhS]
    congr 1
    funext x
    ring
  have hband (x : ℂ) : |g x - h x| ≤ δ * (T.mass n) x := by
    by_cases hx : x ∈ T.K n
    · rw [T.mass_eq_one n x hx, mul_one]; exact hclose x
    · rw [hgK x hx, hhK x hx, sub_zero, abs_zero]
      exact mul_nonneg hδ (T.mass_nonneg n x)
  have hδχm : Measurable (fun x => δ * (T.mass n) x) := hχm.const_mul δ
  have hδχL : ∀ x, |δ * (T.mass n) x| ≤ δ := fun x => by
    rw [abs_mul, abs_of_nonneg hδ]
    bound
  have hδχS : ∀ x ∉ S, δ * (T.mass n) x = 0 := fun x hx => by grind
  have hnegm : Measurable (fun x => -δ * (T.mass n) x) := hχm.const_mul _
  have hnegL : ∀ x, |-δ * (T.mass n) x| ≤ δ := fun x => by
    grind
  have hnegS : ∀ x ∉ S, -δ * (T.mass n) x = 0 := fun x hx => by grind
  have hup := admissibleCutoffIntegral_mono P U dens ε₀ Y hY S γ r ω hω (Lg + Lh) δ _ _ hdiffm
    hδχm hdiffL hδχL hdiffS hδχS (fun x => (le_abs_self _).trans (hband x))
  have hlow := admissibleCutoffIntegral_mono P U dens ε₀ Y hY S γ r ω hω δ (Lg + Lh) _ _ hnegm
    hdiffm hnegL hdiffL hnegS hdiffS (fun x => by
      grind)
  rw [admissibleCutoffIntegral_smul] at hup hlow
  grind

/-- On the good set, every continuous test with compact support in the chart converges along the
fast cutoff sequence. -/
theorem exists_tendsto_fastCutoff_of_mem_goodSet
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (g : ℂ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) g ω)
      atTop (𝓝 L) := by
  obtain ⟨n, hn⟩ := T.cofinal _ hgc hgU
  have hgK : ∀ x ∉ T.K n, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (hn h))
  obtain ⟨Lg, hLg⟩ := hg.bounded_above_of_compact_support hgc
  have hgL : ∀ x, |g x| ≤ Lg := fun x => by exact hLg x
  -- convergence of the mass-control cutoff
  obtain ⟨i₀, hi₀⟩ := he (.inr n)
  obtain ⟨Lχ, hLχ⟩ := hω.1 i₀
  rw [hi₀] at hLχ
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hLχ).exists_norm_le
  have hBj (j : ℕ) : admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) (T.mass n) ω ≤
      B := (le_abs_self _).trans (by exact hB _ ⟨j, rfl⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set δ : ℝ := ε / (4 * (B + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := T.dense n ⟨g, hg⟩ hgc hn δ hδ
  set h := T.test (n, m)
  obtain ⟨i₁, hi₁⟩ := he (.inl (n, m))
  obtain ⟨Lh, hLh⟩ := hω.1 i₁
  rw [hi₁] at hLh
  have hhconv : Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j)
      h ω) atTop (𝓝 Lh) := hLh
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hhconv.cauchySeq (ε / 2) (by linarith)
  refine ⟨N, fun a ha b hb => ?_⟩
  have hhK : ∀ x ∉ T.K n, h x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h' => hx (T.test_support _ h'))
  have hclose : ∀ x, |g x - h x| ≤ δ := fun x => by
    have := hm x
    rw [Real.norm_eq_abs, abs_sub_comm] at this
    exact this.le
  have happrox (j : ℕ) : |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) g ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) h ω| ≤ δ * B := by
    refine (abs_admissibleCutoffIntegral_sub_le_mass P U dens ε₀ Y hY T γ _ ω n (hω.2 j (.inr n))
      g h hg.measurable h.continuous.measurable Lg ‖h‖ hgL (T.abs_allTest_le (.inl (n, m)))
      hgK hhK δ hδ.le hclose).trans ?_
    exact mul_le_mul_of_nonneg_left (hBj j) hδ.le
  have hδB : δ * B < ε / 4 := by
    rw [hδdef]
    have h4 : 0 < 4 * (B + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ h4 (by norm_num)]
    nlinarith
  have hvab := hN a ha b hb
  rw [Real.dist_eq] at hvab ⊢
  have h1 := happrox a
  have h2 := happrox b
  calc |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) g ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) g ω|
      ≤ |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) g ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω| +
        |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω| +
        |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω -
          admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) g ω| := by
        refine le_of_eq_of_le ?_ (abs_add_three _ _ _)
        ring_nf
    _ < ε / 4 + ε / 2 + ε / 4 := by
        grind
    _ = ε := by ring

end DOZZ.Assembly

end

section

/-! The Riesz measure of the almost sure limit functional on an open chart, its basic properties, and its measurability. -/

/-! ### The Riesz limit functional

The Riesz measure of the almost sure limit functional on an open chart.

On the good set, limits along the fast cutoff sequence define a positive linear functional on
continuous tests with compact support in the chart. Riesz–Markov–Kakutani on the chart, pushed
forward to the plane, gives a measure carried by the chart, finite on compact subsets of it, whose
test integrals are the limits. Off the good set the measure is zero. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal CompactlySupported

namespace DOZZ.Assembly

open DOZZ.Proofs

open Classical in
/-- Extension by zero of a compactly supported continuous test on a chart. -/
def extendFromChart (U : Set ℂ) (g : C_c(U, ℝ)) : ℂ → ℝ :=
  fun x => if h : x ∈ U then g ⟨x, h⟩ else 0

section Extend

variable {U : Set ℂ}

theorem extendFromChart_val (g : C_c(U, ℝ)) (y : U) : extendFromChart U g y = g y := by
  simp [extendFromChart]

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
    rw [Function.mem_support] at hx ⊢
    simpa [extendFromChart, hxU] using hx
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
  (tsupport_extendFromChart_subset g).trans (Subtype.coe_image_subset _ _)

theorem continuous_extendFromChart (hU : IsOpen U) (g : C_c(U, ℝ)) :
    Continuous (extendFromChart U g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hcomp : extendFromChart U g ∘ Subtype.val = g := funext (extendFromChart_val g)
    have h : ContinuousAt (extendFromChart U g ∘ Subtype.val) ⟨x, hx⟩ := by
      exact hcomp ▸ g.continuous.continuousAt
    exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp h
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [(isCompact_image_tsupport g).isClosed.isOpen_compl.mem_nhds (fun h =>
      hx (Subtype.coe_image_subset _ _ h))] with y hy
    exact (Function.notMem_support.mp (fun h => hy (support_extendFromChart_subset g h))).symm

theorem extendFromChart_add (g₁ g₂ : C_c(U, ℝ)) :
    extendFromChart U (g₁ + g₂) = fun x => extendFromChart U g₁ x + extendFromChart U g₂ x := by
  funext x
  by_cases hx : x ∈ U
  · simp [extendFromChart, hx]
  · simp [extendFromChart, hx]

theorem extendFromChart_smul (c : ℝ) (g : C_c(U, ℝ)) :
    extendFromChart U (c • g) = (c * extendFromChart U g ·) := by
  funext x
  by_cases hx : x ∈ U
  · simp [extendFromChart, hx]
  · simp [extendFromChart, hx]

theorem extendFromChart_nonneg (g : C_c(U, ℝ)) (hg : 0 ≤ g) (x : ℂ) :
    0 ≤ extendFromChart U g x := by
  by_cases hx : x ∈ U
  · simp only [extendFromChart, hx, dite_true]; exact hg ⟨x, hx⟩
  · simp [extendFromChart, hx]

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
  tendsto_nhds_limUnder (exists_tendsto_fastCutoff_of_mem_goodSet P U dens ε₀ Y hY T γ R e he c
    ω hω f hf hfc hfU)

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
  have hlin (j : ℕ) :=
    admissibleCutoffIntegral_add P U dens ε₀ Y hY (T.chart (.inl (n, 0))) γ _ ω
      (hω.2 j (.inl (n, 0))) L₁ L₂ f₁ f₂ hf₁.measurable hf₂.measurable
      (fun x => hL₁ x)
      (fun x => hL₂ x)
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hn (Or.inl h))))
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hn (Or.inr h))))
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
    (fun x => a * f x) (continuous_const.mul hf) hfc.mul_left ((tsupport_mul_subset_right (f := fun _ => a)).trans hfU)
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
  exact integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le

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

theorem realizationFunctional_apply
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (T : ChartTestSystem U) (γ : ℝ)
    (R : ChartTestSystem.Index → ℕ → ℝ) (e : ℕ → ChartTestSystem.Index)
    (he : Function.Surjective e) (c : ℝ) (ω : Ω)
    (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c) (g : C_c(U, ℝ)) :
    realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω g =
      realizationLimit P U dens Y γ R e c ω (extendFromChart U g) := by
  simp only [realizationFunctional, hω, dite_true]
  rfl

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

/-! ### Basic properties of the realized measure

Basic properties of the realized random measure: it is carried by the chart, finite on
compact subsets of the chart, and on the good set its integrals of continuous tests with compact
support in the chart are the almost sure cutoff limits. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal CompactlySupported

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
  · simp [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
      Measure.map_apply measurable_subtype_coe hU.isClosed_compl.measurableSet]
  · rw [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω, Measure.coe_zero,
      Pi.zero_apply]

/-- The realized measure is finite on compact subsets of the chart. -/
theorem realizationMeasure_lt_top_of_isCompact (ω : Ω) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ U) : realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω K < ⊤ := by
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · let : LocallyCompactSpace U := hU.locallyCompactSpace
    rw [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
      Measure.map_apply measurable_subtype_coe hK.measurableSet]
    have hcomp := hK
    rw [← inter_eq_right.mpr hKU, ← Subtype.image_preimage_coe, ← Subtype.isCompact_iff] at hcomp
    exact hcomp.measure_lt_top
  · rw [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω, Measure.coe_zero,
      Pi.zero_apply]
    exact ENNReal.zero_lt_top

/-- On the good set, integrals of continuous tests with compact support in the chart are the
cutoff limits. -/
theorem integral_realizationMeasure (ω : Ω) (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
    ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω =
      realizationLimit P U dens Y γ R e c ω f := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  rw [realizationMeasure_of_mem P U hU dens ε₀ Y hY T γ R e he c ω hω,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
  have hsupp : HasCompactSupport (f ∘ (Subtype.val : U → ℂ)) := by
    refine IsCompact.of_isClosed_subset (by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hfU]
      exact hfc) (isClosed_tsupport _) ?_
    exact closure_minimal (fun y hy => subset_tsupport f hy)
      ((isClosed_tsupport f).preimage continuous_subtype_val)
  let g : C_c(U, ℝ) := ⟨⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩, hsupp⟩
  have hint := RealRMK.integral_rieszMeasure
    (realizationFunctional P U hU dens ε₀ Y hY T γ R e he c ω) g
  rw [realizationFunctional_apply P U hU dens ε₀ Y hY T γ R e he c ω hω, show extendFromChart U g = f by
    funext x
    by_cases hx : x ∈ U
    · simp [extendFromChart, hx, g]
    · exact extendFromChart_of_notMem g x hx ▸ (image_eq_zero_of_notMem_tsupport (fun h => hx (hfU h))).symm] at hint
  exact hint

end Props

end DOZZ.Assembly

/-! ### Measurability of the realized measure

Measurability of the realized random measure.

Limits of measurable cutoff integrals are measurable on the good set; continuous ramps give the
mass of every open set whose closure lies in an exhausting compact; a π-system argument gives the
restrictions to the interiors of the exhausting compacts; and these exhaust the chart. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal CompactlySupported

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Every measure of an open set with nonempty complement is the supremum of its continuous
ramp integrals. -/
theorem measure_isOpen_eq_iSup_openRamp (μ : Measure ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hVc : Vᶜ.Nonempty) :
    μ V = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (openRamp V k x) ∂μ := by
  have hrampMeas (k : ℕ) : Measurable (fun x => ENNReal.ofReal (openRamp V k x)) :=
    ENNReal.measurable_ofReal.comp (openRamp V k).continuous.measurable
  rw [← lintegral_iSup hrampMeas (fun k m hkm x =>
    ENNReal.ofReal_le_ofReal (openRamp_mono V x hkm))]
  have hlim (x : ℂ) :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun k m hkm =>
      ENNReal.ofReal_le_ofReal (openRamp_mono V x hkm)) (openRamp_tendsto V hV hVc x)
  simp [hlim, lintegral_indicator_const hV.measurableSet, one_mul]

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
      (fun ω => realizationLimit P U dens Y γ R e c ω f)) := by
  refine measurable_of_tendsto_metrizable (f := fun j => (realizationGoodSet P U dens Y T γ R e c
    ).indicator (fun ω => admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω))
    (fun j => (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ f
      hf.measurable).indicator (realizationGoodSet_measurable P U dens ε₀ Y hY T γ R e c)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
  · simp only [Set.indicator_of_mem hω]
    exact tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU
  · simp only [Set.indicator_of_notMem hω]
    exact tendsto_const_nhds

/-- On the good set, nonnegative continuous tests supported in the chart integrate to their
cutoff limits in the extended sense. -/
theorem lintegral_realizationMeasure (ω : Ω) (hω : ω ∈ realizationGoodSet P U dens Y T γ R e c)
    (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω =
      ENNReal.ofReal (realizationLimit P U dens Y γ R e c ω f) := by
  set μ := realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω
  obtain ⟨L, hL⟩ := hf.bounded_above_of_compact_support hfc
  rw [← ofReal_integral_eq_lintegral_ofReal (by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport f) (subset_tsupport f)]
    have : IsFiniteMeasure (μ.restrict (tsupport f)) := ⟨by
      simpa using realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω _ hfc hfU⟩
    exact Integrable.of_bound hf.aestronglyMeasurable L (ae_of_all _ hL)) (ae_of_all _ hf0),
    integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU]

/-- The mass of an open set whose closure lies in an exhausting compact is measurable. -/
theorem measurable_realizationMeasure_isOpen (n : ℕ) (V : Set ℂ) (hV : IsOpen V)
    (hVK : closure V ⊆ T.K n) :
    Measurable (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω V) := by
  have hramp (k : ℕ) : Continuous (openRamp V k) ∧ HasCompactSupport (openRamp V k) ∧
      tsupport (openRamp V k) ⊆ U := by
    have hsupp : tsupport (openRamp V k) ⊆ T.K n := by
      refine (closure_mono ?_).trans ((closure_mono subset_closure).trans
        ((T.compact n).isClosed.closure_subset_iff.mpr hVK))
      intro x hx
      by_contra hxV
      apply hx
      simp [openRamp_apply, Metric.infDist_zero_of_mem (show x ∈ Vᶜ from hxV)]
    exact ⟨(openRamp V k).continuous, (T.compact n).of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans (T.subset n)⟩
  have heq : (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω V) = fun ω =>
      ⨆ k : ℕ, ENNReal.ofReal ((realizationGoodSet P U dens Y T γ R e c).indicator
        (fun ω => realizationLimit P U dens Y γ R e c ω (openRamp V k)) ω) := by
    funext ω
    by_cases hω : ω ∈ realizationGoodSet P U dens Y T γ R e c
    · rw [measure_isOpen_eq_iSup_openRamp _ V hV (by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      subst h
      exact NormedSpace.unbounded_univ ℝ ℂ ((T.compact n).isBounded.subset (subset_closure.trans hVK)))]
      congr 1
      funext k
      rw [Set.indicator_of_mem hω, lintegral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω
        hω _ (hramp k).1 (hramp k).2.1 (hramp k).2.2 (openRamp_nonneg V k)]
    · simp [realizationMeasure_of_notMem P U hU dens ε₀ Y hY T γ R e he c ω hω,
        Set.indicator_of_notMem hω]
  exact heq ▸ Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
    (measurable_indicator_realizationLimit P U dens ε₀ Y hY T γ R e he c _ (hramp k).1
      (hramp k).2.1 (hramp k).2.2)

omit [IsProbabilityMeasure P] in
include hU in
/-- The interiors of the exhausting compacts exhaust the chart. -/
theorem iUnion_interior_K : (⋃ n, interior (T.K n)) = U := by
  apply subset_antisymm
  · exact iUnion_subset fun n => interior_subset.trans (T.subset n)
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := T.cofinal (Metric.closedBall x (δ / 2)) (isCompact_closedBall _ _)
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact interior_maximal (Metric.ball_subset_closedBall.trans hn) Metric.isOpen_ball
      (Metric.mem_ball_self (by linarith))

/-- The restrictions of the realized measure to the interiors of the exhausting compacts are
measurable random finite measures. -/
theorem measurable_realizationMeasure_restrict_interior (n : ℕ) :
    Measurable (fun ω => (realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω).restrict
      (interior (T.K n))) := by
  have hcl :=
    (closure_mono interior_subset).trans (T.compact n).isClosed.closure_subset
  have hfin : ∀ ω, IsFiniteMeasure ((realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω).restrict
      (interior (T.K n))) := fun ω => ⟨by
    simpa using lt_of_le_of_lt (measure_mono interior_subset)
      (realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω _ (T.compact n)
        (T.subset n))⟩
  refine Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans rfl) isPiSystem_isOpen ?_ ?_
  · intro s hs
    have hs' : IsOpen s := hs
    simp_rw [Measure.restrict_apply hs'.measurableSet]
    exact measurable_realizationMeasure_isOpen P U hU dens ε₀ Y hY T γ R e he c n _
      (hs'.inter isOpen_interior) ((closure_mono inter_subset_right).trans hcl)
  · simp_rw [Measure.restrict_apply_univ]
    exact measurable_realizationMeasure_isOpen P U hU dens ε₀ Y hY T γ R e he c n _
      isOpen_interior hcl

/-- The realized random measure is measurable. -/
theorem measurable_realizationMeasure :
    Measurable (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmono : Monotone (fun n => A ∩ interior (T.K n)) := fun n m hnm =>
    inter_subset_inter_right _ (interior_mono (monotone_nat_of_le_succ T.mono hnm))
  have heq : (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω A) = fun ω =>
      ⨆ n, (realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω).restrict
        (interior (T.K n)) A := by
    funext ω
    rw [← measure_inter_conull
      (realizationMeasure_compl P U hU dens ε₀ Y hY T γ R e he c ω), show A ∩ U = ⋃ n, A ∩ interior (T.K n) by
      rw [← inter_iUnion, iUnion_interior_K U hU T],
      hmono.measure_iUnion]
    simp_rw [Measure.restrict_apply hA]
  exact heq ▸ Measurable.iSup fun n => (Measure.measurable_coe hA).comp
    (measurable_realizationMeasure_restrict_interior P U hU dens ε₀ Y hY T γ R e he c n)

end Measurable

end DOZZ.Assembly

end

section

/-! Existence of admissible GMC versions (proof of `DOZZ.admissibleLogRegularization_GMC_exists`),
existence of the circle GMC (proof of `DOZZ.equatorGFF_circle_average_GMC_exists`), and uniqueness
for compatible regularizations (proof of `DOZZ.admissibleLogRegularization_GMC_unique_ae`). -/

/-! ### Admissible GMC existence

Existence of an admissible GMC version for every admissible logarithmic regularization.

The realized random measure is measurable, carried by the chart and finite on its compact
subsets. For a continuous test with compact support in the chart, the cutoff integrals are `L¹`
Cauchy and converge almost surely along the fast cutoff sequence to its integral against the
realized measure; Fatou upgrades this to `L¹` convergence along every cutoff, hence convergence
in measure. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Convergence in expected absolute value implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_lintegral_ofReal_abs {Ω ι : Type*} [MeasurableSpace Ω]
    {l : Filter ι} (P : Measure Ω) (F : ι → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ i, AEStronglyMeasurable (F i) P) (hG : AEStronglyMeasurable G P)
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P) l (𝓝 0)) :
    TendstoInMeasure P F l G := by
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  have heq : (fun i => eLpNorm (F i - G) 1 P) =
      fun i => ∫⁻ ω, ENNReal.ofReal |F i ω - G ω| ∂P := by
    funext i
    simp [eLpNorm_one_eq_lintegral_enorm ((hF i).sub hG), Pi.sub_apply,
      Real.enorm_eq_ofReal_abs]
  exact heq ▸ h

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
  have hFm (r : ℝ) :=
    admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f hf.measurable
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun _ => hεtop ▸ le_top
  obtain ⟨R₀, hR₀⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY _ hfc
    hfU _ isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) Lf ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω|) atTop
      (𝓝 (ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
        ∫ x, f x ∂realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω|)) := by
    filter_upwards [(ae_mem_realizationGoodSet P U dens ε₀ Y hY T γ R hR e c hc hcut)] with ω hω
    rw [integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU]
    have h := tendsto_realizationLimit P U dens ε₀ Y hY T γ R e he c ω hω f hf hfc hfU
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub h))
  trans liminf (fun j => ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
    admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) f ω| ∂P) atTop
  · refine le_of_eq_of_le ?_ (lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hFm r).sub (hFm _))))
    apply lintegral_congr_ae
    filter_upwards [hlim] with ω hω
    exact hω.liminf_eq.symm
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [(tendsto_fastCutoff R e c hc).eventually (eventually_ge_atTop R₀)]
    with j hj
  have h := hR₀ r _ hr hj γ rfl f hf.measurable (fun x => hLf x) (fun x => image_eq_zero_of_notMem_tsupport)
  rw [ENNReal.ofReal_toReal hεtop] at h
  exact h.le

include hγ hγ2 hR hc hcut in
/-- The realized random measure is an admissible GMC version. -/
theorem realizationMeasure_isAdmissibleGMCVersion :
    IsAdmissibleGMCVersion P U dens Y γ
      (fun ω => realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω) := by
  refine ⟨measurable_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c,
    realizationMeasure_compl P U hU dens ε₀ Y hY T γ R e he c,
    fun ω K hK hKU => realizationMeasure_lt_top_of_isCompact P U hU dens ε₀ Y hY T γ R e he c ω K
      hK hKU, ?_⟩
  intro f hfc hfU
  apply tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (fun r =>
    (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f
      f.continuous.measurable).aestronglyMeasurable) (by
        refine (measurable_indicator_realizationLimit P U dens ε₀ Y hY T γ R e he c f f.continuous
          hfc hfU).aestronglyMeasurable.congr ?_
        filter_upwards [(ae_mem_realizationGoodSet P U dens ε₀ Y hY T γ R hR e c hc hcut)] with ω hω
        rw [Set.indicator_of_mem hω, integral_realizationMeasure P U hU dens ε₀ Y hY T γ R e he c ω hω
          f f.continuous hfc hfU])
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
    ∃ M : Ω → Measure ℂ, IsAdmissibleGMCVersion P U dens Y γ M := by
  have : IsProbabilityMeasure P := admissibleLogRegularization_isProbabilityMeasure P U dens ε₀ Y hY
  have hU := hY.openChart
  obtain ⟨T⟩ := exists_chartTestSystem U hU
  obtain ⟨R, hR⟩ := exists_test_cauchy_thresholds P U dens ε₀ Y hY T γ hγ hγ2
  obtain ⟨e, he⟩ := exists_surjective_nat ChartTestSystem.Index
  exact ⟨_, realizationMeasure_isAdmissibleGMCVersion P U hU dens ε₀ Y hY T γ hγ hγ2 R hR e he
    |Real.log ε₀| (abs_nonneg _) (le_of_le_of_eq (Real.exp_le_exp.mpr (by grind)) (Real.exp_log hY.cutoffPositive))⟩

end DOZZ.Proofs

/-! ### Circle GMC existence

Existence of a circle-average process and a circle GMC for every equator GFF.

The supplied field has a jointly measurable circle-average witness. Its circle regularization is
admissible on the whole plane, so the admissible construction gives a measurable whole-plane
version; modified on one null set it satisfies the `IsGMCOf` predicate. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

open DOZZ.Assembly

/-- For every equator GFF and every `0 < γ < 2`, there are a circle-average process and a finite
random measure satisfying the `IsGMCOf` predicate. See [KRV, (circleav), (Meps1) and (law)]. -/
theorem equatorGFF_circle_average_GMC_exists
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ Xc : Ω → ℂ → ℝ → ℝ, ∃ M : Ω → Measure ℂ,
      IsCircleAverage P X Xc ∧ IsGMCOf P X γ M := by
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness X hX
  obtain ⟨M, hM⟩ := admissibleLogRegularization_GMC_exists P Set.univ circleDensity 1
    _ (circleRegularization_admissible P X hX Xc hXc) γ hγ hγ2
  obtain ⟨N, -, hN, -⟩ := admissibleCircleVersion_to_IsGMCOf P X hX γ Xc hXc M hM
  grind

end DOZZ.Proofs

/-! ### Interleaved regularizations

Interleaving two compatible admissible regularizations.

At cutoffs whose logarithmic scale is a natural number or has even integer part the interleaved
family uses the first regularization; at the remaining cutoffs it uses the second. Coarse scales are
therefore always taken from the first family, and compatibility makes the interleaved family
admissible. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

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
  exact h k (log_one_div_exp_neg _)

theorem secondScale_exp_neg_odd_half (j : ℕ) :
    secondScale (Real.exp (-(2 * j + 3 / 2))) := by
  rw [secondScale, log_one_div_exp_neg]
  constructor
  · have hfloor : ⌊2 * (j : ℝ) + 3 / 2⌋ = 2 * j + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    exact hfloor ▸ ⟨j, by ring⟩
  · intro k hk
    have h2 : (2 : ℝ) * (k - 2 * j) = 3 := by linarith
    have h2' : (2 : ℤ) * (k - 2 * j) = 3 := by exact_mod_cast h2
    omega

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
  congr 1
  funext ω
  ring

/-- The interleaving of two compatible admissible regularizations is admissible. -/
theorem interleavedRegularization_admissible
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z) :
    IsAdmissibleLogRegularization P U dens (min ε₀ ε₁) (interleavedRegularization Y Z) := by
  classical
  obtain ⟨hjoint, hcovYZ, hcoarseYZ, hoffYZ, hfixYZ⟩ := hYZ
  set W := interleavedRegularization Y Z with hWdef
  have hnat (k : ℕ) (ω : Ω) (x : ℂ) : W ω (Real.exp (-k)) x = Y ω (Real.exp (-k)) x :=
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
    · simp [W, interleavedRegularization, hs]
    · simp [W, interleavedRegularization, hs]
  · intro K hK hKU
    obtain ⟨CY, hCY, hY'⟩ := hY.covarianceBound K hK hKU
    obtain ⟨CZ, hCZ, hZ'⟩ := hZ.covarianceBound K hK hKU
    obtain ⟨CX, hCX, hX'⟩ := hcovYZ K hK hKU
    refine ⟨max CY (max CZ CX), le_max_of_le_left hCY, ?_⟩
    intro ε δ hε hεc hδ hδc x hx y hy
    have hεY : ε ≤ ε₀ := hεc.trans (min_le_left _ _)
    have hεZ : ε ≤ ε₁ := hεc.trans (min_le_right _ _)
    have hδY : δ ≤ ε₀ := hδc.trans (min_le_left _ _)
    have hδZ : δ ≤ ε₁ := hδc.trans (min_le_right _ _)
    have hCY' : CY ≤ max CY (max CZ CX) := le_max_left _ _
    have hCZ' : CZ ≤ max CY (max CZ CX) := le_trans (le_max_left _ _) (le_max_right _ _)
    by_cases hsε : secondScale ε <;> by_cases hsδ : secondScale δ
    · simp only [W, interleavedRegularization, hsε, hsδ, ite_true]
      grind
    · simp only [W, interleavedRegularization, hsε, hsδ, ite_true, ite_false]
      rw [gaussianCovariance_comm, norm_sub_rev, max_comm ε δ]
      grind
    · simp only [W, interleavedRegularization, hsε, hsδ, ite_true, ite_false]
      grind
    · simp only [W, interleavedRegularization, hsε, hsδ, ite_false]
      grind
  · intro K hK hKU
    obtain ⟨C, hC, hvar⟩ := hY.coarseVarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨CY, hCY, hY'⟩ := hY.coarseMixedBound K hK hKU
    obtain ⟨CX, hCX, hX'⟩ := hcoarseYZ K hK hKU
    refine ⟨max CY CX, le_max_of_le_left hCY, fun k hk ε hε hεk x hx => ?_⟩
    simp only [hnat]
    by_cases hs : secondScale ε
    · simp only [W, interleavedRegularization, hs, ite_true]
      exact (hX' k (hk.trans (min_le_left _ _)) ε hε
        (le_min (hεk.trans (hk.trans (min_le_right _ _))) hεk) x hx).trans (le_max_right _ _)
    · simp only [W, interleavedRegularization, hs, ite_false]
      exact (hY' k (hk.trans (min_le_left _ _)) ε hε hεk x hx).trans (le_max_left _ _)
  · obtain ⟨H, hH, hlim⟩ := hY.offDiagonalLimit
    refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hoffYZ K hK hKU s hs (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε ε' hε hεc hε' hε'c x hx y hy hxy => ?_⟩
    have hε1 : ε ≤ min δ₁ ε₀ := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
      ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
    have hε2 : ε ≤ min δ₂ (min ε₀ ε₁) := le_min ((hεc.trans (min_le_left _ _)).trans
      (min_le_right _ _)) (hεc.trans (min_le_right _ _))
    have hε'2 := le_min ((hε'c.trans (min_le_left _ _)).trans
      (min_le_right _ _)) (hε'c.trans (min_le_right _ _))
    have hYY := h₁ ε ε' hε hε1 hε' (le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_left _ _))
      ((hε'c.trans (min_le_right _ _)).trans (min_le_left _ _))) x hx y hy hxy
    by_cases hsε : secondScale ε <;> by_cases hsε' : secondScale ε'
    · simp only [W, interleavedRegularization, hsε, hsε', ite_true]
      have h := (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).2
      refine lt_of_lt_of_eq (b := η / 2 + η / 2) ?_ ?_
      · exact lt_of_le_of_lt (abs_sub_le _ _ _) (add_lt_add h hYY)
      ring
    · simp only [W, interleavedRegularization, hsε, hsε', ite_true, ite_false]
      have h := (h₂ ε' ε hε' hε'2 hε hε2 y hy x hx (by rwa [norm_sub_rev])).1
      rw [gaussianCovariance_comm P (fun ω => Y ω ε' y)] at h
      rw [gaussianCovariance_comm P (fun ω => Y ω ε' y) (fun ω => Y ω ε x)] at h
      rw [gaussianCovariance_comm P (fun ω => Z ω ε x)]
      calc _ ≤ |gaussianCovariance P (fun ω => Y ω ε' y) (fun ω => Z ω ε x) -
              gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y)| +
            |gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y) -
              (Real.log (1 / ‖x - y‖) + H x y)| := abs_sub_le _ _ _
        _ < η / 2 + η / 2 := by
            refine add_lt_add ?_ hYY
            rwa [gaussianCovariance_comm P (fun ω => Z ω ε x)] at h
        _ = η := by ring
    · simp only [W, interleavedRegularization, hsε, hsε', ite_true, ite_false]
      have h := (h₂ ε ε' hε hε2 hε' hε'2 x hx y hy hxy).1
      refine lt_of_lt_of_eq (b := η / 2 + η / 2) ?_ ?_
      · exact lt_of_le_of_lt (abs_sub_le _ _ _) (add_lt_add h hYY)
      ring
    · simp only [W, interleavedRegularization, hsε, hsε', ite_false]
      linarith
  · obtain ⟨κ, hκ⟩ := hY.fixedCoarseLimit
    refine ⟨κ, fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := hκ K hK hKU k (hk.trans (min_le_left _ _)) (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hfixYZ K hK hKU k hk (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεc x hx y hy => ?_⟩
    have hYk := h₁ ε hε (le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
      ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))) x hx y hy
    simp only [hnat]
    by_cases hs : secondScale ε
    · simp only [W, interleavedRegularization, hs, ite_true]
      have h := h₂ ε hε (le_min ((hεc.trans (min_le_left _ _)).trans
        (min_le_right _ _)) (hεc.trans (min_le_right _ _))) x hx y hy
      refine lt_of_lt_of_eq (b := η / 2 + η / 2) ?_ ?_
      · exact lt_of_le_of_lt (abs_sub_le _ _ _) (add_lt_add h hYk)
      ring
    · simp only [W, interleavedRegularization, hs, ite_false]
      linarith

end DOZZ.Assembly

/-! ### Uniqueness for compatible regularizations

Compatible admissible regularizations have the same GMC limit.

The interleaved regularization agrees with the first family at even integer logarithmic scales and
with the second at the scales `2 j + 3 / 2`. It is admissible, so its cutoff integrals are `L¹`
Cauchy; along these two scale sequences the cutoff integrals of the two families are therefore
asymptotically equal in `L¹`. Each family converges in `L¹` to its own limit, so the two limits
agree on every compact test, and a countable determining family identifies the measures. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology TopologicalSpace _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

theorem admissibleCutoffIntegral_interleaved_nat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y Z : Ω → ℝ → ℂ → ℝ) (γ : ℝ) (k : ℕ)
    (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens (interleavedRegularization Y Z) γ (k : ℝ) f ω =
      admissibleCutoffIntegral P U dens Y γ (k : ℝ) f ω := by
  unfold admissibleCutoffIntegral
  simp [interleaved_exp_neg_nat]

theorem admissibleCutoffIntegral_interleaved_odd_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y Z : Ω → ℝ → ℂ → ℝ) (γ : ℝ) (j : ℕ)
    (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens (interleavedRegularization Y Z) γ (2 * (j : ℝ) + 3 / 2) f ω =
      admissibleCutoffIntegral P U dens Z γ (2 * (j : ℝ) + 3 / 2) f ω := by
  unfold admissibleCutoffIntegral
  simp only [interleaved_of_secondScale Y Z _ (secondScale_exp_neg_odd_half j)]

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
    ∃ R : ℝ, ∀ r, R ≤ r → ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r f ω -
      ∫ x, f x ∂M ω| ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY _ hfc
    hfU _ isCompact_singleton (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖f‖ ε hε
  refine ⟨R, fun r hr => ?_⟩
  apply lintegral_abs_sub_limit_le_of_uniform_l1_cauchy P
    _ _
    (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ · f f.continuous.measurable)
    (hM.2.2.2 f hfc hfU) r R ε
  intro s hs
  exact (hR r s hr hs γ rfl f f.continuous.measurable
    (fun x => f.norm_coe_le_norm x)
    (fun x => image_eq_zero_of_notMem_tsupport)).le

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
  have : IsProbabilityMeasure P := admissibleLogRegularization_isProbabilityMeasure P U dens ε₀ Y hY
  have hU := hY.openChart
  -- equality of the two limits on every compact test
  have htest : ∀ f : BoundedContinuousFunction ℂ ℝ, HasCompactSupport f →
      tsupport f ⊆ U →
      (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] fun ω => ∫ x, f x ∂N ω := by
    intro f hfc hfU
    have hMf :=
      (hM.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
        (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f
          f.continuous.measurable).aestronglyMeasurable
    have hzero : ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂M ω - ∫ x, f x ∂N ω| ∂P = 0 := by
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
      obtain ⟨RW, hRW⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens _
        _ (interleavedRegularization_admissible P U dens ε₀ ε₁ Y Z hY hZ hYZ) _ hfc hfU _ isCompact_singleton
        (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖f‖ ε hε
      obtain ⟨j, hj⟩ := exists_nat_ge (max RY (max RZ RW))
      set r : ℝ := ((2 * j : ℕ) : ℝ) with hrdef
      set s : ℝ := 2 * j + 3 / 2 with hsdef
      have hjr : max RY (max RZ RW) ≤ r := by
        rw [hrdef]; push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hjs : max RY (max RZ RW) ≤ s := by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hYmeas := admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ r f
        f.continuous.measurable
      refine le_trans (lintegral_ofReal_abs_sub_le_add P _ _ _ hMf.aemeasurable hYmeas.aemeasurable) ?_
      refine le_of_le_of_eq (b := ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal ε)) ?_ ?_
      · refine add_le_add (by
          have h := hRY r ((le_max_left _ _).trans hjr)
          refine le_of_eq_of_le ?_ h
          congr 1
          funext ω
          rw [abs_sub_comm]) ?_
        exact (lintegral_ofReal_abs_sub_le_add P _ _ _ hYmeas.aemeasurable
          (admissibleCutoffIntegral_measurable P U dens ε₁ Z hZ γ s f
            f.continuous.measurable).aemeasurable).trans (add_le_add (by
            have h := (hRW r s (((le_max_right _ _).trans (le_max_right _ _)).trans hjr) (((le_max_right _ _).trans (le_max_right _ _)).trans hjs) γ rfl f f.continuous.measurable (fun x => by
              exact f.norm_coe_le_norm x) (fun x => image_eq_zero_of_notMem_tsupport)).le
            simp only [hrdef, admissibleCutoffIntegral_interleaved_nat, hsdef,
              admissibleCutoffIntegral_interleaved_odd_half] at h
            exact h) (hRZ s (((le_max_left _ _).trans (le_max_right _ _)).trans hjs)))
      rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add hε.le (by positivity),
        hεdef]
      conv_lhs => arg 1; equals (δ : ℝ) => ring
      exact ENNReal.ofReal_coe_nnreal
    filter_upwards [((lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hMf.aemeasurable.sub ((hN.2.2.2 f hfc hfU).aestronglyMeasurable fun r =>
        (admissibleCutoffIntegral_measurable P U dens ε₁ Z hZ γ r f
          f.continuous.measurable).aestronglyMeasurable).aemeasurable)))).mp
      hzero)] with ω hω
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg _)))
  -- countable determination
  obtain ⟨K, hKc, hKU, -, -, hcof, f, hf, hdense⟩ :=
    DOZZ.Proofs.exists_countable_dense_admissible_tests U hU
  filter_upwards [(ae_all_iff.mpr fun nm => htest (f nm) (hf _ _).1 (hf _ _).2.2)] with ω hω
  exact DOZZ.Proofs.admissible_countable_tests_determine_chart_measures U hU _ _
    (hM.2.1 ω) (hN.2.1 ω) (hM.2.2.1 ω)
    (hN.2.2.1 ω) K hKc hKU hcof f
    (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense (fun n m => hω _)

end DOZZ.Proofs

end
