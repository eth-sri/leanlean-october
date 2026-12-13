/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.AdmissibleGMCCountableTests
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.MetricSpace.Thickening
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.Construction.GMCPathwiseSummableIncrements
public import Mathlib.Analysis.SpecificLimits.Basic
public import DOZZ.GMC.Assembly.CircleIntensity
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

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

theorem exists_chartTestSystem (U : Set ℂ) (hU : IsOpen U) : Nonempty (ChartTestSystem U) := by
  obtain ⟨K, hKc, hKU, hKmono, -, hcof, f, hf, hdense⟩ :=
    DOZZ.Proofs.exists_countable_dense_admissible_tests U hU
  have hmass : ∀ n, ∃ χ : C(ℂ, ℝ), EqOn χ 1 (K n) ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ U := fun n => by
    obtain ⟨δ, hδ, hδU⟩ := (hKc n).exists_cthickening_subset_open hU (hKU n)
    obtain ⟨χ, hχ1, hχ0, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact (hKc n)
      (Metric.isOpen_thickening (δ := δ) (E := K n)).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (Metric.self_subset_thickening hδ (K n)))
    exact ⟨χ, hχ1, hχc, hχI, (closure_mono fun x hx => by by_contra hxt; exact hx (hχ0 hxt)).trans
      ((Metric.closure_thickening_subset_cthickening δ (K n)).trans hδU)⟩
  choose χ hχ1 hχc hχI hχU using hmass
  exact ⟨{
    K := K, compact := hKc, subset := hKU, mono := hKmono, cofinal := hcof, test := f,
    test_compact := fun i => (hf i.1 i.2).1, test_support := fun i => (hf i.1 i.2).2.1, dense := hdense,
    mass := fun n => BoundedContinuousFunction.ofNormedAddCommGroup (χ n) (χ n).continuous 1
      fun x => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hχI n x).1, (hχI n x).2],
    mass_nonneg := fun n x => (hχI n x).1, mass_le_one := fun n x => (hχI n x).2,
    mass_eq_one := fun n x hx => hχ1 n hx, mass_compact := hχc, mass_support := hχU }⟩

namespace ChartTestSystem
variable {U : Set ℂ}
abbrev Index := (ℕ × ℕ) ⊕ ℕ
def allTest (T : ChartTestSystem U) : Index → BoundedContinuousFunction ℂ ℝ
  | .inl i => T.test i
  | .inr n => T.mass n
def chart (T : ChartTestSystem U) : Index → Set ℂ
  | .inl i => T.K i.1
  | .inr n => tsupport (T.mass n : ℂ → ℝ)
theorem chart_compact (T : ChartTestSystem U) (i : Index) : IsCompact (T.chart i) := by
  cases i with | inl i => exact T.compact i.1 | inr n => exact T.mass_compact n
theorem chart_subset (T : ChartTestSystem U) (i : Index) : T.chart i ⊆ U := by
  cases i with | inl i => exact T.subset i.1 | inr n => exact T.mass_support n
theorem allTest_eq_zero (T : ChartTestSystem U) (i : Index) (x : ℂ) (hx : x ∉ T.chart i) :
    T.allTest i x = 0 := by
  cases i with
  | inl i => exact image_eq_zero_of_notMem_tsupport fun h => hx (T.test_support i h)
  | inr n => exact image_eq_zero_of_notMem_tsupport hx
theorem abs_allTest_le (T : ChartTestSystem U) (i : Index) (x : ℂ) : |T.allTest i x| ≤ ‖T.allTest i‖ := by
  rw [← Real.norm_eq_abs]; exact (T.allTest i).norm_coe_le_norm x
theorem K_subset_tsupport_mass (T : ChartTestSystem U) (n : ℕ) : T.K n ⊆ tsupport (T.mass n : ℂ → ℝ) :=
  fun x hx => subset_tsupport _ (by rw [Function.mem_support, T.mass_eq_one n x hx]; exact one_ne_zero)
end ChartTestSystem

noncomputable def fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (j : ℕ) : ℝ :=
  c + j + ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (k + 1), |R (e i) k|

theorem tendsto_fastCutoff (R : ChartTestSystem.Index → ℕ → ℝ)
    (e : ℕ → ChartTestSystem.Index) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fastCutoff R e c) atTop atTop :=
  tendsto_atTop_mono (fun j => by
    unfold fastCutoff
    linarith [Finset.sum_nonneg (s := Finset.range (j + 1)) fun k _ =>
      Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => abs_nonneg (R (e i) k)])
    tendsto_natCast_atTop_atTop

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
        admissibleCutoffIntegral P U dens Y γ s (T.allTest i) ω| ∂P < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun i k => by
    obtain ⟨R, hR⟩ := admissibleCutoffIntegral_L1_uniform_cauchy P U dens ε₀ Y hY (T.chart i)
      (T.chart_compact i) (T.chart_subset i) {γ} isCompact_singleton
      (Set.singleton_subset_iff.mpr ⟨hγ, hγ2⟩) ‖T.allTest i‖ ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨R, fun r s hr hs => hR r s hr hs γ rfl _ (T.allTest i).continuous.measurable
      (T.abs_allTest_le i) (T.allTest_eq_zero i)⟩
  choose R hR using h; exact ⟨R, hR⟩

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
    rw [show {ω | ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U
        dens Y γ (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)} =
      ⋂ i : ℕ, {ω | ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ
        (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L)} by ext; simp]
    exact MeasurableSet.iInter fun i => StronglyMeasurable.measurableSet_exists_tendsto fun j =>
      (admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ _ (T.allTest (e i)).continuous.measurable).stronglyMeasurable
  have h2 : MeasurableSet {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} := by
    rw [show {ω | ∀ (j : ℕ) (i : ChartTestSystem.Index),
        chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} =
      ⋂ j : ℕ, ⋂ i : ChartTestSystem.Index,
        {ω | chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤} by ext; simp]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      (wickEventMass_measurable P U dens ε₀ Y hY _ γ _ Set.univ MeasurableSet.univ _ measurable_const)
        (measurableSet_singleton (⊤ : ℝ≥0∞)).compl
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
  have hconst (j : ℕ) : c ≤ fastCutoff R e c j := by
    unfold fastCutoff
    linarith [Nat.cast_nonneg (α := ℝ) j, Finset.sum_nonneg (s := Finset.range (j + 1)) fun k _ =>
      Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => abs_nonneg (R (e i) k)]
  have hcutj (j : ℕ) : Real.exp (-fastCutoff R e c j) ≤ ε₀ :=
    (Real.exp_le_exp.mpr (by linarith [hconst j])).trans hcut
  have hle_fc (i k j : ℕ) (hik : i ≤ k) (hkj : k ≤ j) : R (e i) k ≤ fastCutoff R e c j := by
    unfold fastCutoff
    have h1 := Finset.single_le_sum (f := fun i' => |R (e i') k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : i < k + 1))
    have h2 := Finset.single_le_sum (f := fun k' => ∑ i' ∈ Finset.range (k' + 1), |R (e i') k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : k < j + 1))
    linarith [le_abs_self (R (e i) k), Nat.cast_nonneg (α := ℝ) j]
  have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => admissibleCutoffIntegral P U dens Y γ
      (fastCutoff R e c j) (T.allTest (e i)) ω) atTop (𝓝 L) := by
    refine ae_forall_tendsto_of_summable_lintegral_abs_increments P _
      (fun i j => admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ _ _ (T.allTest (e i)).continuous.measurable)
      fun i => ?_
    set t := T.allTest (e i)
    set B : ℝ≥0∞ := 2 * (ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)))
    have hBfin : B ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY _ (T.chart_compact _) (T.chart_subset _)))
    have hterm (j : ℕ) : (∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j.succ) t ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) t ω| ∂P) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) + Set.indicator {j : ℕ | j < i} (fun _ => B) j := by
      by_cases hj : i ≤ j
      · exact (hR (e i) j _ _ (hle_fc i j (j + 1) hj (by omega)) (hle_fc i j j hj le_rfl)).le.trans le_self_add
      · rw [Set.indicator_of_mem (show j ∈ {j : ℕ | j < i} from by simp only [Set.mem_ofPred_eq]; omega)]
        refine le_trans ?_ le_add_self
        have hbound (k : ℕ) : (∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c k) t ω| ∂P) ≤
            ENNReal.ofReal ‖t‖ * logRegularizationReference U dens (T.chart (e i)) :=
          (lintegral_mono fun ω => by
            rw [← Real.enorm_eq_ofReal_abs]; unfold admissibleCutoffIntegral
            refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
            exact (lintegral_congr fun x => by
              rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)]).trans
              (lintegral_cutoff_integrand_eq_chartMass P U dens Y (T.chart (e i)) γ _ (fun x => |t x|)
                (fun _ => abs_nonneg _) (fun x hx => by rw [T.allTest_eq_zero _ x hx, abs_zero]) ω)).trans
            (lintegral_chartMass_le P U dens ε₀ Y hY _ γ _ (hcutj k) ‖t‖ _ (continuous_abs.measurable.comp t.continuous.measurable)
              (T.abs_allTest_le _))
        have hmeas (k : ℕ) := admissibleCutoffIntegral_measurable P U dens ε₀ Y hY γ (fastCutoff R e c k) t t.continuous.measurable
        calc _ ≤ ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j.succ) t ω| +
                ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) t ω| ∂P :=
              lintegral_mono fun ω => by rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
          _ = _ := lintegral_add_left (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hmeas j.succ))) _
          _ ≤ _ := add_le_add (hbound j.succ) (hbound j)
          _ = B := by dsimp [B]; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add]; refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    · rw [tsum_eq_sum (s := Finset.range i) fun j hj => Set.indicator_of_notMem (by simpa using hj) _]
      exact ENNReal.sum_ne_top.mpr fun j _ => by
        by_cases hj : j < i
        · rw [Set.indicator_of_mem (show j ∈ {j : ℕ | j < i} from hj)]; exact hBfin
        · rw [Set.indicator_of_notMem (show j ∉ {j : ℕ | j < i} from hj)]; exact ENNReal.zero_ne_top
  have h2 : ∀ᵐ ω ∂P, ∀ (j : ℕ) (i : ChartTestSystem.Index),
      chartUnitMass P U dens (T.chart i) Y γ (fastCutoff R e c j) ω ≠ ⊤ :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
      chartUnitMass_ne_top_ae P U dens ε₀ Y hY (T.chart i) (T.chart_compact i) (T.chart_subset i) γ _ (hcutj j)
  filter_upwards [h1, h2] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩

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
  obtain ⟨n, hn⟩ := T.cofinal (tsupport g) hgc hgU
  have hgK : ∀ x ∉ T.K n, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)
  obtain ⟨Lg, hLg⟩ := hg.bounded_above_of_compact_support hgc
  have hgL : ∀ x, |g x| ≤ Lg := fun x => by rw [← Real.norm_eq_abs]; exact hLg x
  obtain ⟨i₀, hi₀⟩ := he (.inr n)
  obtain ⟨Lχ, hLχ⟩ := hω.1 i₀; rw [hi₀] at hLχ
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hLχ).exists_norm_le
  have hBj (j : ℕ) : admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) (T.mass n) ω ≤ B :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hB _ ⟨j, rfl⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  set δ : ℝ := ε / (4 * (B + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := T.dense n ⟨g, hg⟩ hgc hn δ hδ
  set h := T.test (n, m)
  obtain ⟨i₁, hi₁⟩ := he (.inl (n, m))
  obtain ⟨Lh, hLh⟩ := hω.1 i₁; rw [hi₁] at hLh
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLh.cauchySeq (ε / 2) (by linarith)
  have hhK : ∀ x ∉ T.K n, (h : ℂ → ℝ) x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (T.test_support (n, m) h')
  have happrox (j : ℕ) : |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) g ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c j) h ω| ≤ δ * B := by
    set r := fastCutoff R e c j; set S := T.chart (.inr n)
    have hKS := T.K_subset_tsupport_mass n
    have hgS : ∀ x ∉ S, g x = 0 := fun x hx => hgK x fun h' => hx (hKS h')
    have hhS : ∀ x ∉ S, (h : ℂ → ℝ) x = 0 := fun x hx => hhK x fun h' => hx (hKS h')
    have hχS : ∀ x ∉ S, (T.mass n : ℂ → ℝ) x = 0 := T.allTest_eq_zero (.inr n)
    have hχL : ∀ x, |(T.mass n : ℂ → ℝ) x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [T.mass_nonneg n x], T.mass_le_one n x⟩
    have hdiffL : ∀ x, |g x - h x| ≤ Lg + ‖h‖ := fun x => (abs_sub _ _).trans (add_le_add (hgL x) (T.abs_allTest_le (.inl (n, m)) x))
    have hdiffS : ∀ x ∉ S, g x - h x = 0 := fun x hx => by rw [hgS x hx, hhS x hx, sub_zero]
    have hsplit : admissibleCutoffIntegral P U dens Y γ r g ω =
        admissibleCutoffIntegral P U dens Y γ r (fun x => g x - h x) ω + admissibleCutoffIntegral P U dens Y γ r h ω := by
      have ha := admissibleCutoffIntegral_add P U dens ε₀ Y hY S γ r ω (hω.2 j (.inr n)) (Lg + ‖h‖) ‖h‖
        (fun x => g x - h x) h (hg.measurable.sub h.continuous.measurable) h.continuous.measurable
        hdiffL (T.abs_allTest_le (.inl (n, m))) hdiffS hhS
      rw [← ha]; congr 1; funext x; ring
    have hband (x : ℂ) : |g x - h x| ≤ δ * (T.mass n : ℂ → ℝ) x := by
      by_cases hx : x ∈ T.K n
      · rw [T.mass_eq_one n x hx, mul_one]; have := hm x; rw [Real.norm_eq_abs, abs_sub_comm] at this; exact this.le
      · rw [hgK x hx, hhK x hx, sub_zero, abs_zero]; exact mul_nonneg hδ.le (T.mass_nonneg n x)
    have hδχL : ∀ x, |δ * (T.mass n : ℂ → ℝ) x| ≤ δ := fun x => by
      rw [abs_mul, abs_of_nonneg hδ.le]; exact (mul_le_mul_of_nonneg_left (hχL x) hδ.le).trans_eq (mul_one δ)
    have hup := admissibleCutoffIntegral_mono P U dens ε₀ Y hY S γ r ω (hω.2 j (.inr n)) (Lg + ‖h‖) δ
      (fun x => g x - h x) (fun x => δ * (T.mass n : ℂ → ℝ) x)
      (hg.measurable.sub h.continuous.measurable) ((T.mass n).continuous.measurable.const_mul δ) hdiffL hδχL hdiffS
      (fun x hx => by rw [hχS x hx, mul_zero]) fun x => (le_abs_self _).trans (hband x)
    have hlow := admissibleCutoffIntegral_mono P U dens ε₀ Y hY S γ r ω (hω.2 j (.inr n)) δ (Lg + ‖h‖)
      (fun x => (-δ) * (T.mass n : ℂ → ℝ) x) (fun x => g x - h x)
      ((T.mass n).continuous.measurable.const_mul (-δ)) (hg.measurable.sub h.continuous.measurable)
      (fun x => by rw [neg_mul, abs_neg]; exact hδχL x) hdiffL (fun x hx => by rw [hχS x hx, mul_zero]) hdiffS
      fun x => by have hb := hband x; have hn := neg_abs_le (g x - h x); linarith
    rw [admissibleCutoffIntegral_smul] at hup hlow
    have hab : |admissibleCutoffIntegral P U dens Y γ r g ω - admissibleCutoffIntegral P U dens Y γ r h ω| ≤
        δ * admissibleCutoffIntegral P U dens Y γ r (T.mass n) ω := by
      rw [hsplit, add_sub_cancel_right, abs_le]; exact ⟨by linarith [hlow], hup⟩
    exact hab.trans (mul_le_mul_of_nonneg_left (hBj j) hδ.le)
  have hδB : δ * B < ε / 4 := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨N, fun a ha b hb => ?_⟩
  have hvab : |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω| < ε / 2 := by
    simpa only [Real.dist_eq, ChartTestSystem.allTest, h] using hN a ha b hb
  rw [Real.dist_eq]
  have htri : |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) g ω -
      admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) g ω| ≤
      |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) g ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω| +
      |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω| +
      |admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) g ω -
        admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω| := by
    have h1 := abs_add_three
      (admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) g ω - admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω)
      (admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c a) h ω - admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω)
      (admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω - admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) g ω)
    rw [abs_sub_comm (admissibleCutoffIntegral P U dens Y γ (fastCutoff R e c b) h ω)] at h1
    simpa [sub_add_sub_cancel] using h1
  linarith [happrox a, happrox b, hδB, hvab, htri]

end DOZZ.Assembly
