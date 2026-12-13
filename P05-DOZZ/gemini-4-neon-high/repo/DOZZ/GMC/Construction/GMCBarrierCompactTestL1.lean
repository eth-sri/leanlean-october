/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.GMC.IsCenteredJointlyGaussian
public import DOZZ.Statements.GMC.GaussianVariance
public import DOZZ.Statements.GMC.IsAdmissibleLogRegularization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import DOZZ.GMC.FiniteChaosMean

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

noncomputable def gaussianRectangleIndicator {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c : ι → ℝ) : Ω → ℝ :=
  fun ω => if ∀ i, Z ω i + c i ≤ b i then 1 else 0

/-- Uniform convergence of every coordinate shift implies uniform convergence of finite Gaussian
rectangle probabilities, with a bound independent of the correlations and of the parameterized
Gaussian vectors. -/
theorem finite_gaussian_rectangle_probability_two_shift_tendsto_uniformly
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Γ : Set ℝ) (S : Set α)
    (Z : α → Ω → ι → ℝ)
    (hZ : ∀ a ∈ S, IsCenteredJointlyGaussian P (Z a))
    (b : ι → ℝ)
    (hv : ∀ a ∈ S, ∀ i, 1 ≤ gaussianVariance P (fun ω => Z a ω i))
    (c : ℝ → ℝ → ℝ → α → ι → ℝ) (d : ℝ → α → ι → ℝ)
    (hshift : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i, |c ε ε' γ a i - d γ a i| < η) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S,
          |(∫ ω, gaussianRectangleIndicator (Z a) b (c ε ε' γ a) ω ∂P) -
            (∫ ω, gaussianRectangleIndicator (Z a) b (d γ a) ω ∂P)| < η := by
  classical
  intro η hη
  let η' : ℝ := η / ((Fintype.card ι : ℝ) + 1)
  have hη' : 0 < η' := by positivity
  obtain ⟨δ, hδ, hcoord⟩ := hshift η' hη'
  refine ⟨δ, hδ, fun ε ε' hε hεcut hε' hε'cut γ hγ a ha => ?_⟩
  have hZa := hZ a ha
  have _ : IsFiniteMeasure P := ⟨hZa.1.measure_univ ▸ ENNReal.one_lt_top⟩
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hZae : AEMeasurable (Z a) P := AEMeasurable.of_eval fun i => hZa.2.1 i
  let c₁ := c ε ε' γ a; let d₁ := d γ a
  have hrectInt (e : ι → ℝ) : Integrable (gaussianRectangleIndicator (Z a) b e) P := by
    have hS : MeasurableSet {z : ι → ℝ | ∀ i, z i + e i ≤ b i} := by
      rw [show {z : ι → ℝ | ∀ i, z i + e i ≤ b i} = ⋂ i, {z : ι → ℝ | z i + e i ≤ b i} by ext; simp]
      exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
    exact hone.mono' (((Measurable.ite hS measurable_const measurable_const).comp_aemeasurable hZae).aestronglyMeasurable)
      (ae_of_all _ fun ω => by dsimp [gaussianRectangleIndicator]; split_ifs <;> norm_num)
  let band (i : ι) : Set Ω := {ω | Z a ω i ∈ Set.Icc (min (b i - c₁ i) (b i - d₁ i)) (max (b i - c₁ i) (b i - d₁ i))}
  let ind (i : ι) : Ω → ℝ := Set.indicator (band i) (fun _ => 1)
  have hindNN (i : ι) (ω : Ω) : 0 ≤ ind i ω := by dsimp [ind]; by_cases h : ω ∈ band i <;> simp [h]
  have hbandInt (i : ι) : Integrable (ind i) P := by
    have hS : MeasurableSet {z : ι → ℝ | z i ∈ Set.Icc (min (b i - c₁ i) (b i - d₁ i)) (max (b i - c₁ i) (b i - d₁ i))} :=
      isClosed_Icc.measurableSet.preimage (measurable_pi_apply i)
    have heq : ind i = (fun z : ι → ℝ => if z ∈ {z : ι → ℝ | z i ∈ Set.Icc (min (b i - c₁ i) (b i - d₁ i)) (max (b i - c₁ i) (b i - d₁ i))} then (1 : ℝ) else 0) ∘ Z a :=
      funext fun ω => by simp [ind, band, Set.indicator]
    exact hone.mono' (heq ▸ ((Measurable.ite hS measurable_const measurable_const).comp_aemeasurable hZae).aestronglyMeasurable)
      (ae_of_all _ fun ω => by dsimp [ind]; by_cases h : ω ∈ band i <;> simp [h])
  have hpt (ω : Ω) : |gaussianRectangleIndicator (Z a) b c₁ ω - gaussianRectangleIndicator (Z a) b d₁ ω| ≤ ∑ i, ind i ω := by
    have hmem_sum : ∀ i, ω ∈ band i → 1 ≤ ∑ j, ind j ω := fun i hi =>
      (show (1 : ℝ) = ind i ω by simp [ind, hi]).trans_le (Finset.single_le_sum (fun j _ => hindNN j ω) (Finset.mem_univ i))
    by_cases hc : ∀ i, Z a ω i + c₁ i ≤ b i <;> by_cases hd : ∀ i, Z a ω i + d₁ i ≤ b i
    · simpa [gaussianRectangleIndicator, hc, hd] using Finset.sum_nonneg fun j _ => hindNN j ω
    · obtain ⟨i, hi⟩ := not_forall.mp hd; have := lt_of_not_ge hi
      simpa [gaussianRectangleIndicator, hc, hd] using hmem_sum i
        ⟨(min_le_right _ _).trans (by linarith), (by linarith [hc i] : Z a ω i ≤ b i - c₁ i).trans (le_max_left _ _)⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hc; have := lt_of_not_ge hi
      simpa [gaussianRectangleIndicator, hc, hd] using hmem_sum i
        ⟨(min_le_left _ _).trans (by linarith), (by linarith [hd i] : Z a ω i ≤ b i - d₁ i).trans (le_max_right _ _)⟩
    · simpa [gaussianRectangleIndicator, hc, hd] using Finset.sum_nonneg fun j _ => hindNN j ω
  have hbandProb (i : ι) : P.real (band i) ≤ |c₁ i - d₁ i| := by
    obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P (Z a) hZa i
    have hv' : 1 ≤ (v : ℝ) := by simpa [hvar] using hv a ha i
    have hvne : v ≠ 0 := fun hz => by rw [hz] at hv'; norm_num at hv'
    let lo := min (b i - c₁ i) (b i - d₁ i); let hi := max (b i - c₁ i) (b i - d₁ i)
    have hpdf (x : ℝ) : gaussianPDFReal 0 v x ≤ 1 := by
      rw [gaussianPDFReal_def]
      have hden : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by simpa using Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi * (v : ℝ))
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))) (by positivity)).trans
        (by rw [mul_one, inv_le_one₀ (by positivity)]; exact hden)
    have hP : P (band i) ≤ ENNReal.ofReal |c₁ i - d₁ i| := by
      have h1 : P (band i) = gaussianReal 0 v (Set.Icc lo hi) := by
        rw [← hmap, Measure.map_apply_of_aemeasurable (hZa.2.1 i) isClosed_Icc.measurableSet]; rfl
      rw [h1, gaussianReal_apply_eq_integral 0 hvne (Set.Icc lo hi),
        show |c₁ i - d₁ i| = hi - lo by dsimp [hi, lo]; rw [max_sub_min_eq_abs]; congr 1; ring]
      exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
        (integrableOn_const (by simp)) isClosed_Icc.measurableSet fun x _ => hpdf x).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Icc_of_le (show lo ≤ hi from min_le_max)]; simp))
    simpa [Measure.real, ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  have hnorm : ‖c₁ - d₁‖ ≤ η' := (pi_norm_le_iff_of_nonneg hη'.le).2 fun i => by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hcoord ε ε' hε hεcut hε' hε'cut γ hγ a ha i).le
  have hlip : |(∫ ω, gaussianRectangleIndicator (Z a) b c₁ ω ∂P) - (∫ ω, gaussianRectangleIndicator (Z a) b d₁ ω ∂P)| ≤
      (Fintype.card ι : ℝ) * ‖c₁ - d₁‖ := calc
    _ = ‖∫ ω, gaussianRectangleIndicator (Z a) b c₁ ω - gaussianRectangleIndicator (Z a) b d₁ ω ∂P‖ := by
        rw [integral_sub (hrectInt c₁) (hrectInt d₁), Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖gaussianRectangleIndicator (Z a) b c₁ ω - gaussianRectangleIndicator (Z a) b d₁ ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ∑ i, ind i ω ∂P := integral_mono ((hrectInt c₁).sub (hrectInt d₁)).norm (integrable_finsetSum _ fun i _ => hbandInt i)
        fun ω => by simpa [Real.norm_eq_abs] using hpt ω
    _ = ∑ i, P.real (band i) := by
        rw [integral_finsetSum _ fun i _ => hbandInt i]
        exact Finset.sum_congr rfl fun i _ => by dsimp [ind]; rw [integral_indicator₀ (show NullMeasurableSet (band i) P from (hZa.2.1 i).nullMeasurableSet_preimage isClosed_Icc.measurableSet), setIntegral_const]; simp
    _ ≤ ∑ i, |c₁ i - d₁ i| := Finset.sum_le_sum fun i _ => hbandProb i
    _ ≤ ∑ _i, ‖c₁ - d₁‖ := Finset.sum_le_sum fun i _ => by simpa using norm_le_pi_norm (c₁ - d₁) i
    _ = (Fintype.card ι : ℝ) * ‖c₁ - d₁‖ := by simp
  exact (hlip.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))).trans_lt (by dsimp [η']; field_simp; nlinarith)

end DOZZ.Proofs
