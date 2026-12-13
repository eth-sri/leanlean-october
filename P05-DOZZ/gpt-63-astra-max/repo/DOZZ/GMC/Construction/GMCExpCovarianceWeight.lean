/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.GreenKernel
public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Uniform-barrier cutoff construction for compact GMC tests. -/

def gaussianRectangleIndicator {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c : ι → ℝ) : Ω → ℝ :=
  fun ω => if ∀ i, Z ω i + c i ≤ b i then 1 else 0

private def gaussianRectangleShiftBandIndicator
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c d : ι → ℝ) (i : ι) : Ω → ℝ :=
  Set.indicator {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
      (max (b i - c i) (b i - d i))} (fun _ => (1 : ℝ))

private theorem gaussianRectangleShiftBandIndicator_nonneg
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c d : ι → ℝ) (i : ι) (ω : Ω) :
    0 ≤ gaussianRectangleShiftBandIndicator Z b c d i ω := by
  change 0 ≤ Set.indicator _
    _ ω
  by_cases hi : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
      (max (b i - c i) (b i - d i))
  · have hi' : ω ∈ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))} := hi
    rw [Set.indicator_of_mem hi']
    norm_num
  · have hi' : ω ∉ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))} := hi
    rw [Set.indicator_of_notMem hi']

private theorem gaussianRectangleShiftBandIndicator_aestronglyMeasurable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (b c d : ι → ℝ) (i : ι) :
    AEStronglyMeasurable (gaussianRectangleShiftBandIndicator Z b c d i) P := by
  let S : Set (ι → ℝ) := {z | z i ∈ Set.Icc (min (b i - c i) (b i - d i))
    (max (b i - c i) (b i - d i))}
  have hEq : gaussianRectangleShiftBandIndicator Z b c d i =
      (fun z : ι → ℝ => if z ∈ S then (1 : ℝ) else 0) ∘ Z := by
    funext ω
    simp [S, gaussianRectangleShiftBandIndicator, Set.indicator]
  exact hEq ▸ (Measurable.ite (isClosed_Icc.measurableSet.preimage (measurable_pi_apply i)) measurable_const measurable_const).comp_aemeasurable (by
    apply AEMeasurable.of_eval
    intro j
    exact hZ.2.1 j) |>.aestronglyMeasurable

private theorem gaussianRectangleShiftBandIndicator_pointwise
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (b c d : ι → ℝ) (ω : Ω) :
    |gaussianRectangleIndicator Z b c ω - gaussianRectangleIndicator Z b d ω| ≤
      ∑ i, gaussianRectangleShiftBandIndicator Z b c d i ω := by
  classical
  by_cases hc : ∀ i, Z ω i + c i ≤ b i
  · by_cases hd : ∀ i, Z ω i + d i ≤ b i
    · have hsum : 0 ≤ ∑ j, gaussianRectangleShiftBandIndicator Z b c d j ω :=
        Finset.sum_nonneg fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω
      simpa [gaussianRectangleIndicator, hc, hd] using hsum
    · obtain ⟨i, hi⟩ := not_forall.mp hd
      have hgt := lt_of_not_ge hi
      have hupper : Z ω i ≤ b i - c i := by linarith [hc i]
      have hlower : b i - d i < Z ω i := by linarith
      have hmem : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i)) := by
        constructor
        · exact (min_le_right _ _).trans hlower.le
        · exact hupper.trans (le_max_left _ _)
      have hband : gaussianRectangleShiftBandIndicator Z b c d i ω = 1 := by
        change Set.indicator _ _ ω = 1
        have hmem' : ω ∈ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
            (max (b i - c i) (b i - d i))} := hmem
        rw [Set.indicator_of_mem hmem']
      have hsum := le_of_eq_of_le hband.symm (Finset.single_le_sum
        (fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω)
        (Finset.mem_univ i))
      simpa [gaussianRectangleIndicator, hc, hd] using hsum
  · by_cases hd : ∀ i, Z ω i + d i ≤ b i
    · obtain ⟨i, hi⟩ := not_forall.mp hc
      have hlower : b i - c i < Z ω i := by linarith
      have hmem : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i)) := by
        constructor
        · exact (min_le_left _ _).trans hlower.le
        · refine le_trans ?_ (le_max_right _ _)
          linarith [hd i]
      have hband : gaussianRectangleShiftBandIndicator Z b c d i ω = 1 := by
        change Set.indicator _ _ ω = 1
        have hmem' : ω ∈ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
            (max (b i - c i) (b i - d i))} := hmem
        rw [Set.indicator_of_mem hmem']
      simpa [gaussianRectangleIndicator, hc, hd] using (le_of_eq_of_le hband.symm (Finset.single_le_sum
        (fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω)
        (Finset.mem_univ i)))
    · simpa [gaussianRectangleIndicator, hc, hd] using Finset.sum_nonneg fun j _ => gaussianRectangleShiftBandIndicator_nonneg Z b c d j ω

/-- A real Gaussian with variance at least one assigns an interval no more mass than its
Lebesgue length. This gives a covariance-independent boundary-strip bound for finite Gaussian
rectangle probabilities. -/
theorem gaussianReal_interval_le_length_of_variance_ge_one
    (μ : ℝ) (v : ℝ≥0) (hv : 1 ≤ v) (a b : ℝ) (hab : a ≤ b) :
    gaussianReal μ v (Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
  have hpdf (x : ℝ) : gaussianPDFReal μ v x ≤ 1 := by
    rw [gaussianPDFReal_def]
    have harg : 1 ≤ 2 * Real.pi * v := by
      nlinarith [Real.pi_gt_three]
    have hdenpos : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
    have hinv : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hdenpos]
      have h := Real.sqrt_le_sqrt harg
      simpa using h
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)) ?_
    · have hnum : -(x - μ) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
      have hdenExp : 0 < 2 * v := by positivity
      exact div_nonpos_of_nonpos_of_nonneg hnum hdenExp.le
    simpa using hinv
  have hInt : (∫ x in Set.Icc a b, gaussianPDFReal μ v x) ≤ b - a := by
    refine le_of_le_of_eq (setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn (integrableOn_const (by simp)) isClosed_Icc.measurableSet fun x _ => hpdf x) ?_
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab]
    simp
  rw [gaussianReal_apply_eq_integral μ (by
    intro hz
    rw [hz] at hv
    norm_num at hv) (Set.Icc a b)]
  gcongr

/-- The finite Gaussian rectangle probability is Lipschitz in its deterministic shift, with a
modulus independent of all correlations, as soon as every marginal variance is at least one. -/
theorem finite_gaussian_rectangle_probability_shift_lipschitz
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (b : ι → ℝ) (hv : ∀ i, 1 ≤ gaussianVariance P (fun ω => Z ω i))
    (c d : ι → ℝ) :
    |(∫ ω, gaussianRectangleIndicator Z b c ω ∂P) -
      (∫ ω, gaussianRectangleIndicator Z b d ω ∂P)| ≤
        (Fintype.card ι : ℝ) * ‖c - d‖ := by
  classical
  have hPfinite : IsFiniteMeasure P := by
    refine ⟨?_⟩
    exact hZ.1.measure_univ ▸ ENNReal.one_lt_top
  have hone : Integrable (fun _ => (1 : ℝ)) P := by
    fun_prop
  have hrectAEM (e : ι → ℝ) :
      AEStronglyMeasurable (gaussianRectangleIndicator Z b e) P :=
    by
    let S : Set (ι → ℝ) := {z | ∀ i, z i + e i ≤ b i}
    have hEq : gaussianRectangleIndicator Z b e =
        (fun z : ι → ℝ => if z ∈ S then (1 : ℝ) else 0) ∘ Z := by
      funext ω
      rfl
    refine hEq ▸ (Measurable.ite ?_ measurable_const measurable_const).comp_aemeasurable (by
      apply AEMeasurable.of_eval
      intro i
      exact hZ.2.1 i) |>.aestronglyMeasurable
    rw [← show (⋂ i, {z : ι → ℝ | z i + e i ≤ b i}) = S by
      ext z
      simp [S]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  have hrectInt (e : ι → ℝ) :=
    hone.mono' (hrectAEM e) (by
      apply ae_of_all
      intro ω
      dsimp [gaussianRectangleIndicator]
      split_ifs <;> norm_num)
  have hbandAEM (i : ι) :=
    gaussianRectangleShiftBandIndicator_aestronglyMeasurable P Z hZ b c d i
  have hbandBound (i : ι) :
      ∀ᵐ ω ∂P, ‖gaussianRectangleShiftBandIndicator Z b c d i ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    by_cases hi : Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))
    · change ‖Set.indicator {ω' | Z ω' i ∈ Set.Icc
        (min (b i - c i) (b i - d i)) (max (b i - c i) (b i - d i))}
        (fun _ => 1) ω‖ ≤ 1
      have hi' : ω ∈ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i))} := hi
      rw [Set.indicator_of_mem hi']
      norm_num
    · change ‖Set.indicator {ω' | Z ω' i ∈ Set.Icc
        (min (b i - c i) (b i - d i)) (max (b i - c i) (b i - d i))}
        (fun _ => 1) ω‖ ≤ 1
      have hi' : ω ∉ {ω' | Z ω' i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i))} := hi
      rw [Set.indicator_of_notMem hi']
      norm_num
  have hbandInt (i : ι) :
      Integrable (gaussianRectangleShiftBandIndicator Z b c d i) P :=
    hone.mono' (hbandAEM i) (hbandBound i)
  have hbandNull (i : ι) : NullMeasurableSet
      {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
        (max (b i - c i) (b i - d i))} P :=
    (hZ.2.1 i).nullMeasurableSet_preimage isClosed_Icc.measurableSet
  calc
    |(∫ ω, gaussianRectangleIndicator Z b c ω ∂P) -
        (∫ ω, gaussianRectangleIndicator Z b d ω ∂P)| =
          ‖∫ ω, gaussianRectangleIndicator Z b c ω -
            gaussianRectangleIndicator Z b d ω ∂P‖ := by
              rw [integral_sub (hrectInt c) (hrectInt d), Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖gaussianRectangleIndicator Z b c ω -
          gaussianRectangleIndicator Z b d ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ∑ i, gaussianRectangleShiftBandIndicator Z b c d i ω ∂P :=
      integral_mono ((hrectInt c).sub (hrectInt d)).norm (integrable_finsetSum Finset.univ (fun i _ => hbandInt i))
        (fun ω => by simpa [Real.norm_eq_abs] using
          gaussianRectangleShiftBandIndicator_pointwise Z b c d ω)
    _ = ∑ i, P.real {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
          (max (b i - c i) (b i - d i))} := by
            rw [integral_finsetSum]
            · apply Finset.sum_congr rfl
              intro i _
              let S := {ω | Z ω i ∈ Set.Icc (min (b i - c i) (b i - d i))
                (max (b i - c i) (b i - d i))}
              refine Eq.trans (integral_indicator₀ (hbandNull i)) ?_
              simp
            · intro i _
              fun_prop
    _ ≤ ∑ i, |c i - d i| := Finset.sum_le_sum fun i _ => (by
      let lo := min (b i - c i) (b i - d i)
      let hi := max (b i - c i) (b i - d i)
      /- A coordinate of a centered jointly Gaussian vector with variance at least one has a
covariance-independent interval probability bound. -/
      have hprob' : P {ω | Z ω i ∈ Set.Icc lo hi} ≤ ENNReal.ofReal (hi - lo) := by
        obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z hZ i
        have hprob : P {ω | Z ω i ∈ Set.Icc lo hi} =
            gaussianReal 0 v (Set.Icc lo hi) := by
          rw [← hmap]
          symm
          exact Measure.map_apply_of_aemeasurable (hZ.2.1 i) isClosed_Icc.measurableSet
        exact hprob ▸ gaussianReal_interval_le_length_of_variance_ge_one 0 v (by simpa [hvar] using (hv i)) lo hi min_le_max
      rw [show hi - lo = |c i - d i| by
        rw [max_sub_min_eq_abs]
        congr 1
        ring] at hprob'
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob'
      rw [ENNReal.toReal_ofReal (abs_nonneg (c i - d i))] at hreal
      exact hreal)
  calc
    (∑ i, |c i - d i|) ≤ ∑ i, ‖c - d‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_le_pi_norm (c - d) i
    _ = (Fintype.card ι : ℝ) * ‖c - d‖ := by simp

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
  intro η hη
  let η' := η / ((Fintype.card ι : ℝ) + 1)
  have hη' : 0 < η' := by
    positivity
  obtain ⟨δ, hδ, hcoord⟩ := hshift η' hη'
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
  have hnorm : ‖c ε ε' γ a - d γ a‖ ≤ η' := by
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hη')]
    intro i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (hcoord ε ε' hε hεcut hε' hε'cut γ hγ a ha i).le
  have hprob := finite_gaussian_rectangle_probability_shift_lipschitz
    P (Z a) (hZ a ha) b (hv a ha) (c ε ε' γ a) (d γ a)
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hcardη : (Fintype.card ι : ℝ) * η' < η := by
    dsimp [η']
    field_simp
    nlinarith
  nlinarith

/-! A pair of Wick weights is one finite-dimensional Gaussian tilt, with its cross covariance
factored out. -/

/-- Under a finite-dimensional centered Gaussian law, the product of two Wick weights times any
nonnegative measurable observable is the two-root Cameron--Martin shift, with the cross-covariance
factor separated from the normalized joint tilt. No nonsingularity assumption is used. -/
theorem finite_gaussian_wick_pair_tilt
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z)
    (p q : ι) (γ : ℝ)
    (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω,
      ENNReal.ofReal (Real.exp (γ * Z ω p - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Z ω p))) *
      ENNReal.ofReal (Real.exp (γ * Z ω q - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Z ω q))) * F (Z ω) ∂P) =
    ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
      (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
        DOZZ.gaussianCovariance P (fun ω => Z ω q) (fun ω => Z ω p)))) *
      (∫⁻ ω, F (fun i => Z ω i + γ *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω p) + γ *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω q)) ∂P) := by
  classical
  let a : ι → ℝ := fun i => (if i = p then γ else 0) + (if i = q then γ else 0)
  have hsum (g : ι → ℝ) : (∑ i, a i * g i) = γ * g p + γ * g q := by
    simp [a, add_mul, Finset.sum_add_distrib]
  have hlinear (ω : Ω) := hsum (fun i => Z ω i)
  have hrow (i : ι) :
      (∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) =
        γ * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω p) +
          γ * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω q) := by
    trans (∑ j, (if j = p then γ else 0) *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j)) +
      ∑ j, (if j = q then γ else 0) *
        DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j)
    · rw [← Finset.sum_add_distrib]
      grind
    simp
  have hweight (ω : Ω) :
      Real.exp (γ * Z ω p - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P (fun ω => Z ω p)) *
        Real.exp (γ * Z ω q - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P (fun ω => Z ω q)) =
      Real.exp (γ ^ 2 / 2 *
          (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
            DOZZ.gaussianCovariance P (fun ω => Z ω q) (fun ω => Z ω p))) *
        Real.exp ((∑ i, a i * Z ω i) -
          (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, hlinear]
    conv_rhs => rhs; rhs; rhs; lhs; equals γ ^ 2 * DOZZ.gaussianVariance P (fun ω => Z ω p) +
      γ ^ 2 * DOZZ.gaussianVariance P (fun ω => Z ω q) +
      γ ^ 2 * DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
      γ ^ 2 * DOZZ.gaussianCovariance P (fun ω => Z ω q) (fun ω => Z ω p) =>
      trans ∑ i, ((a i * (γ * DOZZ.gaussianCovariance P
          (fun ω => Z ω i) (fun ω => Z ω p))) +
        (a i * (γ * DOZZ.gaussianCovariance P
          (fun ω => Z ω i) (fun ω => Z ω q))))
      · trans ∑ i, a i * (γ * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω p) +
          γ * DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω q))
        · apply Finset.sum_congr rfl
          intro i hi
          calc
            _ = ∑ j, a i * (DOZZ.gaussianCovariance P
                  (fun ω => Z ω i) (fun ω => Z ω j) * a j) := by
                  ring
            _ = a i * ∑ j, DOZZ.gaussianCovariance P
                  (fun ω => Z ω i) (fun ω => Z ω j) * a j := by
                  rw [Finset.mul_sum]
            _ = _ := by rw [hrow]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      simp [Finset.sum_add_distrib, DOZZ.gaussianVariance]
      rw [hsum (fun i => γ * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω p)), hsum (fun i => γ * DOZZ.gaussianCovariance P
            (fun ω => Z ω i) (fun ω => Z ω q))]
      ring
    congr 1
    ring
  let c := ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
    (DOZZ.gaussianCovariance P (fun ω => Z ω p) (fun ω => Z ω q) +
      DOZZ.gaussianCovariance P (fun ω => Z ω q) (fun ω => Z ω p))))
  trans ∫⁻ ω, c * (ENNReal.ofReal (Real.exp ((∑ i, a i * Z ω i) -
    (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
      (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2)) *
    F (Z ω)) ∂P
  · trans ∫⁻ ω, c * ENNReal.ofReal (Real.exp ((∑ i, a i * Z ω i) -
      (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P
        (fun ω => Z ω i) (fun ω => Z ω j) * a j) / 2)) *
      F (Z ω) ∂P
    · apply lintegral_congr_ae
      filter_upwards [] with ω
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), hweight,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    ac_rfl
  rw [lintegral_const_mul' c _ (by simp [c]), DOZZ.Proofs.finite_gaussian_tilt P Z hZ a F hF]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [] with ω
  congr 1
  funext i
  rw [hrow i]
  ring

/-! Modify a random measure on a null set so it is finite at every outcome. -/

/-- An almost surely finite measurable random measure has a measurable representative that is
finite for every outcome and agrees with the original random measure almost surely. -/
theorem exists_everywhere_finite_measure_version
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (hM : Measurable M)
    (hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (M ω)) :
    ∃ N : Ω → Measure ℂ,
      Measurable N ∧ (∀ ω, IsFiniteMeasure (N ω)) ∧ ∀ᵐ ω ∂P, N ω = M ω := by
  classical
  let good := {ω | M ω Set.univ < ∞}
  have hEval :=
    (Measure.measurable_coe MeasurableSet.univ).comp hM
  let N : Ω → Measure ℂ := fun ω => if ω ∈ good then M ω else 0
  refine ⟨N, Measurable.ite ?_ hM measurable_const, ?_, ?_⟩
  · dsimp [good]
    measurability
  · intro ω
    by_cases hω : ω ∈ good
    · have hmass : M ω Set.univ < ∞ := hω
      exact ⟨by simpa [N, hω] using hmass⟩
    · simpa [N, hω] using ⟨by simp⟩
  · filter_upwards [hfinite] with ω hω
    simp [N, good, hω.measure_univ_lt_top]

/-- Compact-test convergence in measure is unchanged when the limiting random measure is modified
on a null set. -/
theorem tendstoInMeasure_integral_after_ae_measure_change
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    (F : ι → Ω → ℝ) (M N : Ω → Measure ℂ) (f : BoundedContinuousFunction ℂ ℝ)
    (hMN : ∀ᵐ ω ∂P, N ω = M ω)
    (hT : TendstoInMeasure P F l (fun ω => ∫ x, f x ∂M ω)) :
    TendstoInMeasure P F l (fun ω => ∫ x, f x ∂N ω) := by
  apply hT.congr_right
  filter_upwards [hMN] with ω hω
  rw [hω]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped Topology

/-!
# Positivity of the circle energy gap

The logarithmic energy gap is a squared distance in the completed covariance space.  We first
prove positivity for continuous densities by smooth approximation, then pass through the
annular approximations of a circle.
-/

/-- The extended pinned energy is symmetric on compactly supported continuous densities. -/
theorem densityEnergy_comm {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    densityEnergy f g = densityEnergy g f := by
  have hi := integrable_densityEnergy hf hg hsf hsg
  unfold densityEnergy
  rw [Measure.volume_eq_prod, integral_prod _ hi, integral_integral_swap hi]
  refine Eq.trans ?_ (integral_prod _ (integrable_densityEnergy hg hf hsg hsf)).symm
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [gffKernel_comm]
  ring

/-- Subtraction in the first density slot is compatible with pinned energy. -/
theorem densityEnergy_sub_left {f g h : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hsh : HasCompactSupport h) :
    densityEnergy (fun z => f z - g z) h = densityEnergy f h - densityEnergy g h := by
  unfold densityEnergy
  refine Eq.trans ?_ (integral_sub (integrable_densityEnergy hf hh hsf hsh) (integrable_densityEnergy hg hh hsg hsh))
  congr 1
  funext p
  ring

/-- Subtraction in the second density slot is compatible with pinned energy. -/
theorem densityEnergy_sub_right {f g h : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hsh : HasCompactSupport h) :
    densityEnergy f (fun z => g z - h z) = densityEnergy f g - densityEnergy f h := by
  unfold densityEnergy
  refine Eq.trans ?_ (integral_sub (integrable_densityEnergy hf hg hsf hsg) (integrable_densityEnergy hf hh hsf hsh))
  ring

/-- The energy of a difference expands by polarization. -/
theorem densityEnergy_sub_self_eq {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    densityEnergy (fun z => f z - g z) (fun z => f z - g z) =
      densityEnergy f f - 2 * densityEnergy f g + densityEnergy g g := by
  refine Eq.trans (densityEnergy_sub_left hf hg (hf.sub hg) hsf hsg (hsf.sub hsg)) ?_
  rw [densityEnergy_sub_right hf hf hg hsf hsf hsg,
    densityEnergy_sub_right hg hf hg hsg hsf hsg, densityEnergy_comm hf hg hsf hsg]
  ring

/-- The pinned energy of a continuous compactly supported density is nonnegative. -/
theorem densityEnergy_self_nonneg {f : ℂ → ℝ} (hf : Continuous f)
    (hsf : HasCompactSupport f) : 0 ≤ densityEnergy f f := by
  obtain ⟨R, hR, hRsup⟩ := hsf.isBounded.exists_pos_norm_le
  have hts : tsupport f ⊆ closedBall 0 R := by
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    have hz' : z ∈ tsupport f := subset_tsupport f hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRsup z hz'
  let ε : ℕ → ℝ := fun n => 1 / (n + 2)
  have hε n : 0 < ε n := by positivity
  choose g hgs hge using fun n => exists_testFn_uniform_approx hf hR hts (hε n)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp [ε, Nat.cast_add]
  obtain ⟨M, hM⟩ := hsf.exists_bound_of_continuous hf
  have hM0 := (norm_nonneg (f 0)).trans (hM 0)
  have hbound n z : |g n z| ≤ M + 1 := by
    have htri := abs_add_le (g n z - f z) (f z)
    have hdiff : |g n z - f z| < ε n := by grind
    have hε1 : ε n ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hfM : |f z| ≤ M := hM z
    have habs : |g n z| ≤ |g n z - f z| + |f z| := by
      simpa using htri
    linarith
  have hpoint z : Tendsto (g · z) atTop (𝓝 (f z)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hεlim)
      (by simpa using tendsto_const_nhds.add hεlim)
    · intro n
      grind
    · intro n
      grind
  have hnon n : 0 ≤ densityEnergy (g n) (g n) := by
    rw [densityEnergy_testFn]
    exact DOZZ.gffCov_self_nonneg _
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_densityEnergy_of_common_support _ f
    (by linarith) (by linarith)
    (fun n => (g n).continuous.measurable)
    (fun n => (subset_tsupport _).trans (hgs n)) hbound hpoint)
  exact hnon

/-- Every circle energy gap `DOZZ.circleEnergyGap` is nonnegative. -/
theorem circleEnergyGap_nonneg (x : ℂ) (r : ℝ) (f : TestFn) :
    0 ≤ circleEnergyGap x r f := by
  let a := circleAnnularDensity x r
  let kσ : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure x r
  have hkσ := continuous_circleKernelPotential x r
  have hcrossσ : Tendsto (fun n => ∫ z, a n z * kσ z) atTop
      (𝓝 (circleSelfEnergy x r)) := by
    have h := tendsto_integral_circleAnnular_mul x r kσ hkσ
    have htarget : (∫ z, kσ z ∂circleMeasure x r) = circleSelfEnergy x r := rfl
    simpa only [a, kσ, htarget] using h
  have hcrossF' : Tendsto
      (fun n => ∫ z, a n z * (∫ w, gffKernel z w * f w)) atTop
      (𝓝 (circleCross x r f)) := by
    simpa only [a, (circleCross_eq_integral_testKernel x r f).symm] using tendsto_integral_circleAnnular_mul x r
      _ (continuous_testKernelPotential f)
  have hcrossF : Tendsto (fun n => densityEnergy f (a n)) atTop
      (𝓝 (circleCross x r f)) := by
    have hbase : Tendsto (fun n => densityEnergy (a n) f) atTop
        (𝓝 (circleCross x r f)) := by
      apply hcrossF'.congr'
      filter_upwards with n
      rw [densityEnergy, Measure.volume_eq_prod]
      trans ∫ z, ∫ w, a n z * gffKernel z w * f w
      · congr 1
        funext z
        rw [← integral_const_mul]
        ring
      exact (integral_prod _ (integrable_densityEnergy
        (continuous_circleAnnularDensity x r n) f.continuous
        (hasCompactSupport_circleAnnularDensity x r n) f.hasCompactSupport)).symm
    apply hbase.congr'
    filter_upwards with n
    exact densityEnergy_comm (continuous_circleAnnularDensity x r n) f.continuous
      (hasCompactSupport_circleAnnularDensity x r n) f.hasCompactSupport
  have hsubnon n :=
    densityEnergy_self_nonneg (f.continuous.sub (continuous_circleAnnularDensity x r n))
      (f.hasCompactSupport.sub (hasCompactSupport_circleAnnularDensity x r n))
  have hlim : Tendsto
      (fun n => densityEnergy (fun z => f z - a n z) (fun z => f z - a n z)) atTop
      (𝓝 (circleEnergyGap x r f)) := by
    have hgap : densityEnergy f f - 2 * circleCross x r f + circleSelfEnergy x r =
        circleEnergyGap x r f := by
      rw [densityEnergy_testFn]
      rfl
    have he n : densityEnergy (fun z => f z - a n z) (fun z => f z - a n z) =
        densityEnergy f f - 2 * densityEnergy f (a n) + densityEnergy (a n) (a n) := by
      rw [densityEnergy_sub_self_eq f.continuous (continuous_circleAnnularDensity x r n)
        f.hasCompactSupport (hasCompactSupport_circleAnnularDensity x r n)]
    refine hgap.symm ▸ ((tendsto_const_nhds.sub (hcrossF.const_mul 2)).add ?_).congr' (Filter.Eventually.of_forall fun n => (he n).symm)
    have h := ((tendsto_densityCircleGap_circleAnnular x r).add (hcrossσ.const_mul 2)).sub_const (circleSelfEnergy x r)
    have he n : densityCircleGap x r (a n) + 2 *
        (∫ z, a n z * kσ z) - circleSelfEnergy x r = densityEnergy (a n) (a n) := by
      simp only [densityCircleGap, a, kσ]
      ring
    convert h.congr' (Filter.Eventually.of_forall he) using 1; ring_nf
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  exact hsubnon

/-- Scaling both covariance arguments scales their covariance by the square. -/
theorem gffCov_smul_self (a : ℝ) (f g : TestFn) :
    gffCov (a • f) (a • g) = a ^ 2 * gffCov f g := by
  rw [← inner_equatorKernelLimitMap_eq_gffCov, ← inner_equatorKernelLimitMap_eq_gffCov]
  simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  ring_nf

/-- The covariance form expands on sums. -/
theorem gffCov_sub_self (f g : TestFn) :
    gffCov (f - g) (f - g) = gffCov f f - 2 * gffCov f g + gffCov g g := by
  rw [show f - g = f + (-g) by
    rfl, gffCov_add_self]
  rw [show gffCov f (-g) = -gffCov f g by
    rw [← inner_equatorKernelLimitMap_eq_gffCov, ← inner_equatorKernelLimitMap_eq_gffCov,
      map_neg, inner_neg_right]]
  conv_lhs => rhs; equals gffCov g g => simp [← inner_equatorKernelLimitMap_eq_gffCov, map_neg]
  ring

/-- The cross energy is linear in a test. -/
theorem circleCross_add (x : ℂ) (r : ℝ) (f g : TestFn) :
    circleCross x r (f + g) = circleCross x r f + circleCross x r g := by
  let k : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure x r
  have hk := continuous_circleKernelPotential x r
  have hfi : Integrable (fun z => f z * k z) :=
    (f.continuous.mul hk).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hgi : Integrable (fun z => g z * k z) :=
    (g.continuous.mul hk).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
  unfold circleCross
  conv_lhs => arg 2; equals (fun z => f z * (∫ w, gffKernel z w ∂circleMeasure x r) +
    g z * (∫ w, gffKernel z w ∂circleMeasure x r)) =>
    funext z
    simp
    ring
  rw [integral_add hfi hgi]

/-- The cross energy is homogeneous in a test. -/
theorem circleCross_smul (x : ℂ) (r a : ℝ) (f : TestFn) :
    circleCross x r (a • f) = a * circleCross x r f := by
  let k : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure x r
  unfold circleCross
  conv_lhs => rhs; equals fun z => a * (f z * k z) =>
    funext z
    simp
    ring
  rw [integral_const_mul]

/-- The midpoint gap identity isolates the covariance energy of the difference. -/
theorem circleEnergyGap_midpoint (x : ℂ) (r : ℝ) (f g : TestFn) :
    circleEnergyGap x r ((1 / 2 : ℝ) • (f + g)) =
      (circleEnergyGap x r f + circleEnergyGap x r g) / 2 -
        gffCov (f - g) (f - g) / 4 := by
  rw [circleEnergyGap, circleEnergyGap, circleEnergyGap, gffCov_smul_self, circleCross_smul,
    circleCross_add, gffCov_add_self, gffCov_sub_self]
  ring_nf

/-- The covariance energy of a difference is controlled by the two circle gaps. -/
theorem gffCov_sub_le_circleEnergyGaps (x : ℂ) (r : ℝ) (f g : TestFn) :
    gffCov (f - g) (f - g) ≤
      2 * (circleEnergyGap x r f + circleEnergyGap x r g) := by
  have h := circleEnergyGap_nonneg x r ((1 / 2 : ℝ) • (f + g))
  rw [circleEnergyGap_midpoint] at h
  nlinarith

/-- The L² covariance energy of two test evaluations is their covariance energy `DOZZ.gffCov`. -/
theorem equatorGFF_testL2_sub_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f g : TestFn) :
    ‖(equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f) -
      (equatorGFF_test_memLp X hX g).toLp (fun ω => X ω g)‖ ^ 2 =
        gffCov (f - g) (f - g) := by
  let Uf := (equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f)
  let Ug := (equatorGFF_test_memLp X hX g).toLp (fun ω => X ω g)
  have hsubAE := Lp.coeFn_sub Uf Ug
  have hdiff : (fun ω => Uf ω - Ug ω) =ᵐ[P] (X · (f - g)) := by
    filter_upwards [(equatorGFF_test_memLp X hX f).coeFn_toLp,
      (equatorGFF_test_memLp X hX g).coeFn_toLp] with ω hf hg
    rw [show Uf ω = X ω f by assumption, hg]
    exact (map_sub _ f g).symm
  have hae :=
    hsubAE.trans hdiff
  have hmean := integral_congr_ae hae ▸ equatorGFF_test_integral X hX _
  have hinner := covariance_L2_eq (Uf - Ug) (Uf - Ug)
  rw [hmean, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hinner
  refine Eq.trans hinner.symm ?_
  refine Eq.trans (covariance_congr_ae
    (U := fun ω => (Uf - Ug) ω) (V := fun ω => (Uf - Ug) ω)
    (U' := fun ω => (Uf - Ug) ω) (V' := fun ω => Uf ω - Ug ω)
    Filter.EventuallyEq.rfl hsubAE) ?_
  refine Eq.trans ?_ (equatorGFF_test_variance X hX _)
  exact (covariance_self (equatorGFF_test_memLp X hX (f - g)).aemeasurable).symm ▸ covariance_congr_ae hae hdiff

/-- Any sequence of smooth tests with vanishing circle gap is Cauchy in the given GFF's L². -/
theorem equatorGFF_testL2_cauchy_of_circleEnergyGap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (x : ℂ) (r : ℝ)
    (f : ℕ → TestFn)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    CauchySeq (fun n => (equatorGFF_test_memLp X hX (f n)).toLp
      (fun ω => X ω (f n))) := by
  let U n := (equatorGFF_test_memLp X hX (f n)).toLp (fun ω => X ω (f n))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := ε ^ 2 / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (hf.eventually (gt_mem_nhds hδ)))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hqm := hN m hm
  have hqn := hN n hn
  have hbound := gffCov_sub_le_circleEnergyGaps x r (f m) (f n)
  have hnonm := circleEnergyGap_nonneg x r (f m)
  have hnon n := circleEnergyGap_nonneg x r (f n)
  have hsquare : ‖U m - U n‖ ^ 2 < ε ^ 2 := by
    dsimp [U, δ] at *
    rw [equatorGFF_testL2_sub_norm_sq X hX (f m) (f n)]
    nlinarith
  have hnormpos : 0 ≤ ‖U m - U n‖ := norm_nonneg _
  have hnormlt : ‖U m - U n‖ < ε := by nlinarith
  simpa [dist_eq_norm] using hnormlt

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory
open scoped Distributions Topology

/-!
# Bilinear estimates from the circle energy gap

Positivity of the gap `DOZZ.circleEnergyGap` gives a Cauchy--Schwarz estimate against any fixed
smooth test. This identifies mixed energies of two circle approximations without assuming a circle
witness.
-/

/-- Expanding the gap after adding a scalar multiple of a test. -/
theorem circleEnergyGap_add_smul (x : ℂ) (r a : ℝ) (f g : TestFn) :
    circleEnergyGap x r (f + a • g) = circleEnergyGap x r f +
      2 * a * (gffCov f g - circleCross x r g) + a ^ 2 * gffCov g g := by
  rw [circleEnergyGap, circleEnergyGap, gffCov_add_self, gffCov_smul_self,
    circleCross_add, circleCross_smul]
  rw [show gffCov f (a • g) = a * gffCov f g by
    rw [← inner_equatorKernelLimitMap_eq_gffCov, ← inner_equatorKernelLimitMap_eq_gffCov,
      map_smul, inner_smul_right]]
  ring

/-- The mixed energy error is controlled after any positive scalar rescaling. -/
theorem circleEnergyGap_mixed_error_bound (x : ℂ) (r a : ℝ) (ha : 0 < a)
    (f g : TestFn) :
    2 * a * |gffCov f g - circleCross x r g| ≤
      circleEnergyGap x r f + a ^ 2 * gffCov g g := by
  have hplus := circleEnergyGap_nonneg x r (f + a • g)
  have hminus := circleEnergyGap_nonneg x r (f + (-a) • g)
  rw [circleEnergyGap_add_smul] at hplus hminus
  have hA : 0 ≤ circleEnergyGap x r f + a ^ 2 * gffCov g g := by
    have hgap := circleEnergyGap_nonneg x r f
    have henergy := DOZZ.gffCov_self_nonneg g
    positivity
  have hlower : -(circleEnergyGap x r f + a ^ 2 * gffCov g g) ≤
      2 * a * (gffCov f g - circleCross x r g) := by nlinarith
  have hupper : 2 * a * (gffCov f g - circleCross x r g) ≤
      circleEnergyGap x r f + a ^ 2 * gffCov g g := by nlinarith
  have habs := abs_le.mpr ⟨hlower, hupper⟩
  grind

/-- Approximation in vanishing circle gap forces mixed test energies to the circle pairing. -/
theorem tendsto_gffCov_test_circleCross_of_gap
    (x : ℂ) (r : ℝ) (y : ℂ) (s : ℝ)
    (f g : ℕ → TestFn)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => circleEnergyGap y s (g n)) atTop (𝓝 0))
    (hcross : Tendsto (fun n => circleCross y s (g n)) atTop
      (𝓝 (circleSelfEnergy y s))) :
    Tendsto (fun n => gffCov (f n) (g n) - circleCross x r (g n)) atTop (𝓝 0) := by
  have henergy : Tendsto (fun n => gffCov (g n) (g n)) atTop (𝓝 (circleSelfEnergy y s)) := by
    have he n : gffCov (g n) (g n) = circleEnergyGap y s (g n) +
        2 * circleCross y s (g n) - circleSelfEnergy y s := by
      rw [circleEnergyGap]
      ring
    have hl := (hg.add (hcross.const_mul 2)).sub_const (circleSelfEnergy y s)
    have hl' := hl.congr' (Filter.Eventually.of_forall fun n => (he n).symm)
    convert hl' using 2
    symm
    ring
  have hself :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds henergy
      (fun n => DOZZ.gffCov_self_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbounded : ∀ᶠ n in atTop, gffCov (g n) (g n) < circleSelfEnergy y s + 1 :=
    henergy.eventually (Iio_mem_nhds (by linarith))
  let A := circleSelfEnergy y s + 1
  have hA : 0 ≤ A := by linarith
  let a := ε / (2 * (A + 1))
  have ha : 0 < a := by positivity
  have hgapSmall : ∀ᶠ n in atTop, circleEnergyGap x r (f n) < ε * a :=
    hf.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hbounded, hgapSmall] with n hnE hnq
  have hbound := circleEnergyGap_mixed_error_bound x r a ha (f n) (g n)
  have hqnon := circleEnergyGap_nonneg x r (f n)
  have hD : |gffCov (f n) (g n) - circleCross x r (g n)| < ε := by
    have hmul := hbound
    have ha2 :=
      mul_le_mul_of_nonneg_left hnE.le (sq_nonneg a)
    have hpos : 0 < 2 * a := by positivity
    have hmain : ε * a + a ^ 2 * A < 2 * a * ε := by
      dsimp [a]
      field_simp
      nlinarith [hε, hA]
    nlinarith [hnq, ha2, hpos, hmain]
  simpa using hD

/-! Continuity of the circle covariance potential for every Gaussian L² limit. -/

/-- For each fixed circle radius, covariance against any Gaussian `L²` limit is a continuous
function of the center. -/
theorem continuous_gaussianCovariance_circle_of_IsGaussianL2Limit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) (r : ℝ) :
    Continuous (fun x => gaussianCovariance P (fun ω => Xc ω x r) L) := by
  let _ : IsProbabilityMeasure P := hX.1
  let W := hL.1.toLp L
  have hmeanL : (∫ ω, L ω ∂P) = 0 := by
    let _ : IsProbabilityMeasure P := hX.1
    obtain ⟨hLmem, f, hLapprox⟩ := hL
    have hcomm : ∀ n,
        eLpNorm (fun ω => X ω (f n) - L ω) 2 P =
          eLpNorm (fun ω => L ω - X ω (f n)) 2 P := by
      intro n
      exact eLpNorm_sub_comm _ _ _ _
    exact integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX (f n)) hLmem
      (fun n => equatorGFF_test_integral X hX _) (by simpa [hcomm] using hLapprox)
  have hmeanCircle (x : ℂ) :=
    (circleAverage_isGaussianProcess P X Xc hX hXc).2 x r
  have hpair (x : ℂ) :
      gaussianCovariance P (fun ω => Xc ω x r) L =
        inner ℝ (circleAverageL2 hXc (x, r)) W := by
    conv_lhs => equals covariance (fun ω => Xc ω x r) L P =>
      unfold gaussianCovariance
      simp [covariance_eq_sub (hXc.2.1 x r) hL.1, hmeanCircle, hmeanL]
    rw [← covariance_congr_ae (circleAverageL2_ae_eq hXc (x, r))
      (MemLp.coeFn_toLp hL.1),
      covariance_L2_eq]
    simp [circleAverageL2_integral_eq_zero P X Xc hX hXc _, hmeanL.symm ▸ integral_congr_ae (MemLp.coeFn_toLp _), W]
  simpa [hpair] using ((continuous_circleAverageL2 P X Xc hX hXc).comp (continuous_id.prodMk continuous_const)).inner continuous_const

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Uniform bounded-continuous approximants for exponential circle-covariance weights. -/

private def gmcExpBCF
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ) (K : ℝ)
    (hf : ∀ x, |f x| ≤ K) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mk
    ⟨fun x => Real.exp (γ * f x),
      Real.continuous_exp.comp (continuous_const.mul f.continuous)⟩
    ⟨2 * Real.exp (|γ| * K), by
      intro x y
      rw [Real.dist_eq]
      have harg (z : ℂ) : γ * f z ≤ |γ| * K := by
        calc
          γ * f z ≤ |γ * f z| := le_abs_self _
          _ = |γ| * |f z| := abs_mul _ _
          _ ≤ |γ| * K := mul_le_mul_of_nonneg_left (hf z) (abs_nonneg γ)
      have hexp (z : ℂ) : Real.exp (γ * f z) ≤ Real.exp (|γ| * K) :=
        Real.exp_le_exp.mpr (harg z)
      calc
        |Real.exp (γ * f x) - Real.exp (γ * f y)| ≤
            |Real.exp (γ * f x)| + |Real.exp (γ * f y)| := abs_sub _ _
        _ ≤ Real.exp (|γ| * K) + Real.exp (|γ| * K) := by
              exact add_le_add
                (by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp x)
                (by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp y)
        _ = 2 * Real.exp (|γ| * K) := by ring⟩

/-- The covariance weights `exp (γ c_r)` admit a BCF family which agrees with them eventually
and converges uniformly to `exp (γ c)`. The initial radii are filled by the limit weight so the
family is bounded-continuous at every parameter. -/
theorem equatorGFF_circleCovariance_exp_weight_family
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L)
    (γ : ℝ) (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun (r : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop) :
    ∃ u : ℝ → BoundedContinuousFunction ℂ ℝ, ∃ w : BoundedContinuousFunction ℂ ℝ,
      (∀ r x, 0 ≤ u r x) ∧ (∀ x, 0 ≤ w x) ∧
      TendstoUniformly (fun r x => u r x) w atTop ∧
      (∀ᶠ r : ℝ in atTop, ∀ x : ℂ,
        u r x = Real.exp (γ * gaussianCovariance P (fun ω => Xc ω x r) L)) := by
  let cov : ℝ → ℂ → ℝ := fun r x => gaussianCovariance P (fun ω => Xc ω x r) L
  let covCont (r : ℝ) : C(ℂ, ℝ) :=
    ⟨cov r, continuous_gaussianCovariance_circle_of_IsGaussianL2Limit
      P X hX Xc hXc L hL r⟩
  have hnear : ∀ᶠ r : ℝ in atTop, ∀ x : ℂ, dist (c x) (cov r x) < 1 := by
    exact (Metric.tendstoUniformly_iff.mp hc) 1 zero_lt_one
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hnear
  let K := ‖c‖ + 1
  have hcBound (x : ℂ) : |c x| ≤ K := by
    trans ‖c‖
    · exact le_of_eq_of_le (Real.norm_eq_abs _).symm (c.norm_coe_le_norm x)
    linarith
  have hcovBound (r : ℝ) (hr : R ≤ r) (x : ℂ) : |cov r x| ≤ K := by
    have hclose := hR r hr x
    refine le_of_le_of_eq (b := 1 + ‖c‖) ?_ ?_
    · refine le_trans ?_ (add_le_add (le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using hclose)) (by
        calc
          |c x| = ‖c x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖c‖ := c.norm_coe_le_norm x))
      refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    ring
  let covBCF (r : ℝ) :=
    if hr : R ≤ r then
      BoundedContinuousFunction.mk (covCont r)
        ⟨2 * K, by
          intro x y
          refine le_trans (abs_sub _ _) ?_
          refine le_of_le_of_eq (add_le_add (hcovBound r hr x) (hcovBound r hr y)) ?_
          ring⟩
    else c
  have hcovBCF_bound (r : ℝ) (x : ℂ) : |covBCF r x| ≤ K := by
    dsimp only [covBCF]
    by_cases hr : R ≤ r
    · exact dite_eq_left hr ▸ hcovBound r hr x
    · exact dite_eq_right hr ▸ hcBound x
  have hcovBCF_eq (r : ℝ) (hr : R ≤ r) (x : ℂ) : covBCF r x = cov r x := by
    unfold covBCF
    rw [dite_eq_left hr]
    rfl
  let w := gmcExpBCF γ c K hcBound
  let u : ℝ → BoundedContinuousFunction ℂ ℝ := fun r => gmcExpBCF γ _ K
    (hcovBCF_bound r)
  have hu (r : ℝ) (x : ℂ) : 0 ≤ u r x := Real.exp_nonneg _
  have hw (x : ℂ) : 0 ≤ w x := Real.exp_nonneg _
  have heventR :=
    Filter.eventually_atTop.2 ⟨R, fun r hr => hr⟩
  have huEq (r : ℝ) (hr : R ≤ r) (x : ℂ) : u r x = Real.exp (γ * cov r x) := by
    change Real.exp _ = _
    rw [hcovBCF_eq r hr x]
  have hwEq (x : ℂ) : w x = Real.exp (γ * c x) := by
    rfl
  have hgcont : Continuous (fun t => Real.exp (γ * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have huniform : TendstoUniformly (fun r x => u r x) w atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := (Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hgcont.continuousOn)) ε hε
    have hclose :=
      (Metric.tendstoUniformly_iff.mp hc) δ hδ
    filter_upwards [hclose, heventR] with r hclose hr x
    rw [hwEq, huEq r hr x]
    apply hcontrol _ ?_ (cov r x) ?_ (hclose x)
    · exact abs_le.mp (hcBound x)
    · exact abs_le.mp (hcovBound r hr x)
  refine ⟨u, w, hu, hw, huniform, ?_⟩
  filter_upwards [heventR] with r hr x
  exact huEq r hr x

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal

/-! Summable expected successive increments give an almost-sure cutoff limit. -/

/-- If the expected absolute successive increments of a real-valued random sequence are
summable, then the sequence converges almost surely. -/
theorem ae_tendsto_of_summable_lintegral_abs_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℕ → Ω → ℝ)
    (hF : ∀ n, Measurable (F n))
    (hsum : (∑' n, ∫⁻ ω, ENNReal.ofReal |F n.succ ω - F n ω| ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (F · ω) atTop (𝓝 L) := by
  let Q : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal |F n.succ ω - F n ω|
  have hQ (n : ℕ) : Measurable (Q n) := by
    fun_prop
  filter_upwards [(ae_lt_top' (AEMeasurable.tsum fun n => (hQ n).aemeasurable) (by
    rw [lintegral_tsum (fun n => (hQ n).aemeasurable)]
    simpa only [Q] using hsum))] with ω hω
  have hCauchy : CauchySeq (F · ω) := by
    apply cauchySeq_of_edist_le_of_tsum_ne_top (Q · ω)
    · intro n
      dsimp [Q]
      rw [edist_dist, Real.dist_eq]
      exact le_of_eq (by rw [abs_sub_comm])
    · exact hω.ne
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨L, hL⟩

/-- A summable expected-increment bound over countably many observables gives one common
full-measure set on which every observable's cutoff sequence converges. -/
theorem ae_forall_tendsto_of_summable_lintegral_abs_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → ℕ → Ω → ℝ) (hF : ∀ i n, Measurable (F i n))
    (hsum : ∀ i, (∑' n, ∫⁻ ω,
      ENNReal.ofReal |F i n.succ ω - F i n ω| ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ i, ∃ L : ℝ, Tendsto (F i · ω) atTop (𝓝 L) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_tendsto_of_summable_lintegral_abs_increments P _
    (hF i)
  exact hsum i

/-! Fatou's lemma transfers uniform nonnegative expectation bounds through convergence in measure. -/

/-- If real random variables converge in measure and their positive-part expectations are uniformly
bounded, the limiting positive-part expectation has the same bound. -/
theorem lintegral_ofReal_limit_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (G : Ω → ℝ) (C : ℝ≥0∞)
    (hFmeas : ∀ r, Measurable (F r))
    (hT : TendstoInMeasure P F atTop G)
    (hbound : ∀ r, ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ C := by
  obtain ⟨ns, hns, hae⟩ := hT.exists_seq_tendsto_ae'
  let Q : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (F (ns n) ω)
  have hQlim : ∀ᵐ ω ∂P, Tendsto (Q · ω) atTop (𝓝 (ENNReal.ofReal (G ω))) := by
    filter_upwards [hae] with ω hω
    exact ENNReal.tendsto_ofReal hω
  have hliminf : (fun ω => liminf (Q · ω) atTop) =ᵐ[P]
      fun ω => ENNReal.ofReal (G ω) := by
    filter_upwards [hQlim] with ω hω
    exact hω.liminf_eq
  exact lintegral_congr_ae hliminf.symm ▸ le_trans (lintegral_liminf_le (fun n =>
    ENNReal.measurable_ofReal.comp (hFmeas _))) (liminf_le_of_frequently_le' <| Frequently.of_forall fun n => by
    bound)

end DOZZ.Proofs
