module

public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} (P : Measure Ω) (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (γ : ℝ) {x : ℝ}

/-- The double exponential `exp (-exp (x / 2))` has Gaussian decay, since `exp y ≥ y ^ 2 / 2`. -/
theorem laplaceBase_exp_neg_exp_half_le (hx : 0 ≤ x) :
    Real.exp (-Real.exp (x / 2)) ≤ Real.exp (-(x ^ 2 / 8)) := by
  refine Real.exp_le_exp.mpr ?_
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
  linarith

/-- A nonnegative variable `m` has Laplace transform at level `exp x` at most the probability that
`m ≤ exp (-(x / 2))` plus the double exponential `exp (-exp (x / 2))`. -/
theorem laplaceBase_integral_le_measureReal_add [IsProbabilityMeasure P] {m : Ω → ℝ} (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω) :
    ∫ ω, Real.exp (- Real.exp x  * m ω) ∂P ≤
      P.real {ω | m ω ≤ Real.exp (-(x / 2))} + Real.exp (-Real.exp (x / 2)) := by
  have hset : MeasurableSet {ω | _ ≤ Real.exp (-(x / 2))} :=
    measurableSet_le hm measurable_const
  have hind : Integrable ({ω | _}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const _).indicator hset
  have hpoint ω : Real.exp (- Real.exp x  * m ω) ≤
      {ω | m ω ≤ Real.exp (-(x / 2))}.indicator (1 : Ω → ℝ) ω + Real.exp (-Real.exp (x / 2)) := by
    have hpos : 0 < Real.exp (-Real.exp (x / 2)) := Real.exp_pos _
    by_cases hω : m ω ≤ Real.exp (-(x / 2))
    · rw [Set.indicator_of_mem (show ω ∈ _ from hω), Pi.one_apply]
      have h1 := cutoffLaplace_integrand_le_one (Real.exp_pos x).le (hm0 ω)
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ _ from hω), zero_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul  :=
        mul_lt_mul_of_pos_left (not_le.mp hω) (Real.exp_pos x)
      rw [← Real.exp_add, show x + -(x / 2) = x / 2 by ring] at hmul
      linarith
  exact (integral_mono (by
      refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact cutoffLaplace_integrand_le_one (by positivity) (hm0 ω)) (by fun_prop) hpoint).trans_eq (by simp [integral_add hind (integrable_const _), integral_indicator_one hset])

/-- For an almost surely finite `Y`, the event that the real part is at most `ε` is almost
surely contained in the event `Y ≤ ofReal ε`. -/
theorem laplaceBase_measure_toReal_le {Y : Ω → ℝ≥0∞} (hY : ∀ᵐ ω ∂P, Y ω ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | (Y ω).toReal ≤ ε} ≤ P {ω | Y ω ≤ ENNReal.ofReal ε} := by
  refine measure_mono_ae ?_
  filter_upwards [hY] with ω hω h
  exact (ENNReal.le_ofReal_iff_toReal_le hω hε).mpr h

include hX hXc

/-- Gaussian-type negative moments of the cutoff mass of `A` bound its Laplace transform at level
`exp x`, once `a < x / 2`, by the Chernoff small-value tail plus the double exponential. -/
theorem laplaceBase_cutoffLaplace_le_of_negMoment (r : ℝ) {A : Set ℂ} (hA : MeasurableSet A) (a : ℝ) {b : ℝ} (hb : 0 < b) (hmom : ∀ q , 0 < q → ∫⁻ ω,  regularizedGMC P Xc γ r ω A  ^ (-q) ∂P ≤
      ENNReal.ofReal (Real.exp (a * q + b * q ^ 2))) (hx : a < x / 2) :
    cutoffLaplace P Xc γ r A x ≤
      Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) + Real.exp (-Real.exp (x / 2)) := by
  have hP  := hX.1
  have hLaplace := laplaceBase_integral_le_measureReal_add (x := x) P (measurable_regularizedGMC_apply_toReal hX hXc hA γ r) fun _ => ENNReal.toReal_nonneg
  have htail : P.real {ω | (regularizedGMC P Xc γ r ω A).toReal ≤ Real.exp (-(x / 2))} ≤
      Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((laplaceBase_measure_toReal_le P (by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
        simp) (by positivity)).trans (measure_le_exp_neg_of_negMoment ((Measure.measurable_coe hA).comp (regularizedGMC_measurable γ r hX hXc)).aemeasurable hb hmom hx))).trans_eq (ENNReal.toReal_ofReal (by positivity))
  unfold cutoffLaplace
  linarith

/-- At cutoffs in a bounded range, the Laplace transform of a reference-ball mass has Gaussian
decay in the logarithmic level, uniformly in the cutoff. -/
theorem cutoffLaplace_le_gaussian_bounded_cutoff (hγ : 0 < γ) (R T : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hT : 0 ≤ T) :
    ∃ A c , 0 < c ∧ ∀ r , 0 ≤ r → r ≤ T → ∀ x , 0 ≤ x →
      cutoffLaplace P Xc γ r (Metric.ball 0 R) x ≤ A * Real.exp (-c * x ^ 2) := by
  have hVpos  :=
    add_pos_of_nonneg_of_pos hT (show 0 < gmcCircleChartRemainder R from add_pos_of_pos_of_nonneg (by positivity)
                                   (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
  obtain ⟨b, hb⟩ : ∃ b , b = γ ^ 2 * (T + gmcCircleChartRemainder R) / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a ,
      a = b - Real.log (gmcReferenceMeasure (Metric.ball (0 : ℂ) R)).toReal := ⟨_, rfl⟩
  have hbpos : 0 < b := by
    bound
  obtain ⟨A, c, hc, hcore⟩ :=  show ∃ A c : ℝ, 0 < c ∧ ∀ L x : ℝ, 0 ≤ x → L ≤ 1 → (a < x / 2 → L ≤ Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) + Real.exp (-Real.exp (x / 2))) → L ≤ A * Real.exp (-c * x ^ 2) by
      set c : ℝ := min (1 / (32 * b)) (1 / 8)
      have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
      have hc1 : c ≤ _ := min_le_left _ _
      have hc2 : c ≤ _ := min_le_right _ _
      refine ⟨Real.exp (a ^ 2 / (4 * b)) + 1 + Real.exp (c * (2 * a) ^ 2), c, hc0,
        fun L x hx hL h => ?_⟩
      set E : ℝ := Real.exp (-c * x ^ 2) with hE
      have hE0 : 0 < E := Real.exp_pos _
      by_cases hax : a < x / 2
      · have h1 := h hax
        have h2 : Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) ≤ Real.exp (a ^ 2 / (4 * b)) * Real.exp (-(x ^ 2 / (32 * b))) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h : a ^ 2 / (4 * b) + -(x ^ 2 / (32 * b)) -  -(x / 2 - a) ^ 2 / (4 * b)  =
                (x - 4 * a) ^ 2 / (32 * b) := by
              ring
            have h2 : 0 ≤ (x - 4 * a) ^ 2 / (32 * b) := by positivity
            linarith
        have h3 := laplaceBase_exp_neg_exp_half_le hx
        have h5 : Real.exp (-(x ^ 2 / 8)) ≤ E := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
        have h6 : Real.exp _ * Real.exp (-(x ^ 2 / (32 * b))) ≤
            Real.exp (a ^ 2 / (4 * b)) * E :=
          mul_le_mul_of_nonneg_left (by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_right hc1 (sq_nonneg x)
            grind) (by positivity)
        have h7 : 0 ≤ Real.exp (c * (2 * a) ^ 2) * E := (mul_pos (Real.exp_pos _) hE0).le
        linarith
      · have hx2 : x ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
        have h1 : 1 ≤ Real.exp (c * (2 * a) ^ 2) * E := by
          rw [hE, ← Real.exp_add]
          simp_all
        have h2 : 0 ≤ Real.exp (a ^ 2 / (4 * b)) * E := (mul_pos (Real.exp_pos _) hE0).le
        linarith 
  refine ⟨A, c, hc, fun r hr0 hrT x hx0 => ?_⟩
  exact hcore _ x hx0 (cutoffLaplace_le_one P X hX Xc γ r _ x) (laplaceBase_cutoffLaplace_le_of_negMoment  P hX hXc γ r Metric.isOpen_ball.measurableSet a hbpos fun q =>
                                                                                        by
     have hA0 := (gmc_reference_ball_intensity_pos hR hR1).ne'
     have hAtop :=  show gmcReferenceMeasure (Metric.ball (0 : ℂ) R) ≠ ⊤ from ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)) 
     intro hq
     refine (regularizedGMC_inverse_moment_le_variance  hX hq hXc r _ Metric.isOpen_ball.measurableSet hA0 hAtop fun y hy => gmcCircle_variance_le_coarse_chart hX hXc hR.le r hr0 y (mem_ball_zero_iff.mp hy).le hrT).trans (le_of_eq ?_)
     have hσ  := ENNReal.toReal_pos hA0 hAtop
     rw [← ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_rpow_of_pos hσ,
       ← ENNReal.ofReal_mul (by positivity), Real.rpow_def_of_pos hσ, ← Real.exp_add]
     grind )

end DOZZ.Proofs
