module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part17
public import NearlyMinimax.Part27
public import NearlyMinimax.Part32
public import NearlyMinimax.Part33
public import NearlyMinimax.Part35

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
set_option synthInstance.maxHeartbeats 200000
def twoScalarPilotVector (a b : ℝ) :=
  (a - b) • pairCoordinateVector 1 - a • pairCoordinateVector 2

theorem twoScalarPilotVector_coordinates (a b) :
    twoScalarPilotVector a b = WithLp.toLp 2 ![0, a - b, -a] := by
  ext i
  fin_cases i <;> simp [twoScalarPilotVector, pairCoordinateVector]

theorem twoScalarPilotVector_norm_sq (a b) :
    ‖twoScalarPilotVector a b‖ ^ 2 = (a - b) ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, twoScalarPilotVector_coordinates]
  simp [Fin.sum_univ_succ]

theorem twoScalarPilotVector_norm_sq_le (a b) :
    ‖twoScalarPilotVector a b‖ ^ 2 ≤ 3 * a ^ 2 + 2 * b ^ 2 := by
  rw [twoScalarPilotVector_norm_sq]
  nlinarith [sq_nonneg (a + b)]

theorem twoScalarPilotVector_inner (a b v) :
    ⟪twoScalarPilotVector a b, v⟫ = (v 1 - v 2) * a - v 1 * b := by
  rw [twoScalarPilotVector_coordinates]
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b : Ω → ℝ}

theorem twoScalarPilotVector_aestronglyMeasurable
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => twoScalarPilotVector (a x) (b x)) μ :=
  ((ha.sub hb).smul_const _).sub (ha.smul_const _)

theorem twoScalarPilotVector_memLp (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun x => twoScalarPilotVector (a x) (b x)) 2 μ := by
  have hs := twoScalarPilotVector_aestronglyMeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hs).2
  apply ((ha.integrable_sq.const_mul 3).add (hb.integrable_sq.const_mul 2)).mono' (hs.norm.pow 2)
  simp [twoScalarPilotVector_norm_sq_le]

theorem twoScalarPilotVector_mean_zero [IsFiniteMeasure μ]
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hma : ∫ x, a x ∂μ = 0) (hmb : ∫ x, b x ∂μ = 0) :
    ∫ x, twoScalarPilotVector (a x) (b x) ∂μ = 0 := by
  have hai := ha.integrable (by norm_num)
  have hbi := hb.integrable (by norm_num)
  unfold twoScalarPilotVector
  rw [integral_sub (by fun_prop) (hai.smul_const _),
    integral_smul_const, integral_smul_const, integral_sub hai hbi, hma, hmb]
  simp

theorem twoScalarPilotVector_second_le (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
     (hEa : ∫ x, a x ^ 2 ∂μ ≤ E) (hEb : ∫ x, b x ^ 2 ∂μ ≤ E) :
    ∫ x, ‖twoScalarPilotVector (a x) (b x)‖ ^ 2 ∂μ ≤ 5 * E := by
  have h := integral_mono (twoScalarPilotVector_memLp ha hb).norm.integrable_sq
    ((ha.integrable_sq.const_mul 3).add (hb.integrable_sq.const_mul 2))
    fun x => twoScalarPilotVector_norm_sq_le _ _
  change ∫ x, ‖twoScalarPilotVector _ _‖ ^ 2 ∂μ ≤
    ∫ x, 3 * a x ^ 2 + 2 * b x ^ 2 ∂μ at h
  rw [integral_add
    (ha.integrable_sq.const_mul 3) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h
  linarith

end

theorem twoScalarPilotVector_measurable [MeasurableSpace Ω]
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => twoScalarPilotVector (a x) (b x) :=
  ((ha.sub hb).smul measurable_const).sub (ha.smul measurable_const)

theorem pairVector_coordinate_memLp [MeasurableSpace W]
    {M : Measure W} {v : W → PairVector} (hv : MemLp v 2 M) (i) :
    MemLp (fun w => v w i) 2 M := by
  apply hv.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun w => PiLp.norm_apply_le _ i

/-- A universal scalar covariance estimate for each of the two fields yields
the actual vector covariance estimate, with its dimension-free factor six. -/
theorem twoScalarPilotVector_test_second_le
     [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) (M) (a b : Ω → W → ℝ) (hc : 0 ≤ c)
    (hinta : ∀ v, MemLp v 2 M → ∀ x, Integrable (fun w => v w * a x w) M)
    (hintb : ∀ v, MemLp v 2 M → ∀ x, Integrable (fun w => v w * b x w) M)
    (hLa : ∀ v, MemLp v 2 M →
      MemLp (fun x => ∫ w, v w * a x w ∂M) 2 μ)
    (hLb : ∀ v, MemLp v 2 M →
      MemLp (fun x => ∫ w, v w * b x w ∂M) 2 μ)
    (hEa : ∀ v, MemLp v 2 M →
      ∫ x, (∫ w, v w * a x w ∂M) ^ 2 ∂μ ≤ c * ∫ w, v w ^ 2 ∂M)
    (hEb : ∀ v, MemLp v 2 M →
      ∫ x, (∫ w, v w * b x w ∂M) ^ 2 ∂μ ≤ c * ∫ w, v w ^ 2 ∂M)
    (v) (hv : MemLp v 2 M) :
    ∫ x, PilotFields.test (M := M) (fun x w => twoScalarPilotVector (a x w) (b x w)) v x ^ 2 ∂μ ≤
      6 * c * ∫ w, ‖v w‖ ^ 2 ∂M := by
  let vA w := v w 1 - v w 2
  let vB w := v w 1
  have hvA : MemLp vA 2 M := (pairVector_coordinate_memLp hv 1).sub (pairVector_coordinate_memLp hv 2)
  have hvB : MemLp vB 2 M := pairVector_coordinate_memLp hv 1
  let A x := ∫ w, vA w * a x w ∂M
  let B x := ∫ w, vB w * b x w ∂M
  have hA : MemLp A 2 μ := hLa vA hvA
  have hB : MemLp B 2 μ := hLb vB hvB
  have heq x : PilotFields.test (M := M)
      (fun x w => twoScalarPilotVector (a x w) (b x w)) v x = A x - B x := by
    unfold PilotFields.test
    simp_rw [twoScalarPilotVector_inner]
    exact integral_sub (by fun_prop) (by fun_prop)
  have hsq := integral_mono (hA.sub hB).integrable_sq
    ((hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul 2))
    fun x => show (A x - B x) ^ 2 ≤ 2 * A x ^ 2 + 2 * B x ^ 2 by
      nlinarith [sq_nonneg (A x + B x)]
  change ∫ x, (A x - B x) ^ 2 ∂μ ≤ ∫ x, 2 * A x ^ 2 + 2 * B x ^ 2 ∂μ at hsq
  rw [integral_add (f := fun x => 2 * A x ^ 2) (g := fun x => 2 * B x ^ 2)
    (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hsq
  have hweights : ∫ w, vA w ^ 2 + vB w ^ 2 ∂M ≤ 3 * ∫ w, ‖v w‖ ^ 2 ∂M := by
    have hp w : vA w ^ 2 + vB w ^ 2 ≤ 3 * ‖v w‖ ^ 2 := by
      have hn : ‖v w‖ ^ 2 = v w 0 ^ 2 + v w 1 ^ 2 + v w 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_succ, add_assoc]
      nlinarith
    have hh := integral_mono (hvA.integrable_sq.add hvB.integrable_sq)
      (hv.norm.integrable_sq.const_mul 3) hp
    rwa [integral_const_mul] at hh
  rw [integral_add hvA.integrable_sq hvB.integrable_sq] at hweights
  simp_rw [heq]
  have hca := hEa vA hvA
  have hcb := hEb vB hvB
  nlinarith
end

section
set_option synthInstance.maxHeartbeats 200000
theorem PairPilotAssumptions.mono_lam [MeasurableSpace Ω]
       {μ : Measure Ω}
    (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam) (hl : lam ≤ lam') :
    PairPilotAssumptions θ k hk μ bar η Cp W lam' := by
  refine { hp with lamNonnegative := hp.lamNonnegative.trans hl, linearTest := ?_ }
  intro v hv
  exact (hp.linearTest v hv).trans (by gcongr)

theorem pairPilotAssumptions_of_two_scalars
     [MeasurableSpace Ω] (μ) [IsFiniteMeasure μ]
    (θ k hk bar)
    (a b : Ω → Covariate d × Covariate d → ℝ)
     (hCp : 0 ≤ Cp) (hW : 0 ≤ W)
    (htest : 0 ≤ test) (hΛ : 0 < Λ) (hpoint : 5 * point ≤ Cp)
    (hmbar : Measurable bar)
    (hma : Measurable fun z : Ω × Covariate d × Covariate d => a z.1 z.2)
    (hmb : Measurable fun z : Ω × Covariate d × Covariate d => b z.1 z.2)
    (hbar : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ‖bar w‖ ≤ Cp)
    (hsections : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        MemLp (fun x => a x w) 2 μ ∧ MemLp (fun x => b x w) 2 μ)
    (henergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        ∫ x, a x w ^ 2 ∂μ ≤ point * W ∧ ∫ x, b x w ^ 2 ∂μ ≤ point * W)
    (hcenter : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      ∫ x, a x w ∂μ = 0 ∧ ∫ x, b x w ∂μ = 0)
    (hinta : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) → ∀ x,
        Integrable (fun w => v w * a x w) (regularPairDesignMeasure θ k hk))
    (hintb : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) → ∀ x,
        Integrable (fun w => v w * b x w) (regularPairDesignMeasure θ k hk))
    (hLa : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        MemLp (fun x => ∫ w, v w * a x w ∂regularPairDesignMeasure θ k hk) 2 μ)
    (hLb : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        MemLp (fun x => ∫ w, v w * b x w ∂regularPairDesignMeasure θ k hk) 2 μ)
    (hEa : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        ∫ x, (∫ w, v w * a x w ∂regularPairDesignMeasure θ k hk) ^ 2 ∂μ ≤
          test * W / Λ * ∫ w, v w ^ 2 ∂regularPairDesignMeasure θ k hk)
    (hEb : ∀ v,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        ∫ x, (∫ w, v w * b x w ∂regularPairDesignMeasure θ k hk) ^ 2 ∂μ ≤
          test * W / Λ * ∫ w, v w ^ 2 ∂regularPairDesignMeasure θ k hk) :
    PairPilotAssumptions θ k hk μ bar (fun x w => twoScalarPilotVector (a x w) (b x w))
      Cp W (6 * (test * W / Λ)) := by
  refine ⟨hCp, hW, hmbar, twoScalarPilotVector_measurable hma hmb, hbar, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hsections] with w hw hs
    exact twoScalarPilotVector_memLp (by tauto) (by tauto)
  · filter_upwards [hsections, henergy] with w hw he hs
    exact (twoScalarPilotVector_second_le (by tauto) (by tauto) (he hs).1 (he hs).2).trans
      (by nlinarith)
  · filter_upwards [regularPairDesignMeasure_ae_of_supported θ k hk hsections, hcenter] with w hw hc
    exact twoScalarPilotVector_mean_zero hw.1 hw.2 hc.1 hc.2
  · positivity
  · exact twoScalarPilotVector_test_second_le μ _ a b
      (by positivity) hinta hintb hLa hLb hEa hEb

theorem scalarPilot_covariance_sample_budget {Cp W test Λ n : ℝ}
    (hn : 0 < n) (hW : 0 ≤ W) (htest : 0 ≤ test) (hΛ : n / 12 ≤ Λ)
    (hCp : 72 * test ≤ Cp ^ 2) :
    6 * (test * W / Λ) ≤ Cp ^ 2 * W / n := by
  have hm := mul_le_mul_of_nonneg_right hCp hW
  have hden := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (sq_nonneg Cp) hW)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith) hn).mpr
  nlinarith
end

def paperAllocatedPilotSeries (C : ModelConstants d) (A C₀ C_D n) :=
  dyadicSeriesEnvelope C A (threeBlockSize n / 2)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)

def paperAllocatedPilotBudget (C : ModelConstants d) (A C₀ C_D n) :=
  dyadicMultilevelBudget (paperAllocatedPilotSeries C A C₀ C_D n)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperAllocatedFinestLevel C (C₀ * C_D) n)

theorem paperAllocatedPilotBudget_nonneg (C : ModelConstants d)
    (A C₀ C_D n) : 0 ≤ paperAllocatedPilotBudget C A C₀ C_D n := mul_nonneg (by positivity)
    (dyadicSeriesEnvelope_nonneg C A _ (by positivity) _ _)

/-- The actual pilot variance budget is eventually dominated by the scalar
variance reserve, with the true finest-grid rounding supplied explicitly. -/
theorem eventually_paperAllocatedPilotBudget_le_scalar (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (A C₀ C_D)
    (hC : 1 ≤ C₀) (hD : 1 ≤ C_D)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    ∀ᶠ n : ℕ in atTop,
      paperAllocatedPilotBudget C A C₀ C_D n ≤
      actualAllocationVarianceRatio (paperDyadicStep C) (paperUpperSaddle C) (paperUpperShift C)
        C₀ C_D (paperDegreeReserve C) (paperDegreeSlope C) (paperUpperEta C) (paperUpperVarpi C) n := by
  have hH : 0 < C₀ * C_D := by positivity
  have hgrid :=
    tendsto_natCast_atTop_atTop.eventually
      ((eventually_paper_allocated_grid_guard C hreg hH).mono fun _ h => h.1)
  filter_upwards [eventually_paper_dyadic_series_envelope_le C hreg.1 A
    _ _ C₀ C_D (paperUpperSaddle_pos C hreg)
    (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hD) hcoef, hgrid] with n hseries hside
  have hround := (dyadicRoundedSide_bounds hside).2
  have hsquare := pow_le_pow_left₀ (Real.exp_pos _).le hround 2
  have hj : ((2 : ℝ) ^ paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) ^ 2 =
      Real.exp (2 / (d : ℝ) * (Real.log n + paperAllocatedDepth C (C₀ * C_D) n)) := by
    rw [paperAllocatedDepth_eq_level]
    have hd : d ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
    have he : 2 / d * (Real.log n +
        (paperDyadicStep C * paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n - Real.log n)) =
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n * Real.log 2 * 2 := by
      unfold paperDyadicStep
      field_simp
      ring
    rw [he]
    have hJ : Real.exp (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n * Real.log 2) =
        2 ^ paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← hJ]
    simpa [mul_comm] using (Real.exp_nat_mul
      (paperDyadicTerminalLevel C _ _ _ n * Real.log 2) 2).symm
  unfold paperAllocatedPilotBudget dyadicMultilevelBudget
  rw [paperAllocatedFinestLevel, ← dyadicRoundedSide_eq_inv_pow]
  exact mul_le_mul (by
    exact (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)).trans_eq (by
        rw [hj, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        exact paper_spatial_reserve_identity C hreg _ _)) hseries
    (dyadicSeriesEnvelope_nonneg C A _ (by positivity) _ _)
    (by positivity)

/-- Actual U13: the allocated statistical pilot budget tends to zero. -/
theorem paperAllocatedPilotBudget_tends_zero (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (A C₀ C_D)
    (hC : 1 ≤ C₀) (hD : 1 ≤ C_D)
    (hDβ : 4 * paperDegreeSlope C ≤ C_D)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    Tendsto (paperAllocatedPilotBudget C A C₀ C_D) atTop (𝓝 0) := by
  apply squeeze_zero' (by simp [paperAllocatedPilotBudget_nonneg])
    (eventually_paperAllocatedPilotBudget_le_scalar C hreg A C₀ C_D hC hD hcoef)
  exact (actualAllocationVarianceRatio_tends_zero (paperDyadicStep_pos C) (paperUpperSaddle_pos C hreg)
    hC hD hDβ (paperDegreeSlope_pos C hreg.1) (paperDegreeReserve_pos C hreg.1).le
    (paperUpperEta_pos C).le _ rfl
    (paper_upper_saddle_budget_identity C hreg)).comp tendsto_natCast_atTop_atTop

theorem eventually_paperAllocatedPilotBudget_le_one (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (A C₀ C_D)
    (hC : 1 ≤ C₀) (hD : 1 ≤ C_D)
    (hDβ : 4 * paperDegreeSlope C ≤ C_D)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, paperAllocatedPilotBudget C A C₀ C_D n ≤ 1 :=
  ((paperAllocatedPilotBudget_tends_zero C hreg A C₀ C_D hC hD hDβ hcoef).eventually
    (gt_mem_nhds (by simp))).mono fun _ h => h.le

theorem uniform_domain_dyadic_pair_pilot_assumptions (C)
    (hs : 1 < C.smoothness) :
    ∃ A Cp, 0 < A ∧ 0 < Cp ∧
      ∀ U, ∀ θ : RegressionParameter d, Admissible (C.withDomain U) θ →
      ∀ (n), 0 < n → ∀ N J L, J ≤ L → ∀ m,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ N) →
      ∀ Λ, 0 < Λ → n / 12 ≤ Λ →
      (∀ j : Fin (J + 1), Λ ≤ (N : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1) →
      PairPilotAssumptions θ (2 ^ L) (by positivity) (sampleLaw θ N)
        (dyadicPopulationCoefficients C θ J m)
        (fun z w => twoScalarPilotVector (dyadicMultilevelErrorField C θ N J 0 m z w)
          (dyadicMultilevelErrorField C θ N J 1 m z w))
        Cp (dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L)
        (Cp ^ 2 * dyadicMultilevelBudget
          (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L / n) := by
  letI := anchoredIndex_nonempty_of_one_lt_smoothness C hs
  obtain ⟨D, A, hD, hA, hb⟩ := uniform_domain_common_dyadicMultilevel_bounds C
  obtain ⟨Cp₀, hCp₀, hbar⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound C hs
  let point := 4 * (anchoredDimension d C.order * D) ^ 2 * d
  let test := 4 * C.densityUpper ^ 2 * 2 ^ d *
    (anchoredDimension d C.order * D) ^ 2 * d
  let Cp := max Cp₀ (max 1 (5 * point + 72 * test + 1))
  have hp0 : 0 ≤ point := by positivity
  have ht0 : 0 ≤ test := by positivity
  have hCp₀le : Cp₀ ≤ Cp := le_max_left _ _
  have hC1 : 1 ≤ Cp := by grind
  have hCall : 5 * point + 72 * test + 1 ≤ Cp := by grind
  have hCp := zero_lt_one.trans_le hC1
  have hpoint : 5 * point ≤ Cp := by linarith
  use A, Cp, hA, hCp
  intro U θ hθ n hn N J L hJL m hdegree Λ hΛ hΛn hΛdegree
  let CU := C.withDomain U
  letI : Nonempty (AnchoredIndex d CU.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  let := sampleLaw_isProbability CU θ hθ N
  let := designLaw_isProbability CU θ hθ
  let W := dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L
  have hW : 0 ≤ W := mul_nonneg (by positivity)
    (dyadicSeriesEnvelope_nonneg _ _ _ hΛ.le _ _)
  have hy0 : |0| ≤ max C.holderBound 1 := by
    simp
  have hy1 : |1| ≤ max C.holderBound 1 := by simp
  have hbounds y hy :=
    hb U θ hθ N J L hJL y hy m hdegree Λ hΛ hΛdegree
  have hcubes : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ), w.1 ∈ unitCube d ∧ w.2 ∈ unitCube d := by
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := designLaw θ).ae
      (designLaw_cube_ae θ), Measure.quasiMeasurePreserving_snd (ν := designLaw θ).ae
      (designLaw_cube_ae θ)] with w hx hz
    tauto
  have hf y (w : Covariate d × Covariate d) hx :=
    dyadicMultilevelErrorField_point_moment_facts CU θ hθ N J w.1 hx w.2 y m hdegree
  have hsections : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell (2 ^ L) (by positivity)) w ≠ 0 →
        MemLp (fun z => dyadicMultilevelErrorField C θ N J 0 m z w) 2 (sampleLaw θ N) ∧
        MemLp (fun z => dyadicMultilevelErrorField C θ N J 1 m z w) 2 (sampleLaw θ N) := by
    filter_upwards [hcubes] with w hw _
    exact ⟨(hf 0 w hw.1).1, (hf 1 w hw.1).1⟩
  have henergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell ((2 : ℕ) ^ L) (by positivity)) w ≠ 0 →
        (∫ z, dyadicMultilevelErrorField C θ N J 0 m z w ^ 2 ∂sampleLaw θ N) ≤ point * W ∧
        (∫ z, dyadicMultilevelErrorField C θ N J 1 m z w ^ 2 ∂sampleLaw θ N) ≤ point * W := by
    filter_upwards [hcubes] with w hw hs
    have hc : regularGridCell ((2 : ℕ) ^ L) (by positivity) w.1 =
        regularGridCell ((2 : ℕ) ^ L) (by positivity) w.2 := by
      grind [sameLabelKernel]
    exact ⟨(hbounds 0 hy0).1 w.1 hw.1 w.2 hw.2 hc,
      (hbounds 1 hy1).1 w.1 hw.1 w.2 hw.2 hc⟩
  have hcenter : ∀ᵐ w ∂regularPairDesignMeasure θ (2 ^ L) (by positivity),
      ∫ z, dyadicMultilevelErrorField C θ N J 0 m z w ∂sampleLaw θ N = 0 ∧
      ∫ z, dyadicMultilevelErrorField C θ N J 1 m z w ∂sampleLaw θ N = 0 := by
    filter_upwards [regularPairDesignMeasure_cube_ae CU θ hθ _ _] with w hw
    exact ⟨(hf 0 w hw.1).2, (hf 1 w hw.1).2⟩
  exact (pairPilotAssumptions_of_two_scalars _ θ _ _
    _
    _ _
    hCp.le hW ht0 hΛ hpoint
    (dyadicPopulationCoefficients_measurable CU θ hθ J m)
    (dyadicMultilevelErrorField_joint_measurable CU θ hθ N J 0 m hdegree)
    (dyadicMultilevelErrorField_joint_measurable CU θ hθ N J 1 m hdegree)
    ((hbar U θ hθ J L hJL m).mono fun _ hw hs => (hw hs).trans hCp₀le)
    hsections henergy hcenter
    (dyadicMultilevelErrorField_envelope_weighted_integrable CU θ hθ N J L hJL 0 hy0 m hdegree)
    (dyadicMultilevelErrorField_envelope_weighted_integrable CU θ hθ N J L hJL 1 hy1 m hdegree)
    (fun v hv => (dyadicMultilevelErrorField_envelope_test_moment_facts CU θ hθ N J L hJL 0 hy0 m hdegree v hv).1)
    (fun v hv => (dyadicMultilevelErrorField_envelope_test_moment_facts CU θ hθ N J L hJL 1 hy1 m hdegree v hv).1)
    (hbounds 0 hy0).2 (hbounds 1 hy1).2).mono_lam (scalarPilot_covariance_sample_budget hn hW ht0 hΛn (by
    nlinarith))

/-- The actual paper profile produces the primitive pair assumptions under
original sample laws, uniformly over every extension domain. No degree,
covariance, or pilot-budget inequality is an input to this endpoint. -/
theorem uniform_domain_eventually_allocated_pair_pilot_assumptions
    (C) (hreg : highSmoothnessRegime C) :
    ∃ A Cp, 0 < A ∧ 0 < Cp ∧ ∀ C₀ C_D, 0 < C₀ → 0 < C_D →
      ∀ᶠ n : ℕ in atTop, ∀ U, ∀ θ : RegressionParameter d,
      Admissible (C.withDomain U) θ →
      PairPilotAssumptions θ (2 ^ paperAllocatedFinestLevel C (C₀ * C_D) n)
        (by positivity) (sampleLaw θ _)
        (dyadicPopulationCoefficients C θ
          (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
          (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n))
        (fun z w => twoScalarPilotVector
          (dyadicMultilevelErrorField C θ _
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            0 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w)
          (dyadicMultilevelErrorField C θ (threeBlockSize n)
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            1 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w))
        Cp (paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n)
        (Cp ^ 2 * paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n / n) := by
  obtain ⟨A, Cp, hA, hCp, hp⟩ := uniform_domain_dyadic_pair_pilot_assumptions C hreg.1
  use A, Cp, hA, hCp
  intro C₀ C_D hC hD
  have hH := mul_pos hC hD
  have hg :=
    tendsto_natCast_atTop_atTop.eventually
      ((eventually_paper_allocated_grid_guard C hreg hH).mono fun _ h => h.2)
  filter_upwards [hg, eventually_paper_degree_three_block_guards C hreg.1
    _ _ _ (paperUpperSaddle_pos C hreg) hH,
    eventually_ge_atTop 6] with n hg hdeg h6
  intro U θ hθ
  have hd (j : Fin _) :=
    (hdeg j.val (Nat.le_of_lt_succ j.isLt)).1
  have hΛd (j : Fin _) := by
    simpa [paperDyadicTotalDegree] using
      (hdeg j.val (Nat.le_of_lt_succ j.isLt)).2.2
  exact hp U θ hθ n (by positivity) _ (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    _ hg (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) hd
    _ (hdeg 0 (Nat.zero_le _)).2.1 (by
    have hf := threeBlockSize_fraction h6
    linarith) hΛd

section
open Matrix
def polynomialLiftLinearMap {n p }
    (X : Fin n → Ω → Fin p → ℝ) (z : Ω) : MvPolynomial (Fin p) ℝ →ₗ[ℝ] ℝ where
  toFun P := Finsupp.linearCombination ℝ (fun α =>
    RoughRegime.Upper.monomialLift (RoughRegime.Upper.exponentCoordinates α) X z) P.coeff
  map_add' P Q := by simp
  map_smul' a P := by simp

theorem polynomialLiftLinearMap_apply
    (X : Fin n → Ω → Fin p → ℝ) (z P) :
    polynomialLiftLinearMap X z P = RoughRegime.Upper.polynomialLift P X z := by
  rfl

theorem polynomialLift_joint_measurable [MeasurableSpace Ω]
    (P) (X : Fin n → Ω → Fin p → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (RoughRegime.Upper.polynomialLift P X) := by
  classical
  unfold RoughRegime.Upper.polynomialLift RoughRegime.Upper.monomialLift
  fun_prop

theorem rowIncrementPolynomial_lift
    (a b T y m row)
    (X : Fin n → Ω → Fin _ → ℝ) (z) :
    RoughRegime.Upper.polynomialLift (rowIncrementPolynomial r a b T y m row) X z =
      ∑ i, row i * RoughRegime.Upper.polynomialLift (incrementFinPolynomial r a b T y m i) X z := by
  simp [← polynomialLiftLinearMap_apply, rowIncrementPolynomial, ← MvPolynomial.smul_eq_C_mul]

attribute [local irreducible] dyadicIncrementRawVector

set_option backward.isDefEq.respectTransparency true in
theorem dyadicPolynomialPilot_raw_joint_measurable {d : ℕ} (C : ModelConstants d)
    (n j : ℕ) (y : ℝ) (m : ℕ)
    (row : Covariate d × Covariate d → Fin (anchoredDimension d C.order) → ℝ)
    (hrow : Measurable row) :
    Measurable (fun t : (Fin n → Observation d) × (Covariate d × Covariate d) =>
      dyadicPolynomialPilot C n j t.2.1 y m (row t.2) t.1) := by
  have hX i : Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
      dyadicIncrementRawVector (ℓ := C.order) j t.2.1 (t.1 i) := by
    have hmarg : Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
        (t.2.1, t.1 i) :=
      by fun_prop
    exact (dyadicIncrementRawVector_joint_measurable j).comp hmarg
  let X : Fin n → (Fin n → Observation d) × Covariate d × Covariate d →
      Fin _ → ℝ :=
    fun i t => dyadicIncrementRawVector (ℓ := C.order) j t.2.1 (t.1 i)
  have heq : (fun t =>
      dyadicPolynomialPilot C n j t.2.1 y m (row t.2) t.1) =
      fun t => ∑ i, row t.2 i * RoughRegime.Upper.polynomialLift
        (incrementFinPolynomial _ C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) y m i) X t := by
    simp only [dyadicPolynomialPilot, rowIncrementPolynomial_lift]
    rfl
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  exact (hrow.eval (a := i).comp measurable_snd).mul
    (polynomialLift_joint_measurable
       _ X hX)

def dyadicRawPilotSum (C n J) (m : ℕ → ℕ)
    (y z) (w : Covariate d × Covariate d) :=
  ∑ j : Fin (J + 1), dyadicPolynomialPilot C n j.val w.1 y (m j.val)
    (dyadicPilotRow j.val w.1 w.2) z

def dyadicRawCoefficients (C : ModelConstants d) (n J : ℕ) (m : ℕ → ℕ)
    (z : Fin n → Observation d) (w : Covariate d × Covariate d) : PairVector :=
  WithLp.toLp 2 ![1, -1 + (dyadicRawPilotSum C n J m 0 z w - dyadicRawPilotSum C n J m 1 z w),
    -dyadicRawPilotSum C n J m 0 z w]

def dyadicNoiseCoefficients (C θ n J m z) (w : Covariate d × Covariate d) :=
  twoScalarPilotVector (dyadicMultilevelErrorField C θ n J 0 m z w)
    (dyadicMultilevelErrorField C θ n J 1 m z w)

theorem dyadicRawPilotSum_joint_measurable (C n J m y) :
    Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
      dyadicRawPilotSum C n J m y t.1 t.2 :=
  Finset.measurable_sum Finset.univ fun j _ =>
    dyadicPolynomialPilot_raw_joint_measurable C n j.val y _
      (fun w => dyadicPilotRow j.val w.1 w.2) (dyadicPilotRow_field_measurable j.val)

theorem dyadicRawCoefficients_joint_measurable (C n J m) :
    Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
      dyadicRawCoefficients C n J m t.1 t.2 := by
  have h0 := dyadicRawPilotSum_joint_measurable C n J m 0
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · simp
  · exact measurable_const.add (h0.sub (dyadicRawPilotSum_joint_measurable C n J m 1))
  measurability

theorem dyadicMultilevelErrorField_eq_raw_sub_population (C θ n J m y z) (w : Covariate d × Covariate d) :
    dyadicMultilevelErrorField C θ n J y m z w = dyadicRawPilotSum C n J m y z w -
      (dyadicPopulationPilotSum C θ J m false w - y * dyadicPopulationPilotSum C θ J m true w) := by
  unfold dyadicMultilevelErrorField dyadicPilotErrorField dyadicRawPilotSum
  rw [Finset.sum_sub_distrib]
  congr 1
  unfold dyadicPopulationPilotSum
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr! with j
  rw [incrementFinScalar, incrementFinVector_affine]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dyadicPopulationRawPolynomial, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  grind

theorem dyadicRawCoefficients_eq_population_add_noise (C θ n J m z) (w : Covariate d × Covariate d) :
    dyadicRawCoefficients C n J m z w = dyadicPopulationCoefficients C θ J m w +
      dyadicNoiseCoefficients C θ n J m z w := by
  ext i
  fin_cases i <;>
    simp [dyadicRawCoefficients, dyadicPopulationCoefficients, dyadicNoiseCoefficients,
      twoScalarPilotVector_coordinates, dyadicMultilevelErrorField_eq_raw_sub_population] <;> ring
end

end NearlyMinimax

namespace NearlyMinimax.PairUStatistic
section
variable {P Ω E I : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem fieldPairAverage_centered_sq_le (hn : 2 ≤ n)
    (X) (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ)
    (label : E → I) (hlabel : Measurable label)
    (hmG : Measurable fun z : P × E × E => G z.1 z.2)
    (hG : MemLp (fun z => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (hsupport : ∀ p x y, label x ≠ label y → G p (x, y) = 0)
     (hw : 0 < weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) (hbound : weight * cap ≤ bound)
    (hd : 0 ≤ d)
    (hmean2 : MemLp (fieldPairMean (μ := μ) weight G) 2 π)
    (hmean : ∫ p, (fieldPairMean (μ := μ) weight G p - c) ^ 2 ∂π ≤ d) :
    ∫ z, (fieldPairAverage n weight G X z - c) ^ 2 ∂π.prod ν ≤
      2 * (bound / n + weight / (2 * n * (n - 1 : ℕ))) *
        (weight * ∫ z : P × E × E, G z.1 z.2 ^ 2 ∂π.prod (μ.prod μ)) + 2 * d := by
  have hmeanC : MemLp (fun p => fieldPairMean weight G p - c) 2 π :=
    hmean2.sub (memLp_const c)
  have hfieldC : MemLp (fun z => fieldPairAverage n weight G X z - c) 2 _ :=
    (fieldPairAverage_memLp weight hG X hind hX).sub (memLp_const c)
  have hr := fieldPairAverage_two_stage_mse_le hn X hind hX label hlabel hmG hG
    hsupport hw hcap hmass hbound hd (by
    rw [← ofReal_integral_eq_lintegral_ofReal
      hmeanC.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    gcongr)
  rw [← ofReal_integral_eq_lintegral_ofReal
    hfieldC.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hr
  have hbn : 0 ≤ bound := by nlinarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hr
end

end NearlyMinimax.PairUStatistic

namespace NearlyMinimax
section
set_option synthInstance.maxHeartbeats 200000
def pairEvaluationCoefficient (C : ModelConstants d) (m k : ℕ) :=
  C.densityUpper / m + k ^ d / (2 * m * (m - 1 : ℕ))

def pairPilotVarianceBase [MeasurableSpace Ω]
    (θ k hk) (μ : Measure Ω)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) :=
  2 * ∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk +
    ∫ z : Ω × Covariate d × Covariate d, ‖η z.1 z.2‖ ^ 2
      ∂μ.prod (regularPairDesignMeasure θ k hk)

theorem pairPilotVarianceBase_nonneg [MeasurableSpace Ω]
    (θ k hk μ bar)
    (η : Ω → Covariate d × Covariate d → PairVector) :
    0 ≤ pairPilotVarianceBase θ k hk μ bar η := by
  unfold pairPilotVarianceBase
  positivity

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
variable {m : ℕ} (hm : 2 ≤ m) (X : Fin m → Ξ → Observation d)
variable (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν (observationLaw θ))
include hθ hp hm hind hX

theorem pairPilotScoreEstimate_centered_sq_le :
    ∫ z, (PairUStatistic.fieldPairAverage m (k ^ d)
      (pairPilotScoreKernel θ k hk bar η) X z -
        ∫ p, pairPilotScoreMean θ k hk bar η p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod ν ≤
      2 * pairEvaluationCoefficient C m k *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
      3 / 2 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 *
        pairPilotVarianceBase θ k hk μ bar η := by
  let := observationLaw_isProbability C θ hθ
  obtain ⟨hmean, hvar⟩ := pairPilotScoreMean_variance_le C θ hθ k hk μ bar η Cp lam (pairPilotAssumptions_meanConditions μ C θ hθ k hk bar η Cp W lam hp)
  have hmeas := rawModelPairScore_measurable θ k hk
    (pairPilotCoefficient_measurable μ θ k hk bar η Cp W lam hp)
  have hL2 := pairPilotScoreKernel_memLp μ C θ hθ k hk bar η Cp W lam hp
  have hkp : 0 < (k : ℝ) ^ d := by positivity
  have hpplus : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hd0 : 0 ≤ 3 / 4 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 *
      pairPilotVarianceBase θ k hk μ bar η := by
    have hb := pairPilotVarianceBase_nonneg θ k hk μ bar η
    have hl := hp.lamNonnegative
    positivity
  have hE : k ^ d *
      ∫ z : (Ω × Ω) × Observation d × Observation d,
        pairPilotScoreKernel θ k hk bar η z.1 z.2 ^ 2
          ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper := by
    apply (mul_le_mul_of_nonneg_left (pairPilotScoreKernel_energy_le μ C θ hθ k hk bar η Cp W lam hp) hkp.le).trans_eq
    field_simp
  have heval : 0 ≤ pairEvaluationCoefficient C m k := by unfold pairEvaluationCoefficient; positivity
  apply (PairUStatistic.fieldPairAverage_centered_sq_le
    (G := pairPilotScoreKernel θ k hk bar η)
    (cap := C.densityUpper / k ^ d) hm X hind hX
    _ (regularObservationLabel_measurable k hk)
    hmeas hL2
    fun p x y hxy => by simpa [rawModelPairScore, pairPilotScoreKernel, pairScoreFieldKernel, regularObservationLabel, pairCovariates, sameLabelKernel] using hxy.elim
    hkp (by positivity)
    fun i => by
      exact regularObservationLabel_mass C θ hθ k hk i ▸ regularGridProbability_cap C θ hθ k hk i
    (by rw [mul_div_cancel₀ _ hkp.ne']) hd0 hmean hvar).trans
  change 2 * pairEvaluationCoefficient C m k * _ + 2 *
    (3 / 4 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * pairPilotVarianceBase θ k hk μ bar η) ≤ _
  nlinarith

theorem pairPilotNoiseEstimate_centered_sq_le :
    ∫ z, (PairUStatistic.fieldPairAverage m (k ^ d)
      (pairPilotNoiseKernel k hk bar η) X z -
        ∫ p, pairPilotNoiseMean θ k hk bar η p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod ν ≤
      8 * pairEvaluationCoefficient C m k *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper) +
      6 * lam * pairPilotVarianceBase θ k hk μ bar η := by
  let := observationLaw_isProbability C θ hθ
  obtain ⟨hmean, hvar⟩ := pairPilotNoiseMean_variance_le C θ hθ k hk μ bar η Cp lam (pairPilotAssumptions_meanConditions μ C θ hθ k hk bar η Cp W lam hp)
  have hmeas := rawModelPairNoise_measurable k hk
    (pairPilotCoefficient_measurable μ θ k hk bar η Cp W lam hp)
  have hL2 := pairPilotNoiseKernel_memLp μ C θ hθ k hk bar η Cp W lam hp
  have hkp : 0 < (k : ℝ) ^ d := by positivity
  have hpplus : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hd0 : 0 ≤ 3 * lam * pairPilotVarianceBase θ k hk μ bar η := by
    have hb := pairPilotVarianceBase_nonneg θ k hk μ bar η
    have hl := hp.lamNonnegative
    positivity
  have hE : k ^ d *
      ∫ z : (Ω × Ω) × Observation d × Observation d,
        pairPilotNoiseKernel k hk bar η z.1 z.2 ^ 2
          ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      4 * (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper := by
    apply (mul_le_mul_of_nonneg_left (pairPilotNoiseKernel_energy_le μ C θ hθ k hk bar η Cp W lam hp) hkp.le).trans_eq
    field_simp
  have heval : 0 ≤ pairEvaluationCoefficient C m k := by unfold pairEvaluationCoefficient; positivity
  apply (PairUStatistic.fieldPairAverage_centered_sq_le
    (G := pairPilotNoiseKernel k hk bar η)
    (cap := C.densityUpper / k ^ d) hm X hind hX
    _ (regularObservationLabel_measurable k hk)
    hmeas hL2
    fun p x y hxy => by simpa [rawModelPairNoise, pairPilotNoiseKernel, pairNoiseFieldKernel, regularObservationLabel, pairCovariates, sameLabelKernel] using hxy.elim
    hkp (by positivity)
    fun i => by
      exact regularObservationLabel_mass C θ hθ k hk i ▸ regularGridProbability_cap C θ hθ k hk i
    (by rw [mul_div_cancel₀ _ hkp.ne']) hd0 hmean hvar).trans
  change 2 * pairEvaluationCoefficient C m k * _ + 2 *
    (3 * lam * pairPilotVarianceBase θ k hk μ bar η) ≤ _
  nlinarith

end
end

section
set_option synthInstance.maxHeartbeats 200000
namespace PairUStatistic
variable {P Ω E : Type*} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace E]

theorem fieldPairAverage_add_smul (n weight V G H) (X : Fin n → Ω → E) (z : P × Ω) :
    fieldPairAverage n weight (fun p w => G p w + V * H p w) X z =
      fieldPairAverage n weight G X z + V * fieldPairAverage n weight H X z := by
  unfold fieldPairAverage pairAverage weightedSymmetrization
  simp
  have hpoint : ∀ i j : Fin n,
      weight / 4 * (G z.1 (X i z.2, X j z.2) + V * H z.1 (X i z.2, X j z.2) +
        (G z.1 (X j z.2, X i z.2) + V * H z.1 (X j z.2, X i z.2))) =
      weight / 4 * (G z.1 (X i z.2, X j z.2) + G z.1 (X j z.2, X i z.2)) +
      V * weight / 4 * (H z.1 (X i z.2, X j z.2) + H z.1 (X j z.2, X i z.2)) := by
    grind
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end PairUStatistic

def pairPilotNumeratorKernel (k hk bar η) (p : Ω × Ω)
    (z : Observation d × Observation d) :=
  sameLabelKernel (regularObservationLabel k hk) z *
    ⟪pairPilotCoefficient bar η p.1 (pairCovariates z),
      InnerProductSpace.rankOne ℝ (pairResponseVector z.1.2 z.2.2)
        (pairResponseVector z.1.2 z.2.2)
          (pairPilotCoefficient bar η p.2 (pairCovariates z))⟫

theorem pairPilotNumeratorKernel_eq_score_add_noise
    (θ k hk bar)
    (η : Ω → Covariate d × Covariate d → PairVector) :
    pairPilotNumeratorKernel k hk bar η =
      fun p z => pairPilotScoreKernel θ k hk bar η p z +
        θ.variance * pairPilotNoiseKernel k hk bar η p z := by
  funext p z
  have hq : sameLabelKernel (regularObservationLabel k hk) z =
      sameLabelKernel _ (z.1.1, z.2.1) := rfl
  simp only [pairPilotNumeratorKernel, pairPilotScoreKernel, pairPilotNoiseKernel, pairScoreFieldKernel, pairNoiseFieldKernel, pairCovariates, pairScoreOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right]
  grind
end

theorem stabilized_ratio_sq_error
    (ha : 0 < a) (hlo : lo ≤ V) (hhi : V ≤ hi)
    (hV : 0 ≤ V) (hED : 2 * a ≤ ED) :
    (clip lo hi (N / max D a) - V) ^ 2 ≤
      2 / a ^ 2 * ((N - V * D) ^ 2 + hi ^ 2 * (D - ED) ^ 2) := by
  have hh := hV.trans hhi
  have hs := pow_le_pow_left₀ (abs_nonneg _) (stabilized_ratio_error ha hlo hhi hV hED (N := N) (D := D)) 2
  rw [sq_abs] at hs
  calc
    _ ≤ _ := hs
    _ = _ := by ring
    _ ≤ a⁻¹ ^ 2 * (2 * (|N - V * D| ^ 2 + (hi * |D - ED|) ^ 2)) :=
      mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)
    _ = _ := by grind

def stabilizedRatio {Ω : Type*} (lo hi a) (N D : Ω → ℝ) (x) :=
  clip lo hi (N x / max (D x) a)

theorem stabilizedRatio_measurable [MeasurableSpace Ω]
    (lo hi a) {N D : Ω → ℝ} (hN : Measurable N) (hD : Measurable D) :
    Measurable (stabilizedRatio lo hi a N D) :=
  (clip_lipschitz lo hi).continuous.measurable.comp
    (by fun_prop)

theorem stabilizedRatio_error_memLp [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (hN : Measurable N) (hD : Measurable D) (hlo : lo ≤ V) (hhi : V ≤ hi) :
    MemLp (fun x => stabilizedRatio lo hi a N D x - V) 2 μ := by
  apply MemLp.of_bound ((stabilizedRatio_measurable lo hi a hN hD).sub measurable_const).aestronglyMeasurable _
  filter_upwards [] with x
  exact clip_error_le_diameter hlo hhi

/-- The reusable Bochner MSE inequality for the actual stabilized ratio. -/
theorem stabilized_ratio_mse_le [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hN : Measurable N) (hD : Measurable D)
    (hS : MemLp (fun x => N x - V * D x) 2 μ) (hD2 : MemLp D 2 μ)
    (ha : 0 < a) (hlo : lo ≤ V) (hhi : V ≤ hi)
    (hV : 0 ≤ V) (hED : 2 * a ≤ ED) :
    ∫ x, (stabilizedRatio lo hi a N D x - V) ^ 2 ∂μ ≤
      2 / a ^ 2 * (∫ x, (N x - V * D x) ^ 2 ∂μ +
        hi ^ 2 * ∫ x, (D x - ED) ^ 2 ∂μ) := by
  have hDc : MemLp (fun x => D x - ED) 2 μ := hD2.sub (memLp_const ED)
  have hiR : Integrable (fun x => 2 / a ^ 2 *
      ((N x - V * D x) ^ 2 + hi ^ 2 * (D x - ED) ^ 2)) μ :=
    (hS.integrable_sq.add (hDc.integrable_sq.const_mul _)).const_mul _
  have hb := integral_mono (stabilizedRatio_error_memLp μ (a := a) hN hD hlo hhi).integrable_sq hiR
    fun x => stabilized_ratio_sq_error ha hlo hhi hV hED
  rwa [integral_const_mul,
    integral_add
      hS.integrable_sq (hDc.integrable_sq.const_mul _), integral_const_mul] at hb

/-- The same inequality in extended-valued risk, without replacing a
nonintegrable loss by the default Bochner integral. -/
theorem stabilized_ratio_lintegral_mse_le [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hN : Measurable N) (hD : Measurable D)
    (hS : MemLp (fun x => N x - V * D x) 2 μ) (hD2 : MemLp D 2 μ)
    (ha : 0 < a) (hlo : lo ≤ V) (hhi : V ≤ hi)
    (hV : 0 ≤ V) (hED : 2 * a ≤ ED) :
    ∫⁻ x, ENNReal.ofReal ((stabilizedRatio lo hi a N D x - V) ^ 2) ∂μ ≤
      ENNReal.ofReal (2 / a ^ 2 * (∫ x, (N x - V * D x) ^ 2 ∂μ +
        hi ^ 2 * ∫ x, (D x - ED) ^ 2 ∂μ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (stabilizedRatio_error_memLp μ hN hD hlo hhi).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_mono (by grind [stabilized_ratio_mse_le])

section
set_option synthInstance.maxHeartbeats 200000
def pairRiskBudget (C : ModelConstants d) (m k Cp W lam B b a) :=
  2 / a ^ 2 *
    (4 * pairEvaluationCoefficient C m k *
      ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
    3 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * B +
    2 * (C.densityUpper / 2 * b ^ 2) ^ 2 +
    C.varianceUpper ^ 2 *
      (8 * pairEvaluationCoefficient C m k *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper) + 6 * lam * B))

theorem integral_sq_le_twice_centered [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (hS : MemLp S 2 ρ) (c : ℝ) :
    ∫ z, S z ^ 2 ∂ρ ≤ 2 * ∫ z, (S z - c) ^ 2 ∂ρ + 2 * c ^ 2 := by
  have hc : MemLp (fun z => S z - c) 2 ρ := hS.sub (memLp_const c)
  have h : ∫ z, S z ^ 2 ∂ρ ≤ ∫ z, 2 * (S z - c) ^ 2 + 2 * c ^ 2 ∂ρ :=
    integral_mono hS.integrable_sq ((hc.integrable_sq.const_mul 2).add (by fun_prop)) fun z => by nlinarith [sq_nonneg (S z - 2 * c)]
  rw [integral_add (hc.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul] at h
  simp_all

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
variable {m : ℕ} (hm : 2 ≤ m) (X : Fin m → Ξ → Observation d)
variable (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν (observationLaw θ))
include hθ hp hm hind hX

/-- Extended-real MSE of the actual floored and clipped ratio. All moments,
conditional means, denominator positivity, and covariance bounds are derived. -/
theorem common_pair_ratio_risk_le (b a) (ha : 0 < a)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b)
    (hfloor : 2 * a ≤ ∫ p, pairPilotNoiseMean θ k hk bar η p ∂μ.prod μ) :
    ∫⁻ z, ENNReal.ofReal
      ((stabilizedRatio C.varianceLower C.varianceUpper a
        (PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNumeratorKernel k hk bar η) X)
        (PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNoiseKernel k hk bar η) X) z -
          θ.variance) ^ 2) ∂(μ.prod μ).prod ν ≤
    ENNReal.ofReal (pairRiskBudget C m k Cp W lam
      (pairPilotVarianceBase θ k hk μ bar η) b a) := by
  let := observationLaw_isProbability C θ hθ
  let S := PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotScoreKernel θ k hk bar η) X
  let D := PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNoiseKernel k hk bar η) X
  let N := PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNumeratorKernel k hk bar η) X
  have hmc := pairPilotCoefficient_measurable μ θ k hk bar η Cp W lam hp
  have hmS : Measurable S := PairUStatistic.fieldPairAverage_measurable _ _
    (rawModelPairScore_measurable θ k hk hmc) X fun i => (hX i).measurable
  have hmD : Measurable D := PairUStatistic.fieldPairAverage_measurable _ _
    (rawModelPairNoise_measurable k hk hmc) X fun i => (hX i).measurable
  have hS : MemLp S 2 _ := PairUStatistic.fieldPairAverage_memLp _
    (pairPilotScoreKernel_memLp μ C θ hθ k hk bar η Cp W lam hp) X hind hX
  have he : N = fun z => S z + θ.variance * D z := by
    funext z
    dsimp [N]
    rw [pairPilotNumeratorKernel_eq_score_add_noise θ]
    exact PairUStatistic.fieldPairAverage_add_smul _ _ _ _ _ _ _
  have hmN : Measurable N := by rw [he]; fun_prop
  have hdif : (fun z => N z - θ.variance * D z) = S := by
    grind
  have hvlo := hθ.2.2.2.2.2.1
  have hr := stabilized_ratio_lintegral_mse_le _ hmN hmD (by grind) (PairUStatistic.fieldPairAverage_memLp _
    (pairPilotNoiseKernel_memLp μ C θ hθ k hk bar η Cp W lam hp) X hind hX)
    ha hvlo hθ.2.2.2.2.2.2.1 (C.varianceLower_pos.le.trans hvlo) hfloor
  have hpoint : ∀ z, N z - θ.variance * D z = S z := by grind
  simp_rw [hpoint] at hr
  have hM := pairPilotAssumptions_meanConditions μ C θ hθ k hk bar η Cp W lam hp
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) (pairPilotScoreMean_abs_bias_le C θ hθ k hk μ bar η Cp lam hM b hresidual) 2
  rw [sq_abs] at hb2
  have hSv := pairPilotScoreEstimate_centered_sq_le μ ν C θ hθ k hk bar η Cp W lam hp hm X hind hX
  have hDv := pairPilotNoiseEstimate_centered_sq_le μ ν C θ hθ k hk bar η Cp W lam hp hm X hind hX
  have hSb := integral_sq_le_twice_centered _ hS
    (∫ p, pairPilotScoreMean θ k hk bar η p ∂μ.prod μ)
  apply hr.trans
  apply ENNReal.ofReal_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

end
end

section
set_option synthInstance.maxHeartbeats 200000
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
include hθ hp

theorem pairPilotVarianceBase_le :
    pairPilotVarianceBase θ k hk μ bar η ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W) := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  have hb := regularPairDesignMeasure_ae_of_supported θ k hk hp.barBound
  have hbar : MemLp bar 2 _ :=
    MemLp.of_bound hp.barMeasurable.aestronglyMeasurable Cp hb
  have hbarE := by
    simpa [mul_comm] using integral_mono_ae hbar.norm.integrable_sq (by fun_prop)
      (hb.mono fun w hw => pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have hnoiseE := PilotFields.joint_energy_le_of_uniform_sections hp.noiseMeasurable (regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseSection)
    (mul_nonneg hp.constantNonnegative hp.budgetNonnegative) (regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseEnergy)
  have hmass := (regularPairDesignMeasure_mass_bounds C θ hθ k hk).2
  have hnoiseU := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hp.constantNonnegative hp.budgetNonnegative)
  unfold pairPilotVarianceBase
  nlinarith
end

def pairFluctuationScale {d } (n k : ℕ) :=
  (Real.sqrt n)⁻¹ + Real.sqrt (k ^ d) / n

theorem pairFluctuationScale_nonneg (n k) :
    0 ≤ pairFluctuationScale (d := d) n k := by unfold pairFluctuationScale; positivity

theorem pairFluctuationScale_sq_lower (n k) (hn : 0 < n) :
    1 / n + k ^ d / n ^ 2 ≤ pairFluctuationScale (d := d) n k ^ 2 := by
  have hk0 : 0 ≤ (k : ℝ) ^ d := by positivity
  have ha : (Real.sqrt n)⁻¹ ^ 2 = 1 / n := by
    simp
  have hb : (Real.sqrt (k ^ d) / n) ^ 2 = k ^ d / n ^ 2 := by
    grind
  have hab : 0 ≤ (Real.sqrt n)⁻¹ * (Real.sqrt (k ^ d) / n) := by positivity
  unfold pairFluctuationScale
  nlinarith

theorem pairEvaluationCoefficient_rate_le (C : ModelConstants d)
    {n m k : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hc : 0 < c)
    (hsize : c * (n : ℝ) ≤ m) :
    pairEvaluationCoefficient C m k ≤
      (C.densityUpper / c + 1 / c ^ 2) * pairFluctuationScale (d := d) n k ^ 2 := by
  have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hm1 : m ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast by omega
  have hmsq : (c * n) ^ 2 ≤ m ^ 2 :=
    by gcongr
  have hden : c ^ 2 * n ^ 2 ≤ 2 * m * (m - 1 : ℕ) := by
    nlinarith
  have hfirst : C.densityUpper / m ≤ C.densityUpper / (c * n) :=
    by gcongr
  have hsecond : k ^ d / (2 * m * (m - 1 : ℕ)) ≤
      k ^ d / (c ^ 2 * n ^ 2) :=
    by gcongr
  have h1 : C.densityUpper / c ≤ C.densityUpper / c + 1 / c ^ 2 := le_add_of_nonneg_right (by positivity)
  have h2 : 1 / c ^ 2 ≤ C.densityUpper / c + 1 / c ^ 2 := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ _ :=
      add_le_add hfirst hsecond
    _ = C.densityUpper / c * (1 / n) +
        1 / c ^ 2 * (k ^ d / n ^ 2) := by ring
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (n : ℝ))
      have hb := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ k ^ d / (n : ℝ) ^ 2)
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairFluctuationScale_sq_lower n k hn) (by positivity)

def pairRateSquaredConstant (C : ModelConstants d) (Cp c a) :=
  2 / a ^ 2 *
    ((4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper) *
      (4 * (C.densityUpper / c + 1 / c ^ 2) * (1 + Cp) ^ 4) +
    (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) *
      (2 * C.densityUpper * (1 + Cp) ^ 4) + C.densityUpper ^ 2 / 2)

theorem pairRateSquaredConstant_pos (C : ModelConstants d)
     (hCp : 0 ≤ Cp) (hc : 0 < c) (ha : 0 < a) :
    0 < pairRateSquaredConstant C Cp c a := by
  have hpp : 0 < C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hEB := responseOperatorEnergyBound_pos C
  unfold pairRateSquaredConstant
  positivity

theorem pairRiskBudget_rate_le (C : ModelConstants d)
    {n m k : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {Cp W lam B b c a : ℝ}
    (hCp : 0 ≤ Cp) (hW : 0 ≤ W) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hc : 0 < c) (ha : 0 < a) (hsize : c * n ≤ m)
    (hlamBudget : lam ≤ Cp ^ 2 * W / n)
    (hBBudget : B ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W)) :
    pairRiskBudget C m k Cp W lam B b a ≤ pairRateSquaredConstant C Cp c a *
      (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W)) ^ 2 := by
  let P := 1 + Cp
  let t := pairFluctuationScale (d := d) n k
  let R := t * (1 + W)
  let E := C.densityUpper / c + 1 / c ^ 2
  let F := 2 * Cp ^ 2 + 2 * Cp * W
  have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hEB := (responseOperatorEnergyBound_pos C).le
  have ht : 0 ≤ t := pairFluctuationScale_nonneg n k
  have hR : 0 ≤ R := by positivity
  have hE : 0 ≤ E := by positivity
  have hF : 0 ≤ F := by positivity
  have hCP : Cp ≤ P ^ 2 := by nlinarith
  have hC2P : Cp ^ 2 ≤ P ^ 2 := by linarith
  have hCW := mul_le_mul_of_nonneg_right hCP hW
  have hF2 : F ^ 2 ≤ 4 * P ^ 4 * (1 + W) ^ 2 := by
    nlinarith
  have hEF : pairEvaluationCoefficient C m k * F ^ 2 ≤ 4 * E * P ^ 4 * R ^ 2 := by
    have h := mul_le_mul (pairEvaluationCoefficient_rate_le (k := k) C hn hm hc hsize) hF2 (sq_nonneg F) (by positivity)
    linarith
  have hBb : B ≤ 2 * C.densityUpper * P ^ 2 * (1 + W) := by
    have h := mul_le_mul_of_nonneg_left (show 2 * Cp ^ 2 + Cp * W ≤ 2 * P ^ 2 * (1 + W) by nlinarith only [hC2P, hCW]) hpp
    linarith
  have hLamSmall : lam ≤ P ^ 2 * W / n := hlamBudget.trans (by gcongr)
  have hLamB : lam * B ≤ 2 * C.densityUpper * P ^ 4 * R ^ 2 := by
    have hW2 : W * (1 + W) ≤ (1 + W) ^ 2 := by linarith
    have ht2 : 1 / n ≤ t ^ 2 := by
      have h := pairFluctuationScale_sq_lower (d := d) n k hn
      have hk0 : 0 ≤ k ^ d / (n : ℝ) ^ 2 := by positivity
      linarith
    calc
      _ ≤ _ := mul_le_mul hLamSmall hBb hB (by positivity)
      _ = 2 * C.densityUpper * P ^ 4 * (W * (1 + W)) * (1 / n) := by ring
      _ ≤ _ := by gcongr
      _ ≤ 2 * C.densityUpper * P ^ 4 * (1 + W) ^ 2 * t ^ 2 := by gcongr
      _ = _ := by ring
  have hA0 : 0 ≤ 4 * responseOperatorEnergyBound C * C.densityUpper +
      8 * C.varianceUpper ^ 2 * C.densityUpper := by positivity
  have hL0 : 0 ≤ 3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2 := by positivity
  have hER := mul_le_mul_of_nonneg_left hEF hA0
  have hLR := mul_le_mul_of_nonneg_left hLamB hL0
  have hsb : b ^ 4 ≤ (b ^ 2 + R) ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg b) (le_add_of_nonneg_right hR) 2
    linarith
  have hCR : 0 ≤ (4 * responseOperatorEnergyBound C * C.densityUpper +
      8 * C.varianceUpper ^ 2 * C.densityUpper) * (4 * E * P ^ 4) +
      (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) *
        (2 * C.densityUpper * P ^ 4) := by positivity
  have hCsb := mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ C.densityUpper ^ 2 / 2)
  have hCsR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (le_add_of_nonneg_left (sq_nonneg b)) 2) hCR
  unfold pairRateSquaredConstant
  rw [mul_assoc _ _ ((b ^ 2 + R) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

section
set_option synthInstance.maxHeartbeats 200000
/-- Proposition `prop:pair-risk`, with the universally valid floor `a=1/4`.
The displayed constant depends only on the model, pilot constant, and fixed
sample fraction. The estimator numerator is the actual observed rank-one form. -/
theorem paper_common_pair_rms [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ ν) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
     (C θ) (hθ : Admissible C θ)
    (k hk bar)
    (η : Ω → Covariate d × Covariate d → PairVector) (Cp W)
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hc : 0 < c)
    (hsize : c * (n : ℝ) ≤ m)
    (hp : PairPilotAssumptions θ k hk μ bar η Cp W (Cp ^ 2 * W / n))
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1)
    (X : Fin m → Ξ → Observation d) (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν (observationLaw θ)) (b)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    (∫⁻ z, ENNReal.ofReal
      ((stabilizedRatio C.varianceLower C.varianceUpper (1 / 4)
        (PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNumeratorKernel k hk bar η) X)
        (PairUStatistic.fieldPairAverage m (k ^ d) (pairPilotNoiseKernel k hk bar η) X) z -
          θ.variance) ^ 2) ∂(μ.prod μ).prod ν) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal (Real.sqrt (pairRateSquaredConstant C Cp c (1 / 4)) *
      (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W))) := by
  have hfloor : 2 * (1 / 4) ≤ ∫ p, pairPilotNoiseMean θ k hk bar η p ∂μ.prod μ := by
    norm_num
    exact pairPilotNoiseMean_denominator_lower C θ hθ k hk μ bar η Cp _ (pairPilotAssumptions_meanConditions μ C θ hθ k hk bar η Cp W _ hp) hfirst
  have hr := common_pair_ratio_risk_le μ ν C θ hθ k hk bar η Cp W _ hp hm X hind hX
    b _ (by norm_num) hresidual hfloor
  have hrate := pairRiskBudget_rate_le (k := k) (b := b) C hn hm hp.constantNonnegative hp.budgetNonnegative
    hp.lamNonnegative (pairPilotVarianceBase_nonneg θ k hk μ bar η)
    hc (by norm_num : (0 : ℝ) < 1 / 4) hsize le_rfl
    (pairPilotVarianceBase_le μ C θ hθ k hk bar η Cp W _ hp)
  have hC0 := (pairRateSquaredConstant_pos C hp.constantNonnegative hc (by norm_num : (0 : ℝ) < 1 / 4)).le
  have hrms := ENNReal.rpow_le_rpow (hr.trans (ENNReal.ofReal_mono hrate)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hC0, Real.sqrt_sq (by
    have ht := pairFluctuationScale_nonneg (d := d) n k
    have hW := hp.budgetNonnegative
    positivity)] at hrms
end

section
set_option synthInstance.maxHeartbeats 200000
def coefficientPairNumeratorKernel (k hk)
    (c : Ω → Covariate d × Covariate d → PairVector) (p : Ω × Ω)
    (z) :=
  sameLabelKernel (regularObservationLabel k hk) z *
    ⟪c p.1 (pairCovariates z), InnerProductSpace.rankOne ℝ
      (pairResponseVector z.1.2 z.2.2) (pairResponseVector z.1.2 z.2.2)
        (c p.2 (pairCovariates z))⟫

theorem coefficientPairNumeratorKernel_measurable [MeasurableSpace Ω]
    (k hk)
    (hmc : Measurable fun z : Ω × Covariate d × Covariate d => c z.1 z.2) :
    Measurable fun z : (Ω × Ω) × Observation d × Observation d =>
      coefficientPairNumeratorKernel k hk c z.1 z.2 := by
  have hm := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun z => pairScoreOperator 0 z.1.2 z.2.2)
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply 0)
    (sameLabelKernel_measurable _
      (regularObservationLabel_measurable k hk))
  change Measurable fun z : (Ω × Ω) × Observation d × Observation d =>
    sameLabelKernel _ z.2 *
      ⟪c z.1.1 _, pairScoreOperator 0 z.2.1.2 z.2.2.2
        _⟫ at hm
  simpa only [coefficientPairNumeratorKernel, pairScoreOperator,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, zero_smul, sub_zero] using hm

def coefficientPairStatistic (C : ModelConstants d) (m k) (hk : 0 < k)
    (c)
    (z : ((Fin m → Observation d) × (Fin m → Observation d)) × (Fin m → Observation d)) :=
  stabilizedRatio C.varianceLower C.varianceUpper (1 / 4)
    (PairUStatistic.fieldPairAverage m (k ^ d) (coefficientPairNumeratorKernel k hk c)
      fun i x => x i)
    (PairUStatistic.fieldPairAverage m (k ^ d) (rawModelPairNoise k hk c)
      fun i x => x i) z

theorem coefficientPairStatistic_measurable (C m k hk) {c }
    (hmc : Measurable fun z : (Fin m → Observation d) × Covariate d × Covariate d => c z.1 z.2) :
    Measurable (coefficientPairStatistic C m k hk c) := stabilizedRatio_measurable C.varianceLower C.varianceUpper _ (PairUStatistic.fieldPairAverage_measurable m (k ^ d)
       (coefficientPairNumeratorKernel_measurable k hk hmc)
      (fun i (x : Fin m → Observation d) => x i) (by fun_prop)) (PairUStatistic.fieldPairAverage_measurable m (k ^ d)
       (rawModelPairNoise_measurable k hk hmc)
      (fun i (x : Fin m → Observation d) => x i) (by fun_prop))

def coefficientPairEstimator (C k hk)
    (c : (Fin _ → Observation d) → Covariate d × Covariate d → PairVector)
    (hmc : Measurable fun z : (Fin (threeBlockSize n) → Observation d) ×
      Covariate d × Covariate d => c z.1 z.2) :=
  threeBlockEstimator _
    (coefficientPairStatistic_measurable C _ k hk hmc)

/-- Independent pilots and evaluation data arise from the original iid sample;
the coefficient field is observable and carries no unknown parameter. -/
theorem coefficientPairEstimator_rms_bound (C θ) (hθ : Admissible C θ) (hn : 6 ≤ n)
    (k hk c hmc bar)
    (η : (Fin _ → Observation d) → Covariate d × Covariate d → PairVector)
    (Cp W b) (heq : c = pairPilotCoefficient bar η)
    (hp : PairPilotAssumptions θ k hk (sampleLaw θ (threeBlockSize n)) bar η
      Cp W (Cp ^ 2 * W / n))
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    meanSquaredRisk (coefficientPairEstimator C k hk c hmc) θ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
        (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W))) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ (threeBlockSize n)
  have h := paper_common_pair_rms _ (sampleLaw θ _)
    C θ hθ k hk bar η Cp W (by omega) (threeBlockSize_two_le hn)
    (by simp) (threeBlockSize_fraction hn) hp hfirst
    (fun i x => x i) (iIndepFun_pi (μ := fun _ : Fin (threeBlockSize n) => observationLaw θ)
    (X := fun _ => id) (by fun_prop)) (measurePreserving_eval fun _ : Fin (threeBlockSize n) => observationLaw θ) b hresidual
  unfold coefficientPairEstimator
  rw [threeBlockEstimator_risk_eq C θ hθ]
  have hnum : coefficientPairNumeratorKernel k hk _ =
      pairPilotNumeratorKernel k hk bar η := rfl
  have hden : rawModelPairNoise k hk _ =
      pairPilotNoiseKernel k hk bar η := rfl
  grind [coefficientPairStatistic]

theorem minimaxRMS_le_of_estimator_rms (C)
    (T : Estimator d n)
    (hT : ∀ θ, Admissible C θ → meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ B) :
    minimaxRMS C n ≤ B := by
  apply (ENNReal.rpow_le_rpow (minimaxRisk_le_worstCaseRisk C T)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
  let φ := ENNReal.orderIsoRpow (1 / 2) (by norm_num)
  change φ (⨆ θ : {θ : RegressionParameter d // Admissible C θ}, meanSquaredRisk T θ.val) ≤ B
  rw [φ.map_iSup]
  exact iSup_le fun θ => hT θ.val θ.property
end

def paperUpperRootReserve (C : ModelConstants d) :=
  (d - 4 * C.smoothness) / (4 * (d + 4))

theorem paperUpperRootReserve_pos (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) : 0 < paperUpperRootReserve C := div_pos (sub_pos.mpr hreg.2) (by positivity)

theorem eventually_paper_allocated_root_noise_bound (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-Real.log x / 2) ≤
      Real.exp (-paperUpperRootReserve C * Real.log x) * paperAllocatedRiskScale C H x := by
  have hlim := tendsto_sqrt_log_div_log.const_mul
    (paperUpperRiskDepthCoefficient C * paperUpperSaddle C)
  simp at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (paperUpperRootReserve_pos C hreg)),
    eventually_paper_allocated_depth_le_width C hreg hH,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x hx hT hL
  have hshift : 0 ≤ paperUpperShift C := by
    exact add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by norm_num) (by linarith [paperUpperEta_pos C])) (paperDegreeSlope_pos C hreg.1).le)
  have hS : allocationWidth (paperUpperSaddle C) (paperUpperShift C) x ≤
      paperUpperSaddle C * Real.sqrt (Real.log x) := by
    unfold allocationWidth
    linarith
  have hm := mul_le_mul_of_nonneg_left (hT.trans hS) (paperUpperRiskDepthCoefficient_pos C hreg.1).le
  have hsmall : paperUpperRiskDepthCoefficient C * paperUpperSaddle C * Real.sqrt (Real.log x) ≤
      paperUpperRootReserve C * Real.log x := by
    rw [← mul_div_assoc] at hx
    exact ((div_lt_iff₀ hL).mp hx).le
  have hgap : 1 / 2 - rateExponent C.smoothness d = 2 * paperUpperRootReserve C := by
    rw [half_minus_rateExponent hreg.1 hreg.2]
    grind [paperUpperRootReserve]
  have hgapL := congrArg (fun t => t * Real.log x) hgap
  unfold paperAllocatedRiskScale
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The true rounded bias squared is controlled by the common scalar risk. -/
theorem paper_allocated_bias_square_bound (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (H x) (hg : paperAllocatedLogSide C H x ≤ 0) :
    (paperAllocatedSide C H x *
      dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x) ^
        (-paperSpatialExponent C)) ^ 2 ≤ paperAllocatedRiskScale C H x := by
  have hs := (dyadicRoundedSide_bounds hg).2
  have hs0 : 0 ≤ paperAllocatedSide C H x := (Real.exp_pos _).le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _)).trans_eq
  rw [dyadicPilotScale_eq_exp C, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have hdepth : Real.log x + paperAllocatedDepth C H x = paperDyadicStep C *
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x := by
    rw [paperAllocatedDepth_eq_level]
    ring
  have hbalance := spatial_balance hreg.1 hreg.2 (Real.log x) (paperAllocatedDepth C H x)
  have hrate := spatial_balance_rate hreg.1 hreg.2 (Real.log x) (paperAllocatedDepth C H x)
  change _ = -rateExponent C.smoothness d * Real.log x -
    2 * (C.smoothness - 1) / (d + 4) * paperAllocatedDepth C H x
  grind [paperAllocatedLogSide, paperSpatialExponent]

theorem pairFluctuationScale_dyadic_eq (hn : 0 < n) (L : ℕ) :
    pairFluctuationScale (d := d) n (2 ^ L) =
      Real.exp (-Real.log n / 2) +
        Real.exp (-Real.log n - d / 2 * (-Real.log 2 * L)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hroot : (Real.sqrt n)⁻¹ = Real.exp (-Real.log n / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR, ← Real.exp_neg]
    ring
  exact congrArg₂ _ hroot (by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_pow, (Real.exp_log hnR).symm,
      ← Real.exp_sub, Real.log_exp]
    ring)

def paperAllocatedMasterConstant (C : ModelConstants d) (B) :=
  B ^ 2 * d + 2 * (1 + Real.exp (d / 2 * Real.log 2))

theorem paperAllocatedMasterConstant_pos (C : ModelConstants d) (B) :
    0 < paperAllocatedMasterConstant C B := by
  unfold paperAllocatedMasterConstant
  positivity

theorem eventually_paper_allocated_fluctuation_bound (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop,
      pairFluctuationScale (d := d) n (2 ^ paperAllocatedFinestLevel C H n) ≤
        (1 + Real.exp (d / 2 * Real.log 2)) * paperAllocatedRiskScale C H n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard C hreg hH), tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_root_noise_bound C hreg hH), eventually_ge_atTop 1] with n hgrid hroot hn
  have hlog : 0 ≤ Real.log n := by positivity
  have hroot' := hroot.trans (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (paperUpperRootReserve_pos C hreg).le) hlog)) (Real.exp_pos _).le)
  have hpair := paper_allocated_pair_noise_bound C hreg H n hgrid.1
  rw [pairFluctuationScale_dyadic_eq (by omega)]
  change _ + Real.exp (-Real.log n - d / 2 *
    dyadicRoundedLogSide _) ≤ _
  linarith

/-- U15 with every bandwidth factor and degree profile explicitly instantiated.
Only the already-derived nonnegative statistical budget W≤1 is needed here. -/
theorem eventually_paper_allocated_master_rate (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) (B) :
    ∀ᶠ n : ℕ in atTop, ∀ W, 0 ≤ W → W ≤ 1 →
      (B * Real.sqrt d * paperAllocatedSide C H n *
        dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n) ^
          (-paperSpatialExponent C)) ^ 2 +
        pairFluctuationScale (d := d) n (2 ^ paperAllocatedFinestLevel C H n) * (1 + W) ≤
      paperAllocatedMasterConstant C B * paperAllocatedRiskScale C H n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard C hreg hH), eventually_paper_allocated_fluctuation_bound C hreg hH] with n hgrid hfl
  intro W hW hW1
  have hmul := mul_le_mul_of_nonneg_left (paper_allocated_bias_square_bound C hreg H n hgrid.1) (by positivity : 0 ≤ B ^ 2 * d)
  have hsq : (B * Real.sqrt d * paperAllocatedSide C H n *
      dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n) ^
        (-paperSpatialExponent C)) ^ 2 =
      B ^ 2 * d * (paperAllocatedSide C H n *
        dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n) ^
          (-paperSpatialExponent C)) ^ 2 := by
    grind
  have hWmul := mul_le_mul_of_nonneg_left (show 1 + W ≤ 2 by linarith) (pairFluctuationScale_nonneg (d := d) n (2 ^ paperAllocatedFinestLevel C H n))
  unfold paperAllocatedMasterConstant
  linarith

theorem paper_allocated_risk_scale_upper (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∃ A, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      paperAllocatedRiskScale C H n ≤ A * paperUpperScale C n := by
  obtain ⟨_, A, _, hA, ha⟩ := paper_allocated_risk_scale_bracket C hreg hH
  use A, hA
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, eventually_ge_atTop _] with n hn hn2
  exact paperUpperScale_eq_rateScale C hn2 ▸ hn.2

theorem paper_upper_sharp_estimator (C)
    (hreg : highSmoothnessRegime C) :
    ∃ K, 0 < K ∧ ∃ n₀, 2 ≤ n₀ ∧
      ∀ (U) (n), n₀ ≤ n → ∃ T : Estimator d n,
        ∀ θ, Admissible (C.withDomain U) θ →
          meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (K * paperUpperScale C n) := by
  obtain ⟨A, Cp, hA, hCp, hp⟩ := uniform_domain_eventually_allocated_pair_pilot_assumptions C hreg
  let C₀ := max 1 (12 * paperPilotMomentFactor (pilotModelConstants C) A)
  let C_D := max 1 (4 * paperDegreeSlope C)
  have hC : 1 ≤ C₀ := le_max_left _ _
  have hD : 1 ≤ C_D := le_max_left _ _
  have hCpos : 0 < C₀ := zero_lt_one.trans_le hC
  have hDpos : 0 < C_D := zero_lt_one.trans_le hD
  have hDβ : 4 * paperDegreeSlope (pilotModelConstants C) ≤ C_D := le_max_right _ _
  have hcoef : 12 * paperPilotMomentFactor _ A ≤ C₀ := le_max_right _ _
  let H := C₀ * C_D
  have hH : 0 < H := mul_pos hCpos hDpos
  obtain ⟨_, B, _, hB, hpop⟩ := uniform_domain_allocated_population_pair_witnesses C hreg hH
  obtain ⟨S, hS, hscale⟩ := paper_allocated_risk_scale_upper C hreg hH
  let K := Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
    paperAllocatedMasterConstant C B * S
  have hall : ∀ᶠ n : ℕ in atTop, ∀ U : ExtensionDomain d,
      ∃ T : Estimator d n, ∀ θ, Admissible (C.withDomain U) θ →
        meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (K * paperUpperScale C n) := by
    filter_upwards [hp C₀ C_D hCpos hDpos, hpop, hscale, (eventually_paperAllocatedPilotBudget_le_one (pilotModelConstants C)
    hreg A C₀ C_D hC hD hDβ hcoef),
      eventually_paper_allocated_master_rate C hreg hH B,
      eventually_ge_atTop _] with n hpn hpopn hscalen hWn hmastern hn6
    intro U
    let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
    let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
    let k := 2 ^ paperAllocatedFinestLevel C H n
    let W := paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n
    let c := dyadicRawCoefficients C (threeBlockSize n) J m
    have hmc : Measurable fun z : (Fin _ → Observation d) ×
        Covariate d × Covariate d => c z.1 z.2 :=
      dyadicRawCoefficients_joint_measurable C _ J m
    use coefficientPairEstimator (C.withDomain U) k (by positivity) c hmc
    intro θ hθ
    let bar := dyadicPopulationCoefficients C θ J m
    let η := dyadicNoiseCoefficients C θ (threeBlockSize n) J m
    have heq : c = pairPilotCoefficient bar η := by
      funext z w
      exact dyadicRawCoefficients_eq_population_add_noise C θ _ J m z w
    have hpr : PairPilotAssumptions θ k (by positivity)
        (sampleLaw θ _) bar η Cp W (Cp ^ 2 * W / n) := by tauto
    have hpopulation := hpopn U θ hθ
    have hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k (by positivity), bar w 0 = 1 :=
      Filter.Eventually.of_forall hpopulation.2.1
    let b := B * Real.sqrt d * paperAllocatedSide C H n *
      dyadicPilotScale d J ^ (-paperSpatialExponent C)
    apply (coefficientPairEstimator_rms_bound _ θ hθ hn6 k
      _ c hmc bar η Cp W b heq hpr hfirst hpopulation.2.2.2).trans
    apply ENNReal.ofReal_mono
    have hm := hmastern W (paperAllocatedPilotBudget_nonneg (pilotModelConstants C) A C₀ C_D n) hWn
    have hPC : 0 ≤ Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) := Real.sqrt_nonneg _
    have hMC := (paperAllocatedMasterConstant_pos C B).le
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hPC
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscalen (mul_nonneg hPC hMC)
      _ = _ := by ring
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hall
  use K, mul_pos (mul_pos
    (Real.sqrt_pos.mpr (pairRateSquaredConstant_pos C hCp.le (by norm_num) (by norm_num)))
    (paperAllocatedMasterConstant_pos C B)) hS, max 2 n₀, le_max_left _ _
  simp_all

theorem paper_upper_sharp (C : ModelConstants d) : UpperSharpClaim C := by
  intro hreg
  obtain ⟨K, hK, n₀, hn₀, hT⟩ := paper_upper_sharp_estimator C hreg
  use K, hK, n₀, hn₀
  intro U n hn
  obtain ⟨T, hr⟩ := hT U n hn
  exact minimaxRMS_le_of_estimator_rms _ T hr

theorem polynomial_bounds_nat_of_rateBracket
    (hk : 0 < kappa) (h : HasNatRateBracket risk lam kappa a Gamma) :
    ∃ c A, 0 < c ∧ 0 < A ∧ ∀ epsilon, 0 < epsilon →
      ∀ᶠ n : ℕ in atTop,
        c*n^(-lam-epsilon) ≤ risk n ∧ risk n ≤ A*n^(-lam) := by
  obtain ⟨c,A,hc,hA,hb⟩ := h
  refine ⟨c,A,hc,hA,fun epsilon he => ?_⟩
  filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually
    (eventually_correction_between_powers kappa a he),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_stretched_log_factor hk (a+Gamma)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn hlow hupp hn1
  have hn0 : 0 < (n : ℝ) := by positivity
  have hp : 0 < Real.exp (-lam*Real.log n) := Real.exp_pos _
  constructor
  · apply le_trans _ hn.1
    rw [rateScale_eq_base_mul_correction]
    have hr : n^(-lam-epsilon) = Real.exp (-lam*Real.log n)*n^(-epsilon) := by
      rw [Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,←Real.exp_add]
      ring
    simp_all
  · apply le_trans hn.2
    rw [rateScale_eq_base_mul_correction,Real.rpow_def_of_pos hn0]
    calc
      _ ≤ A*(Real.exp _*1) := by gcongr
      _ = _ := by ring

theorem paper_main (C : ModelConstants d) : MainBracketClaim C :=
  mainBracketClaim_of_separate_bounds C (paper_upper_sharp C) (paper_lower_sharp C)

theorem paper_exponent_limit (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) :
    Tendsto (fun n => -Real.log (minimaxRMS C n).toReal / Real.log n)
      atTop (𝓝 (rateExponent C.smoothness d)) :=
  paper_exponent_limit_of_mainBracketClaim C hreg (paper_main C)

theorem paper_polynomial_bounds (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) :
    ∃ c A, 0 < c ∧ 0 < A ∧ ∀ epsilon, 0 < epsilon →
      ∀ᶠ n : ℕ in atTop,
        c*n^(-rateExponent C.smoothness d-epsilon) ≤ (minimaxRMS C n).toReal ∧
        (minimaxRMS C n).toReal ≤ A*n^(-rateExponent C.smoothness d) :=
  polynomial_bounds_nat_of_rateBracket (paper_stretchConstant_pos C hreg)
    (hasNatRateBracket_of_mainBracketClaim C hreg (paper_main C))

section
open Matrix
/-- Independence factors arbitrary finite lists of coordinate errors,
including repeated indices grouped into their multiplicities. -/
theorem independent_error_list_moment [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ι → Ω → ℝ) (hind : iIndepFun ε μ)
    (hmeas : ∀ i, AEStronglyMeasurable (ε i) μ) (l : List ι) :
    ∫ ω, (l.map fun i => ε i ω).prod ∂μ =
      ∏ i ∈ l.toFinset, ∫ ω, ε i ω ^ l.count i ∂μ := by
  have hid ω : (l.map fun i => ε i ω).prod = ∏ i : ι, ε i ω ^ l.count i := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ l.toFinset)
    intro i hi hin
    rw [List.count_eq_zero.mpr (by simp_all), pow_zero]
  simp_rw [hid]
  have hiPow : iIndepFun (fun i ω => ε i ω ^ l.count i) μ :=
    hind.comp (fun i x => x ^ l.count i) (by fun_prop)
  rw [hiPow.integral_fun_prod_eq_prod_integral (by fun_prop)]
  symm
  apply Finset.prod_subset (Finset.subset_univ l.toFinset)
  intro i hi hin
  have hn : i ∉ l := by simp_all
  simp only [List.count_eq_zero.mpr hn]
  simp

/-- The four-coordinate moment rule behind the variance of a quadratic
form, derived from actual independence and centered errors. -/
theorem independent_error_fourth_product [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε) (hind : iIndepFun ε μ)
    (hmeas : ∀ i, AEStronglyMeasurable (ε i) μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0) (V : ℝ)
    (hsecond : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = V) (i j k l : ι) :
    ∫ ω, ε i ω * ε j ω * ε k ω * ε l ω ∂μ =
      if i = j then
        if k = l then if i = k then ∫ ω, ε i ω ^ 4 ∂μ else V ^ 2 else 0
      else if i = k ∧ j = l then V ^ 2
      else if i = l ∧ j = k then V ^ 2 else 0 := by
  have he := independent_error_list_moment μ ε hind hmeas [i, j, k, l]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at he
  simp_rw [← mul_assoc] at he
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    subst_vars <;>
    simp_all [pow_two] <;>
    simp_all [eq_comm, pow_two]
  tauto

/-- Fourth-integrable coordinate errors have square-integrable products. -/
theorem independent_error_product_memLp_two {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ε : ι → Ω → ℝ)
    (hε : ∀ i, MemLp (ε i) 4 μ) (i j) :
    MemLp (fun ω => ε i ω * ε j ω) 2 μ := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  convert (hε j).mul (r := 2) (hε i) using 1
  funext ω
  simp [mul_comm]

/-- The actual independent-error covariance rule for quadratic
monomials. Its diagonal coefficient is the variance of the squared
coordinate error, and both crossing pairs contribute `V²`. -/
theorem independent_error_product_covariance [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε) (hind : iIndepFun ε μ) (hε : ∀ i, MemLp (ε i) 4 μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0) (V)
    (hsecond : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = V) (i j k l : ι) :
    covariance (fun ω => ε i ω * ε j ω) (fun ω => ε k ω * ε l ω) μ =
      (if i = k ∧ j = l then
        if i = j then ∫ ω, ε i ω ^ 4 ∂μ - V ^ 2 else V ^ 2 else 0) +
      if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0 := by
  have htwo i : MemLp (ε i) 2 μ := (hε i).mono_exponent (by norm_num)
  have hcov := projection_coordinate_covariance μ _ V htwo hind hmean hsecond
  rw [covariance_eq_sub (independent_error_product_memLp_two μ ε hε i j)
    (independent_error_product_memLp_two μ ε hε k l)]
  simp only [Pi.mul_apply]
  simp_rw [← mul_assoc]
  rw [independent_error_fourth_product μ ε hind (fun i => (hε i).aestronglyMeasurable)
    hmean V hsecond i j k l, hcov i j, hcov k l]
  grind

/-- Full conditional residual-estimator risk inequality from actual
independent centered errors with bounded fourth moments. All primitive
product covariance rules in the earlier variance theorem are discharged. -/
theorem independent_projection_estimator_mse_bound
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hd : 0 < A.trace)
    (f) (ε : ι → Ω → ℝ) (V C₄)
    (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    (hsecond : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = V)
    (hfourth : ∀ i, ∫ ω, ε i ω ^ 4 ∂μ ≤ C₄) :
    ∫ ω, (projectionEstimator A (f + fun i => ε i ω) - V) ^ 2 ∂μ ≤
      (2 * max C₄ (2 * V ^ 2) * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 +
        (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
  have htwo i : MemLp (ε i) 2 μ := (hε i).mono_exponent (by norm_num)
  apply projection_estimator_mse_bound μ A hsym hidem hd f _
    V _ _
    htwo hmean (projection_coordinate_covariance μ _ V htwo hind hmean hsecond)
    (independent_error_product_memLp_two μ ε hε)
    (independent_error_product_covariance μ ε hind hε hmean V hsecond)
  · intro i
    have hf := hfourth i
    have hmax := le_max_left C₄ (2 * V ^ 2)
    nlinarith
  simp
end

section
open Matrix
/-- The half-sample degrees-of-freedom calculation in the projection
upper bound, with separate uniform-size and approximation bounds. -/
theorem projection_half_degrees_risk_algebra {n d e b H V C : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hdegree : n / 2 ≤ d)
    (he : 0 ≤ e) (heH : e ≤ n * H ^ 2) (heb : e ≤ n * b ^ 2)
    (hV : 0 ≤ V) (hC : 0 ≤ C) :
    (2 * C * d + 8 * V * e) / d ^ 2 + (e / d) ^ 2 ≤
      (4 * C + 32 * V * H ^ 2) / n + 4 * b ^ 4 := by
  have hnsq : n ^ 2 ≤ 4 * d ^ 2 := by
    nlinarith
  have hfirst : 2 * C * n * d ≤ 4 * C * d ^ 2 := by
    have hp := mul_nonneg (mul_nonneg hC hd.le) (by positivity)
    nlinarith
  have hsecond1 : 8 * V * n * e ≤ 8 * V * n ^ 2 * H ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left heH (by positivity)
    nlinarith
  have hsecond2 : 8 * V * n ^ 2 * H ^ 2 ≤ 32 * V * d ^ 2 * H ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hnsq (by positivity : 0 ≤ 8 * V * H ^ 2)
    nlinarith
  have hesq : e ^ 2 ≤ n ^ 2 * b ^ 4 := by
    nlinarith
  have hlhs : (2 * C * d + 8 * V * e) / d ^ 2 + (e / d) ^ 2 =
      (2 * C * d + 8 * V * e + e ^ 2) / d ^ 2 := by
    ring
  have hrhs : (4 * C + 32 * V * H ^ 2) / n + 4 * b ^ 4 =
      (4 * C + 32 * V * H ^ 2 + 4 * b ^ 4 * n) / n := by
    field_simp
  rw [hlhs, hrhs]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) hn).mpr
  nlinarith

/-- A uniform coordinate bound controls the residual energy regardless
of the cell approximation or the arrangement of the design points. -/
theorem projection_energy_le_uniform_bound [Fintype ι]
    (A) (hsym : Aᵀ = A) (hidem : A * A = A)
    (f : ι → ℝ) (H) (hH : 0 ≤ H) (hf : ∀ i, |f i| ≤ H) :
    projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * H ^ 2 := by
  apply (projection_energy_le A hsym hidem f).trans
  unfold projectionEnergy dotProduct
  calc
    _ ≤ ∑ _i : ι, H ^ 2 := by
      gcongr with i hi
      have hs := (sq_le_sq₀ (abs_nonneg _) hH).mpr (hf i)
      rw [sq_abs] at hs
      linarith
    _ = _ := by simp

/-- The independent-error residual estimator has conditional risk
`C/n + 4 b^4` when half the sample remains as residual degrees of freedom.
Its approximation and uniform-size hypotheses are about the actual
regression vector, not about estimator risk or variance. -/
theorem independent_projection_half_degrees_mse
     [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hn : 0 < Fintype.card ι)
    (hdegree : (Fintype.card ι : ℝ) / 2 ≤ A.trace)
    (f) (ε : ι → Ω → ℝ) (V C₄ H b) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hf : ∀ i, |f i| ≤ H) (he : projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * b ^ 2)
    (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    (hsecond : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = V)
    (hfourth : ∀ i, ∫ ω, ε i ω ^ 4 ∂μ ≤ C₄) :
    ∫ ω, (projectionEstimator A (f + fun i => ε i ω) - V) ^ 2 ∂μ ≤
      (4 * max C₄ (2 * V ^ 2) + 32 * V * H ^ 2) / Fintype.card ι + 4 * b ^ 4 := by
  have hnreal : (0 : ℝ) < Fintype.card ι := by positivity
  have hd : 0 < A.trace := by linarith
  apply (independent_projection_estimator_mse_bound μ A hsym hidem hd f ε V C₄
    hε hind hmean hsecond hfourth).trans
  exact projection_half_degrees_risk_algebra hnreal hd hdegree
    (projectionEnergy_nonneg _) (projection_energy_le_uniform_bound A hsym hidem f H hH hf) he hV
    (by positivity)
end

section
open Matrix
/-- A uniform stochastic constant depending only on the fixed model. -/
def gridProjectionConstant (C : ModelConstants d) :=
  4 * max C.fourthBound (2 * C.varianceUpper ^ 2) +
    32 * C.varianceUpper * C.holderBound ^ 2

theorem gridProjectionConstant_nonneg (C : ModelConstants d) :
    0 ≤ gridProjectionConstant C := by
  have hV := C.varianceLower_pos.trans C.variance_interval
  unfold gridProjectionConstant
  positivity

end

end NearlyMinimax
