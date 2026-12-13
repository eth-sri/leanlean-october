module

public import NearlyMinimax.PilotAnalyticToStatistics
public import NearlyMinimax.ActualVarianceAllocation
public import NearlyMinimax.CoefficientPairEstimator

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Actual dyadic population bias at the explicit allocation of the paper.
No per-level or total approximation-budget premise is assumed. -/

section
variable {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness) (a offset H n : ℝ) (j : ℕ)

def paperDyadicStep (_C : ModelConstants d) : ℝ := (d : ℝ) * Real.log 2

def paperSpatialExponent : ℝ := (C.smoothness - 1) / (d : ℝ)

def paperDegreeSlope : ℝ := paperSpatialExponent C / paperTau C

def paperDegreeReserve : ℝ :=
  ((anchoredDimension d C.order : ℝ) + 1 / 2) / paperSpatialExponent C

def paperDyadicTerminalLevel : ℕ :=
  terminalAllocationLevel (paperDyadicStep C) a offset H (paperDegreeReserve C) n

def paperDyadicApproximationDegree : ℕ :=
  actualApproximationDegree (paperDyadicStep C) a offset H (paperDegreeSlope C) n j (paperPolynomialDimension C)

theorem paperDyadicStep_pos : 0 < paperDyadicStep C :=
  mul_pos (Nat.cast_pos.mpr C.dimension_pos) (Real.log_pos (by norm_num))

include hs in
theorem paperSpatialExponent_pos :
    0 < paperSpatialExponent C := div_pos (sub_pos.mpr hs) (Nat.cast_pos.mpr C.dimension_pos)

theorem dyadicPilotScale_eq_exp :
    dyadicPilotScale d j = Real.exp (paperDyadicStep C * (j : ℝ)) := by
  have hl : Real.log (dyadicPilotScale d j) = paperDyadicStep C * (j : ℝ) := by
    unfold dyadicPilotScale paperDyadicStep
    rw [Real.log_pow, Real.log_pow]
    ring
  rw [← hl, Real.exp_log (dyadicPilotScale_pos d j)]

theorem dyadic_spatial_weight_eq :
    (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) =
      (dyadicPilotScale d j) ^ (-paperSpatialExponent C) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (dyadicPilotScale_pos d j),
      Real.log_inv]
  unfold dyadicPilotScale paperSpatialExponent
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  congr 1
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  field_simp

theorem exp_negative_nat_eq_pow (τ : ℝ) (m : ℕ) :
    Real.exp (-(m : ℝ) * τ) = (Real.exp (-τ)) ^ m := by
  rw [← Real.exp_nat_mul]
  ring

/-- The actual anchored bias budget is exactly the scalar cell-mass budget. -/
theorem dyadicPopulationBiasBudget_eq_scalar (J : ℕ) (m : ℕ → ℕ) :
    dyadicPopulationBiasBudget C J m =
      (Real.exp (paperDyadicStep C * (J : ℝ))) ^ (-paperSpatialExponent C) +
      ∑ j ∈ Finset.range (J + 1), (Real.exp (paperDyadicStep C * (j : ℝ))) ^ (-paperSpatialExponent C) *
        ((m j : ℝ) + 1) ^ anchoredDimension d C.order * (Real.exp (-paperTau C)) ^ m j := by
  unfold dyadicPopulationBiasBudget
  simp_rw [dyadic_spatial_weight_eq C, dyadicPilotScale_eq_exp C, exp_negative_nat_eq_pow,
    Nat.cast_add, Nat.cast_one]

include hs in
/-- U12 for the actual population-bias budget and its actual floored degree
profile, with all scalar identities supplied by the original model constants. -/
theorem eventually_paper_dyadic_bias_budget
    (ha : 0 < a) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℝ in atTop,
      dyadicPopulationBiasBudget C (paperDyadicTerminalLevel C a offset H n)
        (paperDyadicApproximationDegree C a offset H n) ≤
      B * (dyadicPilotScale d (paperDyadicTerminalLevel C a offset H n)) ^ (-paperSpatialExponent C) := by
  have hθ := paperSpatialExponent_pos C hs
  have hτ := paperTau_pos C
  have hβ := div_pos hθ hτ
  have hτβ : paperTau C * paperDegreeSlope C = paperSpatialExponent C := by
    unfold paperDegreeSlope
    exact mul_div_cancel₀ _ hτ.ne'
  have hθγ : paperSpatialExponent C * paperDegreeReserve C =
      (anchoredDimension d C.order : ℝ) + 1 / 2 := by
    unfold paperDegreeReserve
    exact mul_div_cancel₀ _ hθ.ne'
  let r := anchoredDimension d C.order
  let q := paperPolynomialDimension C
  let δ := paperDyadicStep C
  let γ := paperDegreeReserve C
  let β := paperDegreeSlope C
  let θ := paperSpatialExponent C
  let τ := paperTau C
  have hδ := paperDyadicStep_pos C
  obtain ⟨B, hB, hb⟩ :
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
        (∑ j ∈ Finset.range (terminalAllocationLevel δ a offset H γ x + 1),
          (Real.exp (δ * (j : ℝ))) ^ (-θ) * ((actualApproximationDegree δ a offset H β x j q : ℝ) + 1) ^ r *
            (Real.exp (-τ)) ^ (actualApproximationDegree δ a offset H β x j q)) ≤
          B * (Real.exp (δ * (terminalAllocationLevel δ a offset H γ x : ℝ))) ^ (-θ) := by
    refine ⟨allocationBiasSumConstant r q β θ τ δ,
      allocationBiasSumConstant_pos r q hβ.le hθ hδ, ?_⟩
    filter_upwards [(allocationWidth_tendsto_atTop ha offset).eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_terminal_cell_log_nonneg ha hH offset γ,
      eventually_width_degree_threshold ha hβ offset q] with x hS hLT hdegree
    let J := terminalAllocationLevel δ a offset H γ x
    let S := allocationWidth a offset x
    let ell := Real.log (H * S)
    let T := δ * (J : ℝ) - Real.log x
    let u₀ := -Real.log x + ell - S / 2
    let Kstar := Real.exp (δ * (J : ℝ))
    have hu := (roundedTerminalDepth_bounds hδ hLT).2
    change T ≤ S - ell - γ * Real.log S at hu
    have hz (j : ℕ) : u₀ + (j : ℝ) * δ + S / 2 = allocationLevelPosition δ a offset H x j := by
      unfold allocationLevelPosition
      dsimp [u₀, ell, S]
      ring
    have hbound := floored_raw_allocation_bias_sum_bound (Finset.range (J + 1)) r q
      u₀ δ β θ τ S ell T Kstar (fun j : ℕ => Real.exp (δ * (j : ℝ)))
      hδ hβ.le hθ hτ hS hτβ (Real.exp_pos _) (fun j hj => Real.exp_pos _) (by
        intro j hj
        dsimp [Kstar]
        rw [Real.log_exp, Real.log_exp]
        dsimp [u₀, T]
        ring) (by
          have he : θ * γ * Real.log S = ((r : ℝ) + 1 / 2) * Real.log S := by rw [hθγ]
          nlinarith) (fun j hj =>
        profile_coordinate_order_admissible q hβ.le (by linarith : 0 < S) (by
            change (q : ℝ) + 2 ≤ β * S / 4 at hdegree
            linarith))
    simp_rw [hz] at hbound
    bound
  refine ⟨1 + B, by positivity, ?_⟩
  filter_upwards [hb] with n hn
  rw [dyadicPopulationBiasBudget_eq_scalar, dyadicPilotScale_eq_exp C]
  change (Real.exp (paperDyadicStep C * (paperDyadicTerminalLevel C a offset H n : ℝ))) ^ (-paperSpatialExponent C) +
      _ ≤ (1 + B) * (Real.exp (paperDyadicStep C * (paperDyadicTerminalLevel C a offset H n : ℝ))) ^ (-paperSpatialExponent C)
  exact (add_le_add le_rfl hn).trans_eq (by unfold paperDyadicTerminalLevel; ring)

/-! The original paper's upper allocation constants and exact exponent identities. -/

def paperUpperVarpi : ℝ :=
  ((d : ℝ) - 4 * C.smoothness) / ((d : ℝ) * ((d : ℝ) + 4))

def paperUpperEta : ℝ :=
  2 * ((d : ℝ) + 4 * C.smoothness) / ((d : ℝ) * ((d : ℝ) + 4))

def paperUpperSaddle : ℝ :=
  upperSaddleCoefficient C.smoothness d (paperTau C)

def paperUpperShift : ℝ :=
  1 + 2 * (paperUpperEta C + 2) / paperDegreeSlope C

def paperUpperRiskDepthCoefficient : ℝ :=
  2 * (C.smoothness - 1) / ((d : ℝ) + 4)

theorem paperUpperEta_pos : 0 < paperUpperEta C := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr C.dimension_pos
  have hs := C.smoothness_pos
  unfold paperUpperEta
  positivity

include hs

variable {C}

theorem paperDegreeSlope_pos :
    0 < paperDegreeSlope C := div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)

theorem paperDegreeReserve_pos :
    0 < paperDegreeReserve C := by
  unfold paperDegreeReserve
  exact div_pos (by positivity) (paperSpatialExponent_pos C hs)

end

section
variable (ell : ℝ) {d : ℕ} {C : ModelConstants d} (hs : 1 < C.smoothness)
  (hreg : highSmoothnessRegime C)
include hreg

theorem paperUpperSaddle_pos :
    0 < paperUpperSaddle C := by
  have hs := sub_pos.mpr hreg.1
  have hgap := sub_pos.mpr hreg.2
  have htau := paperTau_pos C
  unfold paperUpperSaddle upperSaddleCoefficient
  positivity

omit hreg
include hs

theorem paperUpperRiskDepthCoefficient_pos : 0 < paperUpperRiskDepthCoefficient C := by
  unfold paperUpperRiskDepthCoefficient
  positivity

omit hs
include hreg

/-- The exact quadratic reserve coefficient, with the original model's tau. -/
theorem paper_upper_saddle_budget_identity :
    paperDegreeSlope C * paperUpperSaddle C ^ 2 / 4 = 2 * paperUpperVarpi C := by
  have hdp : (d : ℝ) + 4 ≠ 0 := by positivity
  have hsp := sub_pos.mpr hreg.1
  have hs := hsp.ne'
  have htau := paperTau_pos C
  have hgap := sub_pos.mpr hreg.2
  unfold paperDegreeSlope paperSpatialExponent paperUpperSaddle upperSaddleCoefficient paperUpperVarpi
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem paper_upper_stretch_identity :
    paperUpperRiskDepthCoefficient C * paperUpperSaddle C =
      stretchConstant C.smoothness d (paperTau C) :=
  upper_saddle_stretchConstant hreg.1 hreg.2 (paperTau_pos C)

omit hreg
include hs

/-- The exact logarithmic gap, rather than an unspecified logarithmic factor. -/
theorem paper_upper_log_power_identity :
    paperUpperRiskDepthCoefficient C * (1 + paperDegreeReserve C) / 2 =
      lowerLogPower C.smoothness d + paperLogGap C := by
  have hcard : (anchoredDimension d C.order : ℝ) = (paperPolynomialDimension C : ℝ) - 1 := by
    unfold anchoredDimension paperPolynomialDimension
    rw [anchoredIndex_card, Nat.cast_sub (Nat.succ_le_of_lt (Nat.choose_pos (by omega))), Nat.cast_one]
  unfold paperUpperRiskDepthCoefficient paperDegreeReserve paperSpatialExponent lowerLogPower paperLogGap
  grind

omit hs
include hreg

/-- Logarithm of the original spatial variance reserve. -/
theorem paper_spatial_reserve_identity
    {L T : ℝ} :
    2 * spatialBalanceLog C.smoothness d L T + 2 / (d : ℝ) * (L + T) =
      -2 * paperUpperVarpi C * L + paperUpperEta C * T := by
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  unfold spatialBalanceLog paperUpperVarpi paperUpperEta
  field_simp
  ring

/-! The actual finest dyadic bandwidth and its one-cell rounding loss. -/

def dyadicLevelFromLogSide : ℕ := Nat.ceil (-ell / Real.log 2)

def dyadicRoundedLogSide : ℝ := -Real.log 2 * (dyadicLevelFromLogSide ell : ℝ)

def dyadicRoundedSide : ℝ := Real.exp (dyadicRoundedLogSide ell)

end

section
variable {ell d : ℝ} (hell : ell ≤ 0)
include hell in
theorem dyadicRoundedLogSide_bounds :
    ell - Real.log 2 < dyadicRoundedLogSide ell ∧ dyadicRoundedLogSide ell ≤ ell := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr hell) hl.le)) hl
  have hhi := mul_le_mul_of_nonneg_right (Nat.le_ceil (-ell / Real.log 2)) hl.le
  rw [div_mul_cancel₀ _ hl.ne'] at hhi
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at hlo
  unfold dyadicRoundedLogSide dyadicLevelFromLogSide
  grind

theorem dyadicRoundedSide_eq_inv_pow (ell : ℝ) :
    dyadicRoundedSide ell = ((2 : ℝ) ^ dyadicLevelFromLogSide ell)⁻¹ := by
  unfold dyadicRoundedSide dyadicRoundedLogSide
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

include hell

theorem dyadicRoundedSide_bounds :
    Real.exp ell / 2 < dyadicRoundedSide ell ∧ dyadicRoundedSide ell ≤ Real.exp ell := by
  obtain ⟨hlo, hhi⟩ := dyadicRoundedLogSide_bounds hell
  constructor
  · have h := Real.exp_lt_exp.mpr hlo
    rw [Real.exp_sub, Real.exp_log (by norm_num)] at h
    exact h
  · exact Real.exp_le_exp.mpr hhi

theorem dyadicRounded_noise_bound (hd : 0 ≤ d) (L : ℝ) :
    Real.exp (-L - d / 2 * dyadicRoundedLogSide ell) ≤
      Real.exp (d / 2 * Real.log 2) * Real.exp (-L - d / 2 * ell) := by
  have hm := mul_le_mul_of_nonneg_left (dyadicRoundedLogSide_bounds hell).1.le (by positivity : 0 ≤ d / 2)
  rw [← Real.exp_add]
  bound

omit hell

end

/-! The paper's actual terminal depth, finest dyadic grid and spatial risk scale. -/

section
variable {d : ℕ} (C : ModelConstants d) (H x : ℝ)

def paperAllocatedDepth : ℝ :=
  roundedTerminalDepth (paperDyadicStep C) (Real.log x)
    (candidateTerminalDepth (paperUpperSaddle C) (paperUpperShift C) H (paperDegreeReserve C) x)

def paperAllocatedLogSide : ℝ :=
  spatialBalanceLog C.smoothness d (Real.log x) (paperAllocatedDepth C H x)

def paperAllocatedFinestLevel : ℕ :=
  dyadicLevelFromLogSide (paperAllocatedLogSide C H x)

def paperAllocatedSide : ℝ :=
  dyadicRoundedSide (paperAllocatedLogSide C H x)

def paperAllocatedRiskScale : ℝ :=
  Real.exp (-rateExponent C.smoothness d * Real.log x -
    paperUpperRiskDepthCoefficient C * paperAllocatedDepth C H x)

theorem paperAllocatedDepth_eq_level :
    paperAllocatedDepth C H x = paperDyadicStep C *
      (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) - Real.log x := rfl

end

section
variable {d : ℕ} {C : ModelConstants d} (hreg : highSmoothnessRegime C) {H : ℝ}
  (hH : 0 < H)
include hreg hH

theorem eventually_paper_allocated_depth_le_width :
    ∀ᶠ x : ℝ in atTop, paperAllocatedDepth C H x ≤
      allocationWidth (paperUpperSaddle C) (paperUpperShift C) x := by
  have hw := allocationWidth_tendsto_atTop (paperUpperSaddle_pos hreg) (paperUpperShift C)
  filter_upwards [hw.eventually (eventually_ge_atTop (2 : ℝ)),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg (paperUpperSaddle_pos hreg) hH
      (paperUpperShift C) (paperDegreeReserve C)] with x hS hHS hLT
  have ht := (roundedTerminalDepth_bounds (paperDyadicStep_pos C) hLT).2
  have hlogH :=
    Real.log_nonneg hHS
  have hm := mul_nonneg (paperDegreeReserve_pos hreg.1).le (Real.log_nonneg (by linarith only [hS]))
  unfold candidateTerminalDepth at ht
  exact ht.trans (by linarith)

/-- The actual finest pair grid refines the allocated terminal pilot grid. -/
theorem eventually_paper_allocated_grid_guard :
    ∀ᶠ x : ℝ in atTop,
      paperAllocatedLogSide C H x ≤ 0 ∧
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x ≤
        paperAllocatedFinestLevel C H x := by
  filter_upwards [(allocationWidth_tendsto_atTop (paperUpperSaddle_pos hreg) (paperUpperShift C)).eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_paper_allocated_depth_le_width hreg hH] with x hS hL hT
  have hb := quadratic_allocation_budget (paperDegreeSlope_pos hreg.1)
    (show 0 ≤ paperUpperEta C + 2 by linarith only [paperUpperEta_pos C])
    (show 0 ≤ allocationWidth (paperUpperSaddle C) (paperUpperShift C) x by positivity)
    (show allocationWidth (paperUpperSaddle C) (paperUpperShift C) x =
      paperUpperSaddle C * Real.sqrt (Real.log x) -
        (1 + 2 * (paperUpperEta C + 2) / paperDegreeSlope C) by rfl)
  have hbase : paperDegreeSlope C * (paperUpperSaddle C * Real.sqrt (Real.log x)) ^ 2 / 4 =
      2 * paperUpperVarpi C * Real.log x := by
    rw [mul_pow, Real.sq_sqrt hL]
    trans (paperDegreeSlope C * paperUpperSaddle C ^ 2 / 4) * Real.log x
    · ring
    rw [paper_upper_saddle_budget_identity hreg]
  rw [hbase] at hb
  have hm := mul_le_mul_of_nonneg_left hT (paperUpperEta_pos C).le
  have hquad : 0 ≤ paperDegreeSlope C *
      (allocationWidth (paperUpperSaddle C) (paperUpperShift C) x) ^ 2 / 4 := div_nonneg (mul_nonneg (paperDegreeSlope_pos hreg.1).le (sq_nonneg _)) (by norm_num)
  have hn : -2 * paperUpperVarpi C * Real.log x +
      paperUpperEta C * paperAllocatedDepth C H x ≤ 0 := by
    bound
  rw [← paper_spatial_reserve_identity hreg] at hn
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr C.dimension_pos
  have hlevel : Real.log x + paperAllocatedDepth C H x =
      paperDyadicStep C * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) := by
    rw [paperAllocatedDepth_eq_level]
    ring
  rw [hlevel] at hn
  have hlog : 2 / (d : ℝ) * (paperDyadicStep C *
      (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ)) =
      2 * (Real.log 2 * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ)) := by
    unfold paperDyadicStep
    field_simp
  rw [hlog] at hn
  have hg : paperAllocatedLogSide C H x + Real.log 2 *
      (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) ≤ 0 := by
    change spatialBalanceLog C.smoothness d (Real.log x) (paperAllocatedDepth C H x) + _ ≤ 0
    linarith
  have hnonneg : 0 ≤ Real.log 2 *
      (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) :=
    mul_nonneg (Real.log_pos (by norm_num)).le (Nat.cast_nonneg _)
  exact ⟨by linarith, by
    let ell := paperAllocatedLogSide C H x
    have hj : ((paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x) : ℝ) ≤ -ell / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
    exact_mod_cast hj.trans (Nat.le_ceil (-ell / Real.log 2))⟩

/-! Bias and sample noise at the original allocated and rounded bandwidth. -/

variable (C)

def paperUpperRootReserve : ℝ :=
  ((d : ℝ) - 4 * C.smoothness) / (4 * ((d : ℝ) + 4))

omit hH in
theorem paperUpperRootReserve_pos : 0 < paperUpperRootReserve C := by
  exact div_pos (sub_pos.mpr hreg.2) (mul_pos (by norm_num) (by positivity))

theorem eventually_paper_allocated_root_noise_bound :
    ∀ᶠ x : ℝ in atTop, Real.exp (-Real.log x / 2) ≤
      Real.exp (-paperUpperRootReserve C * Real.log x) * paperAllocatedRiskScale C H x := by
  have hlim := tendsto_sqrt_log_div_log.const_mul
    (paperUpperRiskDepthCoefficient C * paperUpperSaddle C)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (paperUpperRootReserve_pos C hreg)),
    eventually_paper_allocated_depth_le_width hreg hH,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hT hL
  have hshift : 0 ≤ paperUpperShift C := by
    unfold paperUpperShift
    exact add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by norm_num) (by linarith only [paperUpperEta_pos C]))
        (paperDegreeSlope_pos hreg.1).le)
  have hS : allocationWidth (paperUpperSaddle C) (paperUpperShift C) x ≤
      paperUpperSaddle C * Real.sqrt (Real.log x) := by
    unfold allocationWidth
    linarith only [hshift]
  have hm := mul_le_mul_of_nonneg_left (hT.trans hS) (paperUpperRiskDepthCoefficient_pos hreg.1).le
  have hsmall : paperUpperRiskDepthCoefficient C * paperUpperSaddle C * Real.sqrt (Real.log x) ≤
      paperUpperRootReserve C * Real.log x := by
    rw [← mul_div_assoc] at hx
    exact ((div_lt_iff₀ hL).mp hx).le
  have hgap : 1 / 2 - rateExponent C.smoothness d = 2 * paperUpperRootReserve C := by
    rw [half_minus_rateExponent hreg.1 hreg.2]
    unfold paperUpperRootReserve
    have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring
  have hgapL := congrArg (fun t : ℝ => t * Real.log x) hgap
  unfold paperAllocatedRiskScale
  rw [← Real.exp_add]
  bound

omit hH

/-! The actual master pair-risk expression at the paper's rounded allocation. -/

omit hreg

def paperAllocatedMasterConstant (C : ModelConstants d) (B : ℝ) : ℝ :=
  B ^ 2 * (d : ℝ) + 2 * (1 + Real.exp ((d : ℝ) / 2 * Real.log 2))

theorem paperAllocatedMasterConstant_pos (B : ℝ) :
    0 < paperAllocatedMasterConstant C B := by
  unfold paperAllocatedMasterConstant
  positivity

include hreg hH

theorem eventually_paper_allocated_fluctuation_bound :
    ∀ᶠ n : ℕ in atTop,
      pairFluctuationScale (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n) ≤
        (1 + Real.exp ((d : ℝ) / 2 * Real.log 2)) * paperAllocatedRiskScale C H n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard hreg hH), tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_root_noise_bound C hreg hH), eventually_ge_atTop (1 : ℕ)] with n hgrid hroot hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hroot' := hroot.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (paperUpperRootReserve_pos C
      hreg).le) hlog)) (Real.exp_pos _).le)
  have hpair :
      Real.exp (-Real.log n - (d : ℝ) / 2 * dyadicRoundedLogSide (paperAllocatedLogSide C H n)) ≤
        Real.exp ((d : ℝ) / 2 * Real.log 2) * paperAllocatedRiskScale C H n := by
    have h := dyadicRounded_noise_bound hgrid.1 (Nat.cast_nonneg d) (Real.log n)
    rw [paperAllocatedLogSide, spatial_balance_rate hreg.1 hreg.2] at h
    exact h
  have pairFluctuationScale_dyadic_eq (L : ℕ) :
      pairFluctuationScale (d := d) n ((2 : ℕ) ^ L) =
        Real.exp (-Real.log n / 2) +
          Real.exp (-Real.log n - (d : ℝ) / 2 * (-Real.log 2 * (L : ℝ))) := by
    have hn : 0 < n := (by omega : 0 < n)
    have hnR : 0 < (n : ℝ) := by positivity
    have hroot : (Real.sqrt (n : ℝ))⁻¹ = Real.exp (-Real.log n / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR, ← Real.exp_neg]
      ring
    apply congrArg₂ (· + ·) hroot
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_pow]
    rw [show (n : ℝ) = Real.exp (Real.log n) from (Real.exp_log hnR).symm,
      ← Real.exp_sub, Real.log_exp]
    ring
  rw [pairFluctuationScale_dyadic_eq]
  change _ + Real.exp (-Real.log n - (d : ℝ) / 2 *
    dyadicRoundedLogSide (paperAllocatedLogSide C H n)) ≤ _
  linarith

/-- U15 with every bandwidth factor and degree profile explicitly instantiated.
Only the already-derived nonnegative statistical budget W≤1 is needed here. -/
theorem eventually_paper_allocated_master_rate
    (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℝ, 0 ≤ W → W ≤ 1 →
      (B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
        (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^
          (-paperSpatialExponent C)) ^ 2 +
        pairFluctuationScale (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n) * (1 + W) ≤
      paperAllocatedMasterConstant C B * paperAllocatedRiskScale C H n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard hreg hH), eventually_paper_allocated_fluctuation_bound C hreg hH] with n hgrid hfl
  intro W hW hW1
  have hb :
      (paperAllocatedSide C H n *
        (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^
          (-paperSpatialExponent C)) ^ 2 ≤ paperAllocatedRiskScale C H n := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le (dyadicRoundedSide_bounds hgrid.1).2 2
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq
    rw [dyadicPilotScale_eq_exp C, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    unfold paperAllocatedRiskScale
    congr 1
    have hdepth : Real.log n + paperAllocatedDepth C H n = paperDyadicStep C *
        (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n : ℝ) := by
      rw [paperAllocatedDepth_eq_level]
      ring
    have hbalance := spatial_balance hreg.1 hreg.2 (Real.log n) (paperAllocatedDepth C H n)
    have hrate := spatial_balance_rate hreg.1 hreg.2 (Real.log n) (paperAllocatedDepth C H n)
    change _ = -rateExponent C.smoothness d * Real.log n -
      2 * (C.smoothness - 1) / ((d : ℝ) + 4) * paperAllocatedDepth C H n
    unfold paperAllocatedLogSide paperSpatialExponent
    grind
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B ^ 2 * (d : ℝ))
  have hsq : (B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
      (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^
        (-paperSpatialExponent C)) ^ 2 =
      (B ^ 2 * (d : ℝ)) * (paperAllocatedSide C H n *
        (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^
          (-paperSpatialExponent C)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  rw [← hsq] at hmul
  have hWmul := mul_le_mul_of_nonneg_left (show 1 + W ≤ 2 by linarith only [hW1])
    (pairFluctuationScale_nonneg (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n))
  unfold paperAllocatedMasterConstant
  linarith

theorem paper_allocated_risk_scale_upper :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      paperAllocatedRiskScale C H n ≤ A * paperUpperScale C n := by
  obtain ⟨_, A, _, hA, ha⟩ :
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
        A * Real.exp (-rateExponent C.smoothness d * Real.log x -
          stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log x) +
          (lowerLogPower C.smoothness d + paperLogGap C) * Real.log (Real.log x)) ≤
            paperAllocatedRiskScale C H x ∧
        paperAllocatedRiskScale C H x ≤ B * Real.exp (-rateExponent C.smoothness d * Real.log x -
          stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log x) +
          (lowerLogPower C.smoothness d + paperLogGap C) * Real.log (Real.log x)) := by
    obtain ⟨A, B, hA, hB, hb⟩ := rounded_upper_saddle_scale_bracket
      (paperUpperSaddle_pos hreg) hH (paperDyadicStep_pos C)
      (paperUpperShift C) (paperDegreeReserve C) (rateExponent C.smoothness d)
      (paperUpperRiskDepthCoefficient_pos hreg.1).le
    refine ⟨A, B, hA, hB, ?_⟩
    simpa only [paperAllocatedRiskScale, paperAllocatedDepth, ← mul_assoc,
      paper_upper_stretch_identity hreg, paper_upper_log_power_identity hreg.1] using hb
  refine ⟨A, hA, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  rw [paperUpperScale_eq_rateScale C hn2]
  exact hn.2

end

/-! The actual floored degrees satisfy the factorial-lift sample guards.
The polynomial coordinate cost is the exact binomial feature dimension. -/

section
variable {d : ℕ} (C : ModelConstants d) (A Λ : ℝ) (hs : 1 < C.smoothness) (a offset H : ℝ)
  (ha : 0 < a) (hH : 0 < H) (n : ℝ) (j : ℕ)

theorem paperPolynomialDimension_eq_anchoredDimension_add_one :
    paperPolynomialDimension C = anchoredDimension d C.order + 1 := by
  unfold paperPolynomialDimension anchoredDimension
  rw [anchoredIndex_card]
  have hp : 0 < (d + C.order).choose d := Nat.choose_pos (by omega)
  omega

def paperDyadicTotalDegree : ℕ :=
  paperDyadicApproximationDegree C a offset H n j + anchoredDimension d C.order + 1

include hs ha

variable {a}

/-- Eventually the coordinate subtraction has no truncation: the actual total
lift degree is exactly the floor of the quadratic profile at every level. -/
theorem eventually_paper_total_degree_eq_floor :
    ∀ᶠ n : ℝ in atTop, ∀ j : ℕ,
      paperDyadicTotalDegree C a offset H n j =
      Nat.floor (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset H n j)) := by
  have hβ : 0 < paperDegreeSlope C := div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)
  filter_upwards [eventually_width_degree_threshold ha hβ offset (paperPolynomialDimension C),
    (allocationWidth_tendsto_atTop ha offset).eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn hS
  intro j
  have hq : paperPolynomialDimension C ≤ Nat.floor
      (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset H n j)) :=
    profile_coordinate_order_admissible _ hβ.le hS (by linarith)
  unfold paperDyadicTotalDegree paperDyadicApproximationDegree actualApproximationDegree allocatedApproximationDegree
  rw [Nat.add_assoc, ← paperPolynomialDimension_eq_anchoredDimension_add_one]
  omega

include hH

variable {H}

/-- The exact lift degrees have the paper's uniform logarithmic growth. -/
theorem eventually_paper_total_degree_log_bound :
    ∀ᶠ n : ℝ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      (paperDyadicTotalDegree C a offset H n j : ℝ) ≤
        allocationDegreeCoefficient a (paperDegreeSlope C) * (Real.log n) ^ (3 / 2 : ℝ) := by
  have hβ := (div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)).le
  have hγ : 0 ≤ paperDegreeReserve C := by
    unfold paperDegreeReserve
    exact div_nonneg (by positivity) (paperSpatialExponent_pos C hs).le
  let β := (paperSpatialExponent C) / (paperTau C)
  let z := allocationLevelPosition (paperDyadicStep C) a offset H
  have hb :
      ∀ᶠ x : ℝ in atTop, ∀ j ∈ (fun n => Finset.range (terminalAllocationLevel (paperDyadicStep C) a offset H
          (paperDegreeReserve C) n +
          1)) x,
        (Nat.floor (β * quadraticProfile (allocationWidth a offset x) (z x j)) : ℝ) ≤
          allocationDegreeCoefficient a β * (Real.log x) ^ (3 / 2 : ℝ) := by
    filter_upwards [eventually_allocationWidth_comparable ha offset, (eventually_actual_allocation_level_range
      (paperDyadicStep_pos C) ha hH hγ offset)] with x hx hz
    intro j hj
    have hS :=
      (mul_pos (by positivity : 0 < a / 2) (Real.sqrt_pos.2 (by linarith : 0 < Real.log x))).trans_le hx.2.1
    have hQ : 0 ≤ quadraticProfile (allocationWidth a offset x) (z x j) :=
      (by positivity : (0 : ℝ) ≤ allocationWidth a offset x / 4).trans (quadraticProfile_lower hS)
    have hf := Nat.floor_le (mul_nonneg hβ hQ)
    have hm := mul_le_mul_of_nonneg_left
      (quadraticProfile_degree_scale_bound hx.1 (by positivity : 0 < a / 2)
        (by positivity : 0 ≤ 2 * a) hx.2.1 hx.2.2 (hz j hj).1 (hz j hj).2) hβ
    unfold allocationDegreeCoefficient
    linarith
  filter_upwards [eventually_paper_total_degree_eq_floor C hs offset H ha, hb] with n he hn
  intro j hj
  rw [he]
  exact hn j (Finset.mem_range.mpr (by change j < paperDyadicTerminalLevel C a offset H n + 1; omega))

/-- Every fixed positive sample fraction dominates all actual lift degrees. -/
theorem eventually_paper_total_degree_lt_fraction
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      (paperDyadicTotalDegree C a offset H n j : ℝ) < ε * n := by
  filter_upwards [eventually_paper_total_degree_log_bound C hs offset ha hH,
    eventually_log_power_lt_sample (3 / 2) (allocationDegreeCoefficient a (paperDegreeSlope C)) hε]
    with n hn he
  grind

/-- The actual two-pilot split permits the exact factorial lifts and the
variance denominator Λ=N/2, uniformly over every allocated level. -/
theorem eventually_paper_degree_three_block_guards :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      paperDyadicTotalDegree C a offset H n j ≤ threeBlockSize n ∧
      0 < (threeBlockSize n : ℝ) / 2 ∧
      (threeBlockSize n : ℝ) / 2 ≤
        (threeBlockSize n : ℝ) - (paperDyadicTotalDegree C a offset H n j : ℝ) + 1 := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      (paperDyadicTotalDegree C a offset H n j : ℝ) < (1 / 8 : ℝ) * n :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_paper_total_degree_lt_fraction C hs offset ha hH (by norm_num))
  filter_upwards [hb, eventually_ge_atTop (6 : ℕ)] with n hn h6
  intro j hj
  have hm := threeBlockSize_fraction h6
  have hd := hn j hj
  have hhalf : (paperDyadicTotalDegree C a offset H n j : ℝ) ≤ (threeBlockSize n : ℝ) / 2 := by
    linarith
  have hmpos : 0 < (threeBlockSize n : ℝ) := by
    grind
  refine ⟨?_, by positivity, by linarith⟩
  exact_mod_cast (hhalf.trans (by linarith : (threeBlockSize n : ℝ) / 2 ≤ threeBlockSize n))

/-! The genuine factorial-pilot envelope is bounded by the scalar allocation.
Every degree and sample-denominator guard follows from the actual paper profile. -/

def paperPilotMomentFactor : ℝ :=
  A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
    preconditionedPilotMomentConstant C C.order)

omit hs ha hH

theorem paperPilotMomentFactor_nonneg :
    0 ≤ paperPilotMomentFactor C A := by
  unfold paperPilotMomentFactor
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)

theorem dyadicPilotSeries_eq_factorialSeries (m : ℕ) :
    dyadicPilotSeries C A Λ j m = factorialSeries (m + anchoredDimension d C.order + 1)
      (paperPilotMomentFactor C A * dyadicPilotScale d j / Λ) := by
  unfold dyadicPilotSeries factorialSeries paperPilotMomentFactor
  simpa only [mul_assoc] using (Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ((k + 1).factorial : ℝ) *
      (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
        preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (k + 1))
    (m + anchoredDimension d C.order + 1))

theorem factorialSeries_mono_argument (D : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    factorialSeries D x ≤ factorialSeries D y := by
  unfold factorialSeries
  gcongr

/-- A genuine pilot block denominator and a fixed model constant dominate the
actual raw-feature moment argument. -/
theorem paper_pilot_series_argument_le
    {n Λ C₀ : ℝ} (hn : 0 < n) (hΛ : n / 12 ≤ Λ)
    (hC : 12 * paperPilotMomentFactor C A ≤ C₀) (j : ℕ) :
    paperPilotMomentFactor C A * dyadicPilotScale d j / Λ ≤ C₀ * dyadicPilotScale d j / n := by
  have hk := (dyadicPilotScale_pos d j).le
  have hCpos := (mul_nonneg (by norm_num) (paperPilotMomentFactor_nonneg C A)).trans hC
  apply (div_le_div_iff₀ ((div_pos hn (by norm_num)).trans_le hΛ) hn).mpr
  have hm := mul_le_mul_of_nonneg_right hC hk
  have hnΛ := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hCpos hk)
  nlinarith

include hs

/-- Uniform comparison of the actual maximum series on the actual three-block
pilot sample with the scalar maximum at H=C₀ C_D. -/
theorem eventually_paper_dyadic_series_envelope_le
    {A a offset C₀ C_D : ℝ}
    (ha : 0 < a) (hC : 0 < C₀) (hD : 0 < C_D)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    ∀ᶠ n : ℕ in atTop,
      dyadicSeriesEnvelope C A ((threeBlockSize n : ℝ) / 2)
        (paperDyadicTerminalLevel C a offset (C₀ * C_D) n)
        (paperDyadicApproximationDegree C a offset (C₀ * C_D) n) ≤
      actualVarianceMaximum (paperDyadicStep C) a offset C₀ C_D (paperDegreeReserve C) (paperDegreeSlope C) n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_total_degree_eq_floor C hs offset (C₀ * C_D) ha), tendsto_natCast_atTop_atTop.eventually
      ((allocationWidth_tendsto_atTop ha offset).eventually (eventually_gt_atTop (0 : ℝ))), eventually_ge_atTop (6 : ℕ)] with n hd hS h6
  have hn : (0 : ℝ) < n := by positivity
  have hΛ : (n : ℝ) / 12 ≤ (threeBlockSize n : ℝ) / 2 := by linarith [threeBlockSize_fraction h6]
  unfold dyadicSeriesEnvelope
  apply Finset.sup'_le
  intro j _
  have paper_pilot_series_weight_le_profile :
      dyadicPilotSeries C A ((↑(threeBlockSize n)) / 2) j.val (paperDyadicApproximationDegree C a offset (C₀ * C_D)
        (↑n) j.val) *
          max 1 (((↑(threeBlockSize n)) / 2) / dyadicPilotScale d j.val) ≤
        profileVarianceWeight C₀ C_D (paperDegreeSlope C) (allocationWidth a offset (↑n))
          (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) (↑n) j.val) := by
    rw [actual_profileVarianceWeight_eq_cell_weight hC hD hn hS, ← dyadicPilotScale_eq_exp,
        dyadicPilotSeries_eq_factorialSeries]
    have hΛpos := (div_pos hn (by norm_num)).trans_le hΛ
    have hseries := factorialSeries_mono_argument
      (paperDyadicTotalDegree C a offset (C₀ * C_D) (↑n) j.val)
        (div_nonneg (mul_nonneg (paperPilotMomentFactor_nonneg C A) (dyadicPilotScale_pos _ _).le) hΛpos.le)
      (paper_pilot_series_argument_le C A hn hΛ hcoef j.val)
    rw [(hd j.val)] at hseries
    change factorialSeries (paperDyadicTotalDegree C a offset (C₀ * C_D) (↑n) j.val) _ * _ ≤ _
    rw [(hd j.val)]
    refine mul_le_mul hseries (max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (dyadicPilotScale_pos _ _).le))
      (by positivity) (factorialSeries_nonneg _
        (div_nonneg (mul_nonneg hC.le (dyadicPilotScale_pos _ _).le) hn.le))
    have hm : threeBlockSize n ≤ n := by unfold threeBlockSize; omega
    have hmR : (threeBlockSize n : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  apply paper_pilot_series_weight_le_profile.trans
  unfold actualVarianceMaximum
  exact Finset.le_sup' (s := Finset.range
    (terminalAllocationLevel (paperDyadicStep C) a offset (C₀ * C_D) (paperDegreeReserve C) n + 1))
    (b := j.val) (fun i : ℕ => profileVarianceWeight C₀ C_D (paperDegreeSlope C) (allocationWidth a offset n)
      (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) n i)) (Finset.mem_range.mpr j.isLt)

end

/-! The true statistical multilevel variance budget at the original allocation
converges to zero. Its maximum factorial series is never assumed bounded. -/

variable {d : ℕ} (C : ModelConstants d) (hreg : highSmoothnessRegime C) (A C₀ C_D : ℝ)
  (hC : 1 ≤ C₀) (hD : 1 ≤ C_D) (hDβ : 4 * paperDegreeSlope C ≤ C_D)
  (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) (n : ℕ)

def paperAllocatedPilotSeries : ℝ :=
  dyadicSeriesEnvelope C A ((threeBlockSize n : ℝ) / 2)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)

def paperAllocatedPilotBudget : ℝ :=
  dyadicMultilevelBudget (paperAllocatedPilotSeries C A C₀ C_D n)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperAllocatedFinestLevel C (C₀ * C_D) n)

theorem paperAllocatedPilotBudget_nonneg : 0 ≤ paperAllocatedPilotBudget C A C₀ C_D n := by
  unfold paperAllocatedPilotBudget dyadicMultilevelBudget paperAllocatedPilotSeries
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (dyadicSeriesEnvelope_nonneg C A (by positivity) _ _)

include hreg hC hD hcoef

/-- The actual pilot variance budget is eventually dominated by the scalar
variance reserve, with the true finest-grid rounding supplied explicitly. -/
theorem eventually_paperAllocatedPilotBudget_le_scalar :
    ∀ᶠ n : ℕ in atTop,
      paperAllocatedPilotBudget C A C₀ C_D n ≤
      actualAllocationVarianceRatio (paperDyadicStep C) (paperUpperSaddle C) (paperUpperShift C)
        C₀ C_D (paperDegreeReserve C) (paperDegreeSlope C) (paperUpperEta C) (paperUpperVarpi C) n := by
  have hH := mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hD)
  filter_upwards [eventually_paper_dyadic_series_envelope_le C hreg.1 (paperUpperSaddle_pos hreg)
    (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hD) hcoef, tendsto_natCast_atTop_atTop.eventually
        ((eventually_paper_allocated_grid_guard hreg hH).mono fun _ h => h.1)] with n hseries hside
  have hsquare := pow_le_pow_left₀ (Real.exp_pos _).le (dyadicRoundedSide_bounds hside).2 2
  have hj : ((2 : ℝ) ^ paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) ^ 2 =
      Real.exp (2 / (d : ℝ) * (Real.log n + paperAllocatedDepth C (C₀ * C_D) n)) := by
    rw [paperAllocatedDepth_eq_level]
    have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
    have he : 2 / (d : ℝ) * (Real.log n +
        (paperDyadicStep C * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n : ℝ) - Real.log n)) =
      (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n : ℝ) * Real.log 2 * 2 := by
      unfold paperDyadicStep
      field_simp
      ring
    rw [he]
    have hJ : Real.exp ((paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n : ℝ) * Real.log 2) =
        (2 : ℝ) ^ paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← hJ]
    simpa only [Nat.cast_ofNat, mul_comm] using (Real.exp_nat_mul
      ((paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n : ℝ) * Real.log 2) 2).symm
  have hscale : (paperAllocatedSide C (C₀ * C_D) n) ^ 2 *
      ((2 : ℝ) ^ paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) ^ 2 ≤
      Real.exp (-2 * paperUpperVarpi C * Real.log n + paperUpperEta C * paperAllocatedDepth C (C₀ * C_D) n) := by
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _))
    rw [hj, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simpa only [paperAllocatedLogSide, Nat.cast_ofNat, mul_comm _ (2 : ℝ)] using
      paper_spatial_reserve_identity hreg
  change _ ≤ Real.exp _ * _
  unfold paperAllocatedPilotBudget dyadicMultilevelBudget
  rw [paperAllocatedFinestLevel, ← dyadicRoundedSide_eq_inv_pow]
  exact mul_le_mul hscale hseries
    (dyadicSeriesEnvelope_nonneg C A (by positivity) _ _)
    (Real.exp_pos _).le

include hDβ

/-- Actual U13: the allocated statistical pilot budget tends to zero. -/
theorem paperAllocatedPilotBudget_tends_zero :
    Tendsto (paperAllocatedPilotBudget C A C₀ C_D) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (paperAllocatedPilotBudget_nonneg C A C₀ C_D))
    (eventually_paperAllocatedPilotBudget_le_scalar C hreg A C₀ C_D hC hD hcoef)
  have ha := paperUpperSaddle_pos hreg
  let C' := paperUpperShift C
  have actualAllocationVarianceRatio_tends_zero :
      Tendsto (actualAllocationVarianceRatio (paperDyadicStep C) (paperUpperSaddle C) C' C₀ C_D
        (paperDegreeReserve C) (paperDegreeSlope C) (paperUpperEta C) (paperUpperVarpi C)) atTop (𝓝 0) := by
    have hb := eventually_actualAllocationVarianceRatio_bound (paperDyadicStep_pos C) ha hC hD hDβ
      (paperDegreeSlope_pos hreg.1) (paperDegreeReserve_pos hreg.1).le (paperUpperEta_pos C).le rfl
      (paper_upper_saddle_budget_identity hreg)
    apply squeeze_zero' (hb.mono fun x hx => hx.1) (hb.mono fun x hx => hx.2)
    exact (tendsto_allocation_reserve_bound C₀ C_D).comp (allocationWidth_tendsto_atTop ha C')
  exact actualAllocationVarianceRatio_tends_zero.comp tendsto_natCast_atTop_atTop

end NearlyMinimax
