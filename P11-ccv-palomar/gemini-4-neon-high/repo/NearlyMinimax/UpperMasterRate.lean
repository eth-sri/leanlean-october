module

public import NearlyMinimax.PopulationPilotCoefficients
public import NearlyMinimax.SaddleAsymptotics
public import NearlyMinimax.AnchoredCard
public import NearlyMinimax.SampleThirds
public import NearlyMinimax.DyadicPilotPointwise
public import NearlyMinimax.PilotSeriesEnvelope
public import NearlyMinimax.DyadicPilotMultilevel

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace

namespace NearlyMinimax
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def quadraticProfile (S z : ℝ) : ℝ := S / 4 + (S - z) ^ 2 / S
def allocatedApproximationDegree (β S z : ℝ) (q : ℕ) : ℕ := Nat.floor (β * quadraticProfile S z) - q
def terminalAllocationLevel (δ a C H γ x : ℝ) : ℕ := Nat.floor ((Real.log x + candidateTerminalDepth a C H γ x) / δ)
def allocationLevelPosition (δ a C H x : ℝ) (j : ℕ) : ℝ := δ * (j : ℝ) - Real.log x + Real.log (H * allocationWidth a C x)
def actualApproximationDegree (δ a C H β x : ℝ) (j q : ℕ) : ℕ :=
  allocatedApproximationDegree β (allocationWidth a C x) (allocationLevelPosition δ a C H x j) q

def paperDyadicStep {d : ℕ} (_C : ModelConstants d) : ℝ := (d : ℝ) * Real.log 2
def paperSpatialExponent {d : ℕ} (C : ModelConstants d) : ℝ := (C.smoothness - 1) / (d : ℝ)
def paperDegreeSlope {d : ℕ} (C : ModelConstants d) : ℝ := paperSpatialExponent C / paperTau C
def paperDegreeReserve {d : ℕ} (C : ModelConstants d) : ℝ := ((anchoredDimension d C.order : ℝ) + 1 / 2) / paperSpatialExponent C
def paperDyadicTerminalLevel {d : ℕ} (C : ModelConstants d) (a offset H n : ℝ) : ℕ :=
  terminalAllocationLevel (paperDyadicStep C) a offset H (paperDegreeReserve C) n
def paperDyadicApproximationDegree {d : ℕ} (C : ModelConstants d) (a offset H n : ℝ) (j : ℕ) : ℕ :=
  actualApproximationDegree (paperDyadicStep C) a offset H (paperDegreeSlope C) n j (paperPolynomialDimension C)
def paperDyadicTotalDegree {d : ℕ} (C : ModelConstants d) (a offset H n : ℝ) (j : ℕ) : ℕ :=
  paperDyadicApproximationDegree C a offset H n j + anchoredDimension d C.order + 1

def paperUpperVarpi {d : ℕ} (C : ModelConstants d) : ℝ := ((d : ℝ) - 4 * C.smoothness) / ((d : ℝ) * ((d : ℝ) + 4))
def paperUpperEta {d : ℕ} (C : ModelConstants d) : ℝ := 2 * ((d : ℝ) + 4 * C.smoothness) / ((d : ℝ) * ((d : ℝ) + 4))
def paperUpperSaddle {d : ℕ} (C : ModelConstants d) : ℝ := upperSaddleCoefficient C.smoothness d (paperTau C)
def paperUpperShift {d : ℕ} (C : ModelConstants d) : ℝ := 1 + 2 * (paperUpperEta C + 2) / paperDegreeSlope C
def paperUpperRiskDepthCoefficient {d : ℕ} (C : ModelConstants d) : ℝ := 2 * (C.smoothness - 1) / ((d : ℝ) + 4)

def dyadicLevelFromLogSide (ell : ℝ) : ℕ := Nat.ceil (-ell / Real.log 2)
def dyadicRoundedLogSide (ell : ℝ) : ℝ := -Real.log 2 * (dyadicLevelFromLogSide ell : ℝ)
def dyadicRoundedSide (ell : ℝ) : ℝ := Real.exp (dyadicRoundedLogSide ell)

def paperAllocatedDepth {d : ℕ} (C : ModelConstants d) (H x : ℝ) : ℝ :=
  roundedTerminalDepth (paperDyadicStep C) (Real.log x)
    (candidateTerminalDepth (paperUpperSaddle C) (paperUpperShift C) H (paperDegreeReserve C) x)
def paperAllocatedLogSide {d : ℕ} (C : ModelConstants d) (H x : ℝ) : ℝ :=
  spatialBalanceLog C.smoothness d (Real.log x) (paperAllocatedDepth C H x)
def paperAllocatedFinestLevel {d : ℕ} (C : ModelConstants d) (H x : ℝ) : ℕ :=
  dyadicLevelFromLogSide (paperAllocatedLogSide C H x)
def paperAllocatedSide {d : ℕ} (C : ModelConstants d) (H x : ℝ) : ℝ :=
  dyadicRoundedSide (paperAllocatedLogSide C H x)
def paperAllocatedRiskScale {d : ℕ} (C : ModelConstants d) (H x : ℝ) : ℝ :=
  Real.exp (-rateExponent C.smoothness d * Real.log x - paperUpperRiskDepthCoefficient C * paperAllocatedDepth C H x)

def paperPilotMomentFactor {d : ℕ} (C : ModelConstants d) (A : ℝ) : ℝ :=
  A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) * preconditionedPilotMomentConstant C C.order)
def paperAllocatedPilotSeries {d : ℕ} (C : ModelConstants d) (A C₀ C_D : ℝ) (n : ℕ) : ℝ :=
  dyadicSeriesEnvelope C A ((threeBlockSize n : ℝ) / 2)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
def paperAllocatedPilotBudget {d : ℕ} (C : ModelConstants d) (A C₀ C_D : ℝ) (n : ℕ) : ℝ :=
  dyadicMultilevelBudget (paperAllocatedPilotSeries C A C₀ C_D n)
    (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
    (paperAllocatedFinestLevel C (C₀ * C_D) n)
def paperAllocatedMasterConstant {d : ℕ} (C : ModelConstants d) (B : ℝ) : ℝ :=
  B ^ 2 * (d : ℝ) + 2 * (1 + Real.exp ((d : ℝ) / 2 * Real.log 2))

theorem paperAllocatedMasterConstant_pos {d : ℕ} (C : ModelConstants d) (B : ℝ) :
    0 < paperAllocatedMasterConstant C B := by unfold paperAllocatedMasterConstant; positivity

theorem paperAllocatedPilotBudget_nonneg {d : ℕ} (C : ModelConstants d) (A C₀ C_D : ℝ) (n : ℕ) :
    0 ≤ paperAllocatedPilotBudget C A C₀ C_D n :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (dyadicSeriesEnvelope_nonneg C A _ (by positivity) _ _)

theorem paperUpperSaddle_pos {d : ℕ} (C : ModelConstants d) (hreg : highSmoothnessRegime C) :
    0 < paperUpperSaddle C := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr C.dimension_pos
  have hs : 0 < C.smoothness - 1 := sub_pos.mpr hreg.1
  have hgap : 0 < (d : ℝ) - 4 * C.smoothness := sub_pos.mpr hreg.2
  have htau := paperTau_pos C
  unfold paperUpperSaddle upperSaddleCoefficient; positivity

theorem dyadicRoundedSide_eq_inv_pow (ell : ℝ) :
    dyadicRoundedSide ell = ((2 : ℝ) ^ dyadicLevelFromLogSide ell)⁻¹ := by
  unfold dyadicRoundedSide dyadicRoundedLogSide
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private lemma paperDyadicStep_pos {d : ℕ} (C : ModelConstants d) : 0 < paperDyadicStep C :=
  mul_pos (Nat.cast_pos.mpr C.dimension_pos) (Real.log_pos (by norm_num))

private lemma paperSpatialExponent_pos {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperSpatialExponent C := div_pos (sub_pos.mpr hs) (Nat.cast_pos.mpr C.dimension_pos)

private lemma paperDegreeSlope_pos {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperDegreeSlope C := div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)

private lemma paperDegreeReserve_pos {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperDegreeReserve C := div_pos (by positivity) (paperSpatialExponent_pos C hs)

private lemma paperUpperEta_pos {d : ℕ} (C : ModelConstants d) : 0 < paperUpperEta C := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr C.dimension_pos
  have hs := C.smoothness_pos
  unfold paperUpperEta; positivity

private lemma dyadicPilotScale_eq_exp {d : ℕ} (C : ModelConstants d) (j : ℕ) :
    dyadicPilotScale d j = Real.exp (paperDyadicStep C * (j : ℝ)) := by
  rw [← Real.exp_log (dyadicPilotScale_pos d j)]
  congr 1; unfold dyadicPilotScale paperDyadicStep; rw [Real.log_pow, Real.log_pow]; ring

private lemma dyadicRoundedLogSide_bounds {ell : ℝ} (hell : ell ≤ 0) :
    ell - Real.log 2 < dyadicRoundedLogSide ell ∧ dyadicRoundedLogSide ell ≤ ell := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr hell) hl.le)) hl
  have hhi := mul_le_mul_of_nonneg_right (Nat.le_ceil (-ell / Real.log 2)) hl.le
  rw [div_mul_cancel₀ _ hl.ne'] at hhi; rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at hlo
  unfold dyadicRoundedLogSide dyadicLevelFromLogSide; constructor <;> linarith only [hlo, hhi]

private lemma quadraticProfile_lower {S z : ℝ} (hS : 0 < S) : S / 4 ≤ quadraticProfile S z :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hS.le)

private lemma normalized_gaussian_lattice_sum_le (A : Finset ℕ) (u₀ b a S : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hS : 1 ≤ S) :
    (∑ j ∈ A, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) / Real.sqrt S ≤
      2 + Real.sqrt (Real.pi / a) / b := by
  classical
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hrange (c : ℝ) (hc : 0 < c) (N : ℕ) :
      (∑ k ∈ Finset.range N, Real.exp (-c * (k : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / c) / 2 := by
    cases N with
    | zero => simp; positivity
    | succ N =>
      rw [Finset.sum_range_succ']
      have hant : AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Icc 0 (0 + (N : ℝ))) := fun x hx y hy hxy =>
        Real.exp_le_exp.mpr (by nlinarith [(sq_le_sq₀ hx.1 hy.1).2 hxy])
      have hInt : (∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2)) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ hx => hx.1)
      have hcomp1 : (∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) := by
        simpa using hant.sum_le_integral
      have hcomp : (∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) :=
        hcomp1.trans hInt
      rw [integral_gaussian_Ioi] at hcomp
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
      linarith
  let c := a / S * b ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hhalf (B : Finset ℕ) (f : ℕ → ℕ) (hinj : Set.InjOn f B)
      (hbound : ∀ j ∈ B, (f j : ℝ) * b ≤ |u₀ + (j : ℝ) * b|) :
      (∑ j ∈ B, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) ≤ 1 + Real.sqrt (Real.pi / c) / 2 := by
    let M := (B.image f).sup id + 1
    calc (∑ j ∈ B, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S))
        ≤ ∑ j ∈ B, Real.exp (-c * (f j : ℝ) ^ 2) := Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr (by
          have hsq : ((f j : ℝ) * b) ^ 2 ≤ (u₀ + (j : ℝ) * b) ^ 2 := by
            simpa only [sq_abs] using (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (hbound j hj)
          have h1 : c * (f j : ℝ) ^ 2 ≤ a / S * (u₀ + (j : ℝ) * b) ^ 2 := by
            rw [show c * (f j : ℝ) ^ 2 = (a / S) * ((f j : ℝ) * b) ^ 2 by dsimp [c]; ring]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
          rw [show -a * (u₀ + (j : ℝ) * b) ^ 2 / S = -(a / S * (u₀ + (j : ℝ) * b) ^ 2) by ring]; linarith)
      _ = ∑ m ∈ B.image f, Real.exp (-c * (m : ℝ) ^ 2) := (Finset.sum_image (f := fun m : ℕ => Real.exp (-c * (m : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ m ∈ Finset.range M, Real.exp (-c * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
            fun _ _ _ => (Real.exp_pos _).le
      _ ≤ 1 + Real.sqrt (Real.pi / c) / 2 := hrange c hc M
  let k₀ : ℤ := ⌊-u₀ / b⌋
  have hklo : (k₀ : ℝ) ≤ -u₀ / b := Int.floor_le _
  have hkhi : -u₀ / b < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 := hhalf (A.filter fun j : ℕ => k₀ + 1 ≤ (j : ℤ)) (fun j => ((j : ℤ) - (k₀ + 1)).toNat)
    (fun i hi j hj he => by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
      have : (i : ℤ) - (k₀ + 1) = (j : ℤ) - (k₀ + 1) := by
        dsimp only at he
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ (i : ℤ) - (k₀ + 1)), ← Int.toNat_of_nonneg (by omega : 0 ≤ (j : ℤ) - (k₀ + 1)), he]
      omega)
    (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hcast : (((((j : ℤ) - (k₀ + 1)).toNat : ℕ) : ℝ)) = (j : ℝ) - ((k₀ : ℝ) + 1) := by
        have : (((((j : ℤ) - (k₀ + 1)).toNat : ℕ) : ℤ)) = (j : ℤ) - (k₀ + 1) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
      have hlt : -u₀ < ((k₀ : ℝ) + 1) * b := (div_lt_iff₀ hb).mp hkhi
      exact (by nlinarith : ((j : ℝ) - ((k₀ : ℝ) + 1)) * b ≤ u₀ + (j : ℝ) * b).trans (le_abs_self _))
  have h2 := hhalf (A.filter fun j : ℕ => ¬k₀ + 1 ≤ (j : ℤ)) (fun j => (k₀ - (j : ℤ)).toNat)
    (fun i hi j hj he => by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
      have : k₀ - (i : ℤ) = k₀ - (j : ℤ) := by
        dsimp only at he
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ k₀ - (i : ℤ)), ← Int.toNat_of_nonneg (by omega : 0 ≤ k₀ - (j : ℤ)), he]
      omega)
    (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hcast : ((((k₀ - (j : ℤ)).toNat : ℕ) : ℝ)) = (k₀ : ℝ) - (j : ℝ) := by
        have : ((((k₀ - (j : ℤ)).toNat : ℕ) : ℤ)) = k₀ - (j : ℤ) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
      have hle : (k₀ : ℝ) * b ≤ -u₀ := (le_div_iff₀ hb).mp hklo
      exact (by nlinarith : ((k₀ : ℝ) - (j : ℝ)) * b ≤ -(u₀ + (j : ℝ) * b)).trans (neg_le_abs _))
  have htot : (∑ j ∈ A, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) ≤ 2 + Real.sqrt (Real.pi / c) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun j : ℕ => k₀ + 1 ≤ (j : ℤ))]; linarith
  have hsqrt : Real.sqrt (Real.pi / c) = Real.sqrt (Real.pi / a) * Real.sqrt S / b := by
    rw [show Real.pi / c = (Real.pi / a * S) / b ^ 2 by dsimp [c]; field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le]
  rw [hsqrt] at htot
  refine (div_le_iff₀ (Real.sqrt_pos.2 hS0)).2 ?_
  have h1S : 1 ≤ Real.sqrt S := Real.one_le_sqrt.2 hS
  nlinarith [show Real.sqrt (Real.pi / a) * Real.sqrt S / b = (Real.sqrt (Real.pi / a) / b) * Real.sqrt S by ring]

private lemma eventually_actual_allocation_level_range {δ a H γ : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hH : 0 < H) (hγ : 0 ≤ γ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ Finset.range (terminalAllocationLevel δ a C H γ x + 1),
      -Real.log x ≤ allocationLevelPosition δ a C H x j ∧
        allocationLevelPosition δ a C H x j ≤ allocationWidth a C x := by
  have hw := allocationWidth_tendsto_atTop ha C
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ)),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg ha hH C γ] with x hS hHS hLT j hj
  have hjle : (j : ℝ) ≤ (terminalAllocationLevel δ a C H γ x : ℝ) := by exact_mod_cast (show j ≤ _ by have := Finset.mem_range.1 hj; omega)
  have hf := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hLT hδ.le)) hδ.le
  rw [mul_div_cancel₀ _ hδ.ne'] at hf
  have hmj := mul_le_mul_of_nonneg_left hjle hδ.le
  unfold terminalAllocationLevel at hmj; unfold allocationLevelPosition candidateTerminalDepth at *
  exact ⟨by linarith [mul_nonneg hδ.le (Nat.cast_nonneg j), Real.log_nonneg hHS],
    by linarith [mul_nonneg hγ (Real.log_nonneg hS)]⟩

theorem eventually_paper_dyadic_bias_budget {d : ℕ} (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H : ℝ) (ha : 0 < a) (hH : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℝ in atTop,
      dyadicPopulationBiasBudget C (paperDyadicTerminalLevel C a offset H n)
        (paperDyadicApproximationDegree C a offset H n) ≤
      B * (dyadicPilotScale d (paperDyadicTerminalLevel C a offset H n)) ^ (-paperSpatialExponent C) := by
  let r := anchoredDimension d C.order; let q := paperPolynomialDimension C
  let δ := paperDyadicStep C; let θ := paperSpatialExponent C
  let τ := paperTau C; let β := paperDegreeSlope C; let γ := paperDegreeReserve C
  have hδ : 0 < δ := paperDyadicStep_pos C
  have hθ : 0 < θ := paperSpatialExponent_pos C hs
  have hτ : 0 < τ := paperTau_pos C
  have hβ : 0 < β := div_pos hθ hτ
  have hτβ : τ * β = θ := mul_div_cancel₀ _ hτ.ne'
  have hθγ : θ * γ = (r : ℝ) + 1 / 2 := mul_div_cancel₀ _ hθ.ne'
  let Cpoly : ℝ := (r.factorial : ℝ) / (θ / 2) ^ r * Real.exp (θ / 2)
  let B₀ : ℝ := (1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1)) * Cpoly * (2 + Real.sqrt (Real.pi / (θ / 2)) / δ)
  have hCpoly : 0 < Cpoly := by dsimp [Cpoly]; positivity
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  refine ⟨1 + B₀, by positivity, ?_⟩
  filter_upwards [(allocationWidth_tendsto_atTop ha offset).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg ha hH offset γ,
    eventually_width_degree_threshold ha hβ offset q] with x hS hLT hdeg
  let S := allocationWidth a offset x; let J := terminalAllocationLevel δ a offset H γ x
  have hS1 : 1 ≤ S := hS
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  let ell := Real.log (H * S); let T := δ * (J : ℝ) - Real.log x; let u₀ := -Real.log x + ell - S / 2
  have hu : T ≤ S - ell - γ * Real.log S := (roundedTerminalDepth_bounds hδ hLT).2
  have hreserve : ((r : ℝ) + 1 / 2) * Real.log S ≤ θ * (S - ell - T) := by
    have := mul_le_mul_of_nonneg_left hu hθ.le; rw [← hθγ]; linarith
  have hqS : (q : ℝ) ≤ β * S / 4 := by change (q : ℝ) + 2 ≤ β * S / 4 at hdeg; linarith
  have hterm (j : ℕ) :
      let m := actualApproximationDegree δ a offset H β x j q
      let z := allocationLevelPosition δ a offset H x j
      (Real.exp (δ * (j : ℝ))) ^ (-θ) * ((m : ℝ) + 1) ^ r * (Real.exp (-τ)) ^ m ≤
        (Real.exp (δ * (J : ℝ))) ^ (-θ) *
          (((1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1)) * Cpoly) / Real.sqrt S *
            Real.exp (-(θ / 2) * (u₀ + (j : ℝ) * δ) ^ 2 / S)) := by
    dsimp only; let z := allocationLevelPosition δ a offset H x j; let m := allocatedApproximationDegree β S z q
    have hzu : z - S / 2 = u₀ + (j : ℝ) * δ := by dsimp [z, allocationLevelPosition, u₀, ell, S]; ring
    have hQ : S / 4 ≤ quadraticProfile S z := quadraticProfile_lower hS0
    have hβQ : 0 ≤ β * quadraticProfile S z := mul_nonneg hβ.le ((by positivity : 0 ≤ S / 4).trans hQ)
    have hqle : q ≤ Nat.floor (β * quadraticProfile S z) := Nat.le_floor (by nlinarith [mul_le_mul_of_nonneg_left hQ hβ.le])
    have hml : β * quadraticProfile S z - (q : ℝ) - 1 ≤ (m : ℝ) := by
      dsimp [m, allocatedApproximationDegree]; rw [Nat.cast_sub hqle]; linarith [Nat.lt_floor_add_one (β * quadraticProfile S z)]
    have hmu : (m : ℝ) + 1 ≤ β * quadraticProfile S z + 1 := by
      dsimp [m, allocatedApproximationDegree]; rw [Nat.cast_sub hqle]; linarith [Nat.floor_le hβQ, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    have hmass : Real.exp (-θ * (z - ell - T) - τ * (m : ℝ)) ≤
        Real.exp (τ * ((q : ℝ) + 1)) * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) * Real.exp (-θ * (z - S / 2) ^ 2 / S) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hid : z + quadraticProfile S z - S = (z - S / 2) ^ 2 / S := by dsimp [quadraticProfile]; field_simp [hS0.ne']; ring
      have hml' := mul_le_mul_of_nonneg_left hml hτ.le
      have h1 : τ * (β * quadraticProfile S z - (q : ℝ) - 1) = θ * quadraticProfile S z - τ * ((q : ℝ) + 1) := by rw [← hτβ]; ring
      rw [h1] at hml'
      have hhid : θ * (z + quadraticProfile S z - S) = θ * (z - S / 2) ^ 2 / S := by rw [hid]; ring
      ring_nf at hml' hreserve hhid ⊢; linarith
    have hpref : ((m : ℝ) + 1) ^ r ≤ (1 + 3 * β / 2) ^ r * S ^ r * (1 + (z - S / 2) ^ 2 / S) ^ r := by
      have hQup : quadraticProfile S z ≤ S + 3 * (z - S / 2) ^ 2 / (2 * S) := by
        have : S + 3 * (z - S / 2) ^ 2 / (2 * S) - quadraticProfile S z = (z + S / 2) ^ 2 / (2 * S) := by dsimp [quadraticProfile]; field_simp [hS0.ne']; ring
        linarith [show 0 ≤ (z + S / 2) ^ 2 / (2 * S) by positivity]
      have ht : 0 ≤ (z - S / 2) ^ 2 / S := div_nonneg (sq_nonneg _) hS0.le
      have hup : (m : ℝ) + 1 ≤ (1 + 3 * β / 2) * S * (1 + (z - S / 2) ^ 2 / S) := by
        have := mul_le_mul_of_nonneg_left hQup hβ.le
        have h3 : 3 * (z - S / 2) ^ 2 / (2 * S) = 3 / 2 * ((z - S / 2) ^ 2 / S) := by ring
        rw [h3] at this
        nlinarith [mul_nonneg hβ.le (mul_nonneg (sub_nonneg.mpr hS1) ht), mul_nonneg hS0.le ht, mul_nonneg hβ.le hS0.le]
      simpa only [mul_pow, mul_assoc] using pow_le_pow_left₀ (by positivity) hup r
    have habs : (1 + (z - S / 2) ^ 2 / S) ^ r * Real.exp (-θ * (z - S / 2) ^ 2 / S) ≤ Cpoly * Real.exp (-(θ / 2) * (z - S / 2) ^ 2 / S) := by
      let t := (z - S / 2) ^ 2 / S
      have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hS0.le
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).1 (Real.pow_div_factorial_le_exp (θ / 2 * (1 + t)) (by positivity) r)
      rw [mul_pow] at hh
      have hp : (1 + t) ^ r ≤ (r.factorial : ℝ) / (θ / 2) ^ r * Real.exp (θ / 2 * (1 + t)) := by
        rw [div_mul_eq_mul_div]; exact (le_div_iff₀ (pow_pos (by positivity : 0 < θ / 2) r)).2 (by nlinarith)
      refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq ?_
      dsimp [Cpoly, t]; rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlogS : S ^ r * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) = 1 / Real.sqrt S := by
      rw [← Real.exp_log (pow_pos hS0 r), Real.log_pow, ← Real.exp_add, show 1 / Real.sqrt S = (Real.sqrt S)⁻¹ by ring,
        ← Real.exp_log (Real.sqrt_pos.2 hS0), ← Real.exp_neg, Real.log_sqrt hS0.le]; congr 1; ring
    have heq : (Real.exp (δ * (j : ℝ))) ^ (-θ) * (Real.exp (-τ)) ^ m =
        (Real.exp (δ * (J : ℝ))) ^ (-θ) * Real.exp (-θ * (z - ell - T) - τ * (m : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.log_exp,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [z, allocationLevelPosition, ell, T, S]; ring
    calc (Real.exp (δ * (j : ℝ))) ^ (-θ) * ((m : ℝ) + 1) ^ r * (Real.exp (-τ)) ^ m
        = (Real.exp (δ * (J : ℝ))) ^ (-θ) * (Real.exp (-θ * (z - ell - T) - τ * (m : ℝ)) * ((m : ℝ) + 1) ^ r) := by
          rw [mul_right_comm, heq]; ring
      _ ≤ (Real.exp (δ * (J : ℝ))) ^ (-θ) *
            ((Real.exp (τ * ((q : ℝ) + 1)) * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) * Real.exp (-θ * (z - S / 2) ^ 2 / S)) *
              ((1 + 3 * β / 2) ^ r * S ^ r * (1 + (z - S / 2) ^ 2 / S) ^ r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmass hpref (by positivity) (by positivity)) (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
      _ = (Real.exp (δ * (J : ℝ))) ^ (-θ) *
            (((1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1))) * (S ^ r * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S)) *
              ((1 + (z - S / 2) ^ 2 / S) ^ r * Real.exp (-θ * (z - S / 2) ^ 2 / S))) := by ring
      _ ≤ (Real.exp (δ * (J : ℝ))) ^ (-θ) *
            (((1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1))) * (S ^ r * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S)) *
              (Cpoly * Real.exp (-(θ / 2) * (z - S / 2) ^ 2 / S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (by positivity)) (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
      _ = _ := by rw [hlogS, hzu]; ring
  have hsum : (∑ j ∈ Finset.range (J + 1), (Real.exp (δ * (j : ℝ))) ^ (-θ) *
        ((actualApproximationDegree δ a offset H β x j q : ℝ) + 1) ^ r * (Real.exp (-τ)) ^ actualApproximationDegree δ a offset H β x j q) ≤
        B₀ * (Real.exp (δ * (J : ℝ))) ^ (-θ) := by
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hg := normalized_gaussian_lattice_sum_le (Finset.range (J + 1)) u₀ δ (θ / 2) S (by positivity) hδ hS
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1)) * Cpoly))
      (Real.rpow_pos_of_pos (Real.exp_pos (δ * (J : ℝ))) (-θ)).le
    exact (by ring : _ = _).trans_le (hmul.trans_eq (by dsimp [B₀]; ring))
  have hbud : dyadicPopulationBiasBudget C J (paperDyadicApproximationDegree C a offset H x) =
      (Real.exp (δ * (J : ℝ))) ^ (-θ) +
      ∑ j ∈ Finset.range (J + 1), (Real.exp (δ * (j : ℝ))) ^ (-θ) *
        ((actualApproximationDegree δ a offset H β x j q : ℝ) + 1) ^ r * (Real.exp (-τ)) ^ actualApproximationDegree δ a offset H β x j q := by
    unfold dyadicPopulationBiasBudget
    have hw (j : ℕ) : (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) = (dyadicPilotScale d j) ^ (-θ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (dyadicPilotScale_pos d j), Real.log_inv]
      unfold dyadicPilotScale; dsimp [θ, paperSpatialExponent]; rw [Real.log_pow, Real.log_pow, Real.log_pow]
      congr 1; have : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'; field_simp
    have he (m : ℕ) : Real.exp (-(m : ℝ) * paperTau C) = (Real.exp (-τ)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hw, dyadicPilotScale_eq_exp C, he, Nat.cast_add, Nat.cast_one]; rfl
  change dyadicPopulationBiasBudget C J (paperDyadicApproximationDegree C a offset H x) ≤ _
  rw [hbud, dyadicPilotScale_eq_exp C]
  change (Real.exp (δ * (J : ℝ))) ^ (-θ) + _ ≤ (1 + B₀) * (Real.exp (δ * (J : ℝ))) ^ (-θ)
  exact (add_le_add le_rfl hsum).trans_eq (by ring)

private lemma eventually_paper_total_degree_eq_floor {d : ℕ} (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℝ in atTop, ∀ j : ℕ,
      paperDyadicTotalDegree C a offset H n j =
      Nat.floor (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset H n j)) := by
  have hβ := paperDegreeSlope_pos C hs
  filter_upwards [eventually_width_degree_threshold ha hβ offset (paperPolynomialDimension C),
    (allocationWidth_tendsto_atTop ha offset).eventually (eventually_gt_atTop (0 : ℝ))] with n hn hS j
  have hq : paperPolynomialDimension C ≤ Nat.floor (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
      (allocationLevelPosition (paperDyadicStep C) a offset H n j)) :=
    Nat.le_floor (by nlinarith [mul_le_mul_of_nonneg_left (quadraticProfile_lower (z := allocationLevelPosition (paperDyadicStep C) a offset H n j) hS) hβ.le])
  have hdim : paperPolynomialDimension C = anchoredDimension d C.order + 1 := by
    unfold paperPolynomialDimension anchoredDimension; rw [anchoredIndex_card]
    have := Nat.choose_pos (show d ≤ d + C.order by omega); omega
  unfold paperDyadicTotalDegree paperDyadicApproximationDegree actualApproximationDegree allocatedApproximationDegree
  rw [Nat.add_assoc, ← hdim]; exact Nat.sub_add_cancel hq

theorem eventually_paper_degree_three_block_guards {d : ℕ} (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H : ℝ) (ha : 0 < a) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      paperDyadicTotalDegree C a offset H n j ≤ threeBlockSize n ∧
      0 < (threeBlockSize n : ℝ) / 2 ∧
      (threeBlockSize n : ℝ) / 2 ≤ (threeBlockSize n : ℝ) - (paperDyadicTotalDegree C a offset H n j : ℝ) + 1 := by
  have hβ := paperDegreeSlope_pos C hs
  let coeff := paperDegreeSlope C * ((2 * a) / 4 + (2 * a + 1) ^ 2 / (a / 2))
  have hlog : ∀ᶠ n : ℝ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      (paperDyadicTotalDegree C a offset H n j : ℝ) < (1 / 8 : ℝ) * n := by
    have ht := allocationWidth_div_sqrt_log_limit a offset
    filter_upwards [eventually_paper_total_degree_eq_floor C hs a offset H ha,
      eventually_actual_allocation_level_range (paperDyadicStep_pos C) ha hH (paperDegreeReserve_pos C hs).le offset,
      ht.eventually (lt_mem_nhds (by linarith : a / 2 < a)),
      ht.eventually (gt_mem_nhds (by linarith : a < 2 * a)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_log_power_lt_sample (3 / 2) coeff (by norm_num : (0 : ℝ) < 1 / 8)]
      with n heq hrange hlo hhi hL hsmall j hj
    have hL0 : 0 < Real.log n := zero_lt_one.trans_le hL
    have hsq : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.2 hL0
    have hSl : (a / 2) * Real.sqrt (Real.log n) ≤ allocationWidth a offset n := ((lt_div_iff₀ hsq).1 hlo).le
    have hSu : allocationWidth a offset n ≤ (2 * a) * Real.sqrt (Real.log n) := ((div_lt_iff₀ hsq).1 hhi).le
    have hS0 : 0 < allocationWidth a offset n := (by positivity : 0 < (a / 2) * Real.sqrt (Real.log n)).trans_le hSl
    have hzr := hrange j (Finset.mem_range.mpr (by change j < paperDyadicTerminalLevel C a offset H n + 1; omega))
    have hsqrtL : Real.sqrt (Real.log n) ≤ Real.log n := (Real.sqrt_le_left hL0.le).2 (by nlinarith)
    have hdiff : 0 ≤ allocationWidth a offset n - allocationLevelPosition (paperDyadicStep C) a offset H n j := sub_nonneg.2 hzr.2
    have hdiffup : allocationWidth a offset n - allocationLevelPosition (paperDyadicStep C) a offset H n j ≤ (2 * a + 1) * Real.log n := by
      have : allocationWidth a offset n ≤ (2 * a) * Real.log n := hSu.trans (mul_le_mul_of_nonneg_left hsqrtL (by positivity))
      linarith [hzr.1]
    have h32 : Real.log n * Real.sqrt (Real.log n) = (Real.log n) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
    have hQ : quadraticProfile (allocationWidth a offset n) (allocationLevelPosition (paperDyadicStep C) a offset H n j) ≤
        ((2 * a) / 4 + (2 * a + 1) ^ 2 / (a / 2)) * (Real.log n) ^ (3 / 2 : ℝ) := by
      have hterm : (allocationWidth a offset n - allocationLevelPosition (paperDyadicStep C) a offset H n j) ^ 2 / allocationWidth a offset n ≤
          ((2 * a + 1) ^ 2 / (a / 2)) * (Real.log n * Real.sqrt (Real.log n)) := by
        calc _ ≤ (allocationWidth a offset n - allocationLevelPosition (paperDyadicStep C) a offset H n j) ^ 2 / ((a / 2) * Real.sqrt (Real.log n)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hSl
          _ ≤ ((2 * a + 1) * Real.log n) ^ 2 / ((a / 2) * Real.sqrt (Real.log n)) :=
              div_le_div_of_nonneg_right ((sq_le_sq₀ hdiff (by positivity)).2 hdiffup) (by positivity)
          _ = ((2 * a + 1) ^ 2 / (a / 2)) * ((Real.log n) ^ 2 / Real.sqrt (Real.log n)) := by ring
          _ = _ := by
              congr 1; rw [div_eq_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hL0.le]; ring
      unfold quadraticProfile; rw [← h32]
      have h1 : allocationWidth a offset n / 4 ≤ (2 * a) / 4 * (Real.log n * Real.sqrt (Real.log n)) := by
        nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ (2 * a) * Real.sqrt (Real.log n) / 4 by positivity)]
      linarith
    rw [heq j]
    have hf := Nat.floor_le (mul_nonneg hβ.le ((by positivity : 0 ≤ allocationWidth a offset n / 4).trans
      (quadraticProfile_lower (z := allocationLevelPosition (paperDyadicStep C) a offset H n j) hS0)))
    exact (hf.trans ((mul_le_mul_of_nonneg_left hQ hβ.le).trans_eq (by dsimp [coeff]; ring))).trans_lt hsmall
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop (6 : ℕ)] with n hn h6 j hj
  have hhalf : (paperDyadicTotalDegree C a offset H n j : ℝ) ≤ (threeBlockSize n : ℝ) / 2 := by linarith [threeBlockSize_fraction h6, hn j hj]
  have hmpos : 0 < (threeBlockSize n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (threeBlockSize_two_le h6))
  have hle : (paperDyadicTotalDegree C a offset H n j : ℝ) ≤ (threeBlockSize n : ℝ) := by linarith
  exact ⟨by exact_mod_cast hle, by positivity, by linarith⟩

private lemma quadratic_allocation_budget {β H t S : ℝ} (hβ : 0 < β) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hdef : S = t - (1 + 2 * H / β)) : β * S ^ 2 / 4 + H * S ≤ β * t ^ 2 / 4 := by
  have ht : t = S + (1 + 2 * H / β) := by linarith
  have hid : β * t ^ 2 / 4 - (β * S ^ 2 / 4 + H * S) = β * (1 + 2 * H / β) ^ 2 / 4 + β * S / 2 := by rw [ht]; field_simp; ring
  linarith [show 0 ≤ β * (1 + 2 * H / β) ^ 2 / 4 + β * S / 2 by positivity]

private lemma paper_upper_saddle_budget_identity {d : ℕ} (C : ModelConstants d) (hreg : highSmoothnessRegime C) :
    paperDegreeSlope C * paperUpperSaddle C ^ 2 / 4 = 2 * paperUpperVarpi C := by
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  have hdp : (d : ℝ) + 4 ≠ 0 := by positivity
  have hs : 0 < C.smoothness - 1 := sub_pos.mpr hreg.1
  have hgap : 0 < (d : ℝ) - 4 * C.smoothness := sub_pos.mpr hreg.2
  have htau := paperTau_pos C
  unfold paperDegreeSlope paperSpatialExponent paperUpperSaddle upperSaddleCoefficient paperUpperVarpi
  rw [Real.sq_sqrt (by positivity)]; field_simp; ring

private lemma paper_spatial_reserve_identity {d : ℕ} (C : ModelConstants d) (L T : ℝ) :
    2 * spatialBalanceLog C.smoothness d L T + 2 / (d : ℝ) * (L + T) = -2 * paperUpperVarpi C * L + paperUpperEta C * T := by
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  have hdp : (d : ℝ) + 4 ≠ 0 := by positivity
  unfold spatialBalanceLog paperUpperVarpi paperUpperEta; field_simp; ring

private lemma eventually_paper_allocated_depth_le_width {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ x : ℝ in atTop, paperAllocatedDepth C H x ≤ allocationWidth (paperUpperSaddle C) (paperUpperShift C) x := by
  have hw := allocationWidth_tendsto_atTop (paperUpperSaddle_pos C hreg) (paperUpperShift C)
  filter_upwards [hw.eventually (eventually_ge_atTop (2 : ℝ)), (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg (paperUpperSaddle_pos C hreg) hH (paperUpperShift C) (paperDegreeReserve C)] with x hS hHS hLT
  have ht := (roundedTerminalDepth_bounds (paperDyadicStep_pos C) hLT).2
  unfold candidateTerminalDepth at ht
  exact ht.trans (by linarith only [Real.log_nonneg hHS, mul_nonneg (paperDegreeReserve_pos C hreg.1).le (Real.log_nonneg (by linarith only [hS]))])

theorem eventually_paper_allocated_grid_guard {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ x : ℝ in atTop,
      paperAllocatedLogSide C H x ≤ 0 ∧
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x ≤ paperAllocatedFinestLevel C H x := by
  have hw := allocationWidth_tendsto_atTop (paperUpperSaddle_pos C hreg) (paperUpperShift C)
  filter_upwards [hw.eventually (eventually_ge_atTop (2 : ℝ)), Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_paper_allocated_depth_le_width C hreg hH] with x hS hL hT
  have hb := quadratic_allocation_budget (paperDegreeSlope_pos C hreg.1) (by linarith only [paperUpperEta_pos C])
    (by linarith only [hS]) (rfl : allocationWidth (paperUpperSaddle C) (paperUpperShift C) x = _)
  have hbase : paperDegreeSlope C * (paperUpperSaddle C * Real.sqrt (Real.log x)) ^ 2 / 4 = 2 * paperUpperVarpi C * Real.log x := by
    rw [mul_pow, Real.sq_sqrt hL, ← paper_upper_saddle_budget_identity C hreg]; ring
  rw [hbase] at hb
  have hn : -2 * paperUpperVarpi C * Real.log x + paperUpperEta C * paperAllocatedDepth C H x ≤ 0 := by
    nlinarith only [hb, mul_le_mul_of_nonneg_left hT (paperUpperEta_pos C).le,
      div_nonneg (mul_nonneg (paperDegreeSlope_pos C hreg.1).le (sq_nonneg (allocationWidth (paperUpperSaddle C) (paperUpperShift C) x))) (by norm_num : (0 : ℝ) ≤ 4), hS]
  rw [← paper_spatial_reserve_identity C] at hn
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  have hlevel : 2 / (d : ℝ) * (Real.log x + paperAllocatedDepth C H x) =
      2 * (Real.log 2 * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ)) := by
    change 2 / (d : ℝ) * (Real.log x + (paperDyadicStep C * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) - Real.log x)) = _
    unfold paperDyadicStep; field_simp; ring
  rw [hlevel] at hn
  have hg : paperAllocatedLogSide C H x + Real.log 2 * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) ≤ 0 := by
    change spatialBalanceLog C.smoothness d (Real.log x) (paperAllocatedDepth C H x) + _ ≤ 0; linarith only [hn]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x : ℝ) ≤ (paperAllocatedFinestLevel C H x : ℝ) :=
    ((le_div_iff₀ hl).mpr (by linarith only [hg])).trans (Nat.le_ceil _)
  exact ⟨by linarith only [hg, mul_nonneg hl.le (Nat.cast_nonneg (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x))],
    by exact_mod_cast hceil⟩

theorem eventually_paperAllocatedPilotBudget_le_one {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (A C₀ C_D : ℝ) (hC : 1 ≤ C₀) (hD : 1 ≤ C_D)
    (hDβ : 4 * paperDegreeSlope C ≤ C_D) (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, paperAllocatedPilotBudget C A C₀ C_D n ≤ 1 := by
  let H := C₀ * C_D; let β := paperDegreeSlope C; let a := paperUpperSaddle C; let off := paperUpperShift C
  have hC0 : 0 < C₀ := zero_lt_one.trans_le hC; have hD0 : 0 < C_D := zero_lt_one.trans_le hD
  have hH : 0 < H := mul_pos hC0 hD0; have hβ : 0 < β := paperDegreeSlope_pos C hreg.1
  have ha : 0 < a := paperUpperSaddle_pos C hreg; have hη : 0 < paperUpperEta C := paperUpperEta_pos C
  have hw := allocationWidth_tendsto_atTop ha off
  have htend : Tendsto (fun n : ℕ => 2 * C₀ * C_D ^ 2 * (allocationWidth a off n) ^ 2 * Real.exp (-2 * allocationWidth a off n)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) 2 (by norm_num)).const_mul (2 * C₀ * C_D ^ 2)
    have h1 : Tendsto (fun S : ℝ => 2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (-2 * S)) atTop (𝓝 0) := by
      convert h0 using 1 <;> simp [mul_assoc]
    exact h1.comp (hw.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (hw.eventually (eventually_ge_atTop (2 : ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard C hreg hH),
    tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_depth_le_width C hreg hH),
    tendsto_natCast_atTop_atTop.eventually (eventually_paper_total_degree_eq_floor C hreg.1 a off H ha),
    tendsto_natCast_atTop_atTop.eventually (eventually_actual_allocation_level_range (paperDyadicStep_pos C) ha hH (paperDegreeReserve_pos C hreg.1).le off),
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ))),
    eventually_ge_atTop (6 : ℕ)] with n hsmall hS hgrid hT hdeg hrange hL h6
  refine le_of_lt (lt_of_le_of_lt ?_ hsmall)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS0 : 0 < allocationWidth a off n := by linarith
  have hCS : 0 < C_D * allocationWidth a off n := mul_pos hD0 hS0
  have hΛ : (n : ℝ) / 12 ≤ (threeBlockSize n : ℝ) / 2 := by linarith [threeBlockSize_fraction h6]
  have hΛn : (threeBlockSize n : ℝ) / 2 ≤ n := by
    have : (threeBlockSize n : ℝ) ≤ n := by exact_mod_cast (show threeBlockSize n ≤ n by unfold threeBlockSize; omega)
    linarith [Nat.cast_nonneg (α := ℝ) (threeBlockSize n)]
  have hΛ0 : 0 < (threeBlockSize n : ℝ) / 2 := (div_pos hn0 (by norm_num)).trans_le hΛ
  let S := allocationWidth a off n; let J := paperDyadicTerminalLevel C a off H n
  have hS0' : 0 < S := hS0
  have hseries : paperAllocatedPilotSeries C A C₀ C_D n ≤ 2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by
    unfold paperAllocatedPilotSeries dyadicSeriesEnvelope
    refine Finset.sup'_le _ _ fun j _ => ?_
    let D := paperDyadicTotalDegree C a off H n j.val
    let z := allocationLevelPosition (paperDyadicStep C) a off H n j.val
    have hD_eq : D = Nat.floor (β * quadraticProfile S z) := hdeg j.val
    have hzS : z ≤ S := (hrange j.val (Finset.mem_range.mpr j.isLt)).2
    have hx_arg : paperPilotMomentFactor C A * dyadicPilotScale d j.val / ((threeBlockSize n : ℝ) / 2) ≤ C₀ * dyadicPilotScale d j.val / n := by
      have hp : 0 ≤ paperPilotMomentFactor C A := mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
      have hk := (dyadicPilotScale_pos d j.val).le
      exact (div_le_div_iff₀ hΛ0 hn0).mpr (by nlinarith [mul_le_mul_of_nonneg_right hcoef hk, mul_le_mul_of_nonneg_left hΛ (mul_nonneg hC0.le hk)])
    have harg_eq : C₀ * dyadicPilotScale d j.val / n = Real.exp z / (C_D * S) := by
      rw [dyadicPilotScale_eq_exp C]; dsimp [z, allocationLevelPosition, H, S]
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hn0, Real.exp_log (mul_pos hH hS0)]; field_simp [hS0.ne', hD0.ne', hn0.ne']; rfl
    let x := Real.exp z / (C_D * S)
    have hx0 : 0 < x := div_pos (Real.exp_pos z) hCS
    have hser_le : dyadicPilotSeries C A ((threeBlockSize n : ℝ) / 2) j.val (paperDyadicApproximationDegree C a off H n j.val) ≤
        ∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) * x ^ (k + 1) := by
      unfold dyadicPilotSeries
      have heq : (∑ k : Fin D, ((k.val + 1).factorial : ℝ) *
            (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
              preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j.val) / ((threeBlockSize n : ℝ) / 2)) ^ (k.val + 1)) =
          ∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) *
            (paperPilotMomentFactor C A * dyadicPilotScale d j.val / ((threeBlockSize n : ℝ) / 2)) ^ (k + 1) := by
        simpa only [paperPilotMomentFactor, mul_assoc] using Fin.sum_univ_eq_sum_range (fun k : ℕ =>
          ((k + 1).factorial : ℝ) * (paperPilotMomentFactor C A * dyadicPilotScale d j.val / ((threeBlockSize n : ℝ) / 2)) ^ (k + 1)) D
      change (∑ k : Fin D, _) ≤ _; rw [heq]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have : 0 ≤ paperPilotMomentFactor C A := mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
        exact div_nonneg (mul_nonneg this (dyadicPilotScale_pos d j.val).le) hΛ0.le) (hx_arg.trans_eq harg_eq) _) (Nat.cast_nonneg _)
    have hwt_le : max 1 (((threeBlockSize n : ℝ) / 2) / dyadicPilotScale d j.val) ≤ max 1 (C₀ / x) := by
      rw [show C₀ / x = (n : ℝ) / dyadicPilotScale d j.val by dsimp only [x]; rw [← harg_eq]; field_simp [hC0.ne', (dyadicPilotScale_pos d j.val).ne']]
      exact max_le_max le_rfl (div_le_div_of_nonneg_right hΛn (dyadicPilotScale_pos d j.val).le)
    refine (mul_le_mul hser_le hwt_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
    have hDf : (D : ℝ) ≤ β * quadraticProfile S z := by rw [hD_eq]; exact Nat.floor_le (mul_nonneg hβ.le ((by positivity : 0 ≤ S / 4).trans (quadraticProfile_lower hS0)))
    rcases le_or_gt z 0 with hz0 | hz0
    · have hcoarse : Real.exp z * quadraticProfile S z ≤ 5 * S / 4 := by
        let f : ℝ → ℝ := fun u => Real.exp u * quadraticProfile S u
        have hd (u : ℝ) : HasDerivAt f (Real.exp u * (quadraticProfile S u + 2 * (u - S) / S)) u := by
          have hq : HasDerivAt (quadraticProfile S) (2 * (u - S) / S) u := by
            convert (hasDerivAt_const u (S / 4)).add (((hasDerivAt_const u S).sub (hasDerivAt_id u)).pow 2 |>.div_const S) using 1
            · funext v; simp [quadraticProfile, div_eq_mul_inv]
            · simp only [Pi.sub_apply, id_eq]; ring
          convert (Real.hasDerivAt_exp u).mul hq using 1; ring
        have hm : MonotoneOn f (Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
          fun u hu => by
            rw [(hd u).deriv]; have hu0 : u ≤ 0 := by simpa using interior_subset hu
            have hid : quadraticProfile S u + 2 * (u - S) / S = ((S - u) * (S - u - 2) + S ^ 2 / 4) / S := by dsimp [quadraticProfile]; field_simp; ring
            rw [hid]; exact mul_nonneg (Real.exp_pos u).le (div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hS0.le)
        simpa [f, quadraticProfile, show S / 4 + S ^ 2 / S = 5 * S / 4 by field_simp; ring] using hm hz0 (by simp) hz0
      have hDx : (D : ℝ) * x ≤ 1 / 2 := by
        dsimp [x]; rw [← mul_div_assoc]; refine (div_le_iff₀ hCS).2 ?_
        have := mul_le_mul_of_nonneg_right hDf (Real.exp_pos z).le
        have := mul_le_mul_of_nonneg_left hcoarse hβ.le
        have := mul_le_mul_of_nonneg_right hDβ hS0.le
        nlinarith [mul_nonneg hβ.le hS0.le]
      have hterm_g (k : ℕ) (hk : k < D) : ((k + 1).factorial : ℝ) * x ^ (k + 1) ≤ x * (1 / 2 : ℝ) ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hrat : ((k + 2 : ℕ) : ℝ) * x ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 2 ≤ D)) hx0.le).trans hDx
          have := ih (by omega)
          rw [show ((k + 1 + 1).factorial : ℝ) * x ^ (k + 1 + 1) = (((k + 2 : ℕ) : ℝ) * x) * (((k + 1).factorial : ℝ) * x ^ (k + 1)) by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring]
          exact (mul_le_mul hrat this (by positivity) (by norm_num)).trans_eq (by rw [pow_succ]; ring)
      have hser2 : (∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) * x ^ (k + 1)) ≤ 2 * x := by
        have hg : (∑ k ∈ Finset.range D, (1 / 2 : ℝ) ^ k) ≤ 2 := by
          have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := D) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          convert h using 1 <;> norm_num
        exact (Finset.sum_le_sum fun k hk => hterm_g k (Finset.mem_range.1 hk)).trans
          (by rw [← Finset.mul_sum]; nlinarith)
      have hxC : 1 ≤ C₀ / x := (le_div_iff₀ hx0).2 (by
        have h1 : x ≤ 1 := (div_le_one hCS).2 ((Real.exp_le_one_iff.2 hz0).trans (by nlinarith))
        linarith)
      rw [max_eq_right hxC]
      have h2C : (∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) * x ^ (k + 1)) * (C₀ / x) ≤ 2 * C₀ :=
        (mul_le_mul_of_nonneg_right hser2 (by positivity)).trans_eq (by field_simp)
      have hfac : 1 ≤ C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) :=
        one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (C_D * S - 1)]) (Real.one_le_exp_iff.2 (by positivity))
      exact h2C.trans (by nlinarith [mul_le_mul_of_nonneg_left hfac (show 0 ≤ 2 * C₀ by positivity)])
    · have hQup : quadraticProfile S z ≤ 5 * S / 4 := by
        have hsq : (S - z) ^ 2 ≤ S ^ 2 := by nlinarith [mul_nonneg hz0.le (sub_nonneg.mpr hzS)]
        dsimp [quadraticProfile]; have := (div_le_div_iff_of_pos_right hS0).mpr hsq
        rw [show S ^ 2 / S = S by field_simp] at this; linarith
      have hQfine : z * quadraticProfile S z ≤ S ^ 2 / 4 := by
        have hid : S ^ 2 / 4 - z * quadraticProfile S z = (S - z) * (2 * z - S) ^ 2 / (4 * S) := by dsimp [quadraticProfile]; field_simp; ring
        linarith [show 0 ≤ (S - z) * (2 * z - S) ^ 2 / (4 * S) from div_nonneg (mul_nonneg (sub_nonneg.mpr hzS) (sq_nonneg _)) (by positivity)]
      have hDle : (D : ℝ) ≤ C_D * S := by
        have := mul_le_mul_of_nonneg_left hQup hβ.le; have := mul_le_mul_of_nonneg_right hDβ hS0.le; nlinarith [mul_nonneg hβ.le hS0.le]
      have hDz : (D : ℝ) * z ≤ β * S ^ 2 / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hDf hz0.le, mul_le_mul_of_nonneg_left hQfine hβ.le]
      have hDx : (D : ℝ) * x ≤ Real.exp z := by
        refine (mul_le_mul_of_nonneg_right hDle hx0.le).trans_eq ?_; dsimp [x]; field_simp [hD0.ne', hS0'.ne']
      have hserF : (∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) * x ^ (k + 1)) ≤ C_D * S * Real.exp (β * S ^ 2 / 4) := by
        refine (Finset.sum_le_sum (g := fun _ => Real.exp (β * S ^ 2 / 4)) fun k hk => ?_).trans
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hDle (Real.exp_pos _).le)
        have hkD : k + 1 ≤ D := Finset.mem_range.1 hk
        have hfac : ((k + 1).factorial : ℝ) ≤ (D : ℝ) ^ (k + 1) := by exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hkD _)
        calc ((k + 1).factorial : ℝ) * x ^ (k + 1) ≤ (D : ℝ) ^ (k + 1) * x ^ (k + 1) := mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ((D : ℝ) * x) ^ (k + 1) := (mul_pow ..).symm
          _ ≤ Real.exp z ^ (k + 1) := pow_le_pow_left₀ (by positivity) hDx _
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * z) := (Real.exp_nat_mul ..).symm
          _ ≤ Real.exp (β * S ^ 2 / 4) := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkD) hz0.le).trans hDz)
      have hwtF : max 1 (C₀ / x) ≤ C₀ * C_D * S := max_le (by nlinarith) ((div_le_iff₀ hx0).2 (by
        have h1 : C₀ ≤ C₀ * Real.exp z := by simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.2 hz0.le) hC0.le
        exact h1.trans_eq (by dsimp [x]; field_simp [hD0.ne', hS0'.ne'])))
      refine (mul_le_mul hserF hwtF (by positivity) (by positivity)).trans ?_
      have : 0 ≤ C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by positivity
      nlinarith
  have hbudget := quadratic_allocation_budget hβ (by linarith only [hη]) hS0.le (rfl : S = _)
  have hbase : β * (a * Real.sqrt (Real.log n)) ^ 2 / 4 = 2 * paperUpperVarpi C * Real.log n := by
    rw [mul_pow, Real.sq_sqrt hL, ← paper_upper_saddle_budget_identity C hreg]; ring
  rw [hbase] at hbudget
  have hres : Real.exp (-2 * paperUpperVarpi C * Real.log n + paperUpperEta C * paperAllocatedDepth C H n) ≤
      Real.exp (-β * S ^ 2 / 4 - 2 * S) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hT hη.le])
  have hscale : (paperAllocatedSide C H n) ^ 2 * ((2 : ℝ) ^ J) ^ 2 ≤
      Real.exp (-2 * paperUpperVarpi C * Real.log n + paperUpperEta C * paperAllocatedDepth C H n) := by
    have hround : paperAllocatedSide C H n ≤ Real.exp (paperAllocatedLogSide C H n) := Real.exp_le_exp.mpr (dyadicRoundedLogSide_bounds hgrid.1).2
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hround 2
    have hj : ((2 : ℝ) ^ J) ^ 2 = Real.exp (2 / (d : ℝ) * (Real.log n + paperAllocatedDepth C H n)) := by
      have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
      have he : 2 / (d : ℝ) * (Real.log n + paperAllocatedDepth C H n) = (J : ℝ) * Real.log 2 * 2 := by
        change 2 / (d : ℝ) * (Real.log n + (paperDyadicStep C * (J : ℝ) - Real.log n)) = _
        unfold paperDyadicStep; field_simp; ring
      rw [he, show (J : ℝ) * Real.log 2 * 2 = ((2 : ℕ) : ℝ) * ((J : ℝ) * Real.log 2) by norm_num; ring,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    refine (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq ?_
    rw [hj, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
    simpa only [paperAllocatedLogSide, Nat.cast_ofNat, mul_comm _ (2 : ℝ)] using paper_spatial_reserve_identity C (Real.log n) (paperAllocatedDepth C H n)
  unfold paperAllocatedPilotBudget dyadicMultilevelBudget
  rw [paperAllocatedFinestLevel, ← dyadicRoundedSide_eq_inv_pow]
  refine (mul_le_mul (hscale.trans hres) hseries (dyadicSeriesEnvelope_nonneg C A _ (by positivity) _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [show Real.exp (-β * S ^ 2 / 4 - 2 * S) * (2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4)) =
      2 * C₀ * C_D ^ 2 * S ^ 2 * (Real.exp (-β * S ^ 2 / 4 - 2 * S) * Real.exp (β * S ^ 2 / 4)) by ring, ← Real.exp_add]
  congr 2; ring

theorem eventually_paper_allocated_master_rate {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℝ, 0 ≤ W → W ≤ 1 →
      (B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
        (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^
          (-paperSpatialExponent C)) ^ 2 +
        pairFluctuationScale (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n) * (1 + W) ≤
      paperAllocatedMasterConstant C B * paperAllocatedRiskScale C H n := by
  let ρ := ((d : ℝ) - 4 * C.smoothness) / (4 * ((d : ℝ) + 4))
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hreg.2) (by have : 0 < (d : ℝ) := Nat.cast_pos.mpr C.dimension_pos; positivity)
  have hlim : Tendsto (fun x => paperUpperRiskDepthCoefficient C * paperUpperSaddle C * (Real.sqrt (Real.log x) / Real.log x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_log_div_log.const_mul (paperUpperRiskDepthCoefficient C * paperUpperSaddle C)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_grid_guard C hreg hH),
    tendsto_natCast_atTop_atTop.eventually (eventually_paper_allocated_depth_le_width C hreg hH),
    tendsto_natCast_atTop_atTop.eventually (hlim.eventually (gt_mem_nhds hρ)),
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))),
    eventually_ge_atTop (1 : ℕ)] with n hgrid hT hsmall hL hn1 W hW hW1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbias : (paperAllocatedSide C H n *
      (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^ (-paperSpatialExponent C)) ^ 2 ≤
      paperAllocatedRiskScale C H n := by
    have hs := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (dyadicRoundedLogSide_bounds hgrid.1).2) 2
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
    rw [dyadicPilotScale_eq_exp C, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    unfold paperAllocatedRiskScale; congr 1
    have hdepth : Real.log n + paperAllocatedDepth C H n = paperDyadicStep C * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n : ℝ) := by
      change Real.log n + (paperDyadicStep C * (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n : ℝ) - Real.log n) = _; ring
    have hbal := spatial_balance hreg.1 hreg.2 (Real.log n) (paperAllocatedDepth C H n)
    have hrat := spatial_balance_rate hreg.1 hreg.2 (Real.log n) (paperAllocatedDepth C H n)
    rw [hdepth] at hbal; unfold paperAllocatedLogSide paperSpatialExponent paperUpperRiskDepthCoefficient; nlinarith only [hbal, hrat]
  have hroot : Real.exp (-Real.log n / 2) ≤ paperAllocatedRiskScale C H n := by
    have hchi : 0 < paperUpperRiskDepthCoefficient C := div_pos (mul_pos (by norm_num) (sub_pos.mpr hreg.1)) (by positivity)
    have hshift : 0 ≤ paperUpperShift C := add_nonneg (by norm_num) (div_nonneg (by linarith only [paperUpperEta_pos C]) (paperDegreeSlope_pos C hreg.1).le)
    have hS : allocationWidth (paperUpperSaddle C) (paperUpperShift C) n ≤ paperUpperSaddle C * Real.sqrt (Real.log n) := by
      unfold allocationWidth; linarith only [hshift]
    have hsm : paperUpperRiskDepthCoefficient C * paperUpperSaddle C * Real.sqrt (Real.log n) ≤ ρ * Real.log n := by
      rw [← mul_div_assoc] at hsmall; exact ((div_lt_iff₀ hL).mp hsmall).le
    have hgap : 1 / 2 - rateExponent C.smoothness d = 2 * ρ := by
      rw [half_minus_rateExponent hreg.1 hreg.2]; dsimp [ρ]
      have : (d : ℝ) + 4 ≠ 0 := by positivity
      field_simp; ring
    have hstep : Real.exp (-Real.log n / 2) ≤ Real.exp (-ρ * Real.log n) * paperAllocatedRiskScale C H n := by
      unfold paperAllocatedRiskScale; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (hT.trans hS) hchi.le, hsm, congrArg (· * Real.log n) hgap]
    have hle1 : Real.exp (-ρ * Real.log n) * paperAllocatedRiskScale C H n ≤ paperAllocatedRiskScale C H n := by
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith only [hρ, hL]))
        (show 0 ≤ paperAllocatedRiskScale C H n from (Real.exp_pos _).le)
    exact hstep.trans hle1
  have hpair : Real.exp (-Real.log n - (d : ℝ) / 2 * dyadicRoundedLogSide (paperAllocatedLogSide C H n)) ≤
      Real.exp ((d : ℝ) / 2 * Real.log 2) * paperAllocatedRiskScale C H n := by
    have hlo : spatialBalanceLog C.smoothness d (Real.log n) (paperAllocatedDepth C H n) - Real.log 2 ≤
        dyadicRoundedLogSide (spatialBalanceLog C.smoothness d (Real.log n) (paperAllocatedDepth C H n)) :=
      (dyadicRoundedLogSide_bounds hgrid.1).1.le
    unfold paperAllocatedRiskScale paperUpperRiskDepthCoefficient paperAllocatedLogSide
    rw [← spatial_balance_rate hreg.1 hreg.2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (d : ℝ) / 2)])
  have hfl : pairFluctuationScale (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n) ≤
      (1 + Real.exp ((d : ℝ) / 2 * Real.log 2)) * paperAllocatedRiskScale C H n := by
    have heq : pairFluctuationScale (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n) =
        Real.exp (-Real.log n / 2) + Real.exp (-Real.log n - (d : ℝ) / 2 * dyadicRoundedLogSide (paperAllocatedLogSide C H n)) := by
      unfold pairFluctuationScale dyadicRoundedLogSide paperAllocatedFinestLevel
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0, ← Real.exp_neg]; congr 1; ring
      · rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_pow,
          show (n : ℝ) = Real.exp (Real.log n) from (Real.exp_log hn0).symm, ← Real.exp_sub, Real.log_exp]; congr 1; ring
    rw [heq]; linarith only [hroot, hpair]
  have hsq : (B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
      (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^ (-paperSpatialExponent C)) ^ 2 =
      (B ^ 2 * (d : ℝ)) * (paperAllocatedSide C H n *
        (dyadicPilotScale d (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n)) ^ (-paperSpatialExponent C)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  rw [hsq]; unfold paperAllocatedMasterConstant
  nlinarith only [mul_le_mul_of_nonneg_left hbias (by positivity : 0 ≤ B ^ 2 * (d : ℝ)),
    mul_le_mul_of_nonneg_left (show 1 + W ≤ 2 by linarith only [hW1]) (pairFluctuationScale_nonneg (d := d) n ((2 : ℕ) ^ paperAllocatedFinestLevel C H n)), hfl]

theorem paper_allocated_risk_scale_upper {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, paperAllocatedRiskScale C H n ≤ A * paperUpperScale C n := by
  have hchi : 0 < paperUpperRiskDepthCoefficient C := div_pos (mul_pos (by norm_num) (sub_pos.mpr hreg.1)) (by positivity)
  obtain ⟨_, A, _, hA, ha⟩ := rounded_upper_saddle_scale_bracket (paperUpperSaddle_pos C hreg) hH
    (paperDyadicStep_pos C) (paperUpperShift C) (paperDegreeReserve C) (rateExponent C.smoothness d) hchi.le
  have hstretch : paperUpperRiskDepthCoefficient C * paperUpperSaddle C = stretchConstant C.smoothness d (paperTau C) :=
    upper_saddle_stretchConstant hreg.1 hreg.2 (paperTau_pos C)
  have hlog : paperUpperRiskDepthCoefficient C * (1 + paperDegreeReserve C) / 2 = lowerLogPower C.smoothness d + paperLogGap C := by
    have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
    have hdp : (d : ℝ) + 4 ≠ 0 := by positivity
    have hs0 : C.smoothness - 1 ≠ 0 := (sub_pos.mpr hreg.1).ne'
    have hcard : (anchoredDimension d C.order : ℝ) = (paperPolynomialDimension C : ℝ) - 1 := by
      unfold anchoredDimension paperPolynomialDimension
      rw [anchoredIndex_card, Nat.cast_sub (Nat.succ_le_of_lt (Nat.choose_pos (by omega))), Nat.cast_one]
    unfold paperUpperRiskDepthCoefficient paperDegreeReserve paperSpatialExponent lowerLogPower paperLogGap
    rw [hcard]; field_simp; ring
  refine ⟨A, hA, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  rw [paperUpperScale_eq_rateScale C hn2]; unfold rateScale rateLog
  simpa only [paperAllocatedRiskScale, paperAllocatedDepth, ← mul_assoc, hstretch, hlog] using hn.2

end NearlyMinimax
