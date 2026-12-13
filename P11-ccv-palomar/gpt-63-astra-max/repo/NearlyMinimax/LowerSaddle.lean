module

public import NearlyMinimax.Rates
public import NearlyMinimax.MomentRules

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace NearlyMinimax

/-!
# Asymptotics of the actual upper saddle parameters

This module proves the square-root and logarithmic expansions used for the
candidate upper allocation. All assertions concern explicit scalar sequences;
they do not assert statistical admissibility or an estimator risk bound.
-/

section
variable (a C H γ x : ℝ)

/-- The width `S=a_* sqrt(log n)-C_S`. -/
def allocationWidth : ℝ := a * Real.sqrt (Real.log x) - C

/-- The candidate terminal depth `T°`, before dyadic flooring. -/
def candidateTerminalDepth : ℝ :=
  allocationWidth a C x - Real.log (H * allocationWidth a C x) - γ * Real.log (allocationWidth a C x)

end

theorem tendsto_sqrt_log_atTop :
    Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop := by
  simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp Real.tendsto_log_atTop

section
variable {a H : ℝ} (ha : 0 < a) (hH : 0 < H) (C γ lam c : ℝ)
include ha in
theorem allocationWidth_tendsto_atTop :
    Tendsto (allocationWidth a C) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-C)
    (tendsto_sqrt_log_atTop.const_mul_atTop ha)
  measurability

theorem allocationWidth_div_sqrt_log_limit (a C : ℝ) :
    Tendsto (fun x : ℝ => allocationWidth a C x / Real.sqrt (Real.log x)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).sub (by
      simpa [div_eq_mul_inv] using tendsto_sqrt_log_atTop.inv_tendsto_atTop.const_mul C)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hp := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  unfold allocationWidth
  field_simp

include ha

include hH

/-- The logarithmic correction in `T°` is proved, including its constant limit. -/
theorem terminalDepth_expansion_limit :
    Tendsto (fun x : ℝ => candidateTerminalDepth a C H γ x - a * Real.sqrt (Real.log x) +
      (1 + γ) / 2 * Real.log (Real.log x)) atTop
        (𝓝 (-C - Real.log H - (1 + γ) * Real.log a)) := by
  have hl :
      Tendsto (fun x : ℝ => Real.log (allocationWidth a C x) - Real.log (Real.log x) / 2)
        atTop (𝓝 (Real.log a)) := by
    refine ((Real.continuousAt_log ha.ne').tendsto.comp (allocationWidth_div_sqrt_log_limit a C)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (allocationWidth_tendsto_atTop ha C).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hw
    simp only [Function.comp_apply]
    rw [Real.log_div hw.ne' (Real.sqrt_pos.2 (Real.log_pos hx)).ne', Real.log_sqrt (Real.log_pos hx).le]
  refine ((tendsto_const_nhds (x := -C - Real.log H)).sub (hl.const_mul (1 + γ))).congr' ?_
  filter_upwards [(allocationWidth_tendsto_atTop ha C).eventually
    (eventually_gt_atTop (0 : ℝ))] with x hw
  unfold candidateTerminalDepth allocationWidth
  unfold allocationWidth at hw
  rw [Real.log_mul hH.ne' hw.ne']
  ring

theorem candidateTerminalDepth_tendsto_atTop :
    Tendsto (candidateTerminalDepth a C H γ) atTop atTop := by
  have hw := allocationWidth_tendsto_atTop ha C
  have terminalDepth_div_width_limit :
      Tendsto (fun x : ℝ => candidateTerminalDepth a C H γ x / allocationWidth a C x)
        atTop (𝓝 1) := by
    have hw := allocationWidth_tendsto_atTop ha C
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hw).const_mul (1 + γ))).sub (by
        simpa [div_eq_mul_inv] using hw.inv_tendsto_atTop.const_mul (Real.log H))
    simp only [mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    simp only [Function.comp_apply, id_eq]
    unfold candidateTerminalDepth
    rw [Real.log_mul hH.ne' hx.ne']
    field_simp
    ring
  refine (hw.atTop_mul_pos zero_lt_one terminalDepth_div_width_limit).congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact mul_div_cancel₀ _ hx.ne'

/-- The unrounded allocation scale is therefore bounded above and below by the displayed rate. -/
theorem upper_saddle_scale_bracket :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      A * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
        c * (1 + γ) / 2 * Real.log (Real.log x)) ≤
          Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) ∧
      Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) ≤
        B * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
          c * (1 + γ) / 2 * Real.log (Real.log x)) := by
  let Q := Real.exp (c * (C + Real.log H + (1 + γ) * Real.log a))
  have hQ : 0 < Q := Real.exp_pos _
  have ht :
      Tendsto (fun x : ℝ =>
        Real.exp (-lam * Real.log x - c * candidateTerminalDepth a C H γ x) /
          Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
            c * (1 + γ) / 2 * Real.log (Real.log x))) atTop
        (𝓝 (Real.exp (c * (C + Real.log H + (1 + γ) * Real.log a)))) := by
    have hl := Real.continuous_exp.continuousAt.tendsto.comp
      ((terminalDepth_expansion_limit ha hH C γ).const_mul (-c))
    have hvalue : -c * (-C - Real.log H - (1 + γ) * Real.log a) =
        c * (C + Real.log H + (1 + γ) * Real.log a) := by ring
    rw [hvalue] at hl
    apply hl.congr'
    filter_upwards [] with x
    simp only [Function.comp_apply]
    rw [← Real.exp_sub]
    ring
  refine ⟨Q / 2, 2 * Q, by positivity, by positivity, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (by linarith : Q / 2 < Q)),
    ht.eventually (gt_mem_nhds (by linarith : Q < 2 * Q))] with x hlo hhi
  have hp := Real.exp_pos (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
    c * (1 + γ) / 2 * Real.log (Real.log x))
  exact ⟨((lt_div_iff₀ hp).1 hlo).le, ((div_lt_iff₀ hp).1 hhi).le⟩

end

/-- Natural flooring of the terminal log-cell count. -/
def roundedTerminalDepth (δ L T : ℝ) : ℝ :=
  δ * (Nat.floor ((L + T) / δ) : ℝ) - L

section
variable {δ L T c lam : ℝ} (hδ : 0 < δ) (hLT : 0 ≤ L + T)
include hδ hLT

/-- The exact one-cell loss due to dyadic terminal-depth rounding. -/
theorem roundedTerminalDepth_bounds :
    T - δ < roundedTerminalDepth δ L T ∧ roundedTerminalDepth δ L T ≤ T := by
  have hum := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hLT hδ.le)) hδ.le
  have hlm := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((L + T) / δ)) hδ
  have he : δ * ((L + T) / δ) = L + T := by field_simp
  rw [he] at hum hlm
  unfold roundedTerminalDepth
  constructor <;> linarith

end

section
variable {a β H δ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hH : 0 < H) (hδ : 0 < δ) (C γ : ℝ)
include ha hH

/-- The candidate terminal-cell count is eventually nonnegative. -/
theorem eventually_terminal_cell_log_nonneg :
    ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log x + candidateTerminalDepth a C H γ x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    (candidateTerminalDepth_tendsto_atTop ha hH C γ).eventually (eventually_ge_atTop (0 : ℝ))]
    with x hx ht
  positivity

include hδ

/-- This is the full scalar saddle rate after dyadic terminal-depth rounding. -/
theorem rounded_upper_saddle_scale_bracket (lam : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      A * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
        c * (1 + γ) / 2 * Real.log (Real.log x)) ≤
          Real.exp (-lam * Real.log x - c * roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C H γ x)) ∧
      Real.exp (-lam * Real.log x - c * roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C H γ x)) ≤
        B * Real.exp (-lam * Real.log x - c * a * Real.sqrt (Real.log x) +
          c * (1 + γ) / 2 * Real.log (Real.log x)) := by
  obtain ⟨A, B, hA, hB, hb⟩ := upper_saddle_scale_bracket ha hH C γ lam c
  refine ⟨A, Real.exp (c * δ) * B, hA, mul_pos (Real.exp_pos _) hB, ?_⟩
  filter_upwards [hb, eventually_terminal_cell_log_nonneg ha hH C γ] with x hx ht
  let L := Real.log x
  let T := candidateTerminalDepth a C H γ x
  obtain ⟨hl, hu⟩ :
      Real.exp (-lam * L - c * T) ≤ Real.exp (-lam * L - c * roundedTerminalDepth δ L T) ∧
        Real.exp (-lam * L - c * roundedTerminalDepth δ L T) ≤
          Real.exp (c * δ) * Real.exp (-lam * L - c * T) := by
    obtain ⟨hl, hu⟩ := roundedTerminalDepth_bounds hδ ht
    constructor
    · apply Real.exp_le_exp.2
      gcongr
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
  constructor
  · grind
  · apply hu.trans
    have hm := mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos (c * δ)).le
    linarith

omit hH hδ
include hβ

/-- The lower profile-degree threshold is met eventually by the actual width. -/
theorem eventually_width_degree_threshold (q : ℕ) :
    ∀ᶠ x : ℝ in atTop, (q : ℝ) + 2 ≤ β * allocationWidth a C x / 4 := by
  have he := ((allocationWidth_tendsto_atTop ha C).const_mul_atTop
      (by positivity : 0 < β / 4)).eventually (eventually_ge_atTop ((q : ℝ) + 2))
  grind

end

/-- Every fixed power of the logarithm is negligible relative to the sample size. -/
theorem tendsto_log_power_div_sample (p : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ p / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero

/-- A concrete eventual version sufficient for sample-size guards on degree scales. -/
theorem eventually_log_power_lt_sample (p A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, A * (Real.log x) ^ p < δ * x := by
  have h := (tendsto_log_power_div_sample p).const_mul A
  simp only [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℝ)] with x hx hx₀
  apply (div_lt_iff₀ hx₀).1
  grind

/-!
# The actual lower saddle allocation

This file constructs and analyzes the scalar parameters of `lem:saddle` in
`sections/lower_fisher.tex`. Natural ceilings are used for the polynomial
degree and the spatial grid. The statements in this file are deterministic
numeric allocation results; they do not postulate the local score construction
or its statistical energy estimate.
-/

section
variable (d m θ C x : ℝ)

def lowerSaddleM : ℕ := Nat.ceil (m * Real.sqrt (Real.log x))

def lowerSaddleD : ℕ := Nat.ceil ((d + 8) / 4 * lowerSaddleM m x)

def lowerSaddleOmegaZero : ℝ :=
  θ * lowerSaddleM m x - Real.log (lowerSaddleM m x) + C

def lowerSaddleGridBase : ℝ :=
  Real.exp ((Real.log x + lowerSaddleOmegaZero m θ C x) / d)

def lowerSaddleGrid : ℕ := Nat.ceil (lowerSaddleGridBase d m θ C x)

def lowerSaddleH : ℝ := (lowerSaddleGrid d m θ C x : ℝ)⁻¹

def lowerSaddleMu : ℝ := x * (lowerSaddleH d m θ C x) ^ d

def lowerSaddleOmega : ℝ :=
  d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x

end

theorem lowerSaddleM_rounding {m x : ℝ} (hm : 0 ≤ m) :
    m * Real.sqrt (Real.log x) ≤ (lowerSaddleM m x : ℝ) ∧
      (lowerSaddleM m x : ℝ) < m * Real.sqrt (Real.log x) + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hm (Real.sqrt_nonneg _))⟩

section
variable {m : ℝ} (hm : 0 < m)
include hm

theorem lowerSaddleM_tendsto_atTop :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun x => (lowerSaddleM_rounding hm.le).1)
  exact tendsto_sqrt_log_atTop.const_mul_atTop hm

theorem lowerSaddleM_div_sqrt_log_limit :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) / Real.sqrt (Real.log x))
      atTop (𝓝 m) := by
  have herr : Tendsto (fun x : ℝ =>
      ((lowerSaddleM m x : ℝ) - m * Real.sqrt (Real.log x)) /
        Real.sqrt (Real.log x)) atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => 1 / Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      simpa only [one_div] using! tendsto_sqrt_log_atTop.inv_tendsto_atTop
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.2 (lowerSaddleM_rounding hm.le).1) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (by linarith [(lowerSaddleM_rounding (x := x) hm.le).2])
        (Real.sqrt_nonneg _)
  have hh := (tendsto_const_nhds (x := m)).add herr
  simp only [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hz := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  field_simp
  ring

theorem lowerSaddleM_sq_div_log_limit :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) ^ 2 / Real.log x) atTop (𝓝 (m ^ 2)) := by
  refine ((lowerSaddleM_div_sqrt_log_limit hm).pow 2).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [div_pow, Real.sq_sqrt (Real.log_pos hx).le]

theorem lowerSaddleOmegaZero_div_M_limit (θ C : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleOmegaZero m θ C x / lowerSaddleM m x)
      atTop (𝓝 θ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have hh := ((tendsto_const_nhds (x := θ)).sub
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)).add (by
      simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul C)
  simp only [sub_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  simp only [Function.comp_apply, id_eq]
  unfold lowerSaddleOmegaZero
  field_simp

end

section
variable (d m θ C x : ℝ)

theorem lowerSaddleGrid_positive : 0 < (lowerSaddleGrid d m θ C x : ℝ) := by
  exact (Real.exp_pos _).trans_le (Nat.le_ceil (lowerSaddleGridBase d m θ C x))

theorem lowerSaddleH_positive : 0 < lowerSaddleH d m θ C x :=
  inv_pos.2 (lowerSaddleGrid_positive d m θ C x)

end

section
variable {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ)
include hd hm hθ

theorem lowerSaddleGridBase_tendsto_atTop :
    Tendsto (lowerSaddleGridBase d m θ C) atTop atTop := Real.tendsto_exp_atTop.comp
    ((Real.tendsto_log_atTop.atTop_add_atTop (by
        have ht := lowerSaddleM_tendsto_atTop hm
        refine (ht.atTop_mul_pos hθ (lowerSaddleOmegaZero_div_M_limit hm θ C)).congr' ?_
        filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
        exact mul_div_cancel₀ _ hx.ne')).atTop_div_const hd)

theorem lowerSaddleGrid_tendsto_atTop :
    Tendsto (fun x : ℝ => (lowerSaddleGrid d m θ C x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun x => Nat.le_ceil _)
  exact lowerSaddleGridBase_tendsto_atTop hd hm hθ C

theorem lowerSaddleGrid_div_base_limit :
    Tendsto (fun x : ℝ => (lowerSaddleGrid d m θ C x : ℝ) / lowerSaddleGridBase d m θ C x)
      atTop (𝓝 1) := by
  have herr : Tendsto (fun x : ℝ =>
      ((lowerSaddleGrid d m θ C x : ℝ) - lowerSaddleGridBase d m θ C x) /
        lowerSaddleGridBase d m θ C x) atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => 1 / lowerSaddleGridBase d m θ C x) atTop (𝓝 0) := by
      simpa only [one_div] using! (lowerSaddleGridBase_tendsto_atTop hd hm hθ C).inv_tendsto_atTop
    apply squeeze_zero' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) hu
    · exact div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (Real.exp_pos _).le
    · apply div_le_div_of_nonneg_right _ (show 0 ≤ lowerSaddleGridBase d m θ C x from (Real.exp_pos _).le)
      change (lowerSaddleGrid d m θ C x : ℝ) - lowerSaddleGridBase d m θ C x ≤ 1
      have hh := Nat.ceil_lt_add_one (show 0 ≤ lowerSaddleGridBase d m θ C x from (Real.exp_pos _).le)
      change (lowerSaddleGrid d m θ C x : ℝ) < lowerSaddleGridBase d m θ C x + 1 at hh
      linarith
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add herr
  simp only [add_zero] at hh
  refine hh.congr (fun x => ?_)
  have hp : lowerSaddleGridBase d m θ C x ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem lowerSaddleOmega_rounding_limit :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x)
      atTop (𝓝 0) := by
  have hh := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
    (lowerSaddleGrid_div_base_limit hd hm hθ C)).const_mul d
  simp only [Real.log_one, mul_zero] at hh
  refine hh.congr (fun x => ?_)
  simp only [Function.comp_apply]
  rw [Real.log_div (lowerSaddleGrid_positive d m θ C x).ne'
    (show lowerSaddleGridBase d m θ C x ≠ 0 from (Real.exp_pos _).ne')]
  unfold lowerSaddleGridBase lowerSaddleOmega
  rw [Real.log_exp]
  field_simp
  ring

omit hd hm hθ

theorem lowerSaddleMu_eq_exp {C x : ℝ} (hx : 0 < x) :
    lowerSaddleMu d m θ C x = Real.exp (-lowerSaddleOmega d m θ C x) := by
  unfold lowerSaddleMu
  calc
    _ = Real.exp (Real.log x) * Real.exp (Real.log (lowerSaddleH d m θ C x) * d) := by
      rw [Real.exp_log hx, Real.rpow_def_of_pos (lowerSaddleH_positive d m θ C x)]
    _ = _ := (Real.exp_add _ _).symm
    _ = _ := by
      congr 1
      unfold lowerSaddleH lowerSaddleOmega
      rw [Real.log_inv]
      ring

theorem lowerSaddleH_eq_exp {C x : ℝ} (hd : d ≠ 0) :
    lowerSaddleH d m θ C x =
      Real.exp (-(Real.log x + lowerSaddleOmega d m θ C x) / d) := by
  unfold lowerSaddleH lowerSaddleOmega
  have hh : -(Real.log x + (d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x)) / d =
      -Real.log (lowerSaddleGrid d m θ C x) := by field_simp; ring
  rw [hh, Real.exp_neg, Real.exp_log (lowerSaddleGrid_positive d m θ C x)]

include hd hm hθ

theorem lowerSaddleOmega_div_M_limit :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x / lowerSaddleM m x) atTop (𝓝 θ) := by
  have hh := (lowerSaddleOmegaZero_div_M_limit hm θ C).add
    ((lowerSaddleOmega_rounding_limit hd hm hθ C).mul
      (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop)
  simp only [mul_zero, add_zero] at hh
  convert! hh using 1
  funext x
  change lowerSaddleOmega d m θ C x / (lowerSaddleM m x : ℝ) =
    lowerSaddleOmegaZero m θ C x / (lowerSaddleM m x : ℝ) +
    (lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x) / (lowerSaddleM m x : ℝ)
  ring

theorem lowerSaddleOmega_tendsto_atTop :
    Tendsto (lowerSaddleOmega d m θ C) atTop atTop := by
  have ht := lowerSaddleM_tendsto_atTop hm
  refine (ht.atTop_mul_pos hθ (lowerSaddleOmega_div_M_limit hd hm hθ C)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact mul_div_cancel₀ _ hx.ne'

omit hd hθ in
theorem lowerSaddleM_div_log_limit :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) / Real.log x) atTop (𝓝 0) := by
  have hh := (lowerSaddleM_div_sqrt_log_limit hm).mul tendsto_sqrt_log_div_log
  simp only [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hz := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  field_simp

theorem lowerSaddleOmega_div_log_limit :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x / Real.log x) atTop (𝓝 0) := by
  have hh := (lowerSaddleOmega_div_M_limit hd hm hθ C).mul (lowerSaddleM_div_log_limit hm)
  simp only [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  field_simp

end

section
variable (s d m θ C CG cf : ℝ) (τM : ℕ → ℝ) (x : ℝ)

/-- `τM` denotes the interval exponent evaluated at the actual natural degree. -/
def lowerSaddleN : ℝ :=
  Real.exp (lowerSaddleLogN s d (Real.log x) (lowerSaddleOmega d m θ C x)
    (τM (lowerSaddleM m x)) (lowerSaddleM m x))

def lowerSaddleEta : ℝ := cf * (lowerSaddleH d m θ C x) ^ s

def lowerSaddleActivity : ℝ :=
  (lowerSaddleN s d m θ C τM x) ^ 2 * Real.exp (τM (lowerSaddleM m x) * lowerSaddleM m x)

def lowerSaddleRisk : ℝ :=
  (lowerSaddleEta s d m θ C cf x) ^ 2 / lowerSaddleActivity s d m θ C τM x

def lowerSaddleEnergyOne : ℝ :=
  x ^ (2 : ℕ) * (lowerSaddleH d m θ C x) ^ (d + 4 * s) *
    (lowerSaddleN s d m θ C τM x) ^ (-d)

def lowerSaddleEnergyTwo : ℝ :=
  x * (lowerSaddleH d m θ C x) ^ (4 * s) *
    Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) *
    (lowerSaddleN s d m θ C τM x) ^ (4 - d) *
    (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleM m x /
      ((lowerSaddleM m x + 1).factorial : ℝ)

def lowerSaddleEnergyThree : ℝ :=
  x * (lowerSaddleH d m θ C x) ^ (4 * s) *
    (lowerSaddleActivity s d m θ C τM x) ^ 2 *
    (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleD d m x /
      ((lowerSaddleD d m x + 1).factorial : ℝ)

theorem lowerSaddleN_positive :
    0 < lowerSaddleN s d m θ C τM x := Real.exp_pos _

theorem lowerSaddleActivity_positive :
    0 < lowerSaddleActivity s d m θ C τM x := by
  unfold lowerSaddleActivity
  exact mul_pos (sq_pos_of_pos (lowerSaddleN_positive s d m θ C τM x)) (Real.exp_pos _)

/-- The fixed endpoint estimate `τ≤τ_M≤τ+Cτ/M`, expressed without division. -/
def LowerExponentControl (τ Cτ : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, τ ≤ τM M ∧ (τM M - τ) * (M : ℝ) ≤ Cτ

end

section
variable {d m θ τ Cτ : ℝ} {τM : ℕ → ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ)
  (hcontrol : LowerExponentControl τM τ Cτ) (s C : ℝ)
include hm

theorem lowerSaddleM_nat_tendsto_atTop :
    Tendsto (lowerSaddleM m) atTop atTop :=
  tendsto_natCast_atTop_iff.1 (lowerSaddleM_tendsto_atTop hm)

include hcontrol

theorem lowerSaddleTau_limit :
    Tendsto (fun x : ℝ => τM (lowerSaddleM m x)) atTop (𝓝 τ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have he := (lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol
  have hh : Tendsto (fun x : ℝ => τM (lowerSaddleM m x) - τ) atTop (𝓝 0) := by
    apply squeeze_zero' (he.mono fun x hx => sub_nonneg.2 hx.1) _ (by
        simpa [div_eq_mul_inv] using! ht.inv_tendsto_atTop.const_mul Cτ)
    filter_upwards [he, ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hM
    exact (le_div_iff₀ hM).2 hx.2
  have h := hh.add_const τ
  measurability

include hd hθ

theorem lowerSaddleLogN_div_log_limit :
    Tendsto (fun x : ℝ => Real.log (lowerSaddleN s d m θ C τM x) / Real.log x)
      atTop (𝓝 ((d - 4 * s) / (d * (d + 4)))) := by
  have hh := (((tendsto_const_nhds (x := (d - 4 * s) / d)).sub
    ((lowerSaddleOmega_div_log_limit hd hm hθ C).const_mul (1 + 4 * s / d))).sub
    (((lowerSaddleTau_limit hm hcontrol).mul (lowerSaddleM_div_log_limit hm)).const_mul 2)).div_const (d + 4)
  simp only [mul_zero, sub_zero] at hh
  rw [div_div _ _ _] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  unfold lowerSaddleN lowerSaddleLogN
  rw [Real.log_exp]
  field_simp [(Real.log_pos hx).ne']

theorem lowerSaddleLogN_div_M_sq_limit :
    Tendsto (fun x : ℝ => Real.log (lowerSaddleN s d m θ C τM x) / (lowerSaddleM m x : ℝ) ^ 2)
      atTop (𝓝 (((d - 4 * s) / (d * (d + 4))) / m ^ 2)) := by
  refine ((lowerSaddleLogN_div_log_limit hd hm hθ hcontrol s C).div
      (lowerSaddleM_sq_div_log_limit hm) (pow_ne_zero 2 hm.ne')).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change (Real.log (lowerSaddleN s d m θ C τM x) / Real.log x) /
    ((lowerSaddleM m x : ℝ) ^ 2 / Real.log x) =
      Real.log (lowerSaddleN s d m θ C τM x) / (lowerSaddleM m x : ℝ) ^ 2
  field_simp [(Real.log_pos hx).ne']

omit hd hm hθ hcontrol

theorem lowerSaddleN_tendsto_atTop {s d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C : ℝ) :
    Tendsto (lowerSaddleN s d m θ C τM) atTop atTop := by
  have hd0 : 0 < d := by linarith
  have hh := Real.tendsto_log_atTop.atTop_mul_pos (by positivity)
    (lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C)
  have ht : Tendsto (fun x : ℝ => Real.log (lowerSaddleN s d m θ C τM x)) atTop atTop := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_div_cancel₀ _ (Real.log_pos hx).ne'
  exact (Real.tendsto_exp_atTop.comp ht).congr (fun x => Real.exp_log (lowerSaddleN_positive s d m θ C τM x))

include hd hm hθ

theorem lowerSaddleMu_tends_zero :
    Tendsto (lowerSaddleMu d m θ C) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (lowerSaddleOmega_tendsto_atTop hd hm hθ C))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (lowerSaddleMu_eq_exp hx).symm

omit hd hm hθ

theorem lowerSaddleEta_tends_zero {s d m θ : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C cf : ℝ) :
    Tendsto (lowerSaddleEta s d m θ C cf) atTop (𝓝 0) := by
  simpa only [Real.zero_rpow hs.ne', mul_zero] using! ((show Tendsto (lowerSaddleH d m θ C) atTop (𝓝 0) from (lowerSaddleGrid_tendsto_atTop hd hm hθ
      C).inv_tendsto_atTop).rpow_const (Or.inr hs.le)).const_mul cf

theorem tendsto_atBot_of_div_negative {f g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun x => f x / g x) atTop (𝓝 c))
    (hc : c < 0) : Tendsto f atTop atBot := by
  refine (hg.atTop_mul_neg hc hf).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact mul_div_cancel₀ _ hx.ne'

include hd hm hθ

end

section
variable {s d m θ γ C CG cf x : ℝ} (hs : 1 < s) (hd : 4 * s < d) (hcf : 0 < cf)
  (τM : ℕ → ℝ)
include hcf

theorem lowerSaddleRisk_positive :
    0 < lowerSaddleRisk s d m θ C cf τM x := by
  unfold lowerSaddleRisk lowerSaddleEta
  exact div_pos (sq_pos_of_pos (mul_pos hcf
    (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s)))
    (lowerSaddleActivity_positive s d m θ C τM x)

include hs hd

omit hs hd hcf

end

def lowerSaddleAliasUpper (s d m θ C CG : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  (d ^ 2 - 16 * s) / (d * (d + 4)) * lowerSaddleOmega d m θ C x +
    (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG + 1 - C) * lowerSaddleM m x

section
variable {s d m θ τ Cτ C CG : ℝ} {τM : ℕ → ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hm : 0 < m)
  (hθ : 0 < θ) (hCG : 0 < CG)
include hd hm hθ hCG

theorem eventually_log_energyTwo_le_aliasUpper
    (hbalance : θ * m ^ 2 = 4 * ((d - 4 * s) / (d * (d + 4)))) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (lowerSaddleEnergyTwo s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) ≤ lowerSaddleAliasUpper s d m θ C CG τM x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop (1 : ℝ)),
    (lowerSaddleGridBase_tendsto_atTop hd hm hθ C).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hx hM hb
  have hMnat : 1 ≤ lowerSaddleM m x := by exact_mod_cast hM
  let M := lowerSaddleM m x
  have hf : (M : ℝ) * Real.log M - M ≤ Real.log ((M + 1).factorial : ℝ) := by
    have hs := Stirling.le_log_factorial_stirling (Nat.ne_of_gt (by omega : 0 < M))
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hMnat)
    have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hfac : (M.factorial : ℝ) ≤ ((M + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ M)
    have hl := Real.log_le_log (by positivity : 0 < (M.factorial : ℝ)) hfac
    linarith
  have lowerSaddleOmega_rounding_bounds :
      lowerSaddleOmegaZero m θ C x ≤ lowerSaddleOmega d m θ C x ∧
        lowerSaddleOmega d m θ C x ≤ lowerSaddleOmegaZero m θ C x + d * Real.log 2 := by
    have hpos : 0 < lowerSaddleGridBase d m θ C x := Real.exp_pos _
    have hlow := Real.log_le_log hpos (Nat.le_ceil (lowerSaddleGridBase d m θ C x))
    change Real.log (lowerSaddleGridBase d m θ C x) ≤
      Real.log (lowerSaddleGrid d m θ C x) at hlow
    have hceil : (lowerSaddleGrid d m θ C x : ℝ) ≤ 2 * lowerSaddleGridBase d m θ C x := by
      have hh := Nat.ceil_lt_add_one hpos.le
      change (lowerSaddleGrid d m θ C x : ℝ) < lowerSaddleGridBase d m θ C x + 1 at hh
      linarith
    have hhigh := Real.log_le_log (lowerSaddleGrid_positive d m θ C x) hceil
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne'] at hhigh
    unfold lowerSaddleGridBase at hlow hhigh
    rw [Real.log_exp] at hlow hhigh
    unfold lowerSaddleOmega
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlow hd.le,
      mul_le_mul_of_nonneg_left hhigh hd.le, mul_div_cancel₀
        (Real.log x + lowerSaddleOmegaZero m θ C x) hd.ne']
  have hω := lowerSaddleOmega_rounding_bounds.1
  have hbudget : 4 * ((d - (4 * s)) / (d * (d + 4))) * Real.log x ≤ θ * (lowerSaddleM m x : ℝ) ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ m * Real.sqrt (Real.log x)) (by positivity)).2
      (lowerSaddleM_rounding (x := x) hm.le).1
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hx.le)] at hsq
    have hh := mul_le_mul_of_nonneg_left hsq hθ.le
    rw [← mul_assoc, hbalance] at hh
    order
  have log_lowerSaddleEnergyTwo_ratio :
      Real.log (lowerSaddleEnergyTwo s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) =
      4 * ((d - 4 * s) / (d * (d + 4))) * Real.log x +
        ((d ^ 2 - 16 * s) / (d * (d + 4)) - lowerSaddleM m x) * lowerSaddleOmega d m θ C x +
        (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG) * lowerSaddleM m x -
        Real.log ((lowerSaddleM m x + 1).factorial : ℝ) := by
    have hMu : 0 < lowerSaddleMu d m θ C x := by
      unfold lowerSaddleMu
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)
    have hH := lowerSaddleH_positive d m θ C x
    have hN := lowerSaddleN_positive s d m θ C τM x
    have hfac : 0 < ((lowerSaddleM m x + 1).factorial : ℝ) := by positivity
    unfold lowerSaddleEnergyTwo
    rw [Real.log_div (by positivity) (pow_ne_zero 2 (lowerSaddleActivity_positive s d m θ C τM x).ne'),
      Real.log_div (by positivity) hfac.ne', Real.log_pow]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_rpow hH, Real.log_exp, Real.log_rpow hN, Real.log_pow,
      Real.log_mul hCG.ne' hMu.ne', lowerSaddleMu_eq_exp (by linarith), Real.log_exp]
    unfold lowerSaddleActivity lowerSaddleN
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, Real.log_exp,
      lowerSaddleH_eq_exp hd.ne', Real.log_exp]
    unfold lowerSaddleLogN
    field_simp
    ring
  rw [log_lowerSaddleEnergyTwo_ratio]
  unfold lowerSaddleAliasUpper lowerSaddleOmegaZero at *
  nlinarith

omit hCG

theorem lowerSaddleAliasUpper_div_M_limit
    (hcontrol : LowerExponentControl τM τ Cτ) {s C CG : ℝ} :
    Tendsto (fun x : ℝ => lowerSaddleAliasUpper s d m θ C CG τM x / lowerSaddleM m x)
      atTop (𝓝 ((d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
        2 * d * τ / (d + 4) + Real.log CG + 1 - C)) := by
  have hh := ((lowerSaddleOmega_div_M_limit hd hm hθ C).const_mul
      ((d ^ 2 - 16 * s) / (d * (d + 4)))).add
    ((((lowerSaddleTau_limit hm hcontrol).const_mul (2 * d)).div_const (d + 4)).add_const
      (Real.log CG + 1 - C))
  have hid : (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
      (2 * d * τ / (d + 4) + (Real.log CG + 1 - C)) =
      (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
        2 * d * τ / (d + 4) + Real.log CG + 1 - C := by ring
  rw [hid] at hh
  refine hh.congr' ?_
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  unfold lowerSaddleAliasUpper
  field_simp
  ring

omit hd hm hθ

include hd hm in
theorem lowerSaddleD_div_M_limit :
    Tendsto (fun x : ℝ => (lowerSaddleD d m x : ℝ) / lowerSaddleM m x)
      atTop (𝓝 ((d + 8) / 4)) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have hu : Tendsto (fun x : ℝ => 1 / (lowerSaddleM m x : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using! ht.inv_tendsto_atTop
  have herr : Tendsto (fun x : ℝ =>
      ((lowerSaddleD d m x : ℝ) - (d + 8) / 4 * lowerSaddleM m x) / lowerSaddleM m x)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) hu
    · exact div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : 0 ≤ (d + 8) / 4 * (lowerSaddleM m x : ℝ) := by positivity
      have hh := Nat.ceil_lt_add_one hc
      change (lowerSaddleD d m x : ℝ) < (d + 8) / 4 * lowerSaddleM m x + 1 at hh
      linarith
  have hh := (tendsto_const_nhds (x := (d + 8) / 4)).add herr
  simp only [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  field_simp
  ring

def lowerSaddleCountUpper (s d m θ C CG x : ℝ) : ℝ :=
  (1 - 4 * s / d) * Real.log x +
    (lowerSaddleD d m x : ℝ) * (Real.log CG - lowerSaddleOmega d m θ C x)

include hs hd hm hθ hCG

theorem eventually_log_energyThree_le_countUpper :
    ∀ᶠ x : ℝ in atTop,
      Real.log (lowerSaddleEnergyThree s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) ≤ lowerSaddleCountUpper s d m θ C CG x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (lowerSaddleOmega_tendsto_atTop hd hm hθ C).eventually (eventually_ge_atTop (0 : ℝ))]
    with x hx hω
  have log_lowerSaddleEnergyThree_ratio :
      Real.log (lowerSaddleEnergyThree s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) =
        (1 - 4 * s / d) * Real.log x - 4 * s / d * lowerSaddleOmega d m θ C x +
        (lowerSaddleD d m x : ℝ) * (Real.log CG - lowerSaddleOmega d m θ C x) -
          Real.log ((lowerSaddleD d m x + 1).factorial : ℝ) := by
    have hMu : 0 < lowerSaddleMu d m θ C x := by
      unfold lowerSaddleMu
      exact mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)
    have hA := lowerSaddleActivity_positive s d m θ C τM x
    have hH := lowerSaddleH_positive d m θ C x
    unfold lowerSaddleEnergyThree
    rw [Real.log_div (by positivity) (pow_ne_zero 2 hA.ne'),
      Real.log_div (by positivity) (by positivity)]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_rpow hH, Real.log_pow, Real.log_pow, Real.log_mul hCG.ne' hMu.ne',
      lowerSaddleMu_eq_exp hx, Real.log_exp, lowerSaddleH_eq_exp hd.ne', Real.log_exp]
    field_simp
    ring
  rw [log_lowerSaddleEnergyThree_ratio]
  have hf : 0 ≤ Real.log ((lowerSaddleD d m x + 1).factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (lowerSaddleD d m x + 1))
  unfold lowerSaddleCountUpper
  have hp : 0 ≤ 4 * s / d * lowerSaddleOmega d m θ C x := by positivity
  linarith

omit hs hCG

theorem lowerSaddleCountUpper_div_log_limit
    (s C CG : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleCountUpper s d m θ C CG x / Real.log x)
      atTop (𝓝 (1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2)) := by
  have hconst : Tendsto (fun x : ℝ => Real.log CG / (lowerSaddleM m x : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using! (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.const_mul (Real.log CG)
  have hh := (tendsto_const_nhds (x := 1 - 4 * s / d)).add
    (((lowerSaddleD_div_M_limit hd hm).mul (hconst.sub (lowerSaddleOmega_div_M_limit hd hm hθ C))).mul (lowerSaddleM_sq_div_log_limit hm))
  have hid : 1 - 4 * s / d + ((d + 8) / 4 * (0 - θ) * m ^ 2) =
      1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2 := by ring
  rw [hid] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hMpos
  unfold lowerSaddleCountUpper
  field_simp [(Real.log_pos hx).ne']

end

section
variable {s d m θ C cf CG τ Cτ : ℝ} {τM : ℕ → ℝ} (hs : 1 < s) (hd : 4 * s < d)
  (hτ : 0 < τ) (hm : 0 < m) (hθ : 0 < θ) (hcf : 0 < cf) (hCG : 0 < CG)
  (hcontrol : LowerExponentControl τM τ Cτ) (hθrelation : 2 * (s - 1) * θ = d * τ)
  (hbalance : θ * m ^ 2 = 4 * ((d - 4 * s) / (d * (d + 4))))
include hs hd hm hθ hCG hbalance

include hcontrol

/-- The combined explicit numerical energy envelope is at most `3 CG B²` eventually. -/
theorem eventually_lowerSaddle_numeric_cost
    (hC : 1 + Real.log CG + (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
      2 * d * τ / (d + 4) < C) :
    ∀ᶠ x : ℝ in atTop,
      CG * ((lowerSaddleActivity s d m θ C τM x) ^ 2 +
        lowerSaddleEnergyOne s d m θ C τM x + lowerSaddleEnergyTwo s d m θ C CG τM x +
        lowerSaddleEnergyThree s d m θ C CG τM x) ≤
          3 * CG * (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have htwo :
      Tendsto (fun x : ℝ => lowerSaddleEnergyTwo s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) atTop (𝓝 0) := by
    have hb := Real.tendsto_exp_atBot.comp
      (tendsto_atBot_of_div_negative (lowerSaddleM_tendsto_atTop hm)
        (lowerSaddleAliasUpper_div_M_limit hd0 hm hθ hcontrol) (by linarith))
    apply squeeze_zero' _ _ hb
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hH := lowerSaddleH_positive d m θ C x
      have hN := lowerSaddleN_positive s d m θ C τM x
      have hA := lowerSaddleActivity_positive s d m θ C τM x
      unfold lowerSaddleEnergyTwo lowerSaddleMu
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_log_energyTwo_le_aliasUpper hd0 hm hθ hCG hbalance] with x hx hlog
      change _ ≤ Real.exp (lowerSaddleAliasUpper s d m θ C CG τM x)
      refine (Real.exp_log ?_).symm.trans_le (Real.exp_le_exp.2 hlog)
      have hH := lowerSaddleH_positive d m θ C x
      have hN := lowerSaddleN_positive s d m θ C τM x
      have hA := lowerSaddleActivity_positive s d m θ C τM x
      unfold lowerSaddleEnergyTwo lowerSaddleMu
      positivity
  have hthree :
      Tendsto (fun x : ℝ => lowerSaddleEnergyThree s d m θ C CG τM x /
        (lowerSaddleActivity s d m θ C τM x) ^ 2) atTop (𝓝 0) := by
    have hd0 : 0 < d := by linarith
    have hc : 1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2 < 0 := by
      rw [mul_assoc, hbalance]
      have hid : 1 - 4 * s / d - (d + 8) / 4 * (4 * ((d - 4 * s) / (d * (d + 4)))) =
        -4 * ((d - 4 * s) / (d * (d + 4))) := by field_simp; ring
      rw [hid]
      have hp : 0 < (d - 4 * s) / (d * (d + 4)) := by positivity
      linarith
    have hb := Real.tendsto_exp_atBot.comp
      (tendsto_atBot_of_div_negative Real.tendsto_log_atTop
        (lowerSaddleCountUpper_div_log_limit hd0 hm hθ s C CG) hc)
    apply squeeze_zero' _ _ hb
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hH := lowerSaddleH_positive d m θ C x
      have hA := lowerSaddleActivity_positive s d m θ C τM x
      unfold lowerSaddleEnergyThree lowerSaddleMu
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_log_energyThree_le_countUpper (s := s) (τM := τM)
          (by linarith) hd0 hm hθ hCG] with x hx hlog
      change _ ≤ Real.exp (lowerSaddleCountUpper s d m θ C CG x)
      refine (Real.exp_log ?_).symm.trans_le (Real.exp_le_exp.2 hlog)
      have hH := lowerSaddleH_positive d m θ C x
      have hA := lowerSaddleActivity_positive s d m θ C τM x
      unfold lowerSaddleEnergyThree lowerSaddleMu
      positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    htwo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hthree.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx h2 h3
  have hA :=
    sq_pos_of_pos (lowerSaddleActivity_positive s d m θ C τM x)
  have h2' := (div_lt_iff₀ hA).1 h2
  have h3' := (div_lt_iff₀ hA).1 h3
  have lowerSaddleEnergyOne_eq_activity_sq :
      lowerSaddleEnergyOne s d m θ C τM x = (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
    have hx2 : x ^ (2 : ℕ) = Real.exp ((2 : ℝ) * Real.log x) := by
      change x ^ (2 : ℕ) = Real.exp (((2 : ℕ) : ℝ) * Real.log x)
      rw [Real.exp_nat_mul, Real.exp_log hx]
    unfold lowerSaddleEnergyOne lowerSaddleActivity lowerSaddleN
    rw [hx2, Real.rpow_def_of_pos (lowerSaddleH_positive d m θ C x),
      Real.rpow_def_of_pos (Real.exp_pos _), mul_pow]
    simp only [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
    congr 1
    unfold lowerSaddleLogN
    field_simp
    ring
  rw [lowerSaddleEnergyOne_eq_activity_sq]
  nlinarith

omit hs hd hm hθ hCG hcontrol hbalance

theorem lowerSaddleRisk_residual_identity {x : ℝ} (τM : ℕ → ℝ)
    (hs : 1 < s) (hd : 4 * s < d) (hcf : 0 < cf)
    (hθrelation : 2 * (s - 1) * θ = d * τ) :
    Real.log (lowerSaddleRisk s d m θ C cf τM x) -
      rateLog (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x =
      (2 * Real.log cf - 2 * (s - 1) / (d + 4) * C) -
      (2 * d * τ / (d + 4)) * ((lowerSaddleM m x : ℝ) - m * Real.sqrt (Real.log x)) +
      (2 * (s - 1) / (d + 4)) * (Real.log (lowerSaddleM m x) - Real.log (Real.log x) / 2) -
      (2 * (s - 1) / (d + 4)) * (lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x) -
      (d / (d + 4)) * ((τM (lowerSaddleM m x) - τ) * lowerSaddleM m x) := by
  have hsm : 2 * (s - 1) ≠ 0 := by linarith
  have log_lowerSaddleRisk :
      Real.log (lowerSaddleRisk s d m θ C cf τM x) =
        2 * Real.log cf - rateExponent s d * Real.log x -
          (2 * (s - 1) * lowerSaddleOmega d m θ C x +
            d * τM (lowerSaddleM m x) * lowerSaddleM m x) / (d + 4) := by
    have hd0 : 0 < d := by linarith
    have hH := lowerSaddleH_positive d m θ C x
    have hEta : 0 < lowerSaddleEta s d m θ C cf x :=
      mul_pos hcf (Real.rpow_pos_of_pos hH s)
    unfold lowerSaddleRisk
    rw [Real.log_div (pow_ne_zero 2 hEta.ne') (lowerSaddleActivity_positive s d m θ C τM x).ne',
      Real.log_pow]
    unfold lowerSaddleEta lowerSaddleActivity
    rw [Real.log_mul hcf.ne' (Real.rpow_pos_of_pos hH s).ne', Real.log_rpow hH,
      Real.log_mul (pow_ne_zero 2 (lowerSaddleN_positive s d m θ C τM x).ne') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
    unfold lowerSaddleN
    rw [Real.log_exp]
    have hh := lower_saddle_rate hs hd (Real.log x) (lowerSaddleOmega d m θ C x)
      (τM (lowerSaddleM m x)) (lowerSaddleM m x)
    ring_nf at hh ⊢
    linarith
  rw [log_lowerSaddleRisk]
  unfold rateLog lowerLogPower lowerSaddleOmegaZero
  grind

include hs hd hm hθ hcf hcontrol hθrelation

theorem lowerSaddleRisk_residual_isBigO :
    (fun x : ℝ => Real.log (lowerSaddleRisk s d m θ C cf τM x) -
      rateLog (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have hd0 : 0 < d := by linarith
  have hceil : (fun x : ℝ => (lowerSaddleM m x : ℝ) - m * Real.sqrt (Real.log x))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with x
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonneg (sub_nonneg.2 (lowerSaddleM_rounding hm.le).1)]
    linarith [(lowerSaddleM_rounding (x := x) hm.le).2]
  have log_lowerSaddleM_residual_limit :
      Tendsto (fun x : ℝ => Real.log (lowerSaddleM m x) - Real.log (Real.log x) / 2)
        atTop (𝓝 (Real.log m)) := by
    refine ((Real.continuousAt_log hm.ne').tendsto.comp (lowerSaddleM_div_sqrt_log_limit hm)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hM
    simp only [Function.comp_apply]
    rw [Real.log_div hM.ne' (Real.sqrt_pos.2 (Real.log_pos hx)).ne',
      Real.log_sqrt (Real.log_pos hx).le]
  have hτ : (fun x : ℝ => (τM (lowerSaddleM m x) - τ) * lowerSaddleM m x)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound Cτ
    filter_upwards [(lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol] with x hx
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hx.1) (by positivity))]
    order
  have hh := ((((Asymptotics.isBigO_const_one
      (2 * Real.log cf - 2 * (s - 1) / (d + 4) * C) (atTop : Filter ℝ) (F := ℝ)).sub (hceil.const_mul_left (2 * d * τ / (d + 4)))).add
    ((log_lowerSaddleM_residual_limit.isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub
    (((lowerSaddleOmega_rounding_limit hd0 hm hθ C).isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub (hτ.const_mul_left (d / (d + 4)))
  exact hh.congr_left (fun x => (lowerSaddleRisk_residual_identity τM hs hd hcf hθrelation).symm)

/-- The actual rounded numeric risk is comparable to the exact displayed saddle scale. -/
theorem eventually_lowerSaddleRisk_rate_bracket :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      c * rateScale (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x ≤
        lowerSaddleRisk s d m θ C cf τM x ∧
      lowerSaddleRisk s d m θ C cf τM x ≤
        A * rateScale (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x := by
  obtain ⟨K, hK⟩ := (lowerSaddleRisk_residual_isBigO hs hd hm hθ hcf hcontrol hθrelation).bound
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_pos _, ?_⟩
  filter_upwards [hK] with x hx
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hx
  have hp := lowerSaddleRisk_positive (s := s) (d := d) (m := m) (θ := θ) (C := C) (x := x) hcf τM
  rcases abs_le.1 hx with ⟨hl, hu⟩
  unfold rateScale
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hp]
    bound
  · rw [← Real.exp_log hp]
    bound

def lowerSaddleTheta (s d τ : ℝ) : ℝ := d * τ / (2 * (s - 1))

omit hm hθ hcf hcontrol hθrelation
include hτ

theorem lowerSaddleCoefficient_pos :
    0 < lowerSaddleCoefficient s d τ := by
  have hd0 : 0 < d := by linarith
  unfold lowerSaddleCoefficient
  positivity

theorem lowerSaddleTheta_pos : 0 < lowerSaddleTheta s d τ := by
  have hd0 : 0 < d := by linarith
  unfold lowerSaddleTheta
  positivity

omit hd hτ in
theorem lowerSaddleTheta_relation :
    2 * (s - 1) * lowerSaddleTheta s d τ = d * τ := by
  unfold lowerSaddleTheta
  grind

theorem lowerSaddle_canonical_balance :
    lowerSaddleTheta s d τ * (lowerSaddleCoefficient s d τ) ^ 2 =
      4 * ((d - 4 * s) / (d * (d + 4))) := by
  have hd0 : 0 < d := by linarith
  have hp : 0 ≤ 8 * (d - 4 * s) * (s - 1) / (d ^ 2 * (d + 4) * τ) := by positivity
  unfold lowerSaddleTheta lowerSaddleCoefficient
  grind

omit hs hd hτ

/-- The exact shrunk-endpoint exponent supplies the saddle's fixed control hypothesis. -/
theorem exists_actual_lowerExponentControl {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧ LowerExponentControl (shrunkDensityExponent a b)
      (densityIntervalExponent a b) Cτ := by
        obtain ⟨K, hK⟩ := (densityIntervalExponent_differentiable_shrink ha hab).isBigO_sub.bound
        have ht : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
        refine ⟨max K 0, le_max_right _ _, ?_⟩
        filter_upwards [ht.eventually hK, ht.eventually (gt_mem_nhds (by linarith : 0 < (b - a) / 2)), eventually_ge_atTop (1 : ℕ)] with M hbound hMsmall hM
        have hMpos : 0 < (M : ℝ) := by positivity
        have hMinv := inv_nonneg.2 hMpos.le
        have hmono := densityIntervalExponent_shrink_mono ha hMinv
          (by linarith : a + (M : ℝ)⁻¹ < b - (M : ℝ)⁻¹)
        change densityIntervalExponent a b ≤ shrunkDensityExponent a b M at hmono
        constructor
        · exact hmono
        · simp only [Real.norm_eq_abs, sub_zero, add_zero, abs_of_nonneg hMinv] at hbound
          change |shrunkDensityExponent a b M - densityIntervalExponent a b| ≤ K * (M : ℝ)⁻¹ at hbound
          rw [abs_of_nonneg (sub_nonneg.2 hmono)] at hbound
          have hb := mul_le_mul_of_nonneg_right hbound hMpos.le
          rw [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at hb
          order

def lowerSaddleResponseQuantity (s d m θ C cf : ℝ) (q : ℕ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  (lowerSaddleEta s d m θ C cf x) ^ (4 * q) * (lowerSaddleN s d m θ C τM x) ^ d

include hs hd hm hθ hcf hcontrol in
theorem lowerSaddleResponseQuantity_tends_zero
    {q : ℕ} (hq : d / (4 * s) - 1 ≤ (q : ℝ)) (C : ℝ) :
    Tendsto (lowerSaddleResponseQuantity s d m θ C cf q τM) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hγ : 0 < (d - 4 * s) / (d * (d + 4)) := by positivity
  have hqmul : d ≤ 4 * s * ((q : ℝ) + 1) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4 * s)).1 (by linarith)
  have hc : (4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))) < 0 := by
    have hid : (4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))) =
        -4 * ((d - 4 * s) / (d * (d + 4))) + (d - 4 * s * ((q : ℝ) + 1)) / d := by
      field_simp
      ring
    rw [hid]
    have hn : (d - 4 * s * ((q : ℝ) + 1)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
    linarith
  have log_lowerSaddleEta_div_log_limit :
      Tendsto (fun x : ℝ => Real.log (lowerSaddleEta s d m θ C cf x) / Real.log x)
        atTop (𝓝 (-s / d)) := by
    have hh := (tendsto_const_div_log (Real.log cf)).sub (((tendsto_const_nhds (x := (1 : ℝ))).add
      (lowerSaddleOmega_div_log_limit hd0 hm hθ C)).const_mul (s / d))
    simp only [add_zero, mul_one, zero_sub, ← neg_div] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    unfold lowerSaddleEta
    rw [Real.log_mul hcf.ne' (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s).ne',
      Real.log_rpow (lowerSaddleH_positive d m θ C x), lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
    field_simp [(Real.log_pos hx).ne']
    ring
  have hlog : Tendsto (fun x : ℝ => Real.log (lowerSaddleResponseQuantity s d m θ C cf q τM x) / Real.log x)
      atTop (𝓝 ((4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))))) := by
    refine ((log_lowerSaddleEta_div_log_limit.const_mul
        ((4 : ℝ) * (q : ℝ))).add
        ((lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C).const_mul d)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hEta : 0 < lowerSaddleEta s d m θ C cf x :=
      mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s)
    unfold lowerSaddleResponseQuantity
    rw [Real.log_mul (pow_ne_zero (4 * q) hEta.ne')
      (Real.rpow_pos_of_pos (lowerSaddleN_positive s d m θ C τM x) d).ne',
      Real.log_pow, Real.log_rpow (lowerSaddleN_positive s d m θ C τM x)]
    push_cast
    ring
  have h := Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative Real.tendsto_log_atTop hlog hc)
  exact h.congr (fun x => Real.exp_log (by
    unfold lowerSaddleResponseQuantity lowerSaddleEta
    have hH := lowerSaddleH_positive d m θ C x
    have hN := lowerSaddleN_positive s d m θ C τM x
    positivity))

def lowerSaddleResponseOrder (s d : ℝ) : ℕ := max 2 (Nat.floor (d / (4 * s)))

theorem lowerSaddleResponseOrder_bound (_hs : 0 < s) (_hd : 0 ≤ d) :
    d / (4 * s) - 1 ≤ (lowerSaddleResponseOrder s d : ℝ) := by
  have hfloor := Nat.lt_floor_add_one (d / (4 * s))
  have hmax : (Nat.floor (d / (4 * s)) : ℝ) ≤ lowerSaddleResponseOrder s d := by
    exact_mod_cast le_max_right 2 (Nat.floor (d / (4 * s)))
  linarith

/-- The complete numerical regime of `eq:LB-regime`, for the actual saddle tuple. -/
def LowerSaddleReg (K η0 s d m θ C cf : ℝ) (M0 : ℕ) (τM : ℕ → ℝ) (x : ℝ) : Prop :=
  M0 ≤ lowerSaddleM m x ∧
  lowerSaddleD d m x = Nat.ceil ((d + 8) / 4 * lowerSaddleM m x) ∧
  1 ≤ lowerSaddleN s d m θ C τM x ∧
  0 < lowerSaddleMu d m θ C x ∧ lowerSaddleMu d m θ C x < 1 ∧
  (lowerSaddleM m x : ℝ) / K ≤ lowerSaddleOmega d m θ C x ∧
  lowerSaddleOmega d m θ C x ≤ K * lowerSaddleM m x ∧
  (lowerSaddleM m x : ℝ) ^ 2 / K ≤ Real.log (lowerSaddleN s d m θ C τM x) ∧
  Real.log (lowerSaddleN s d m θ C τM x) ≤ K * (lowerSaddleM m x : ℝ) ^ 2 ∧
  0 < lowerSaddleEta s d m θ C cf x ∧ lowerSaddleEta s d m θ C cf x ≤ η0 ∧
  lowerSaddleResponseQuantity s d m θ C cf (lowerSaddleResponseOrder s d) τM x ≤ 1

/-- The remaining fixed grid and mass hypotheses of `lem:score-risk` hold eventually. -/
theorem eventually_lowerSaddle_grid_and_mass {cm Cmgf : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hcm : 0 < cm) (hCmgf : 0 < Cmgf)
    (C : ℝ) (gridThreshold : ℕ) :
    ∀ᶠ x : ℝ in atTop, gridThreshold ≤ lowerSaddleGrid d m θ C x ∧
      8 * Cmgf * lowerSaddleMu d m θ C x ≤ cm / lowerSaddleM m x := by
  have hcap : 0 < cm / (8 * Cmgf) := by positivity
  have lowerSaddleM_mul_mu_tends_zero :
      Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) * lowerSaddleMu d m θ C x) atTop (𝓝 0) := by
    have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (lowerSaddleM_tendsto_atTop hm)).sub (lowerSaddleOmega_div_M_limit hd hm hθ C)
    simp only [zero_sub] at hh
    have ht : Tendsto (fun x : ℝ => Real.log (lowerSaddleM m x) - lowerSaddleOmega d m θ C x)
        atTop atBot := by
      apply tendsto_atBot_of_div_negative (lowerSaddleM_tendsto_atTop hm) _ (neg_neg_of_pos hθ)
      convert! hh using 1
      grind
    refine (Real.tendsto_exp_atBot.comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hM
    simp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log hM, lowerSaddleMu_eq_exp hx, Real.exp_neg]
    rfl
  filter_upwards [(tendsto_natCast_atTop_iff.1 (lowerSaddleGrid_tendsto_atTop hd hm hθ C)).eventually (eventually_ge_atTop gridThreshold),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
    lowerSaddleM_mul_mu_tends_zero.eventually (gt_mem_nhds hcap)] with x hx hM hmass
  refine ⟨hx, (le_div_iff₀ hM).2 ?_⟩
  have hh := (lt_div_iff₀ (by positivity : 0 < 8 * Cmgf)).1 hmass
  linarith

end

/-- The mass-tail envelope is negligible compared with the square of every displayed rate. -/
theorem exponential_sample_log_tail_over_rate_tends_zero {c : ℝ} (hc : 0 < c) (lam κ a : ℝ) :
    Tendsto (fun x : ℝ => 2 * Real.exp (-c * x / Real.log x) / (rateScale lam κ a x) ^ 2)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have hwithin : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨by
          simpa only [Real.rpow_one] using tendsto_log_power_div_sample 1, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    exact hwithin.inv_tendsto_nhdsGT_zero.congr (fun x => by
      simp [*])
  have hconst : Tendsto (fun x : ℝ => Real.log 2 / (x / Real.log x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using! hs.inv_tendsto_atTop.const_mul (Real.log 2)
  have hrate : Tendsto (fun x : ℝ => rateLog lam κ a x / Real.log x) atTop (𝓝 (-lam)) := by
    convert! (tendsto_normalized_log_scale lam κ a 0).neg using 1
    funext x
    ring
  have hcorr : Tendsto (fun x : ℝ => rateLog lam κ a x / (x / Real.log x)) atTop (𝓝 0) := by
    have hh := hrate.mul (by
        simpa only [Real.rpow_two] using tendsto_log_power_div_sample 2)
    simp only [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    field_simp
  have hh := (hconst.sub (tendsto_const_nhds (x := c))).sub (hcorr.const_mul 2)
  simp only [zero_sub, mul_zero, sub_zero] at hh
  have hlog : Tendsto (fun x : ℝ =>
      (Real.log 2 - c * x / Real.log x - 2 * rateLog lam κ a x) / (x / Real.log x))
      atTop (𝓝 (-c)) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    field_simp [(Real.log_pos hx).ne']
  have ht := tendsto_atBot_of_div_negative hs hlog (neg_neg_of_pos hc)
  refine (Real.tendsto_exp_atBot.comp ht).congr (fun x => ?_)
  change Real.exp (Real.log 2 - c * x / Real.log x - 2 * rateLog lam κ a x) = _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  unfold rateScale
  rw [show 2 * rateLog lam κ a x = ((2 : ℕ) : ℝ) * rateLog lam κ a x by rfl, Real.exp_nat_mul,
      show -c * x / Real.log x = -(c * x / Real.log x) by ring, Real.exp_neg]
  ring

def lowerSaddleExceptionalTail (d m θ C c x : ℝ) : ℝ :=
  2 * Real.exp (-c / ((lowerSaddleM m x : ℝ) ^ 2 * (lowerSaddleH d m θ C x) ^ d))

section
variable {d m θ c : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hc : 0 < c) (C : ℝ)
include hd hm hθ

theorem eventually_lowerSaddle_mass_variance_bound :
    ∀ᶠ x : ℝ in atTop,
      (lowerSaddleM m x : ℝ) ^ 2 * (lowerSaddleH d m θ C x) ^ d ≤
        2 * m ^ 2 * Real.log x / x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (lowerSaddleM_sq_div_log_limit hm).eventually (gt_mem_nhds (by nlinarith : m ^ 2 < 2 * m ^ 2)),
    (lowerSaddleMu_tends_zero hd hm hθ C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx hM hMu
  have hx0 : 0 < x := by linarith
  have hH : (lowerSaddleH d m θ C x) ^ d ≤ 1 / x := by
    apply (le_div_iff₀ hx0).2
    unfold lowerSaddleMu at hMu
    linarith
  have hM' := (div_lt_iff₀ (Real.log_pos hx)).1 hM
  apply le_trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
  simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using
    mul_le_mul_of_nonneg_right hM'.le (inv_nonneg.2 hx0.le)

include hc

/-- The paper's actual mass exception is `o(Psi²)`, without an exceptional-tail hypothesis. -/
theorem lowerSaddleExceptionalTail_over_rate_tends_zero {lam κ a : ℝ} :
    Tendsto (fun x : ℝ => lowerSaddleExceptionalTail d m θ C c x / (rateScale lam κ a x) ^ 2)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => by
    unfold lowerSaddleExceptionalTail rateScale
    positivity) _
      (exponential_sample_log_tail_over_rate_tends_zero
        (show 0 < c / (2 * m ^ 2) by positivity) lam κ a)
  have eventually_lowerSaddle_exceptionalTail_envelope :
      ∀ᶠ x : ℝ in atTop, lowerSaddleExceptionalTail d m θ C c x ≤
        2 * Real.exp (-(c / (2 * m ^ 2)) * x / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_lowerSaddle_mass_variance_bound hd hm hθ C] with x hx hM hbound
    have hh := div_le_div_of_nonneg_left hc.le
      (mul_pos (sq_pos_of_pos hM) (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)) hbound
    have hid : c / (2 * m ^ 2 * Real.log x / x) = (c / (2 * m ^ 2)) * x / Real.log x := by field_simp
    rw [hid] at hh
    unfold lowerSaddleExceptionalTail
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.2
    grind
  filter_upwards [eventually_lowerSaddle_exceptionalTail_envelope] with x hx
  gcongr

end

/-- Every fixed positive pair of limits lies strictly inside one fixed `Reg(K)` window. -/
theorem exists_regime_window {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 / K < u ∧ u < K ∧ 1 / K < v ∧ v < K := by
  let K := 2 + u + v + 1 / u + 1 / v
  have huinv : 0 < 1 / u := by positivity
  have hvinv : 0 < 1 / v := by positivity
  have hK : 0 < K := by dsimp [K]; linarith
  have h1u : 1 / u < K := by dsimp [K]; linarith
  have h1v : 1 / v < K := by dsimp [K]; linarith
  refine ⟨K, ?_, (div_lt_iff₀ hK).2 ?_, ?_, (div_lt_iff₀ hK).2 ?_, ?_⟩
  · dsimp [K]; linarith
  · simpa only [one_div, mul_inv_cancel₀ hu.ne'] using mul_lt_mul_of_pos_left h1u hu
  · dsimp [K]; linarith
  · simpa only [one_div, mul_inv_cancel₀ hv.ne'] using mul_lt_mul_of_pos_left h1v hv
  grind

/-- A fixed `K` works for the actual shrunk endpoints and every later fixed threshold. -/
theorem actual_lowerSaddle_fixed_regime_window {s d a b cf : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hcf : 0 < cf) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (C η0 : ℝ) (M0 : ℕ), 0 < η0 →
      ∀ᶠ x : ℝ in atTop,
        LowerSaddleReg K η0 s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf M0 (shrunkDensityExponent a b) x := by
  have hτ := densityIntervalExponent_pos ha hab
  have hm := lowerSaddleCoefficient_pos hs hd hτ
  have hθ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  have hγm : 0 < ((d - 4 * s) / (d * (d + 4))) /
      (lowerSaddleCoefficient s d (densityIntervalExponent a b)) ^ 2 := by positivity
  obtain ⟨K, hK, hθl, hθu, hNl, hNu⟩ := exists_regime_window hθ hγm
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  refine ⟨K, hK, fun C η0 M0 hη0 => ?_⟩
  let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
  let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
  have hd0 : 0 < d := by linarith
  have hω := lowerSaddleOmega_div_M_limit hd0 hm hθ C
  have hN := lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop M0),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
    (lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually (eventually_ge_atTop (1 : ℝ)),
    (lowerSaddleMu_tends_zero hd0 hm hθ C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hω.eventually (lt_mem_nhds hθl), hω.eventually (gt_mem_nhds hθu),
    hN.eventually (lt_mem_nhds hNl), hN.eventually (gt_mem_nhds hNu),
    (lowerSaddleEta_tends_zero (s := s) (by linarith) hd0 hm hθ C cf).eventually (gt_mem_nhds hη0),
    (lowerSaddleResponseQuantity_tends_zero hs hd hm hθ hcf hcontrol (lowerSaddleResponseOrder_bound (by linarith) hd0.le) C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx hM0 hMpos hN1 hMu1 hωl hωu hNl hNu hEta0 hRsp
  have hNl' := (lt_div_iff₀ (sq_pos_of_pos hMpos)).1 hNl
  refine ⟨hM0, rfl, hN1, by
      unfold lowerSaddleMu
      exact mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d), hMu1, ?_, ((div_lt_iff₀ hMpos).1 hωu).le, ?_, ((div_lt_iff₀ (sq_pos_of_pos hMpos)).1 hNu).le, mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s), hEta0.le, hRsp.le⟩
  · simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using ((lt_div_iff₀ hMpos).1 hωl).le
  grind

section
variable {s d a b cm Cmgf CG C : ℝ} (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a)
  (hab : a < b)
include hs hd ha hab

end

/-! The rounded deletion degree has a fixed linear bound in the source
resolution. The bound precedes the statistical sample and saddle shift. -/

theorem lowerSaddleD_le_fixed_multiple {d m x : ℝ} (hd : 0 ≤ d)
    (hM : 1 ≤ (lowerSaddleM m x : ℝ)) :
    (lowerSaddleD d m x : ℝ) ≤ ((d+8)/4+1)*(lowerSaddleM m x : ℝ) := by
  have h := Nat.ceil_lt_add_one
    (mul_nonneg (by positivity : 0 ≤ (d+8)/4) (Nat.cast_nonneg (lowerSaddleM m x)))
  change (lowerSaddleD d m x : ℝ) < (d+8)/4*(lowerSaddleM m x : ℝ)+1 at h
  linarith

end NearlyMinimax
