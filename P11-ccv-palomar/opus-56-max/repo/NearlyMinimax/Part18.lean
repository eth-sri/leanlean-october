module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part12
public import NearlyMinimax.Part17

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
def lowerSaddleM (m x) := Nat.ceil (m * Real.sqrt (Real.log x))

def lowerSaddleD (d m x : ℝ) := Nat.ceil ((d + 8) / 4 * lowerSaddleM m x)

def lowerSaddleOmegaZero (m θ C x) :=
  θ * lowerSaddleM m x - Real.log (lowerSaddleM m x) + C

def lowerSaddleGridBase (d m θ C x) :=
  Real.exp ((Real.log x + lowerSaddleOmegaZero m θ C x) / d)

def lowerSaddleGrid (d m θ C x) := Nat.ceil (lowerSaddleGridBase d m θ C x)

def lowerSaddleH (d m θ C x) := (lowerSaddleGrid d m θ C x : ℝ)⁻¹

def lowerSaddleMu (d m θ C x) := x * lowerSaddleH d m θ C x ^ d

def lowerSaddleOmega (d m θ C x) :=
  d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x

theorem lowerSaddleM_rounding (hm : 0 ≤ m) :
    m * Real.sqrt (Real.log x) ≤ lowerSaddleM m x ∧
      lowerSaddleM m x < m * Real.sqrt (Real.log x) + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem lowerSaddleM_tendsto_atTop (hm : 0 < m) :
    Tendsto (fun x => (lowerSaddleM m x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono fun x => (lowerSaddleM_rounding hm.le).1
  exact tendsto_sqrt_log_atTop.const_mul_atTop hm

theorem lowerSaddleM_div_sqrt_log_limit (hm : 0 < m) :
    Tendsto (fun x => lowerSaddleM m x / Real.sqrt (Real.log x))
      atTop (𝓝 m) := by
  have herr : Tendsto (fun x =>
      (lowerSaddleM m x - m * Real.sqrt (Real.log x)) /
        Real.sqrt (Real.log x)) atTop (𝓝 0) := by
    have hu : Tendsto (fun x => 1 / Real.sqrt (Real.log x)) atTop (𝓝 0) := by
      simpa using! tendsto_sqrt_log_atTop.inv_tendsto_atTop
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.2 (lowerSaddleM_rounding hm.le).1) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_gt_atTop _] with x hx
      exact div_le_div_of_nonneg_right (by linarith [(lowerSaddleM_rounding (x := x) hm.le).2])
        (Real.sqrt_nonneg _)
  have hh := tendsto_const_nhds (x := m).add herr
  simp at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hz := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  grind

theorem lowerSaddleM_sq_div_log_limit (hm : 0 < m) :
    Tendsto (fun x => lowerSaddleM m x ^ 2 / Real.log x) atTop (𝓝 (m ^ 2)) := by
  refine ((lowerSaddleM_div_sqrt_log_limit hm).pow 2).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [div_pow, Real.sq_sqrt (Real.log_pos hx).le]

theorem lowerSaddleOmegaZero_div_M_limit (hm : 0 < m) (θ C) :
    Tendsto (fun x => lowerSaddleOmegaZero m θ C x / lowerSaddleM m x)
      atTop (𝓝 θ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have hh := (tendsto_const_nhds (x := θ).sub (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)).add (by
    simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul C)
  simp only [sub_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  grind [lowerSaddleOmegaZero]

theorem lowerSaddleGrid_positive (d m θ C x) : 0 < (lowerSaddleGrid d m θ C x : ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil (lowerSaddleGridBase d m θ C x))

theorem lowerSaddleH_positive (d m θ C x) : 0 < lowerSaddleH d m θ C x :=
  inv_pos.2 (lowerSaddleGrid_positive d m θ C x)

theorem lowerSaddleGridBase_tendsto_atTop
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (lowerSaddleGridBase d m θ C) atTop atTop := Real.tendsto_exp_atTop.comp
    ((Real.tendsto_log_atTop.atTop_add_atTop ((by
      have ht := lowerSaddleM_tendsto_atTop hm
      refine (ht.atTop_mul_pos hθ (lowerSaddleOmegaZero_div_M_limit hm θ C)).congr' ?_
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
      grind))).atTop_div_const hd)

theorem lowerSaddleGrid_tendsto_atTop
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (fun x => (lowerSaddleGrid d m θ C x : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono fun x => Nat.le_ceil _
  exact lowerSaddleGridBase_tendsto_atTop hd hm hθ C

theorem lowerSaddleOmega_rounding_limit
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (fun x => lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x)
      atTop (𝓝 0) := by
  have hh := ((Real.continuousAt_log (by simp)).tendsto.comp
    ((by
      have herr : Tendsto (fun x =>
          (lowerSaddleGrid d m θ C x - lowerSaddleGridBase d m θ C x) /
            lowerSaddleGridBase d m θ C x) atTop (𝓝 0) := by
        have hu : Tendsto (fun x => 1 / lowerSaddleGridBase d m θ C x) atTop (𝓝 0) := by
          simpa using! (lowerSaddleGridBase_tendsto_atTop hd hm hθ C).inv_tendsto_atTop
        apply squeeze_zero' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) hu
        · exact div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (Real.exp_pos _).le
        · apply div_le_div_of_nonneg_right _ ((Real.exp_pos _).le)
          have hh := Nat.ceil_lt_add_one (show 0 ≤ lowerSaddleGridBase d m θ C x from (Real.exp_pos _).le)
          grind [lowerSaddleGrid]
      have hh := tendsto_const_nhds (x := 1).add herr
      simp at hh
      refine hh.congr fun x => ?_
      have hp : lowerSaddleGridBase d m θ C x ≠ 0 := (Real.exp_pos _).ne'
      grind : Tendsto (fun x => lowerSaddleGrid d m θ C x / lowerSaddleGridBase d m θ C x)
      atTop (𝓝 1)))).const_mul d
  simp only [Real.log_one, mul_zero] at hh
  refine hh.congr fun x => ?_
  simp
  rw [Real.log_div (lowerSaddleGrid_positive d m θ C x).ne'
    (by simp [lowerSaddleGridBase])]
  unfold lowerSaddleGridBase lowerSaddleOmega
  rw [Real.log_exp]
  grind

theorem lowerSaddleOmega_rounding_bounds (hd : 0 < d)
    (hb : 1 ≤ lowerSaddleGridBase d m θ C x) :
    lowerSaddleOmegaZero m θ C x ≤ lowerSaddleOmega d m θ C x ∧
      lowerSaddleOmega d m θ C x ≤ lowerSaddleOmegaZero m θ C x + d * Real.log 2 := by
  have hpos : 0 < lowerSaddleGridBase d m θ C x := Real.exp_pos _
  have hlow := Real.log_le_log hpos (Nat.le_ceil _)
  change Real.log _ ≤
    Real.log (lowerSaddleGrid d m θ C x) at hlow
  have hceil : lowerSaddleGrid d m θ C x ≤ 2 * lowerSaddleGridBase d m θ C x := by
    have hh := Nat.ceil_lt_add_one hpos.le
    grind [lowerSaddleGrid]
  have hhigh := Real.log_le_log (lowerSaddleGrid_positive d m θ C x) hceil
  rw [Real.log_mul (by simp) hpos.ne'] at hhigh
  unfold lowerSaddleGridBase at hlow hhigh
  rw [Real.log_exp] at hlow hhigh
  unfold lowerSaddleOmega
  constructor <;> nlinarith [mul_div_cancel₀
      (Real.log x + lowerSaddleOmegaZero m θ C x) hd.ne']

theorem lowerSaddleMu_eq_exp (hx : 0 < x) :
    lowerSaddleMu d m θ C x = Real.exp (-lowerSaddleOmega d m θ C x) := by
  unfold lowerSaddleMu
  calc
    _ = _ := by
      rw [Real.exp_log hx, Real.rpow_def_of_pos (lowerSaddleH_positive d m θ C x)]
    _ = Real.exp (Real.log x + Real.log _ * d) := (Real.exp_add _ _).symm
    _ = _ := by
      unfold lowerSaddleH lowerSaddleOmega
      rw [Real.log_inv]
      ring

theorem lowerSaddleH_eq_exp (hd : d ≠ 0) :
    lowerSaddleH d m θ C x =
      Real.exp (-(Real.log x + lowerSaddleOmega d m θ C x) / d) := by
  unfold lowerSaddleH lowerSaddleOmega
  have hh : -(Real.log x + (d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x)) / d =
      -Real.log (lowerSaddleGrid d m θ C x) := by grind
  rw [hh, Real.exp_neg, Real.exp_log (lowerSaddleGrid_positive d m θ C x)]

theorem lowerSaddleOmega_div_M_limit
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (fun x => lowerSaddleOmega d m θ C x / lowerSaddleM m x) atTop (𝓝 θ) := by
  have hh := (lowerSaddleOmegaZero_div_M_limit hm θ C).add ((lowerSaddleOmega_rounding_limit hd hm hθ C).mul
    (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop)
  simp only [mul_zero, add_zero] at hh
  convert! hh using 1
  funext x
  change lowerSaddleOmega d m θ C x / lowerSaddleM m x =
    lowerSaddleOmegaZero m θ C x / lowerSaddleM m x +
    (lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x) / lowerSaddleM m x
  ring

theorem lowerSaddleOmega_tendsto_atTop
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (lowerSaddleOmega d m θ C) atTop atTop := by
  have ht := lowerSaddleM_tendsto_atTop hm
  refine (ht.atTop_mul_pos hθ (lowerSaddleOmega_div_M_limit hd hm hθ C)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  grind

theorem lowerSaddleM_div_log_limit (hm : 0 < m) :
    Tendsto (fun x => lowerSaddleM m x / Real.log x) atTop (𝓝 0) := by
  have hh := (lowerSaddleM_div_sqrt_log_limit hm).mul tendsto_sqrt_log_div_log
  simp at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop _] with x hx
  have hz := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  field_simp

theorem lowerSaddleOmega_div_log_limit
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (fun x => lowerSaddleOmega d m θ C x / Real.log x) atTop (𝓝 0) := by
  have hh := (lowerSaddleOmega_div_M_limit hd hm hθ C).mul (lowerSaddleM_div_log_limit hm)
  simp at hh
  refine hh.congr' ?_
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)] with x hx
  field_simp

/-- `τM` denotes the interval exponent evaluated at the actual natural degree. -/
def lowerSaddleN (s d m θ C) (τM : ℕ → ℝ) (x) :=
  Real.exp (lowerSaddleLogN s d (Real.log x) (lowerSaddleOmega d m θ C x)
    (τM (lowerSaddleM m x)) (lowerSaddleM m x))

def lowerSaddleEta (s d m θ C cf x : ℝ) := cf * lowerSaddleH d m θ C x ^ s

def lowerSaddleActivity (s d m θ C τM x) :=
  lowerSaddleN s d m θ C τM x ^ 2 * Real.exp (τM (lowerSaddleM m x) * lowerSaddleM m x)

def lowerSaddleRisk (s d m θ C cf τM x) :=
  lowerSaddleEta s d m θ C cf x ^ 2 / lowerSaddleActivity s d m θ C τM x

def lowerSaddleEnergyOne (s d m θ C τM x) :=
  x ^ 2 * lowerSaddleH d m θ C x ^ (d + 4 * s) *
    lowerSaddleN s d m θ C τM x ^ (-d)

def lowerSaddleEnergyTwo (s d m θ C CG τM x) :=
  x * lowerSaddleH d m θ C x ^ (4 * s) *
    Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) *
    lowerSaddleN s d m θ C τM x ^ (4 - d) *
    (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleM m x /
      (lowerSaddleM m x + 1).factorial

def lowerSaddleEnergyThree (s d m θ C CG τM x) :=
  x * lowerSaddleH d m θ C x ^ (4 * s) *
    lowerSaddleActivity s d m θ C τM x ^ 2 *
    (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleD d m x /
      (lowerSaddleD d m x + 1).factorial

theorem lowerSaddleN_positive (s d m θ C τM x) :
    0 < lowerSaddleN s d m θ C τM x := Real.exp_pos _

theorem lowerSaddleActivity_positive (s d m θ C τM x) :
    0 < lowerSaddleActivity s d m θ C τM x := mul_pos (by simp [lowerSaddleN_positive]) (Real.exp_pos _)

/-- The fixed endpoint estimate `τ≤τ_M≤τ+Cτ/M`, expressed without division. -/
def LowerExponentControl (τM : ℕ → ℝ) (τ Cτ) :=
  ∀ᶠ M : ℕ in atTop, τ ≤ τM M ∧ (τM M - τ) * M ≤ Cτ

theorem lowerSaddleM_nat_tendsto_atTop (hm : 0 < m) :
    Tendsto (lowerSaddleM m) atTop atTop :=
  tendsto_natCast_atTop_iff.1 (lowerSaddleM_tendsto_atTop hm)

theorem lowerSaddleTau_limit
    (hm : 0 < m) (hcontrol : LowerExponentControl τM τ Cτ) :
    Tendsto (fun x => τM (lowerSaddleM m x)) atTop (𝓝 τ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have he := (lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol
  have hh : Tendsto (fun x => τM (lowerSaddleM m x) - τ) atTop (𝓝 0) := by
    apply squeeze_zero' (he.mono (by grind)) _ (by
    simpa using! ht.inv_tendsto_atTop.const_mul Cτ)
    filter_upwards [he, ht.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hM
    exact (le_div_iff₀ hM).2 hx.2
  have h := hh.add_const τ
  grind

theorem lowerSaddleLogN_div_log_limit
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (s C) :
    Tendsto (fun x => Real.log (lowerSaddleN s d m θ C τM x) / Real.log x)
      atTop (𝓝 ((d - 4 * s) / (d * (d + 4)))) := by
  have hh := ((tendsto_const_nhds (x := (d - 4 * s) / d).sub ((lowerSaddleOmega_div_log_limit hd hm hθ C).const_mul (1 + 4 * s / d))).sub
    (((lowerSaddleTau_limit hm hcontrol).mul (lowerSaddleM_div_log_limit hm)).const_mul 2)).div_const (d + 4)
  simp at hh
  have hid : (d - 4 * s) / d / (d + 4) = (d - 4 * s) / (d * (d + 4)) := by grind
  rw [hid] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  unfold lowerSaddleN lowerSaddleLogN
  rw [Real.log_exp]
  field_simp [(Real.log_pos hx).ne']

theorem lowerSaddleLogN_div_M_sq_limit
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (s C) :
    Tendsto (fun x => Real.log (lowerSaddleN s d m θ C τM x) / lowerSaddleM m x ^ 2)
      atTop (𝓝 ((d - 4 * s) / (d * (d + 4)) / m ^ 2)) := by
  refine ((lowerSaddleLogN_div_log_limit hd hm hθ hcontrol s C).div
    (lowerSaddleM_sq_div_log_limit hm) (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change Real.log _ / Real.log x /
    (lowerSaddleM m x ^ 2 / Real.log x) =
      Real.log _ / lowerSaddleM m x ^ 2
  field_simp [(Real.log_pos hx).ne']

theorem lowerSaddleN_tendsto_atTop
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C) :
    Tendsto (lowerSaddleN s d m θ C τM) atTop atTop := by
  have hd0 : 0 < d := by linarith
  have hγ : 0 < (d - 4 * s) / (d * (d + 4)) := by positivity
  have ht : Tendsto (fun x => Real.log (lowerSaddleN s d m θ C τM x)) atTop atTop := by
    refine (Real.tendsto_log_atTop.atTop_mul_pos hγ
    (lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C)).congr' ?_
    filter_upwards [eventually_gt_atTop _] with x hx
    exact mul_div_cancel₀ _ (Real.log_pos hx).ne'
  exact (Real.tendsto_exp_atTop.comp ht).congr fun x => Real.exp_log (by simp [lowerSaddleN_positive])

theorem lowerSaddleMu_tends_zero
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (lowerSaddleMu d m θ C) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (lowerSaddleOmega_tendsto_atTop hd hm hθ C))).congr' ?_
  filter_upwards [eventually_gt_atTop _] with x hx
  exact (lowerSaddleMu_eq_exp hx).symm

theorem lowerSaddleEta_tends_zero
    (hs : 0 < s) (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C cf) :
    Tendsto (lowerSaddleEta s d m θ C cf) atTop (𝓝 0) := by
  simpa [Real.zero_rpow hs.ne'] using! ((((lowerSaddleGrid_tendsto_atTop hd hm hθ C).inv_tendsto_atTop)).rpow_const (Or.inr hs.le)).const_mul cf

theorem tendsto_atBot_of_div_negative {f g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun x => f x / g x) atTop (𝓝 c))
    (hc : c < 0) : Tendsto f atTop atBot := by
  refine (hg.atTop_mul_neg hc hf).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with x hx
  grind

theorem lowerSaddleM_mul_mu_tends_zero
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C) :
    Tendsto (fun x => lowerSaddleM m x * lowerSaddleMu d m θ C x) atTop (𝓝 0) := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (lowerSaddleM_tendsto_atTop hm)).sub (lowerSaddleOmega_div_M_limit hd hm hθ C)
  have ht : Tendsto (fun x => Real.log (lowerSaddleM m x) - lowerSaddleOmega d m θ C x)
      atTop atBot := by
    grind [tendsto_atBot_of_div_negative, lowerSaddleM_tendsto_atTop]
  refine (Real.tendsto_exp_atBot.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop _,
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx hM
  simp
  rw [Real.exp_sub, Real.exp_log hM, lowerSaddleMu_eq_exp hx, Real.exp_neg]
  rfl

theorem lowerSaddleRisk_positive (hcf : 0 < cf) (τM) :
    0 < lowerSaddleRisk s d m θ C cf τM x := div_pos (sq_pos_of_pos (mul_pos hcf
    (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s)))
    (by simp [lowerSaddleActivity_positive])

theorem log_lowerSaddleRisk
    (hs : 1 < s) (hd : 4 * s < d) (hcf : 0 < cf) (τM) :
    Real.log (lowerSaddleRisk s d m θ C cf τM x) =
      2 * Real.log cf - rateExponent s d * Real.log x -
        (2 * (s - 1) * lowerSaddleOmega d m θ C x +
          d * τM (lowerSaddleM m x) * lowerSaddleM m x) / (d + 4) := by
  have hd0 : 0 < d := by linarith
  have hH := lowerSaddleH_positive d m θ C x
  have hN := lowerSaddleN_positive s d m θ C τM x
  have hEta : 0 < lowerSaddleEta s d m θ C cf x :=
    mul_pos hcf (by positivity)
  unfold lowerSaddleRisk
  rw [Real.log_div (by positivity) (by grind [lowerSaddleActivity_positive]),
    Real.log_pow]
  unfold lowerSaddleEta lowerSaddleActivity
  rw [Real.log_mul hcf.ne' (by positivity), Real.log_rpow hH,
    Real.log_mul (by positivity) (by simp), Real.log_pow, Real.log_exp,
    lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
  unfold lowerSaddleN
  rw [Real.log_exp]
  have lower_saddle_rate (ω τ M) : -2 * s / d * ((Real.log x) + ω) - 2 * lowerSaddleLogN s d (Real.log x) ω τ M - τ * M =
    -rateExponent s d * (Real.log x) - (2 * (s - 1) * ω + d * τ * M) / (d + 4) := by
    unfold lowerSaddleLogN rateExponent
    grind
  have hh := lower_saddle_rate (lowerSaddleOmega d m θ C x)
    (τM (lowerSaddleM m x)) (lowerSaddleM m x)
  grind

theorem log_factorial_succ_lower (M : ℕ) (hM : 1 ≤ M) :
    M * Real.log M - M ≤ Real.log (M + 1).factorial := by
  have hs := Stirling.le_log_factorial_stirling (Nat.ne_of_gt (by omega : 0 < M))
  have hlogM : 0 ≤ Real.log M := by positivity
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hfac : M.factorial ≤ ((M + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ M)
  have hl := Real.log_le_log (by positivity) hfac
  linarith

theorem log_lowerSaddleEnergyTwo_ratio
    (hd : 0 < d) (hCG : 0 < CG) (hx : 0 < x) (τM) :
    Real.log (lowerSaddleEnergyTwo s d m θ C CG τM x /
      lowerSaddleActivity s d m θ C τM x ^ 2) =
    4 * ((d - 4 * s) / (d * (d + 4))) * Real.log x +
      ((d ^ 2 - 16 * s) / (d * (d + 4)) - lowerSaddleM m x) * lowerSaddleOmega d m θ C x +
      (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG) * lowerSaddleM m x -
      Real.log (lowerSaddleM m x + 1).factorial := by
  have hMu : 0 < lowerSaddleMu d m θ C x := by
    exact mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)
  have hH := lowerSaddleH_positive d m θ C x
  have hN := lowerSaddleN_positive s d m θ C τM x
  have hA := lowerSaddleActivity_positive s d m θ C τM x
  have hfac : 0 < ((lowerSaddleM m x + 1).factorial : ℝ) := by positivity
  unfold lowerSaddleEnergyTwo
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) hfac.ne', Real.log_pow]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow hH, Real.log_exp, Real.log_rpow hN, Real.log_pow,
    Real.log_mul hCG.ne' hMu.ne', lowerSaddleMu_eq_exp hx, Real.log_exp]
  unfold lowerSaddleActivity lowerSaddleN
  rw [Real.log_mul (by positivity) (by simp), Real.log_pow, Real.log_exp, Real.log_exp,
    lowerSaddleH_eq_exp hd.ne', Real.log_exp]
  unfold lowerSaddleLogN
  grind

def lowerSaddleAliasUpper (s d m θ C CG) (τM : ℕ → ℝ) (x) :=
  (d ^ 2 - 16 * s) / (d * (d + 4)) * lowerSaddleOmega d m θ C x +
    (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG + 1 - C) * lowerSaddleM m x

theorem eventually_log_energyTwo_le_aliasUpper
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hCG : 0 < CG)
    (hbalance : θ * m ^ 2 = 4 * ((d - 4 * s) / (d * (d + 4)))) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (lowerSaddleEnergyTwo s d m θ C CG τM x /
        lowerSaddleActivity s d m θ C τM x ^ 2) ≤ lowerSaddleAliasUpper s d m θ C CG τM x := by
  filter_upwards [eventually_gt_atTop _,
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop 1),
    (lowerSaddleGridBase_tendsto_atTop hd hm hθ C).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hx hM hb
  have hMnat : 1 ≤ lowerSaddleM m x := by simp_all
  have hf := log_factorial_succ_lower _ hMnat
  have hω := (lowerSaddleOmega_rounding_bounds hd hb).1
  have hbudget : 4 * ((d - 4 * s) / (d * (d + 4))) * Real.log x ≤ θ * lowerSaddleM m x ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).2 (lowerSaddleM_rounding (x := x) hm.le).1
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hx.le)] at hsq
    have hh := mul_le_mul_of_nonneg_left hsq hθ.le
    rwa [← mul_assoc, hbalance] at hh
  rw [log_lowerSaddleEnergyTwo_ratio hd hCG (by linarith) τM]
  unfold lowerSaddleAliasUpper lowerSaddleOmegaZero at *
  nlinarith

theorem lowerSaddleD_div_M_limit (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x => (lowerSaddleD d m x : ℝ) / lowerSaddleM m x)
      atTop (𝓝 ((d + 8) / 4)) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have hu : Tendsto (fun x => 1 / (lowerSaddleM m x : ℝ)) atTop (𝓝 0) := by
    simpa using! ht.inv_tendsto_atTop
  have herr : Tendsto (fun x =>
      (lowerSaddleD d m x - (d + 8) / 4 * lowerSaddleM m x) / lowerSaddleM m x)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) hu
    · exact div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (by positivity)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : 0 ≤ (d + 8) / 4 * lowerSaddleM m x := by positivity
      have hh := Nat.ceil_lt_add_one hc
      grind [lowerSaddleD]
  have hh := tendsto_const_nhds (x := (d + 8) / 4).add herr
  simp at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  grind

def lowerSaddleCountUpper (s d m θ C CG x) :=
  (1 - 4 * s / d) * Real.log x +
    lowerSaddleD d m x * (Real.log CG - lowerSaddleOmega d m θ C x)

theorem eventually_log_energyThree_le_countUpper
    (hs : 0 ≤ s) (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hCG : 0 < CG) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (lowerSaddleEnergyThree s d m θ C CG τM x /
        lowerSaddleActivity s d m θ C τM x ^ 2) ≤ lowerSaddleCountUpper s d m θ C CG x := by
  filter_upwards [eventually_gt_atTop _,
    (lowerSaddleOmega_tendsto_atTop hd hm hθ C).eventually (eventually_ge_atTop 0)]
    with x hx hω
  rw [(by
    have hMu : 0 < lowerSaddleMu d m θ C x := by
      exact mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)
    have hA := lowerSaddleActivity_positive s d m θ C τM x
    have hH := lowerSaddleH_positive d m θ C x
    unfold lowerSaddleEnergyThree
    rw [Real.log_div (by positivity) (pow_ne_zero 2 hA.ne'),
      Real.log_div (by positivity) (by positivity)]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_rpow hH, Real.log_pow, Real.log_pow, Real.log_mul hCG.ne' hMu.ne',
      lowerSaddleMu_eq_exp hx, Real.log_exp, lowerSaddleH_eq_exp hd.ne', Real.log_exp]
    ring : Real.log (lowerSaddleEnergyThree s d m θ C CG τM x /
    lowerSaddleActivity s d m θ C τM x ^ 2) =
    (1 - 4 * s / d) * Real.log x - 4 * s / d * lowerSaddleOmega d m θ C x +
    lowerSaddleD d m x * (Real.log CG - lowerSaddleOmega d m θ C x) -
      Real.log (lowerSaddleD d m x + 1).factorial)]
  have hf : 0 ≤ Real.log (lowerSaddleD d m x + 1).factorial :=
    by positivity
  unfold lowerSaddleCountUpper
  have hp : 0 ≤ 4 * s / d * lowerSaddleOmega d m θ C x := by positivity
  linarith

/-- The combined explicit numerical energy envelope is at most `3 CG B²` eventually. -/
theorem eventually_lowerSaddle_numeric_cost
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ) (hCG : 0 < CG)
    (hcontrol : LowerExponentControl τM τ Cτ)
    (hbalance : θ * m ^ 2 = 4 * ((d - 4 * s) / (d * (d + 4))))
    (hC : 1 + Real.log CG + (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
      2 * d * τ / (d + 4) < C) :
    ∀ᶠ x : ℝ in atTop,
      CG * (lowerSaddleActivity s d m θ C τM x ^ 2 +
        lowerSaddleEnergyOne s d m θ C τM x + lowerSaddleEnergyTwo s d m θ C CG τM x +
        lowerSaddleEnergyThree s d m θ C CG τM x) ≤
          3 * CG * lowerSaddleActivity s d m θ C τM x ^ 2 := by
  have hd0 : 0 < d := by linarith
  filter_upwards [eventually_gt_atTop 0,
    ((by
      have hu := tendsto_atBot_of_div_negative (lowerSaddleM_tendsto_atTop hm)
        ((by
          have hh := ((lowerSaddleOmega_div_M_limit hd0 hm hθ C).const_mul
            ((d ^ 2 - 16 * s) / (d * (d + 4)))).add ((((lowerSaddleTau_limit hm hcontrol).const_mul (2 * d)).div_const (d + 4)).add_const
            (Real.log CG + 1 - C))
          have hid : (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
              (2 * d * τ / (d + 4) + (Real.log CG + 1 - C)) =
              (d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
                2 * d * τ / (d + 4) + Real.log CG + 1 - C := by ring
          rw [hid] at hh
          refine hh.congr' ?_
          filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)] with x hx
          unfold lowerSaddleAliasUpper
          grind : Tendsto (fun x => lowerSaddleAliasUpper s d m θ C CG τM x / lowerSaddleM m x)
          atTop (𝓝 ((d ^ 2 - 16 * s) / (d * (d + 4)) * θ +
            2 * d * τ / (d + 4) + Real.log CG + 1 - C)))) (by linarith)
      apply squeeze_zero' _ _ (Real.tendsto_exp_atBot.comp hu)
      · filter_upwards [eventually_gt_atTop 0] with x hx
        have hH := lowerSaddleH_positive d m θ C x
        have hN := lowerSaddleN_positive s d m θ C τM x
        unfold lowerSaddleEnergyTwo lowerSaddleMu
        positivity
      · filter_upwards [eventually_gt_atTop 0,
          eventually_log_energyTwo_le_aliasUpper hd0 hm hθ hCG hbalance] with x hx hlog
        have hp : 0 < lowerSaddleEnergyTwo s d m θ C CG τM x /
            lowerSaddleActivity s d m θ C τM x ^ 2 := by
          have hH := lowerSaddleH_positive d m θ C x
          have hN := lowerSaddleN_positive s d m θ C τM x
          have hA := lowerSaddleActivity_positive s d m θ C τM x
          unfold lowerSaddleEnergyTwo lowerSaddleMu
          positivity
        simpa using (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.2 hlog) : Tendsto (fun x => lowerSaddleEnergyTwo s d m θ C CG τM x /
      lowerSaddleActivity s d m θ C τM x ^ 2) atTop (𝓝 0))).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    ((by
      have hd0 : 0 < d := by linarith
      have hu := tendsto_atBot_of_div_negative Real.tendsto_log_atTop
        ((by
          have hconst : Tendsto (fun x => Real.log CG / lowerSaddleM m x) atTop (𝓝 0) := by
            simpa using! (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.const_mul _
          have hh := tendsto_const_nhds (x := 1 - 4 * s / d).add
            (((lowerSaddleD_div_M_limit hd0 hm).mul (hconst.sub (lowerSaddleOmega_div_M_limit hd0 hm hθ C))).mul (lowerSaddleM_sq_div_log_limit hm))
          have hid : 1 - 4 * s / d + (d + 8) / 4 * (0 - θ) * m ^ 2 =
              1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2 := by ring
          rw [hid] at hh
          refine hh.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ),
            (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)] with x hx hMpos
          unfold lowerSaddleCountUpper
          field_simp [(Real.log_pos hx).ne'] : Tendsto (fun x => lowerSaddleCountUpper s d m θ C CG x / Real.log x)
          atTop (𝓝 (1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2)))) (by
        rw [mul_assoc _, hbalance]
        have hid : 1 - 4 * s / d - (d + 8) / 4 * (4 * ((d - 4 * s) / (d * (d + 4)))) =
          -4 * ((d - 4 * s) / (d * (d + 4))) := by field_simp; ring
        have hp : 0 < (d - 4 * s) / (d * (d + 4)) := by positivity
        linarith)
      apply squeeze_zero' _ _ (Real.tendsto_exp_atBot.comp hu)
      · filter_upwards [eventually_gt_atTop 0] with x hx
        have hH := lowerSaddleH_positive d m θ C x
        unfold lowerSaddleEnergyThree lowerSaddleMu
        positivity
      · filter_upwards [eventually_gt_atTop 0,
          eventually_log_energyThree_le_countUpper (s := s) (τM := τM)
            (by linarith) hd0 hm hθ hCG] with x hx hlog
        have hp : 0 < lowerSaddleEnergyThree s d m θ C CG τM x /
            lowerSaddleActivity s d m θ C τM x ^ 2 := by
          have hH := lowerSaddleH_positive d m θ C x
          have hA := lowerSaddleActivity_positive s d m θ C τM x
          unfold lowerSaddleEnergyThree lowerSaddleMu
          positivity
        simpa using (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.2 hlog) : Tendsto (fun x => lowerSaddleEnergyThree s d m θ C CG τM x /
      lowerSaddleActivity s d m θ C τM x ^ 2) atTop (𝓝 0))).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx h2 h3
  have hA : 0 < lowerSaddleActivity s d m θ C τM x ^ 2 :=
    by simp [lowerSaddleActivity_positive]
  have h2' := (div_lt_iff₀ hA).1 h2
  have h3' := (div_lt_iff₀ hA).1 h3
  rw [(by
    have hx2 : x ^ 2 = Real.exp (2 * Real.log x) := by
      change x ^ 2 = Real.exp ((2 : ℕ) * Real.log x)
      rw [Real.exp_nat_mul, Real.exp_log hx]
    unfold lowerSaddleEnergyOne lowerSaddleActivity lowerSaddleN
    rw [hx2, Real.rpow_def_of_pos (lowerSaddleH_positive d m θ C x),
      Real.rpow_def_of_pos (Real.exp_pos _), mul_pow]
    simp only [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
    unfold lowerSaddleLogN
    grind : lowerSaddleEnergyOne s d m θ C τM x = lowerSaddleActivity s d m θ C τM x ^ 2)]
  nlinarith

theorem lowerSaddleRisk_residual_identity (τM)
    (hs : 1 < s) (hd : 4 * s < d) (hcf : 0 < cf)
    (hθrelation : 2 * (s - 1) * θ = d * τ) :
    Real.log (lowerSaddleRisk s d m θ C cf τM x) -
      rateLog (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x =
      2 * Real.log cf - 2 * (s - 1) / (d + 4) * C -
      2 * d * τ / (d + 4) * (lowerSaddleM m x - m * Real.sqrt (Real.log x)) +
      2 * (s - 1) / (d + 4) * (Real.log (lowerSaddleM m x) - Real.log (Real.log x) / 2) -
      2 * (s - 1) / (d + 4) * (lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x) -
      d / (d + 4) * ((τM (lowerSaddleM m x) - τ) * lowerSaddleM m x) := by
  grind [log_lowerSaddleRisk, rateLog, lowerLogPower, lowerSaddleOmegaZero]

theorem lowerSaddleRisk_residual_isBigO
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ) (hcf : 0 < cf)
    (hcontrol : LowerExponentControl τM τ Cτ) (hθrelation : 2 * (s - 1) * θ = d * τ) :
    (fun x => Real.log (lowerSaddleRisk s d m θ C cf τM x) -
      rateLog (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x)
      =O[atTop] fun _ => (1 : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hceil : (fun x => lowerSaddleM m x - m * Real.sqrt (Real.log x))
      =O[atTop] fun _ => (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with x
    simp
    grind [lowerSaddleM_rounding]
  have hτ : (fun x => (τM (lowerSaddleM m x) - τ) * lowerSaddleM m x)
      =O[atTop] fun _ => (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound Cτ
    filter_upwards [(lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol] with x hx
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hx.1) (by positivity))]
    linarith
  have hh := ((((Asymptotics.isBigO_const_one
    (2 * Real.log cf - 2 * (s - 1) / (d + 4) * C) (atTop : Filter ℝ) (F := ℝ)).sub (hceil.const_mul_left (2 * d * τ / (d + 4)))).add
    ((((by
      refine ((Real.continuousAt_log hm.ne').tendsto.comp (lowerSaddleM_div_sqrt_log_limit hm)).congr' ?_
      filter_upwards [eventually_gt_atTop _,
        (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop _)] with x hx hM
      simp
      rw [Real.log_div hM.ne' (Real.sqrt_pos.2 (Real.log_pos hx)).ne',
        Real.log_sqrt (Real.log_pos hx).le] : Tendsto (fun x => Real.log (lowerSaddleM m x) - Real.log (Real.log x) / 2)
      atTop (𝓝 (Real.log m)))).isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub
    (((lowerSaddleOmega_rounding_limit hd0 hm hθ C).isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub (hτ.const_mul_left (d / (d + 4)))
  grind [lowerSaddleRisk_residual_identity]

/-- The actual rounded numeric risk is comparable to the exact displayed saddle scale. -/
theorem eventually_lowerSaddleRisk_rate_bracket
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ) (hcf : 0 < cf)
    (hcontrol : LowerExponentControl τM τ Cτ) (hθrelation : 2 * (s - 1) * θ = d * τ) :
    ∃ c A, 0 < c ∧ 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      c * rateScale (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x ≤
        lowerSaddleRisk s d m θ C cf τM x ∧
      lowerSaddleRisk s d m θ C cf τM x ≤
        A * rateScale (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x := by
  obtain ⟨K, hK⟩ := (lowerSaddleRisk_residual_isBigO hs hd hm hθ hcf hcontrol hθrelation).bound
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_pos _, ?_⟩
  filter_upwards [hK] with x hx
  simp at hx
  have hp := lowerSaddleRisk_positive (s := s) (d := d) (m := m) (θ := θ) (C := C) (x := x) hcf τM
  rcases abs_le.1 hx with ⟨hl, hu⟩
  unfold rateScale
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hp]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_log hp]
    simp_all

def lowerSaddleTheta (s d τ : ℝ) := d * τ / (2 * (s - 1))

theorem lowerSaddleCoefficient_pos
    (hs : 1 < s) (hd : 4 * s < d) (hτ : 0 < τ) :
    0 < lowerSaddleCoefficient s d τ := by
  have hd0 : 0 < d := by linarith
  unfold lowerSaddleCoefficient
  positivity

theorem lowerSaddleTheta_pos
    (hs : 1 < s) (hd : 4 * s < d) (hτ : 0 < τ) : 0 < lowerSaddleTheta s d τ := by
  have hd0 : 0 < d := by linarith
  unfold lowerSaddleTheta
  positivity

theorem lowerSaddle_canonical_balance
    (hs : 1 < s) (hd : 4 * s < d) (hτ : 0 < τ) :
    lowerSaddleTheta s d τ * lowerSaddleCoefficient s d τ ^ 2 =
      4 * ((d - 4 * s) / (d * (d + 4))) := by
  have hd0 : 0 < d := by linarith
  have hp : 0 ≤ 8 * (d - 4 * s) * (s - 1) / (d ^ 2 * (d + 4) * τ) := by positivity
  unfold lowerSaddleTheta lowerSaddleCoefficient
  grind

/-- The exact shrunk-endpoint exponent supplies the saddle's fixed control hypothesis. -/
theorem exists_actual_lowerExponentControl (ha : 0 < a) (hab : a < b) :
    ∃ Cτ, 0 ≤ Cτ ∧ LowerExponentControl (shrunkDensityExponent a b)
      (densityIntervalExponent a b) Cτ := exists_shrunkDensityExponent_control ha hab

/-- With all the paper's fixed constants substituted, the actual risk has its displayed rate. -/
theorem actual_lowerSaddleRisk_rate_bracket
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hcf : 0 < cf) (C) :
    ∃ c A, 0 < c ∧ 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      c * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x ≤
      lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ∧
      lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ≤
      A * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x := by
  have hτ := densityIntervalExponent_pos ha hab
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hh := eventually_lowerSaddleRisk_rate_bracket (C := C)
    hs hd (lowerSaddleCoefficient_pos hs hd hτ) (lowerSaddleTheta_pos hs hd hτ) hcf hcontrol
    ((by grind [lowerSaddleTheta]))
  rwa [(by
    have hd₀ : 0 < d := by linarith
    have hm : 0 ≤ 8 * (d - 4 * s) * (s - 1) / (d ^ 2 * (d + 4) * (densityIntervalExponent a b)) := by positivity
    have hk : 0 ≤ 2 * (densityIntervalExponent a b) * (s - 1) * (d - 4 * s) / (d + 4) ^ 3 := by positivity
    unfold lowerSaddleCoefficient stretchConstant
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    simp [mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hk]
    field_simp
    ring : 2 * d * (densityIntervalExponent a b) / (d + 4) * lowerSaddleCoefficient s d (densityIntervalExponent a b) = stretchConstant s d (densityIntervalExponent a b))] at hh

def lowerSaddleResponseQuantity (s d m θ C cf q τM x) :=
  lowerSaddleEta s d m θ C cf x ^ (4 * q) * lowerSaddleN s d m θ C τM x ^ d

def lowerSaddleResponseOrder (s d : ℝ) := max 2 (Nat.floor (d / (4 * s)))

/-- The complete numerical regime of `eq:LB-regime`, for the actual saddle tuple. -/
def LowerSaddleReg (K η0 s d m θ C cf M0 τM x) :=
  M0 ≤ lowerSaddleM m x ∧
  lowerSaddleD d m x = Nat.ceil ((d + 8) / 4 * lowerSaddleM m x) ∧
  1 ≤ lowerSaddleN s d m θ C τM x ∧
  0 < lowerSaddleMu d m θ C x ∧ lowerSaddleMu d m θ C x < 1 ∧
  lowerSaddleM m x / K ≤ lowerSaddleOmega d m θ C x ∧
  lowerSaddleOmega d m θ C x ≤ K * lowerSaddleM m x ∧
  lowerSaddleM m x ^ 2 / K ≤ Real.log (lowerSaddleN s d m θ C τM x) ∧
  Real.log (lowerSaddleN s d m θ C τM x) ≤ K * lowerSaddleM m x ^ 2 ∧
  0 < lowerSaddleEta s d m θ C cf x ∧ lowerSaddleEta s d m θ C cf x ≤ η0 ∧
  lowerSaddleResponseQuantity s d m θ C cf (lowerSaddleResponseOrder s d) τM x ≤ 1

theorem eventually_lowerSaddleReg
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ) (hcf : 0 < cf)
    (hη0 : 0 < η0) (_hK : 1 ≤ K) (hcontrol : LowerExponentControl τM τ Cτ)
    (hθlow : 1 / K < θ) (hθhigh : θ < K)
    (hNlow : 1 / K < (d - 4 * s) / (d * (d + 4)) / m ^ 2)
    (hNhigh : (d - 4 * s) / (d * (d + 4)) / m ^ 2 < K) (C M0) :
    ∀ᶠ x : ℝ in atTop, LowerSaddleReg K η0 s d m θ C cf M0 τM x := by
  have hd0 : 0 < d := by linarith
  have hω := lowerSaddleOmega_div_M_limit hd0 hm hθ C
  have hN := lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C
  have lowerSaddleResponseQuantity_tends_zero (q : ℕ) (hq : d / (4 * s) - 1 ≤ (q : ℝ)) : Tendsto (lowerSaddleResponseQuantity s d m θ C cf q τM) atTop (𝓝 0) := by
    have hd0 : 0 < d := by linarith
    have hγ : 0 < (d - 4 * s) / (d * (d + 4)) := by positivity
    have hqmul := by
      have hh : d / (4 * s) ≤ q + 1 := by linarith
      simpa [mul_comm] using (div_le_iff₀ (by positivity)).1 hh
    have hlog : Tendsto (fun x => Real.log (lowerSaddleResponseQuantity s d m θ C cf q τM x) / Real.log x)
        atTop (𝓝 (4 * q * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))))) := by
      refine ((((by
        have hh := (tendsto_const_div_log (Real.log cf)).sub ((tendsto_const_nhds (x := 1).add (lowerSaddleOmega_div_log_limit hd0 hm hθ C)).const_mul (s / d))
        simp [← neg_div] at hh
        refine hh.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        unfold lowerSaddleEta
        rw [Real.log_mul hcf.ne' (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s).ne',
          Real.log_rpow (lowerSaddleH_positive d m θ C x), lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
        field_simp [(Real.log_pos hx).ne']
        ring : Tendsto (fun x => Real.log (lowerSaddleEta s d m θ C cf x) / Real.log x)
        atTop (𝓝 (-s / d)))).const_mul
      (4 * (q : ℝ))).add
      ((lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C).const_mul d)).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hEta : 0 < lowerSaddleEta s d m θ C cf x :=
        mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s)
      unfold lowerSaddleResponseQuantity
      rw [Real.log_mul (by positivity)
        (Real.rpow_pos_of_pos (by simp [lowerSaddleN_positive]) d).ne',
        Real.log_pow, Real.log_rpow (by simp [lowerSaddleN_positive])]
      grind
    have ht := tendsto_atBot_of_div_negative Real.tendsto_log_atTop hlog (by
      have hid : 4 * q * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))) =
          -4 * ((d - 4 * s) / (d * (d + 4))) + (d - 4 * s * (q + 1)) / d := by
        field_simp
        ring
      have hn : (d - 4 * s * (q + 1)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
      linarith)
    exact (Real.tendsto_exp_atBot.comp ht).congr fun x => Real.exp_log (by
      unfold lowerSaddleResponseQuantity lowerSaddleEta
      have hH := lowerSaddleH_positive d m θ C x
      have hN := lowerSaddleN_positive s d m θ C τM x
      positivity)
  filter_upwards [eventually_gt_atTop 0,
    (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop M0),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0),
    (lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually (eventually_ge_atTop 1),
    (lowerSaddleMu_tends_zero hd0 hm hθ C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hω.eventually (lt_mem_nhds hθlow), hω.eventually (gt_mem_nhds hθhigh),
    hN.eventually (lt_mem_nhds hNlow), hN.eventually (gt_mem_nhds hNhigh),
    (lowerSaddleEta_tends_zero (s := s) (by linarith) hd0 hm hθ C cf).eventually (gt_mem_nhds hη0),
    (lowerSaddleResponseQuantity_tends_zero
    _ ((by
      have hfloor := Nat.lt_floor_add_one (d / (4 * s))
      have hmax : (Nat.floor (d / (4 * s)) : ℝ) ≤ lowerSaddleResponseOrder s d := by
        exact_mod_cast le_max_right 2 _
      linarith))).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx hM0 hMpos hN1 hMu1 hωl hωu hNl hNu hEta0 hRsp
  have hωl' := (lt_div_iff₀ hMpos).1 hωl
  have hNl' := (lt_div_iff₀ (sq_pos_of_pos hMpos)).1 hNl
  refine ⟨hM0, rfl, hN1, by
    exact mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d), hMu1, ?_, ((div_lt_iff₀ hMpos).1 hωu).le, ?_, ((div_lt_iff₀ (sq_pos_of_pos hMpos)).1 hNu).le, mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) s), hEta0.le, hRsp.le⟩
  all_goals grind

/-- The remaining fixed grid and mass hypotheses of `lem:score-risk` hold eventually. -/
theorem eventually_lowerSaddle_grid_and_mass
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hcm : 0 < cm) (hCmgf : 0 < Cmgf)
    (C gridThreshold) :
    ∀ᶠ x : ℝ in atTop, gridThreshold ≤ lowerSaddleGrid d m θ C x ∧
      8 * Cmgf * lowerSaddleMu d m θ C x ≤ cm / lowerSaddleM m x := by
  have hcap : 0 < cm / (8 * Cmgf) := by positivity
  filter_upwards [(tendsto_natCast_atTop_iff.1 (lowerSaddleGrid_tendsto_atTop hd hm hθ C)).eventually (eventually_ge_atTop gridThreshold),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0),
    (lowerSaddleM_mul_mu_tends_zero hd hm hθ C).eventually (gt_mem_nhds hcap)] with x hx hM hmass
  refine ⟨hx, (le_div_iff₀ hM).2 ?_⟩
  have hh := (lt_div_iff₀ (by positivity)).1 hmass
  linarith

/-- The mass-tail envelope is negligible compared with the square of every displayed rate. -/
theorem exponential_sample_log_tail_over_rate_tends_zero (hc : 0 < c) (lam κ a) :
    Tendsto (fun x => 2 * Real.exp (-c * x / Real.log x) / rateScale lam κ a x ^ 2)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun x => x / Real.log x) atTop atTop := by
    have hwithin : Tendsto (fun x => Real.log x / x) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨by
      simpa using tendsto_log_power_div_sample 1, ?_⟩
      filter_upwards [eventually_gt_atTop _] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    exact hwithin.inv_tendsto_nhdsGT_zero.congr (by simp)
  have hconst : Tendsto (fun x => Real.log 2 / (x / Real.log x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using! hs.inv_tendsto_atTop.const_mul _
  have hrate : Tendsto (fun x => rateLog lam κ a x / Real.log x) atTop (𝓝 (-lam)) := by
    have hh := (tendsto_normalized_log_scale lam κ a 0).neg
    grind
  have hcorr : Tendsto (fun x => rateLog lam κ a x / (x / Real.log x)) atTop (𝓝 0) := by
    have hh := hrate.mul (by
    simpa using tendsto_log_power_div_sample 2)
    simp at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    grind
  have hh := (hconst.sub (tendsto_const_nhds (x := c))).sub (hcorr.const_mul 2)
  simp at hh
  have hlog : Tendsto (fun x =>
      (Real.log 2 - c * x / Real.log x - 2 * rateLog lam κ a x) / (x / Real.log x))
      atTop (𝓝 (-c)) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    field_simp [(Real.log_pos hx).ne']
  have ht := tendsto_atBot_of_div_negative hs hlog (neg_neg_of_pos hc)
  refine (Real.tendsto_exp_atBot.comp ht).congr fun x => ?_
  change Real.exp _ = _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by simp)]
  unfold rateScale
  rw [show 2 * rateLog lam κ a x = (2 : ℕ) * rateLog lam κ a x by rfl, Real.exp_nat_mul, show -c * x / Real.log x = -(c * x / Real.log x) by ring, Real.exp_neg]
  ring

def lowerSaddleExceptionalTail (d m θ C c x) :=
  2 * Real.exp (-c / (lowerSaddleM m x ^ 2 * lowerSaddleH d m θ C x ^ d))

/-- The paper's actual mass exception is `o(Psi²)`, without an exceptional-tail hypothesis. -/
theorem lowerSaddleExceptionalTail_over_rate_tends_zero
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hc : 0 < c) (C lam κ a) :
    Tendsto (fun x => lowerSaddleExceptionalTail d m θ C c x / rateScale lam κ a x ^ 2)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => by
    unfold lowerSaddleExceptionalTail rateScale
    positivity) _ (exponential_sample_log_tail_over_rate_tends_zero
    (show 0 < c / (2 * m ^ 2) by positivity) lam κ a)
  filter_upwards [(by
    filter_upwards [eventually_gt_atTop 1,
      (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0),
      (by
        filter_upwards [eventually_gt_atTop 1,
          (lowerSaddleM_sq_div_log_limit hm).eventually (gt_mem_nhds (by nlinarith : m ^ 2 < 2 * m ^ 2)),
          (lowerSaddleMu_tends_zero hd hm hθ C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
          with x hx hM hMu
        have hx0 : 0 < x := by linarith
        have hH : lowerSaddleH d m θ C x ^ d ≤ 1 / x := by
          apply (le_div_iff₀ hx0).2
          grind [lowerSaddleMu]
        calc
          _ ≤ lowerSaddleM m x ^ 2 * (1 / x) := by gcongr
          _ ≤ _ := by
            simpa [div_eq_mul_inv] using
              mul_le_mul_of_nonneg_right ((div_lt_iff₀ (Real.log_pos hx)).1 hM).le (inv_nonneg.2 hx0.le) : ∀ᶠ x : ℝ in atTop,
        lowerSaddleM m x ^ 2 * lowerSaddleH d m θ C x ^ d ≤
          2 * m ^ 2 * Real.log x / x)] with x hx hM hbound
    have hh := div_le_div_of_nonneg_left hc.le (mul_pos (sq_pos_of_pos hM) (Real.rpow_pos_of_pos (lowerSaddleH_positive d m θ C x) d)) hbound
    have hid : c / (2 * m ^ 2 * Real.log x / x) = c / (2 * m ^ 2) * x / Real.log x := by field_simp
    apply mul_le_mul_of_nonneg_left _ (by simp)
    apply Real.exp_le_exp.2
    grind : ∀ᶠ x : ℝ in atTop, lowerSaddleExceptionalTail d m θ C c x ≤
    2 * Real.exp (-(c / (2 * m ^ 2)) * x / Real.log x))] with x hx
  gcongr

/-- Every fixed positive pair of limits lies strictly inside one fixed `Reg(K)` window. -/
theorem exists_regime_window (hu : 0 < u) (hv : 0 < v) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 / K < u ∧ u < K ∧ 1 / K < v ∧ v < K := by
  let K := 2 + u + v + 1 / u + 1 / v
  have huinv : 0 < 1 / u := by positivity
  have hvinv : 0 < 1 / v := by positivity
  have hK : 0 < K := by positivity
  have h1u : 1 / u < K := by linarith
  have h1v : 1 / v < K := by linarith
  refine ⟨K, ?_, (div_lt_iff₀ hK).2 ?_, ?_, (div_lt_iff₀ hK).2 ?_, ?_⟩
  · linarith
  · have hh := mul_lt_mul_of_pos_left h1u hu
    grind
  · linarith
  · have hh := mul_lt_mul_of_pos_left h1v hv
    grind
  linarith

/-- A fixed `K` works for the actual shrunk endpoints and every later fixed threshold. -/
theorem actual_lowerSaddle_fixed_regime_window
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hcf : 0 < cf) :
    ∃ K, 1 ≤ K ∧ ∀ (C η0) (M0), 0 < η0 →
      ∀ᶠ x : ℝ in atTop,
        LowerSaddleReg K η0 s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf M0 (shrunkDensityExponent a b) x := by
  have hτ := densityIntervalExponent_pos ha hab
  have hm := lowerSaddleCoefficient_pos hs hd hτ
  have hθ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  have hγm : 0 < (d - 4 * s) / (d * (d + 4)) /
      lowerSaddleCoefficient s d (densityIntervalExponent a b) ^ 2 := by positivity
  obtain ⟨K, hK, hθl, hθu, hNl, hNu⟩ := exists_regime_window hθ hγm
  grind [exists_actual_lowerExponentControl, eventually_lowerSaddleReg]

/-- The numerical cost estimate for the exact source parameters, including actual `τ_M`. -/
theorem eventually_actual_lowerSaddle_numeric_cost
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hCG : 0 < CG)
    (hC : 1 + Real.log CG + (d ^ 2 - 16 * s) / (d * (d + 4)) *
      lowerSaddleTheta s d (densityIntervalExponent a b) +
      2 * d * densityIntervalExponent a b / (d + 4) < C) :
    ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      CG * (lowerSaddleActivity s d m θ C τM x ^ 2 + lowerSaddleEnergyOne s d m θ C τM x +
        lowerSaddleEnergyTwo s d m θ C CG τM x + lowerSaddleEnergyThree s d m θ C CG τM x) ≤
          3 * CG * lowerSaddleActivity s d m θ C τM x ^ 2 := by
  have hτ := densityIntervalExponent_pos ha hab
  grind [exists_actual_lowerExponentControl, eventually_lowerSaddle_numeric_cost, lowerSaddleCoefficient_pos, lowerSaddleTheta_pos, lowerSaddle_canonical_balance]

/-- `epsilon_n` with the source's mass-tail coefficient is `o(Psi²)`. -/
theorem actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b)
    (hcm : 0 < cm) (hCmgf : 0 < Cmgf) (C) :
    Tendsto (fun x =>
      lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm ^ 2 / (8 * Cmgf)) x /
        rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
          (lowerLogPower s d) x ^ 2) atTop (𝓝 0) := by
  have hτ := densityIntervalExponent_pos ha hab
  exact lowerSaddleExceptionalTail_over_rate_tends_zero (by linarith)
    (lowerSaddleCoefficient_pos hs hd hτ) (lowerSaddleTheta_pos hs hd hτ)
    (by positivity) C _ _ _

section
/-- A positive polynomial-scale profile has logarithm negligible against the scale. -/
theorem log_profile_div_scale_tends_zero {f M : ℝ → ℝ}
    (hM : Tendsto M atTop atTop) (p) (hc : 0 < c)
    (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => f x / M x^p) atTop (𝓝 c)) :
    Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hr
  have hh := (hlog.mul hM.inv_tendsto_atTop).add ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hM).const_mul (p : ℝ))
  simp only [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hf, hM.eventually (eventually_gt_atTop 0)] with x hx hMx
  simp
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow]
  ring

theorem positive_profile_tends_zero_of_log_div_negative {f M : ℝ → ℝ}
    (hM : Tendsto M atTop atTop) (hc : c < 0) (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative hM hr hc)).congr' (hf.mono fun x hx => Real.exp_log hx)

def lowerAliasH (s d m θ C τM x) :=
  1 + Real.log (lowerSaddleN s d m θ C τM x)

def lowerAliasQ (s d m θ C Cact a τM x) :=
  Cact * lowerSaddleD d m x * lowerAliasH s d m θ C τM x *
    (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x)^(a/d)

def lowerAliasCutoff (s d m θ C c0 τM x) :=
  lowerSaddleN s d m θ C τM x * Real.exp (-c0 * lowerSaddleD d m x)

def lowerAliasTargetScale (s d m θ C τM) (r : ℕ) (x) :=
  lowerSaddleN s d m θ C τM x *
    (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x)^((r-2)/d)

variable {s d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}

theorem lowerAliasH_eventually_positive
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C) :
    ∀ᶠ x in atTop, 0 < lowerAliasH s d m θ C τM x := by
  filter_upwards [(lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually
    (eventually_gt_atTop (1 : ℝ))] with x hx
  unfold lowerAliasH
  linarith [Real.log_pos hx]

theorem log_lowerAliasH_div_M_tends_zero
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C) :
    Tendsto (fun x => Real.log (lowerAliasH s d m θ C τM x) / lowerSaddleM m x)
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  apply log_profile_div_scale_tends_zero (lowerSaddleM_tendsto_atTop hm) 2
    (by positivity : 0 < (d-4*s)/(d*(d+4))/m^2)
    (lowerAliasH_eventually_positive hs hd hm hθ hcontrol C)
  have hh := ((lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.pow 2).add (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
  simp at hh
  convert hh using 1
  simp [lowerAliasH, add_div]

theorem log_lowerSaddleD_div_M_tends_zero (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x => Real.log (lowerSaddleD d m x) / lowerSaddleM m x)
      atTop (𝓝 0) := log_profile_div_scale_tends_zero (lowerSaddleM_tendsto_atTop hm) 1
    (by linarith : 0 < (d+8)/4) (by
    filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)] with x hx
    exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)) (by simpa using lowerSaddleD_div_M_limit hd hm)

/-- The exact source product mu*H has strictly negative logarithmic slope. -/
theorem lowerAliasMuH_log_div_M_limit
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C) :
    Tendsto (fun x => Real.log (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) /
      lowerSaddleM m x) atTop (𝓝 (-θ)) := by
  have hh := (lowerSaddleOmega_div_M_limit (d := d) (by linarith) hm hθ C).neg.add
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
  simp at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop _, lowerAliasH_eventually_positive hs hd hm hθ hcontrol C]
    with x hx hH
  rw [lowerSaddleMu_eq_exp hx, Real.log_mul (by simp) hH.ne', Real.log_exp]
  ring

theorem lowerSaddleD_eventually_positive (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ x in atTop, 0 < (lowerSaddleD d m x : ℝ) := by
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)] with x hx
  exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)

theorem lowerAliasMuH_eventually_positive
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C) :
    ∀ᶠ x in atTop, 0 < lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x := by
  filter_upwards [eventually_gt_atTop _, lowerAliasH_eventually_positive hs hd hm hθ hcontrol C] with x hx hH
  rw [lowerSaddleMu_eq_exp hx]
  positivity

/-- Every fixed target exponent a has the exact negative exponential slope -a*theta/d. -/
theorem lowerAliasQ_log_div_M_limit
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (hCact : 0 < Cact) (C a) :
    Tendsto (fun x => Real.log (lowerAliasQ s d m θ C Cact a τM x) / lowerSaddleM m x)
      atTop (𝓝 (-θ * (a/d))) := by
  have hd0 : 0 < d := by linarith
  have hh := ((((lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.const_mul (Real.log Cact)).add (log_lowerSaddleD_div_M_tends_zero hd0 hm)).add
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)).add
      ((lowerAliasMuH_log_div_M_limit hs hd hm hθ hcontrol C).const_mul (a/d))
  simp only [mul_zero, zero_add, mul_comm (a/d)] at hh
  refine hh.congr' ?_
  filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
    lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
    lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
  simp
  unfold lowerAliasQ
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_mul (mul_pos hCact hD).ne' hH.ne', Real.log_mul hCact.ne' hD.ne', Real.log_rpow hbase]
  ring

theorem lowerSaddleM_sq_tendsto_atTop (hm : 0 < m) :
    Tendsto (fun x => (lowerSaddleM m x : ℝ)^2) atTop atTop := by
  simpa [pow_two] using (lowerSaddleM_tendsto_atTop hm).atTop_mul_atTop₀ (lowerSaddleM_tendsto_atTop hm)

theorem lowerSaddleD_div_M_sq_tends_zero (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x => lowerSaddleD d m x / (lowerSaddleM m x : ℝ)^2) atTop (𝓝 0) := by
  have hh := (lowerSaddleD_div_M_limit hd hm).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop
  simp at hh
  convert hh using 1
  simp [div_eq_mul_inv, pow_two, mul_assoc]

/-- Exact source coarse-cutoff cancellation; no extra exponential in M is introduced. -/
theorem lowerAlias_coarse_ratio_le
    (hτ : τM (lowerSaddleM m x) ≤ c0) :
    Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
      lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1 := by
  have he : Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
      lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x =
      Real.exp ((τM (lowerSaddleM m x)-c0)*lowerSaddleD d m x) := by
    unfold lowerAliasCutoff
    calc
      _ = Real.exp _ * Real.exp (-c0 * lowerSaddleD d m x) := by
        field_simp [(lowerSaddleN_positive s d m θ C τM x).ne']
      _ = _ := by rw [← Real.exp_add]; ring

  rw [he]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Exact scalar fine-band count restriction, obtained by taking logarithms
of the actual target scale above the common cutoff. -/
theorem fine_target_count_lt
    (hN : 0 < N) (hbase : 0 < base) (hd : 0 < d)
    (hgap : 0 < ω - Real.log H) (hlog : Real.log base = -ω + Real.log H)
    (hactive : N * Real.exp (-c0*D) < N * base^((r-2)/d)) :
    r < 2 + d*c0*D/(ω-Real.log H) := by
  have hln := Real.log_lt_log (Real.exp_pos _) ((mul_lt_mul_iff_right₀ hN).mp hactive)
  rw [Real.log_exp, Real.log_rpow hbase, hlog] at hln
  have he : (r-2)/d * (-ω + Real.log H)*d = -(r-2)*(ω-Real.log H) := by
    grind
  have hp : (r-2)*(ω-Real.log H) < d*c0*D := by nlinarith
  have hv := (lt_div_iff₀ hgap).2 hp
  linarith

/-- One fixed rounded integer bounds every nonzero fine-band target. -/
def lowerAliasFineTargetBound (d θ c0 : ℝ) :=
  Nat.ceil (3 + d*c0*((d+8)/4/θ + 1))

/-- The complete source activity hierarchy, with a fixed target-count bound. -/
def LowerAliasHierarchy (s d m θ C Cact Cs c0 τM x) :=
  1 < lowerAliasCutoff s d m θ C c0 τM x ∧
  τM (lowerSaddleM m x) ≤ c0 ∧
  lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x ≤ 1 ∧
  Real.log (lowerAliasH s d m θ C τM x) ≤ lowerSaddleM m x ∧
  2 * Real.log (lowerAliasH s d m θ C τM x) < lowerSaddleOmega d m θ C x ∧
  lowerAliasQ s d m θ C Cact 2 τM x ≤ lowerAliasQ s d m θ C Cact 1 τM x ∧
  lowerAliasQ s d m θ C Cact 1 τM x ≤ 1/2 ∧
  lowerSaddleD d m x^2 * lowerAliasQ s d m θ C Cact 1 τM x ≤ 1 ∧
  Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
    lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1 ∧
  Cs * lowerSaddleD d m x * Real.exp (c0*(lowerSaddleD d m x+1)) ≤
    lowerSaddleN s d m θ C τM x ∧
  lowerAliasFineTargetBound d θ c0 ≤ lowerSaddleM m x ∧
  ∀ r, lowerAliasCutoff s d m θ C c0 τM x < lowerAliasTargetScale s d m θ C τM r x →
    r ≤ lowerAliasFineTargetBound d θ c0

theorem eventually_lowerAlias_hierarchy
    (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ)
    (hCact : 0 < Cact) (hCs : 0 < Cs) (hc0 : 0 < c0) (hτc0 : τ < c0) (C) :
    ∀ᶠ x in atTop, LowerAliasHierarchy s d m θ C Cact Cs c0 τM x := by
  filter_upwards [(by
    have hd0 : 0 < d := by linarith
    have hgap := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
      ((log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C).const_mul 2)
    simp at hgap
    filter_upwards [
      ((by
        apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
          (neg_neg_of_pos hθ)
        · filter_upwards [eventually_gt_atTop _, lowerAliasH_eventually_positive hs hd hm hθ hcontrol C] with x hx hH
          rw [lowerSaddleMu_eq_exp hx]
          positivity
        · exact lowerAliasMuH_log_div_M_limit hs hd hm hθ hcontrol C : Tendsto (fun x => lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) atTop (𝓝 0))).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
      (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
      hgap.eventually (lt_mem_nhds hθ),
      ((by
        have hd0 : 0 < d := by linarith
        apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
          (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos ((by norm_num : (0 : ℝ)<1)) hd0))
        · filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
            lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
            lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
          unfold lowerAliasQ
          positivity
        · exact lowerAliasQ_log_div_M_limit hs hd hm hθ hcontrol hCact C 1 : Tendsto (lowerAliasQ s d m θ C Cact 1 τM) atTop (𝓝 0))).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2)),
      ((by
        have hd0 : 0 < d := by linarith
        have hh := ((log_lowerSaddleD_div_M_tends_zero hd0 hm).const_mul 2).add
          (lowerAliasQ_log_div_M_limit hs hd hm hθ hcontrol hCact C 1)
        simp only [mul_zero, zero_add] at hh
        have hqpos : ∀ᶠ x in atTop, 0 < lowerAliasQ s d m θ C Cact 1 τM x := by
          filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
            lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
            lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
          unfold lowerAliasQ
          positivity
        apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
          (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos ((by norm_num : (0 : ℝ)<1)) hd0))
        · filter_upwards [lowerSaddleD_eventually_positive hd0 hm, hqpos] with x hD hQ
          positivity
        · refine hh.congr' ?_
          filter_upwards [lowerSaddleD_eventually_positive hd0 hm, hqpos] with x hD hQ
          rw [Real.log_mul (by positivity) hQ.ne', Real.log_pow]
          ring : Tendsto (fun x => lowerSaddleD d m x^2 * lowerAliasQ s d m θ C Cact 1 τM x)
        atTop (𝓝 0))).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
      (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
      lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C,
      lowerSaddleD_eventually_positive hd0 hm, lowerAliasH_eventually_positive hs hd hm hθ hcontrol C]
      with x hbase hlog hgap hq hsmall hM hbase0 hD hH
    refine ⟨hbase.le, by simpa using ((div_lt_iff₀ hM).1 hlog).le, ?_, ?_, hq.le, hsmall.le⟩
    · have h := sub_pos.mp hgap
      exact (div_lt_div_iff_of_pos_right hM).mp (by grind)
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hbase0 hbase.le (by apply div_le_div_of_nonneg_right (by norm_num) hd0.le))
        (by positivity) : ∀ᶠ x in atTop,
    lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x ≤ 1 ∧
    Real.log (lowerAliasH s d m θ C τM x) ≤ lowerSaddleM m x ∧
    2 * Real.log (lowerAliasH s d m θ C τM x) < lowerSaddleOmega d m θ C x ∧
    lowerAliasQ s d m θ C Cact 2 τM x ≤ lowerAliasQ s d m θ C Cact 1 τM x ∧
    lowerAliasQ s d m θ C Cact 1 τM x ≤ 1/2 ∧
    lowerSaddleD d m x^2 * lowerAliasQ s d m θ C Cact 1 τM x ≤ 1),
    (by
      filter_upwards [((by
        have hd0 : 0 < d := by linarith
        have hA : 0 < (d-4*s)/(d*(d+4))/m^2 := by positivity
        have hh := (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C).sub
          ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)
        simp at hh
        have hlog : Tendsto (fun x => Real.log (lowerAliasCutoff s d m θ C c0 τM x) /
            lowerSaddleM m x^2) atTop (𝓝 ((d-4*s)/(d*(d+4))/m^2)) := by
          convert hh using 1
          funext x
          rw [lowerAliasCutoff, Real.log_mul (lowerSaddleN_positive _ _ _ _ _ _ _).ne' (by simp), Real.log_exp]
          ring
        have hdiv := (lowerSaddleM_sq_tendsto_atTop hm).atTop_mul_pos hA hlog
        have ht : Tendsto (fun x => Real.log (lowerAliasCutoff s d m θ C c0 τM x)) atTop atTop := by
          refine hdiv.congr' ?_
          filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
          exact mul_div_cancel₀ _ (by positivity)
        convert Real.tendsto_exp_atTop.comp ht using 1
        funext x
        exact (Real.exp_log (mul_pos (lowerSaddleN_positive _ _ _ _ _ _ _) (Real.exp_pos _))).symm : Tendsto (lowerAliasCutoff s d m θ C c0 τM) atTop atTop)).eventually
        (eventually_gt_atTop 1), (lowerSaddleTau_limit hm hcontrol).eventually (gt_mem_nhds hτc0)] with x hell hτ
      grind [lowerAlias_coarse_ratio_le] : ∀ᶠ x in atTop, 1 < lowerAliasCutoff s d m θ C c0 τM x ∧
      τM (lowerSaddleM m x) ≤ c0 ∧
      Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
        lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1),
    (by
      filter_upwards [((by
        have hd0 : 0 < d := by linarith
        have hA : 0 < (d-4*s)/(d*(d+4))/m^2 := by positivity
        have hconst : Tendsto (fun x => Real.log Cs / lowerSaddleM m x^2) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (lowerSaddleM_sq_tendsto_atTop hm).inv_tendsto_atTop.const_mul _
        have hh := (((hconst.add ((by
          have hh := (log_lowerSaddleD_div_M_tends_zero hd0 hm).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop
          simp at hh
          convert hh using 1
          simp [div_eq_mul_inv, pow_two, mul_assoc] : Tendsto (fun x => Real.log (lowerSaddleD d m x) / lowerSaddleM m x^2) atTop (𝓝 0)))).add
          ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)).add (by
          simpa [div_eq_mul_inv] using (lowerSaddleM_sq_tendsto_atTop hm).inv_tendsto_atTop.const_mul c0)).sub
            (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
        simp at hh
        apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_sq_tendsto_atTop hm) (neg_neg_of_pos hA)
        · filter_upwards [lowerSaddleD_eventually_positive hd0 hm] with x hD
          exact div_pos (mul_pos (mul_pos hCs hD) (Real.exp_pos _)) (lowerSaddleN_positive _ _ _ _ _ _ _)
        · refine hh.congr' ?_
          filter_upwards [lowerSaddleD_eventually_positive hd0 hm] with x hD
          rw [Real.log_div (mul_pos (mul_pos hCs hD) (Real.exp_pos _)).ne' (lowerSaddleN_positive _ _ _ _ _ _ _).ne',
            Real.log_mul (mul_pos hCs hD).ne' (Real.exp_pos _).ne', Real.log_mul hCs.ne' hD.ne', Real.log_exp]
          ring : Tendsto (fun x => Cs * lowerSaddleD d m x *
        Real.exp (c0*(lowerSaddleD d m x+1)) / lowerSaddleN s d m θ C τM x)
        atTop (𝓝 0))).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hx
      simpa using ((div_lt_iff₀ (lowerSaddleN_positive _ _ _ _ _ _ _)).1 hx).le : ∀ᶠ x in atTop, Cs * lowerSaddleD d m x *
      Real.exp (c0*(lowerSaddleD d m x+1)) ≤ lowerSaddleN s d m θ C τM x),
    (by
      have hd0 : 0 < d := by linarith
      have hglim := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
        (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
      simp at hglim
      have hh := (((by
        have hd0 : 0 < d := by linarith
        have hgap := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
          (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
        simp at hgap
        refine ((lowerSaddleD_div_M_limit hd0 hm).div hgap hθ.ne').congr' ?_
        filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
        simp [← sub_div, div_div_div_cancel_right₀ hx.ne'] : Tendsto (fun x => lowerSaddleD d m x /
        (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)))
        atTop (𝓝 ((d+8)/4/θ)))).const_mul (d*c0)).const_add 2
      have hmargin : 2 + d*c0*((d+8)/4/θ) < 3 + d*c0*((d+8)/4/θ+1) := by nlinarith
      filter_upwards [hh.eventually (gt_mem_nhds hmargin),
        (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop (lowerAliasFineTargetBound d θ c0)),
        hglim.eventually (lt_mem_nhds hθ),
        (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
        lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C,
        lowerAliasH_eventually_positive hs hd hm hθ hcontrol C, eventually_gt_atTop _]
        with x hthreshold hM hgapnorm hMpos hbase hH hx
      refine ⟨hM, fun r hr => ?_⟩
      have hlog : Real.log (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) =
          -lowerSaddleOmega d m θ C x + Real.log (lowerAliasH s d m θ C τM x) := by
        rw [lowerSaddleMu_eq_exp hx, Real.log_mul (by simp) hH.ne', Real.log_exp]
      have hgap : 0 < lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x) := by
        have hg : 0 < (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) / lowerSaddleM m x := by
          grind
        simp_all
      have hrlt := fine_target_count_lt (lowerSaddleN_positive s d m θ C τM x) hbase hd0 hgap hlog hr
      have hbound := by
        apply hrlt.trans
        have hthr : 2 + d*c0*lowerSaddleD d m x /
            (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) <
            3 + d*c0*((d+8)/4/θ+1) := by grind
        exact hthr.trans_le (Nat.le_ceil _)
      exact Nat.le_of_lt (by exact_mod_cast hbound) : ∀ᶠ x in atTop,
      lowerAliasFineTargetBound d θ c0 ≤ lowerSaddleM m x ∧
      ∀ r, lowerAliasCutoff s d m θ C c0 τM x < lowerAliasTargetScale s d m θ C τM r x →
        r ≤ lowerAliasFineTargetBound d θ c0)]
    with x hrow hcut hsingle hfine
  rcases hrow with ⟨hbase,hlog,hgap,hq21,hq1,hDq⟩
  exact ⟨hcut.1,hcut.2.1,hbase,hlog,hgap,hq21,hq1,hDq,hcut.2.2,hsingle,hfine⟩

/-- The entire hierarchy holds for the paper's actual canonical M, grid,
mu, N and shrunk density endpoints, with c0=tau+1 and fixed representation
constants. The displayed activity bounds are consequences, not premises. -/
theorem actual_lowerAlias_hierarchy
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hCact : 0 < Cact) (hCs : 0 < Cs) (C) :
    ∀ᶠ x in atTop,
      LowerAliasHierarchy s d
        (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C Cact Cs
        (densityIntervalExponent a b + 1) (shrunkDensityExponent a b) x := by
  have hτ := densityIntervalExponent_pos ha hab
  obtain ⟨Cτ,_,hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  exact eventually_lowerAlias_hierarchy hs hd (lowerSaddleCoefficient_pos hs hd hτ)
    (lowerSaddleTheta_pos hs hd hτ) hcontrol hCact hCs (by linarith) (by linarith) C
end

def cardinalBandDimensionConstant (d) :=
  (100 * d)^2 * 16 * spatialScaleIntegralConstant d

theorem cardinalBandDimensionConstant_nonneg (d) :
    0 ≤ cardinalBandDimensionConstant d := by
  unfold cardinalBandDimensionConstant spatialScaleIntegralConstant
  positivity

def lowerAliasSpatialA (d R : ℕ) :=
  R^2 * 2^d * (1+cardinalBandDimensionConstant d)^R

def lowerAliasSpatialL (d R : ℕ) (c0 K : ℝ) :=
  c0*K*(d-4) + R

theorem lowerAliasSpatialL_nonneg (hd : 4 ≤ d)
    (hc0 : 0 ≤ c0) (_hK : 0 ≤ K) : 0 ≤ lowerAliasSpatialL d R c0 K := by
  unfold lowerAliasSpatialL
  have hdR : (4 : ℝ) ≤ d := by simp_all
  positivity

/-- Exact scalar reduction for any bounded-order band with the source cutoff. -/
theorem cardinalBandSquareBudget_cutoff_le
    (hd : 4 ≤ d) (hr : r ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hc0 : 0 ≤ c0) (hDK : D ≤ K*M) (hN : 0 < N)
    (hell : 1 ≤ N*Real.exp (-c0*D))
    (hH : Real.log (1+Real.log N) ≤ M) :
    r^2 * 2^d * cardinalBandSquareBudget d r (N*Real.exp (-c0*D)) ≤
      lowerAliasSpatialA d R * N^(4-(d : ℝ)) * Real.exp (lowerAliasSpatialL d R c0 K * M) := by
  have hC := cardinalBandDimensionConstant_nonneg d
  have hdR : (4 : ℝ) ≤ d := by simp_all
  have he1 : Real.exp (-c0*D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hellN : N*Real.exp (-c0*D) ≤ N := by nlinarith
  have hHp : 0 < 1+Real.log N := by linarith [Real.log_nonneg (hell.trans hellN)]
  have hlog : 1+Real.log (N*Real.exp (-c0*D)) ≤ 1+Real.log N :=
    by gcongr
  have hlog0 : 0 ≤ 1+Real.log (N*Real.exp (-c0*D)) := by linarith [Real.log_nonneg hell]
  have hlogpower : (1+Real.log (N*Real.exp (-c0*D)))^(r-2) ≤ Real.exp (R*M) := by
    calc
      _ ≤ _ := pow_le_pow_left₀ hlog0 (hlog.trans (by
    simpa [Real.exp_log hHp] using Real.exp_le_exp.mpr hH)) _
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hM) (by omega)
      _ = _ := (Real.exp_nat_mul M R).symm
  have hCpower : cardinalBandDimensionConstant d^(r-1) ≤ (1+cardinalBandDimensionConstant d)^R := (pow_le_pow_left₀ hC (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hr2 : r^2 ≤ (R : ℝ)^2 := by gcongr
  have hscale : (N*Real.exp (-c0*D))^(4-(d : ℝ)) ≤
      N^(4-(d : ℝ)) * Real.exp (c0*K*(d-4)*M) := by
    rw [Real.mul_rpow hN.le (by positivity), ← Real.exp_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul_of_nonneg_left hDK (show 0 ≤ c0*(d-4) by positivity)
    nlinarith
  calc
    _ = r^2 * 2^d * cardinalBandDimensionConstant d^(r-1) *
        ((N*Real.exp _)^(4-(d : ℝ)) * (1+Real.log _)^(r-2)) := by
      unfold cardinalBandSquareBudget cardinalBandDimensionConstant
      ring
    _ ≤ _ := (mul_le_mul (mul_le_mul (mul_le_mul hr2 (le_refl (2^d)) (by positivity) (sq_nonneg _))
      hCpower (by positivity) (by positivity))
    (mul_le_mul hscale hlogpower (by positivity) (by positivity)) (by positivity) (by positivity))
    _ = _ := by
      unfold lowerAliasSpatialA lowerAliasSpatialL cardinalBandDimensionConstant
      rw [show Real.exp ((c0*K*(d-4)+R)*M) =
        Real.exp (c0*K*(d-4)*M) * Real.exp (R*M) by rw [← Real.exp_add]; ring]
      ring

def lowerAliasSpatialFixedL (d θ c0) :=
  lowerAliasSpatialL d (lowerAliasFineTargetBound d θ c0) c0 ((d+8)/4+1)

theorem lowerSaddleD_le_fixed_linear (hd : 0 < d)
    (hM : 1 ≤ (lowerSaddleM m x : ℝ)) :
    lowerSaddleD d m x ≤ ((d+8)/4+1) * lowerSaddleM m x := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (d+8)/4*lowerSaddleM m x by positivity)
  grind [lowerSaddleD]

theorem lowerAliasSpatialFixedL_nonneg (hd : 4 ≤ d) (θ)
     (hc0 : 0 ≤ c0) : 0 ≤ lowerAliasSpatialFixedL d θ c0 :=
  lowerAliasSpatialL_nonneg hd hc0 (by positivity)

end NearlyMinimax
