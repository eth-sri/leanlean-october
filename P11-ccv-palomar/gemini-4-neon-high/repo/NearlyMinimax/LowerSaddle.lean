module

public import NearlyMinimax.Rates
public import NearlyMinimax.SaddleAsymptotics
public import NearlyMinimax.Model
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def densityIntervalExponent (a b : ℝ) : ℝ :=
  Real.log ((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a))

def shrunkDensityExponent (a b : ℝ) (M : ℕ) : ℝ :=
  densityIntervalExponent (a + (M : ℝ)⁻¹) (b - (M : ℝ)⁻¹)

theorem densityIntervalExponent_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < densityIntervalExponent a b :=
  Real.log_pos <| (one_lt_div (sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab))).2 (by linarith [Real.sqrt_pos.2 ha])

private theorem densityIntervalExponent_shrink_mono {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hab : a + t < b - t) :
    densityIntervalExponent a b ≤ densityIntervalExponent (a + t) (b - t) := by
  have hden := sub_pos.2 (Real.sqrt_lt_sqrt ha.le (by linarith : a < b))
  have hden' := sub_pos.2 (Real.sqrt_lt_sqrt (by linarith : 0 ≤ a + t) hab)
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hden hden']
  have hp := mul_le_mul (Real.sqrt_le_sqrt (by linarith : a ≤ a + t)) (Real.sqrt_le_sqrt (by linarith : b - t ≤ b))
    (Real.sqrt_nonneg (b - t)) (Real.sqrt_nonneg (a + t))
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg (b - t)]

private theorem exists_shrunkDensityExponent_control {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧ ∀ᶠ M : ℕ in atTop,
      densityIntervalExponent a b ≤ shrunkDensityExponent a b M ∧
      (shrunkDensityExponent a b M - densityIntervalExponent a b) * (M : ℝ) ≤ Cτ := by
  have hb : 0 < b := ha.trans hab
  have hden : Real.sqrt b - Real.sqrt a ≠ 0 := (sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab)).ne'
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => densityIntervalExponent (a + t) (b - t)) 0 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (b - t)) 0 := ((differentiableAt_const b).sub differentiableAt_id).sqrt (by simpa using hb.ne')
    have h2 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (a + t)) 0 := ((differentiableAt_const a).add differentiableAt_id).sqrt (by simpa using ha.ne')
    exact ((h1.add h2).div (h1.sub h2) (by simpa using hden)).log (by simpa using (show (Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) ≠ 0 by positivity))
  obtain ⟨K, hK⟩ := hdiff.isBigO_sub.bound
  have ht : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [ht.eventually hK, ht.eventually (gt_mem_nhds (by linarith : 0 < (b - a) / 2)), eventually_ge_atTop (1 : ℕ)] with M hbound hMsmall hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  have hmono : densityIntervalExponent a b ≤ shrunkDensityExponent a b M :=
    densityIntervalExponent_shrink_mono ha (inv_nonneg.2 hMpos.le) (by linarith)
  refine ⟨hmono, ?_⟩
  simp only [Real.norm_eq_abs, sub_zero, add_zero, abs_of_nonneg (inv_nonneg.2 hMpos.le)] at hbound
  change |shrunkDensityExponent a b M - densityIntervalExponent a b| ≤ K * (M : ℝ)⁻¹ at hbound
  rw [abs_of_nonneg (sub_nonneg.2 hmono)] at hbound
  have h1 := mul_le_mul_of_nonneg_right hbound hMpos.le
  rw [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at h1
  exact h1.trans (le_max_left _ _)

def lowerSaddleM (m x : ℝ) : ℕ := Nat.ceil (m * Real.sqrt (Real.log x))
def lowerSaddleD (d m x : ℝ) : ℕ := Nat.ceil ((d + 8) / 4 * lowerSaddleM m x)
def lowerSaddleOmegaZero (m θ C x : ℝ) : ℝ := θ * lowerSaddleM m x - Real.log (lowerSaddleM m x) + C
def lowerSaddleGridBase (d m θ C x : ℝ) : ℝ := Real.exp ((Real.log x + lowerSaddleOmegaZero m θ C x) / d)
def lowerSaddleGrid (d m θ C x : ℝ) : ℕ := Nat.ceil (lowerSaddleGridBase d m θ C x)
def lowerSaddleH (d m θ C x : ℝ) : ℝ := (lowerSaddleGrid d m θ C x : ℝ)⁻¹
def lowerSaddleMu (d m θ C x : ℝ) : ℝ := x * (lowerSaddleH d m θ C x) ^ d
def lowerSaddleOmega (d m θ C x : ℝ) : ℝ := d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x

private lemma tendsto_natCeil_div_self {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x => (Nat.ceil (f x) : ℝ) / f x) atTop (𝓝 1) := by
  have hu : Tendsto (fun x => 1 / f x) atTop (𝓝 0) := by simpa only [one_div] using! hf.inv_tendsto_atTop
  have herr : Tendsto (fun x => ((Nat.ceil (f x) : ℝ) - f x) / f x) atTop (𝓝 0) :=
    squeeze_zero'
      (hf.eventually (eventually_gt_atTop 0) |>.mono fun x hx => div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) hx.le)
      (hf.eventually (eventually_gt_atTop 0) |>.mono fun x hx =>
        div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hx.le]) hx.le)
      hu
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add herr
  simp only [add_zero] at hh
  refine hh.congr' (hf.eventually (eventually_gt_atTop 0) |>.mono fun x hx => ?_)
  field_simp [hx.ne']; ring

private lemma tendsto_atTop_of_div_pos {f g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun x => f x / g x) atTop (𝓝 c))
    (hc : 0 < c) : Tendsto f atTop atTop :=
  (hg.atTop_mul_pos hc hf).congr' (hg.eventually (eventually_gt_atTop 0) |>.mono fun x hx => mul_div_cancel₀ _ hx.ne')

theorem tendsto_atBot_of_div_negative {f g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun x => f x / g x) atTop (𝓝 c))
    (hc : c < 0) : Tendsto f atTop atBot :=
  (hg.atTop_mul_neg hc hf).congr' (hg.eventually (eventually_gt_atTop 0) |>.mono fun x hx => mul_div_cancel₀ _ hx.ne')

theorem lowerSaddleM_tendsto_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) (tendsto_sqrt_log_atTop.const_mul_atTop hm)

theorem lowerSaddleM_nat_tendsto_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (lowerSaddleM m) atTop atTop :=
  tendsto_natCast_atTop_iff.1 (lowerSaddleM_tendsto_atTop hm)

private lemma lowerSaddleM_div_sqrt_log_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) / Real.sqrt (Real.log x)) atTop (𝓝 m) := by
  have hh := (tendsto_natCeil_div_self (tendsto_sqrt_log_atTop.const_mul_atTop hm)).const_mul m
  rw [mul_one] at hh
  refine hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => ?_)
  have : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
  unfold lowerSaddleM; field_simp

private lemma lowerSaddleM_sq_div_log_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) ^ 2 / Real.log x) atTop (𝓝 (m ^ 2)) :=
  ((lowerSaddleM_div_sqrt_log_limit hm).pow 2).congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => by
    simp only [div_pow, Real.sq_sqrt (Real.log_pos hx).le])

private lemma lowerSaddleOmegaZero_div_M_limit {m : ℝ} (hm : 0 < m) (θ C : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleOmegaZero m θ C x / lowerSaddleM m x) atTop (𝓝 θ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have hh := ((tendsto_const_nhds (x := θ)).sub (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)).add
    (by simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul C)
  simp only [sub_zero, add_zero] at hh
  refine hh.congr' (ht.eventually (eventually_gt_atTop 0) |>.mono fun x hx => ?_)
  simp only [Function.comp_apply, id_eq]; unfold lowerSaddleOmegaZero; field_simp

private lemma lowerSaddleGridBase_tendsto_atTop {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (lowerSaddleGridBase d m θ C) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.atTop_add_atTop
    (tendsto_atTop_of_div_pos (lowerSaddleM_tendsto_atTop hm) (lowerSaddleOmegaZero_div_M_limit hm θ C) hθ)).atTop_div_const hd)

theorem lowerSaddleGrid_positive (d m θ C x : ℝ) : 0 < (lowerSaddleGrid d m θ C x : ℝ) :=
  (Real.exp_pos _).trans_le (Nat.le_ceil _)

theorem lowerSaddleH_positive (d m θ C x : ℝ) : 0 < lowerSaddleH d m θ C x :=
  inv_pos.2 (lowerSaddleGrid_positive d m θ C x)

theorem lowerSaddleGrid_tendsto_atTop {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun x : ℝ => (lowerSaddleGrid d m θ C x : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) (lowerSaddleGridBase_tendsto_atTop hd hm hθ C)

private lemma lowerSaddleOmega_rounding_limit {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x - lowerSaddleOmegaZero m θ C x) atTop (𝓝 0) := by
  have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_natCeil_div_self (lowerSaddleGridBase_tendsto_atTop hd hm hθ C))).const_mul d
  simp only [Real.log_one, mul_zero] at hh
  refine hh.congr fun x => ?_
  simp only [Function.comp_apply]
  change d * Real.log ((lowerSaddleGrid d m θ C x : ℝ) / lowerSaddleGridBase d m θ C x) = _
  rw [Real.log_div (lowerSaddleGrid_positive d m θ C x).ne' (show lowerSaddleGridBase d m θ C x ≠ 0 from (Real.exp_pos _).ne')]
  unfold lowerSaddleGridBase lowerSaddleOmega; rw [Real.log_exp]; field_simp; ring

theorem lowerSaddleMu_eq_exp {d m θ C x : ℝ} (hx : 0 < x) :
    lowerSaddleMu d m θ C x = Real.exp (-lowerSaddleOmega d m θ C x) := by
  unfold lowerSaddleMu
  conv_lhs => arg 1; rw [← Real.exp_log hx]
  rw [Real.rpow_def_of_pos (lowerSaddleH_positive d m θ C x), ← Real.exp_add]
  congr 1; unfold lowerSaddleH lowerSaddleOmega; rw [Real.log_inv]; ring

private lemma lowerSaddleH_eq_exp {d m θ C x : ℝ} (hd : d ≠ 0) :
    lowerSaddleH d m θ C x = Real.exp (-(Real.log x + lowerSaddleOmega d m θ C x) / d) := by
  unfold lowerSaddleH lowerSaddleOmega
  rw [show -(Real.log x + (d * Real.log (lowerSaddleGrid d m θ C x) - Real.log x)) / d =
    -Real.log (lowerSaddleGrid d m θ C x) by field_simp; ring,
    Real.exp_neg, Real.exp_log (lowerSaddleGrid_positive d m θ C x)]

theorem lowerSaddleOmega_div_M_limit {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x / lowerSaddleM m x) atTop (𝓝 θ) := by
  have hh := (lowerSaddleOmegaZero_div_M_limit hm θ C).add
    ((lowerSaddleOmega_rounding_limit hd hm hθ C).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop)
  simp only [mul_zero, add_zero] at hh
  exact hh.congr fun x => by simp only [div_eq_mul_inv, Pi.inv_apply]; ring

private lemma lowerSaddleOmega_div_log_limit {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun x : ℝ => lowerSaddleOmega d m θ C x / Real.log x) atTop (𝓝 0) := by
  have hm0 : Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) / Real.log x) atTop (𝓝 0) := by
    have hh := (lowerSaddleM_div_sqrt_log_limit hm).mul tendsto_sqrt_log_div_log
    rw [mul_zero] at hh
    refine hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => ?_)
    have : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'
    field_simp
  have hh := (lowerSaddleOmega_div_M_limit hd hm hθ C).mul hm0
  rw [mul_zero] at hh
  exact hh.congr' ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0) |>.mono fun x hx => by field_simp)

def lowerSaddleN (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (lowerSaddleLogN s d (Real.log x) (lowerSaddleOmega d m θ C x) (τM (lowerSaddleM m x)) (lowerSaddleM m x))

def lowerSaddleEta (s d m θ C cf x : ℝ) : ℝ := cf * (lowerSaddleH d m θ C x) ^ s
def lowerSaddleActivity (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  (lowerSaddleN s d m θ C τM x) ^ 2 * Real.exp (τM (lowerSaddleM m x) * lowerSaddleM m x)
def lowerSaddleRisk (s d m θ C cf : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  (lowerSaddleEta s d m θ C cf x) ^ 2 / lowerSaddleActivity s d m θ C τM x
def lowerSaddleEnergyOne (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  x ^ (2 : ℕ) * (lowerSaddleH d m θ C x) ^ (d + 4 * s) * (lowerSaddleN s d m θ C τM x) ^ (-d)
def lowerSaddleEnergyTwo (s d m θ C CG : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * (lowerSaddleH d m θ C x) ^ (4 * s) * Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) *
    (lowerSaddleN s d m θ C τM x) ^ (4 - d) * (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleM m x /
      ((lowerSaddleM m x + 1).factorial : ℝ)
def lowerSaddleEnergyThree (s d m θ C CG : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * (lowerSaddleH d m θ C x) ^ (4 * s) * (lowerSaddleActivity s d m θ C τM x) ^ 2 *
    (CG * lowerSaddleMu d m θ C x) ^ lowerSaddleD d m x / ((lowerSaddleD d m x + 1).factorial : ℝ)

theorem lowerSaddleN_positive (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) : 0 < lowerSaddleN s d m θ C τM x :=
  Real.exp_pos _

theorem lowerSaddleActivity_positive (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) :
    0 < lowerSaddleActivity s d m θ C τM x :=
  mul_pos (sq_pos_of_pos (lowerSaddleN_positive ..)) (Real.exp_pos _)

theorem lowerSaddleRisk_positive {s d m θ C cf x : ℝ} (hcf : 0 < cf) (τM : ℕ → ℝ) :
    0 < lowerSaddleRisk s d m θ C cf τM x :=
  div_pos (sq_pos_of_pos (mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) _)))
    (lowerSaddleActivity_positive ..)

def LowerExponentControl (τM : ℕ → ℝ) (τ Cτ : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, τ ≤ τM M ∧ (τM M - τ) * (M : ℝ) ≤ Cτ

theorem lowerSaddleTau_limit {m τ Cτ : ℝ} {τM : ℕ → ℝ}
    (hm : 0 < m) (hcontrol : LowerExponentControl τM τ Cτ) :
    Tendsto (fun x : ℝ => τM (lowerSaddleM m x)) atTop (𝓝 τ) := by
  have ht := lowerSaddleM_tendsto_atTop hm
  have he := (lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol
  have hh : Tendsto (fun x : ℝ => τM (lowerSaddleM m x) - τ) atTop (𝓝 0) :=
    squeeze_zero' (he.mono fun _ h => sub_nonneg.2 h.1)
      (he.and (ht.eventually (eventually_gt_atTop 0)) |>.mono fun _ ⟨h1, h2⟩ => (le_div_iff₀ h2).2 h1.2)
      (by simpa [div_eq_mul_inv] using! ht.inv_tendsto_atTop.const_mul Cτ)
  simpa only [zero_add, sub_add_cancel] using hh.add_const τ

private lemma lowerSaddleLogN_div_log_limit {d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hcontrol : LowerExponentControl τM τ Cτ) (s C : ℝ) :
    Tendsto (fun x : ℝ => Real.log (lowerSaddleN s d m θ C τM x) / Real.log x)
      atTop (𝓝 ((d - 4 * s) / (d * (d + 4)))) := by
  have hm0 : Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) / Real.log x) atTop (𝓝 0) := by
    have hh := (lowerSaddleM_div_sqrt_log_limit hm).mul tendsto_sqrt_log_div_log
    rw [mul_zero] at hh
    exact hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => by
      have : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 (Real.log_pos hx)).ne'; field_simp)
  have hh := (((tendsto_const_nhds (x := (d - 4 * s) / d)).sub
    ((lowerSaddleOmega_div_log_limit hd hm hθ C).const_mul (1 + 4 * s / d))).sub
    (((lowerSaddleTau_limit hm hcontrol).mul hm0).const_mul 2)).div_const (d + 4)
  simp only [mul_zero, sub_zero, div_div] at hh
  refine hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => ?_)
  dsimp only; unfold lowerSaddleN lowerSaddleLogN; rw [Real.log_exp]; field_simp [(Real.log_pos hx).ne']

theorem lowerSaddleLogN_div_M_sq_limit {d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hcontrol : LowerExponentControl τM τ Cτ) (s C : ℝ) :
    Tendsto (fun x : ℝ => Real.log (lowerSaddleN s d m θ C τM x) / (lowerSaddleM m x : ℝ) ^ 2)
      atTop (𝓝 (((d - 4 * s) / (d * (d + 4))) / m ^ 2)) :=
  ((lowerSaddleLogN_div_log_limit hd hm hθ hcontrol s C).div
    (lowerSaddleM_sq_div_log_limit hm) (pow_ne_zero 2 hm.ne')).congr'
    ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => by
      change (Real.log (lowerSaddleN s d m θ C τM x) / Real.log x) / ((lowerSaddleM m x : ℝ) ^ 2 / Real.log x) = _
      field_simp [(Real.log_pos hx).ne'])

theorem lowerSaddleN_tendsto_atTop {s d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (hθ : 0 < θ)
    (hcontrol : LowerExponentControl τM τ Cτ) (C : ℝ) :
    Tendsto (lowerSaddleN s d m θ C τM) atTop atTop := by
  have hd0 : 0 < d := by linarith
  have ht := tendsto_atTop_of_div_pos Real.tendsto_log_atTop
    (lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C) (by positivity)
  exact (Real.tendsto_exp_atTop.comp ht).congr fun x => Real.exp_log (lowerSaddleN_positive ..)

theorem lowerSaddleMu_tends_zero {d m θ : ℝ} (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C : ℝ) :
    Tendsto (lowerSaddleMu d m θ C) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_of_div_pos (lowerSaddleM_tendsto_atTop hm) (lowerSaddleOmega_div_M_limit hd hm hθ C) hθ))).congr'
    ((eventually_gt_atTop 0).mono fun _ hx => (lowerSaddleMu_eq_exp hx).symm)

theorem lowerSaddleEta_tends_zero {s d m θ : ℝ} (hs : 0 < s) (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (C cf : ℝ) :
    Tendsto (lowerSaddleEta s d m θ C cf) atTop (𝓝 0) := by
  have hh := ((lowerSaddleGrid_tendsto_atTop hd hm hθ C).inv_tendsto_atTop.rpow_const (Or.inr hs.le)).const_mul cf
  simpa only [Real.zero_rpow hs.ne', mul_zero] using! hh

theorem lowerSaddleD_div_M_limit {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x : ℝ => (lowerSaddleD d m x : ℝ) / lowerSaddleM m x) atTop (𝓝 ((d + 8) / 4)) := by
  have hh := (tendsto_natCeil_div_self ((lowerSaddleM_tendsto_atTop hm).const_mul_atTop (by positivity : 0 < (d + 8) / 4))).const_mul ((d + 8) / 4)
  rw [mul_one] at hh
  refine hh.congr' ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0) |>.mono fun x hx => ?_)
  unfold lowerSaddleD; field_simp

theorem lowerSaddleD_le_fixed_multiple {d m x : ℝ} (hd : 0 ≤ d)
    (hM : 1 ≤ (lowerSaddleM m x : ℝ)) :
    (lowerSaddleD d m x : ℝ) ≤ ((d + 8) / 4 + 1) * (lowerSaddleM m x : ℝ) := by
  have h := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ (d + 8) / 4) (Nat.cast_nonneg (lowerSaddleM m x)))
  change (lowerSaddleD d m x : ℝ) < (d + 8) / 4 * (lowerSaddleM m x : ℝ) + 1 at h
  nlinarith only [h, hM]

def lowerSaddleTheta (s d τ : ℝ) : ℝ := d * τ / (2 * (s - 1))

theorem lowerSaddleCoefficient_pos {s d τ : ℝ} (hs : 1 < s) (hd : 4 * s < d) (hτ : 0 < τ) :
    0 < lowerSaddleCoefficient s d τ := by
  have : 0 < d := by linarith
  unfold lowerSaddleCoefficient; exact Real.sqrt_pos.2 (by positivity)

theorem lowerSaddleTheta_pos {s d τ : ℝ} (hs : 1 < s) (hd : 4 * s < d) (hτ : 0 < τ) :
    0 < lowerSaddleTheta s d τ := by
  have : 0 < d := by linarith
  unfold lowerSaddleTheta; positivity

theorem exists_actual_lowerExponentControl {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Cτ : ℝ, 0 ≤ Cτ ∧ LowerExponentControl (shrunkDensityExponent a b)
      (densityIntervalExponent a b) Cτ := exists_shrunkDensityExponent_control ha hab

theorem actual_lowerSaddleRisk_rate_bracket {s d a b cf : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hcf : 0 < cf) (C : ℝ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      c * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x ≤
      lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ∧
      lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ≤
      A * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x := by
  let τ := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s d τ
  let θ := lowerSaddleTheta s d τ
  let τM := shrunkDensityExponent a b
  have hτ : 0 < τ := densityIntervalExponent_pos ha hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hcontrol : LowerExponentControl τM τ Cτ := hcontrol
  have hres : (fun x : ℝ => Real.log (lowerSaddleRisk s d m θ C cf τM x) -
      rateLog (rateExponent s d) (2 * d * τ / (d + 4) * m) (lowerLogPower s d) x) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have hceil : (fun x : ℝ => (lowerSaddleM m x : ℝ) - m * Real.sqrt (Real.log x)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 1 <| Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, norm_one, mul_one]
        unfold lowerSaddleM
        rw [abs_of_nonneg (sub_nonneg.2 (Nat.le_ceil _))]
        linarith [Nat.ceil_lt_add_one (mul_nonneg hm.le (Real.sqrt_nonneg (Real.log x)))]
    have hlogM : Tendsto (fun x : ℝ => Real.log (lowerSaddleM m x) - Real.log (Real.log x) / 2) atTop (𝓝 (Real.log m)) :=
      ((Real.continuousAt_log hm.ne').tendsto.comp (lowerSaddleM_div_sqrt_log_limit hm)).congr' <|
        (eventually_gt_atTop (1 : ℝ)).and ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)) |>.mono fun x ⟨hx, hM⟩ => by
          simp only [Function.comp_apply]
          rw [Real.log_div hM.ne' (Real.sqrt_pos.2 (Real.log_pos hx)).ne', Real.log_sqrt (Real.log_pos hx).le]
    have hτO : (fun x : ℝ => (τM (lowerSaddleM m x) - τ) * lowerSaddleM m x) =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound Cτ <| ((lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol).mono fun x hx => by
        simp only [Real.norm_eq_abs, norm_one, mul_one]
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hx.1) (by positivity))]; exact hx.2
    have hh := ((((Asymptotics.isBigO_const_one (2 * Real.log cf - 2 * (s - 1) / (d + 4) * C) (atTop : Filter ℝ) (F := ℝ)).sub
      (hceil.const_mul_left (2 * d * τ / (d + 4)))).add
      ((hlogM.isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub
      (((lowerSaddleOmega_rounding_limit hd0 hm hθ C).isBigO_one ℝ).const_mul_left (2 * (s - 1) / (d + 4)))).sub
      (hτO.const_mul_left (d / (d + 4)))
    refine hh.congr_left fun x => Eq.symm ?_
    have hH := lowerSaddleH_positive d m θ C x
    have hN := lowerSaddleN_positive s d m θ C τM x
    have hEta : 0 < lowerSaddleEta s d m θ C cf x := mul_pos hcf (Real.rpow_pos_of_pos hH s)
    have hlogR : Real.log (lowerSaddleRisk s d m θ C cf τM x) =
        2 * Real.log cf - rateExponent s d * Real.log x -
          (2 * (s - 1) * lowerSaddleOmega d m θ C x + d * τM (lowerSaddleM m x) * lowerSaddleM m x) / (d + 4) := by
      unfold lowerSaddleRisk
      rw [Real.log_div (pow_ne_zero 2 hEta.ne') (lowerSaddleActivity_positive ..).ne', Real.log_pow]
      unfold lowerSaddleEta lowerSaddleActivity
      rw [Real.log_mul hcf.ne' (Real.rpow_pos_of_pos hH s).ne', Real.log_rpow hH,
        Real.log_mul (pow_ne_zero 2 hN.ne') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
        lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
      unfold lowerSaddleN; rw [Real.log_exp]
      have hsr := lower_saddle_rate hs hd (Real.log x) (lowerSaddleOmega d m θ C x) (τM (lowerSaddleM m x)) (lowerSaddleM m x)
      ring_nf at hsr ⊢; linarith
    rw [hlogR]; unfold rateLog lowerLogPower lowerSaddleOmegaZero θ lowerSaddleTheta
    field_simp [show s - 1 ≠ 0 by linarith, show d + 4 ≠ 0 by linarith]; ring
  rw [← lower_saddle_stretchConstant hs hd hτ]
  obtain ⟨K, hK⟩ := hres.bound
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_pos _, hK.mono fun x hx => ?_⟩
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hx
  rcases abs_le.1 hx with ⟨hl, hu⟩
  have hp := lowerSaddleRisk_positive (s := s) (d := d) (m := m) (θ := θ) (C := C) (x := x) hcf τM
  unfold rateScale; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_log hp]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

def lowerSaddleResponseQuantity (s d m θ C cf : ℝ) (q : ℕ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  (lowerSaddleEta s d m θ C cf x) ^ (4 * q) * (lowerSaddleN s d m θ C τM x) ^ d

def lowerSaddleResponseOrder (s d : ℝ) : ℕ := max 2 (Nat.floor (d / (4 * s)))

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

theorem actual_lowerSaddle_fixed_regime_window {s d a b cf : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hcf : 0 < cf) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (C η0 : ℝ) (M0 : ℕ), 0 < η0 →
      ∀ᶠ x : ℝ in atTop,
        LowerSaddleReg K η0 s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf M0 (shrunkDensityExponent a b) x := by
  let τ := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s d τ
  let θ := lowerSaddleTheta s d τ
  let τM := shrunkDensityExponent a b
  have hτ : 0 < τ := densityIntervalExponent_pos ha hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  let γm := ((d - 4 * s) / (d * (d + 4))) / m ^ 2
  have hγm : 0 < γm := by positivity
  let K := 2 + θ + γm + 1 / θ + 1 / γm
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < 1 / θ by positivity, show 0 < 1 / γm by positivity]
  have hθl : 1 / K < θ := (div_lt_iff₀ (by linarith)).2 (by nlinarith [show 1 / θ < K by dsimp [K]; linarith [show 0 < 1 / γm by positivity], mul_inv_cancel₀ hθ.ne', one_div θ])
  have hθu : θ < K := by dsimp [K]; linarith [show 0 < 1 / θ by positivity, show 0 < 1 / γm by positivity]
  have hNl : 1 / K < γm := (div_lt_iff₀ (by linarith)).2 (by nlinarith [show 1 / γm < K by dsimp [K]; linarith [show 0 < 1 / θ by positivity], mul_inv_cancel₀ hγm.ne', one_div γm])
  have hNu : γm < K := by dsimp [K]; linarith [show 0 < 1 / θ by positivity, show 0 < 1 / γm by positivity]
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hcontrol : LowerExponentControl τM τ Cτ := hcontrol
  refine ⟨K, hK, fun C η0 M0 hη0 => ?_⟩
  have hM := lowerSaddleM_tendsto_atTop hm
  have hω := lowerSaddleOmega_div_M_limit hd0 hm hθ C
  have hN := lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C
  have hrsp : Tendsto (lowerSaddleResponseQuantity s d m θ C cf (lowerSaddleResponseOrder s d) τM) atTop (𝓝 0) := by
    let q := lowerSaddleResponseOrder s d
    have hq : d / (4 * s) - 1 ≤ (q : ℝ) := by
      have : (Nat.floor (d / (4 * s)) : ℝ) ≤ q := by exact_mod_cast le_max_right 2 _
      linarith [Nat.lt_floor_add_one (d / (4 * s))]
    have hqmul : d ≤ 4 * s * ((q : ℝ) + 1) := by
      simpa only [mul_comm] using (div_le_iff₀ (by linarith : 0 < 4 * s)).1 (by linarith : d / (4 * s) ≤ (q : ℝ) + 1)
    have hc : (4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))) < 0 := by
      rw [show (4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))) =
        -4 * ((d - 4 * s) / (d * (d + 4))) + (d - 4 * s * ((q : ℝ) + 1)) / d by field_simp; ring]
      linarith [show 0 < (d - 4 * s) / (d * (d + 4)) by positivity,
        div_nonpos_of_nonpos_of_nonneg (by linarith : d - 4 * s * ((q : ℝ) + 1) ≤ 0) hd0.le]
    have hlogEta : Tendsto (fun x : ℝ => Real.log (lowerSaddleEta s d m θ C cf x) / Real.log x) atTop (𝓝 (-s / d)) := by
      have hh := (tendsto_const_div_log (Real.log cf)).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).add (lowerSaddleOmega_div_log_limit hd0 hm hθ C)).const_mul (s / d))
      simp only [add_zero, mul_one, zero_sub, ← neg_div] at hh
      refine hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => ?_)
      dsimp only; unfold lowerSaddleEta
      rw [Real.log_mul hcf.ne' (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) s).ne',
        Real.log_rpow (lowerSaddleH_positive ..), lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
      field_simp [(Real.log_pos hx).ne']; ring
    have hlog : Tendsto (fun x : ℝ => Real.log (lowerSaddleResponseQuantity s d m θ C cf q τM x) / Real.log x)
        atTop (𝓝 ((4 * q : ℝ) * (-s / d) + d * ((d - 4 * s) / (d * (d + 4))))) :=
      ((hlogEta.const_mul (4 * (q : ℝ))).add ((lowerSaddleLogN_div_log_limit hd0 hm hθ hcontrol s C).const_mul d)).congr' <|
        (eventually_gt_atTop (1 : ℝ)).mono fun x _ => by
          have hEta : 0 < lowerSaddleEta s d m θ C cf x := mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) s)
          dsimp only; unfold lowerSaddleResponseQuantity
          rw [Real.log_mul (pow_ne_zero _ hEta.ne') (Real.rpow_pos_of_pos (lowerSaddleN_positive ..) d).ne',
            Real.log_pow, Real.log_rpow (lowerSaddleN_positive ..)]; push_cast; ring
    exact (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative Real.tendsto_log_atTop hlog hc)).congr fun x =>
      Real.exp_log (by unfold lowerSaddleResponseQuantity lowerSaddleEta
                       have := lowerSaddleH_positive d m θ C x; have := lowerSaddleN_positive s d m θ C τM x; positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop M0),
    hM.eventually (eventually_gt_atTop 0), (lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually (eventually_ge_atTop 1),
    (lowerSaddleMu_tends_zero hd0 hm hθ C).eventually (gt_mem_nhds zero_lt_one),
    hω.eventually (lt_mem_nhds hθl), hω.eventually (gt_mem_nhds hθu),
    hN.eventually (lt_mem_nhds hNl), hN.eventually (gt_mem_nhds hNu),
    (lowerSaddleEta_tends_zero (s := s) (by linarith) hd0 hm hθ C cf).eventually (gt_mem_nhds hη0),
    hrsp.eventually (gt_mem_nhds zero_lt_one)]
    with x hx hM0 hMpos hN1 hMu1 hωl hωu hNl' hNu' hEta0 hRsp
  refine ⟨hM0, rfl, hN1, mul_pos hx (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) d), hMu1,
    ?_, ((div_lt_iff₀ hMpos).1 hωu).le, ?_, ((div_lt_iff₀ (sq_pos_of_pos hMpos)).1 hNu').le,
    mul_pos hcf (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) s), hEta0.le, hRsp.le⟩
  · simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using ((lt_div_iff₀ hMpos).1 hωl).le
  · simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using ((lt_div_iff₀ (sq_pos_of_pos hMpos)).1 hNl').le

theorem eventually_lowerSaddle_grid_and_mass {d m θ cm Cmgf : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hθ : 0 < θ) (hcm : 0 < cm) (hCmgf : 0 < Cmgf)
    (C : ℝ) (gridThreshold : ℕ) :
    ∀ᶠ x : ℝ in atTop, gridThreshold ≤ lowerSaddleGrid d m θ C x ∧
      8 * Cmgf * lowerSaddleMu d m θ C x ≤ cm / lowerSaddleM m x := by
  have hMmu : Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) * lowerSaddleMu d m θ C x) atTop (𝓝 0) := by
    have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (lowerSaddleM_tendsto_atTop hm)).sub
      (lowerSaddleOmega_div_M_limit hd hm hθ C)
    simp only [zero_sub] at hh
    have ht := tendsto_atBot_of_div_negative (f := fun x => Real.log (lowerSaddleM m x) - lowerSaddleOmega d m θ C x)
      (lowerSaddleM_tendsto_atTop hm)
      (hh.congr fun x => by simp only [Function.comp_apply, id_eq]; ring)
      (neg_neg_of_pos hθ)
    exact (Real.tendsto_exp_atBot.comp ht).congr' <|
      (eventually_gt_atTop 0).and ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)) |>.mono fun x ⟨hx, hM⟩ => by
        simp only [Function.comp_apply]; rw [Real.exp_sub, Real.exp_log hM, lowerSaddleMu_eq_exp hx, Real.exp_neg]; rfl
  filter_upwards [(tendsto_natCast_atTop_iff.1 (lowerSaddleGrid_tendsto_atTop hd hm hθ C)).eventually (eventually_ge_atTop gridThreshold),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0),
    hMmu.eventually (gt_mem_nhds (by positivity : 0 < cm / (8 * Cmgf)))] with x hx hM hmass
  exact ⟨hx, (le_div_iff₀ hM).2 (by nlinarith [(lt_div_iff₀ (by positivity : 0 < 8 * Cmgf)).1 hmass])⟩

def lowerSaddleExceptionalTail (d m θ C c x : ℝ) : ℝ :=
  2 * Real.exp (-c / ((lowerSaddleM m x : ℝ) ^ 2 * (lowerSaddleH d m θ C x) ^ d))

theorem eventually_actual_lowerSaddle_numeric_cost {s d a b CG C : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hCG : 0 < CG)
    (hC : 1 + Real.log CG + (d ^ 2 - 16 * s) / (d * (d + 4)) *
      lowerSaddleTheta s d (densityIntervalExponent a b) +
      2 * d * densityIntervalExponent a b / (d + 4) < C) :
    ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      CG * ((lowerSaddleActivity s d m θ C τM x) ^ 2 + lowerSaddleEnergyOne s d m θ C τM x +
        lowerSaddleEnergyTwo s d m θ C CG τM x + lowerSaddleEnergyThree s d m θ C CG τM x) ≤
          3 * CG * (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
  let τ := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s d τ
  let θ := lowerSaddleTheta s d τ
  let τM := shrunkDensityExponent a b
  have hτ : 0 < τ := densityIntervalExponent_pos ha hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hcontrol : LowerExponentControl τM τ Cτ := hcontrol
  have hbal : θ * m ^ 2 = 4 * ((d - 4 * s) / (d * (d + 4))) := by
    dsimp only [θ, m]; unfold lowerSaddleTheta lowerSaddleCoefficient
    rw [Real.sq_sqrt (by positivity)]; field_simp [hτ.ne', show s - 1 ≠ 0 by linarith]; ring
  have htwo : Tendsto (fun x : ℝ => lowerSaddleEnergyTwo s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2) atTop (𝓝 0) := by
    let U (x : ℝ) := (d ^ 2 - 16 * s) / (d * (d + 4)) * lowerSaddleOmega d m θ C x +
      (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG + 1 - C) * lowerSaddleM m x
    have hUlim : Tendsto (fun x => U x / lowerSaddleM m x) atTop
        (𝓝 ((d ^ 2 - 16 * s) / (d * (d + 4)) * θ + 2 * d * τ / (d + 4) + Real.log CG + 1 - C)) := by
      have hh := ((lowerSaddleOmega_div_M_limit hd0 hm hθ C).const_mul ((d ^ 2 - 16 * s) / (d * (d + 4)))).add
        ((((lowerSaddleTau_limit hm hcontrol).const_mul (2 * d)).div_const (d + 4)).add_const (Real.log CG + 1 - C))
      rw [show (d ^ 2 - 16 * s) / (d * (d + 4)) * θ + (2 * d * τ / (d + 4) + (Real.log CG + 1 - C)) =
        (d ^ 2 - 16 * s) / (d * (d + 4)) * θ + 2 * d * τ / (d + 4) + Real.log CG + 1 - C by ring] at hh
      exact hh.congr' ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0) |>.mono fun x hx => by
        dsimp only [U]; field_simp; ring)
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun x hx => by
        have := lowerSaddleH_positive d m θ C x; have := lowerSaddleN_positive s d m θ C τM x
        have := lowerSaddleActivity_positive s d m θ C τM x; unfold lowerSaddleEnergyTwo lowerSaddleMu; positivity)
      ?_ (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative (lowerSaddleM_tendsto_atTop hm) hUlim (by linarith)))
    filter_upwards [eventually_gt_atTop (1 : ℝ), (lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop 1),
      (lowerSaddleGridBase_tendsto_atTop hd0 hm hθ C).eventually (eventually_ge_atTop 1)] with x hx hM hb
    have hH := lowerSaddleH_positive d m θ C x
    have hN := lowerSaddleN_positive s d m θ C τM x
    have hA := lowerSaddleActivity_positive s d m θ C τM x
    have hMu : 0 < lowerSaddleMu d m θ C x := mul_pos (by linarith) (Real.rpow_pos_of_pos hH d)
    have hp : 0 < lowerSaddleEnergyTwo s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
      unfold lowerSaddleEnergyTwo lowerSaddleMu; positivity
    refine (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.2 ?_)
    have hlog : Real.log (lowerSaddleEnergyTwo s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2) =
        4 * ((d - 4 * s) / (d * (d + 4))) * Real.log x +
        ((d ^ 2 - 16 * s) / (d * (d + 4)) - lowerSaddleM m x) * lowerSaddleOmega d m θ C x +
        (2 * d * τM (lowerSaddleM m x) / (d + 4) + Real.log CG) * lowerSaddleM m x -
        Real.log ((lowerSaddleM m x + 1).factorial : ℝ) := by
      unfold lowerSaddleEnergyTwo
      rw [Real.log_div (by positivity) (pow_ne_zero 2 hA.ne'), Real.log_div (by positivity) (by positivity), Real.log_pow]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_rpow hH, Real.log_exp, Real.log_rpow hN, Real.log_pow, Real.log_mul hCG.ne' hMu.ne',
        lowerSaddleMu_eq_exp (by linarith), Real.log_exp]
      unfold lowerSaddleActivity lowerSaddleN
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, Real.log_exp,
        lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
      unfold lowerSaddleLogN; field_simp; ring
    have hMnat : 1 ≤ lowerSaddleM m x := by exact_mod_cast hM
    have hfac : (lowerSaddleM m x : ℝ) * Real.log (lowerSaddleM m x) - lowerSaddleM m x ≤
        Real.log ((lowerSaddleM m x + 1).factorial : ℝ) := by
      have hs' := Stirling.le_log_factorial_stirling (by omega : lowerSaddleM m x ≠ 0)
      have hl := Real.log_le_log (by positivity : 0 < ((lowerSaddleM m x).factorial : ℝ))
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ (lowerSaddleM m x)) :
          ((lowerSaddleM m x).factorial : ℝ) ≤ ((lowerSaddleM m x + 1).factorial : ℝ))
      linarith [Real.log_nonneg (by exact_mod_cast hMnat : (1 : ℝ) ≤ lowerSaddleM m x),
        Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)]
    have hω : lowerSaddleOmegaZero m θ C x ≤ lowerSaddleOmega d m θ C x := by
      have hlow : (Real.log x + lowerSaddleOmegaZero m θ C x) / d ≤ Real.log (lowerSaddleGrid d m θ C x : ℝ) := by
        unfold lowerSaddleGrid
        simpa only [lowerSaddleGridBase, Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) (Nat.le_ceil (lowerSaddleGridBase d m θ C x))
      unfold lowerSaddleOmega
      nlinarith [mul_le_mul_of_nonneg_left hlow hd0.le, mul_div_cancel₀ (Real.log x + lowerSaddleOmegaZero m θ C x) hd0.ne']
    have hbud : 4 * ((d - 4 * s) / (d * (d + 4))) * Real.log x ≤ θ * (lowerSaddleM m x : ℝ) ^ 2 := by
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ m * Real.sqrt (Real.log x)) (by positivity)).2 (Nat.le_ceil _)
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hx.le)] at hsq
      have hh := mul_le_mul_of_nonneg_left hsq hθ.le
      rw [← mul_assoc, hbal] at hh; exact hh
    rw [hlog]; dsimp only [U]; unfold lowerSaddleOmegaZero at hω
    nlinarith [mul_le_mul_of_nonneg_left hω (show 0 ≤ (lowerSaddleM m x : ℝ) by positivity)]
  have hthree : Tendsto (fun x : ℝ => lowerSaddleEnergyThree s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2) atTop (𝓝 0) := by
    let V (x : ℝ) := (1 - 4 * s / d) * Real.log x + (lowerSaddleD d m x : ℝ) * (Real.log CG - lowerSaddleOmega d m θ C x)
    have hVlim : Tendsto (fun x => V x / Real.log x) atTop (𝓝 (1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2)) := by
      have hconst : Tendsto (fun x : ℝ => Real.log CG / (lowerSaddleM m x : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using! (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.const_mul (Real.log CG)
      have hh := (tendsto_const_nhds (x := 1 - 4 * s / d)).add
        (((lowerSaddleD_div_M_limit hd0 hm).mul (hconst.sub (lowerSaddleOmega_div_M_limit hd0 hm hθ C))).mul (lowerSaddleM_sq_div_log_limit hm))
      rw [show 1 - 4 * s / d + ((d + 8) / 4 * (0 - θ) * m ^ 2) = 1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2 by ring] at hh
      refine hh.congr' <| (eventually_gt_atTop (1 : ℝ)).and ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0)) |>.mono fun x ⟨hx, hM⟩ => ?_
      dsimp only [V]; field_simp [(Real.log_pos hx).ne']
    have hc : 1 - 4 * s / d - (d + 8) / 4 * θ * m ^ 2 < 0 := by
      rw [mul_assoc ((d + 8) / 4), hbal,
        show 1 - 4 * s / d - (d + 8) / 4 * (4 * ((d - 4 * s) / (d * (d + 4)))) = -4 * ((d - 4 * s) / (d * (d + 4))) by field_simp; ring]
      linarith [show 0 < (d - 4 * s) / (d * (d + 4)) by positivity]
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun x hx => by
        have := lowerSaddleH_positive d m θ C x; have := lowerSaddleActivity_positive s d m θ C τM x
        unfold lowerSaddleEnergyThree lowerSaddleMu; positivity)
      ?_ (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative Real.tendsto_log_atTop hVlim hc))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_atTop_of_div_pos (lowerSaddleM_tendsto_atTop hm) (lowerSaddleOmega_div_M_limit hd0 hm hθ C) hθ).eventually (eventually_ge_atTop 0)]
      with x hx hω
    have hH := lowerSaddleH_positive d m θ C x
    have hA := lowerSaddleActivity_positive s d m θ C τM x
    have hMu : 0 < lowerSaddleMu d m θ C x := mul_pos hx (Real.rpow_pos_of_pos hH d)
    have hp : 0 < lowerSaddleEnergyThree s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
      unfold lowerSaddleEnergyThree lowerSaddleMu; positivity
    refine (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.2 ?_)
    have hlog : Real.log (lowerSaddleEnergyThree s d m θ C CG τM x / (lowerSaddleActivity s d m θ C τM x) ^ 2) =
        (1 - 4 * s / d) * Real.log x - 4 * s / d * lowerSaddleOmega d m θ C x +
        (lowerSaddleD d m x : ℝ) * (Real.log CG - lowerSaddleOmega d m θ C x) -
        Real.log ((lowerSaddleD d m x + 1).factorial : ℝ) := by
      unfold lowerSaddleEnergyThree
      rw [Real.log_div (by positivity) (pow_ne_zero 2 hA.ne'), Real.log_div (by positivity) (by positivity)]
      repeat rw [Real.log_mul (by positivity) (by positivity)]
      rw [Real.log_rpow hH, Real.log_pow, Real.log_pow, Real.log_mul hCG.ne' hMu.ne',
        lowerSaddleMu_eq_exp hx, Real.log_exp, lowerSaddleH_eq_exp hd0.ne', Real.log_exp]
      field_simp; ring
    rw [hlog]; dsimp only [V]
    linarith [Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (lowerSaddleD d m x + 1) : (1 : ℝ) ≤ (lowerSaddleD d m x + 1).factorial),
      show 0 ≤ 4 * s / d * lowerSaddleOmega d m θ C x by positivity]
  filter_upwards [eventually_gt_atTop (0 : ℝ), htwo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hthree.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx h2 h3
  dsimp only
  have hA : 0 < (lowerSaddleActivity s d m θ C τM x) ^ 2 := sq_pos_of_pos (lowerSaddleActivity_positive ..)
  have he1 : lowerSaddleEnergyOne s d m θ C τM x = (lowerSaddleActivity s d m θ C τM x) ^ 2 := by
    unfold lowerSaddleEnergyOne lowerSaddleActivity lowerSaddleN
    rw [show x ^ (2 : ℕ) = Real.exp (((2 : ℕ) : ℝ) * Real.log x) by rw [Real.exp_nat_mul, Real.exp_log hx],
      Real.rpow_def_of_pos (lowerSaddleH_positive ..), Real.rpow_def_of_pos (Real.exp_pos _), mul_pow]
    simp only [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [lowerSaddleH_eq_exp hd0.ne', Real.log_exp]; congr 1; unfold lowerSaddleLogN; field_simp; ring
  change CG * ((lowerSaddleActivity s d m θ C τM x) ^ 2 + lowerSaddleEnergyOne s d m θ C τM x +
      lowerSaddleEnergyTwo s d m θ C CG τM x + lowerSaddleEnergyThree s d m θ C CG τM x) ≤
    3 * CG * (lowerSaddleActivity s d m θ C τM x) ^ 2
  rw [he1]
  have h2' := (div_lt_iff₀ hA).1 h2
  have h3' := (div_lt_iff₀ hA).1 h3
  nlinarith

theorem actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero {s d a b cm Cmgf : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b)
    (hcm : 0 < cm) (hCmgf : 0 < Cmgf) (C : ℝ) :
    Tendsto (fun x : ℝ =>
      lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm ^ 2 / (8 * Cmgf)) x /
        (rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
          (lowerLogPower s d) x) ^ 2) atTop (𝓝 0) := by
  let τ := densityIntervalExponent a b
  let m := lowerSaddleCoefficient s d τ
  let θ := lowerSaddleTheta s d τ
  let c := cm ^ 2 / (8 * Cmgf)
  let lam := rateExponent s d
  let κ := stretchConstant s d τ
  let α := lowerLogPower s d
  have hτ : 0 < τ := densityIntervalExponent_pos ha hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hd0 : 0 < d := by linarith
  have hc : 0 < c := by positivity
  let c' := c / (2 * m ^ 2)
  have hc' : 0 < c' := by positivity
  have hsd : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨by simpa only [Real.rpow_one] using tendsto_log_power_div_sample 1,
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx => div_pos (Real.log_pos hx) (by linarith)⟩).inv_tendsto_nhdsGT_zero.congr
      fun x => by change (Real.log x / x)⁻¹ = _; rw [inv_div]
  have hb : Tendsto (fun x : ℝ => 2 * Real.exp (-c' * x / Real.log x) / (rateScale lam κ α x) ^ 2) atTop (𝓝 0) := by
    have hcorr : Tendsto (fun x : ℝ => rateLog lam κ α x / (x / Real.log x)) atTop (𝓝 0) := by
      have hrate : Tendsto (fun x : ℝ => rateLog lam κ α x / Real.log x) atTop (𝓝 (-lam)) := by
        convert! (tendsto_normalized_log_scale lam κ α 0).neg using 1; funext x; ring
      have hh := hrate.mul (by simpa only [Real.rpow_two] using tendsto_log_power_div_sample 2)
      rw [mul_zero] at hh
      exact hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => by field_simp [(Real.log_pos hx).ne'])
    have hh := ((by simpa [div_eq_mul_inv] using! hsd.inv_tendsto_atTop.const_mul (Real.log 2) :
        Tendsto (fun x : ℝ => Real.log 2 / (x / Real.log x)) atTop (𝓝 0)).sub
      (tendsto_const_nhds (x := c'))).sub (hcorr.const_mul 2)
    simp only [zero_sub, mul_zero, sub_zero] at hh
    have hlog : Tendsto (fun x : ℝ => (Real.log 2 - c' * x / Real.log x - 2 * rateLog lam κ α x) / (x / Real.log x)) atTop (𝓝 (-c')) :=
      hh.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx => by field_simp [(Real.log_pos hx).ne'])
    exact (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative hsd hlog (neg_neg_of_pos hc'))).congr fun x => by
      change Real.exp (Real.log 2 - c' * x / Real.log x - 2 * rateLog lam κ α x) = _
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      unfold rateScale
      rw [show 2 * rateLog lam κ α x = ((2 : ℕ) : ℝ) * rateLog lam κ α x by rfl, Real.exp_nat_mul,
        show -c' * x / Real.log x = -(c' * x / Real.log x) by ring, Real.exp_neg]; ring
  refine squeeze_zero' (Eventually.of_forall fun x => by unfold lowerSaddleExceptionalTail rateScale; positivity) ?_ hb
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop 0),
    (lowerSaddleM_sq_div_log_limit hm).eventually (gt_mem_nhds (by nlinarith : m ^ 2 < 2 * m ^ 2)),
    (lowerSaddleMu_tends_zero hd0 hm hθ C).eventually (gt_mem_nhds zero_lt_one)] with x hx hM hMsq hMu
  have hx0 : 0 < x := by linarith
  have hden : 0 < (lowerSaddleM m x : ℝ) ^ 2 * (lowerSaddleH d m θ C x) ^ d :=
    mul_pos (sq_pos_of_pos hM) (Real.rpow_pos_of_pos (lowerSaddleH_positive ..) d)
  have hH : (lowerSaddleH d m θ C x) ^ d ≤ 1 / x := (le_div_iff₀ hx0).2 (by unfold lowerSaddleMu at hMu; linarith)
  have hbound : (lowerSaddleM m x : ℝ) ^ 2 * (lowerSaddleH d m θ C x) ^ d ≤ 2 * m ^ 2 * Real.log x / x :=
    (mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans <| by
      simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ (Real.log_pos hx)).1 hMsq).le (inv_nonneg.2 hx0.le)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold lowerSaddleExceptionalTail
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hh := div_le_div_of_nonneg_left hc.le hden hbound
  rw [show c / (2 * m ^ 2 * Real.log x / x) = c' * x / Real.log x by dsimp [c']; field_simp] at hh
  convert neg_le_neg hh using 1 <;> ring

def rawCostConstants (CB C5 C6 C7 cf ch : ℝ) : Fin 7 → ℝ :=
  ![1, C6, ch, 1 + CB ^ 2, 3 * (C5 + C7) * cf ^ 4,
    3 * C6 ^ 2 * cf ^ 4, Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2]

def rawCostConstant (CB C5 C6 C7 cf ch : ℝ) : ℝ :=
  Finset.univ.sup' (by simp) (rawCostConstants CB C5 C6 C7 cf ch)

theorem rawCostConstant_ge_one (CB C5 C6 C7 cf ch : ℝ) :
    1 ≤ rawCostConstant CB C5 C6 C7 cf ch := Finset.le_sup' (rawCostConstants CB C5 C6 C7 cf ch) (Finset.mem_univ (0 : Fin 7))

private theorem factorial_succ_energy_reduction {n v mu eta4 h4s cf c C F : ℝ}
    (hv : 0 < v) (hmu : mu = n * v) (hn : 0 ≤ n) (hcf : 0 ≤ cf)
    (hp4s : 0 ≤ h4s) (heta : eta4 = cf ^ 4 * h4s) (hc : 0 ≤ c) (hcC : c ≤ C) (hF : 0 ≤ F) (m : ℕ) :
    v⁻¹ * (eta4 * F * (c * mu) ^ (m + 1) / (m + 1).factorial) ≤
      c * cf ^ 4 * n * h4s * F * (C * mu) ^ m / (m + 1).factorial := by
  have hmu0 : 0 ≤ mu := by rw [hmu]; positivity
  have hp : (c * mu) ^ (m + 1) ≤ c * mu * (C * mu) ^ m := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc hmu0) (mul_le_mul_of_nonneg_right hcC hmu0) _) (mul_nonneg hc hmu0)
  calc _ ≤ v⁻¹ * (eta4 * F * (c * mu * (C * mu) ^ m) / (m + 1).factorial) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by rw [heta]; positivity)) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [heta, hmu]; field_simp

def lowerSaddleRawEnergyBound (s d m θ C cf C5 C6 C7 ch Bl : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  let η := lowerSaddleEta s d m θ C cf x
  let μ := lowerSaddleMu d m θ C x
  let N := lowerSaddleN s d m θ C τM x
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  3 * (C5 + C7) * η ^ 4 * μ ^ 2 * N ^ (-d) +
    3 * C6 * η ^ 4 * (Real.exp (2 * τM M * M) * N ^ (4 - d)) * (C6 * μ) ^ (M + 1) / (M + 1).factorial +
    Real.exp ch * η ^ 4 * (Bl + 1) ^ 2 * (ch * μ) ^ (D + 1) / (D + 1).factorial

theorem eventually_actual_lowerSaddle_raw_cost {s d a b cf CB C5 C6 C7 ch C : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 ≤ cf) (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7) (hch : 0 ≤ ch)
    (hC : 1 + Real.log (rawCostConstant CB C5 C6 C7 cf ch) +
      (d ^ 2 - 16 * s) / (d * (d + 4)) * lowerSaddleTheta s d (densityIntervalExponent a b) +
      2 * d * densityIntervalExponent a b / (d + 4) < C) :
    ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      let B := lowerSaddleActivity s d m θ C τM x
      ∀ Bl E : ℝ, 1 ≤ B → 0 ≤ Bl → Bl ≤ CB * B →
        E ≤ lowerSaddleRawEnergyBound s d m θ C cf C5 C6 C7 ch Bl τM x →
      1 + Bl ^ 2 + (lowerSaddleH d m θ C x) ^ (-d) * E ≤ 3 * rawCostConstant CB C5 C6 C7 cf ch * B ^ 2 := by
  let CG := rawCostConstant CB C5 C6 C7 cf ch
  have hCGge (i : Fin 7) : rawCostConstants CB C5 C6 C7 cf ch i ≤ CG := Finset.le_sup' _ (Finset.mem_univ i)
  have hCG : 0 < CG := lt_of_lt_of_le zero_lt_one (hCGge 0)
  filter_upwards [eventually_actual_lowerSaddle_numeric_cost hs hd ha hab hCG hC, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  dsimp only at hx ⊢
  intro Bl E hB hBl hcost hE
  let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
  let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
  let τM := shrunkDensityExponent a b
  let h := lowerSaddleH d m θ C x
  let B := lowerSaddleActivity s d m θ C τM x
  let μ := lowerSaddleMu d m θ C x
  let N := lowerSaddleN s d m θ C τM x
  have hh : 0 < h := lowerSaddleH_positive ..
  have hv : 0 < h ^ d := Real.rpow_pos_of_pos hh _
  have he : (lowerSaddleEta s d m θ C cf x) ^ 4 = cf ^ 4 * h ^ (4 * s) := by
    unfold lowerSaddleEta; rw [mul_pow, ← Real.rpow_mul_natCast hh.le]; congr 2; ring
  have hbase : 1 + Bl ^ 2 ≤ CG * B ^ 2 := by
    have hBG : 1 + CB ^ 2 ≤ CG := hCGge 3
    have hb2 : Bl ^ 2 ≤ CB ^ 2 * B ^ 2 := by rw [← mul_pow]; exact (sq_le_sq₀ hBl (by positivity)).mpr hcost
    nlinarith [mul_le_mul_of_nonneg_right hBG (sq_nonneg B), show (1 : ℝ) ≤ B ^ 2 by nlinarith]
  have hp : (h ^ d)⁻¹ * (3 * (C5 + C7) * (lowerSaddleEta s d m θ C cf x) ^ 4 * μ ^ 2 * N ^ (-d)) ≤
      CG * lowerSaddleEnergyOne s d m θ C τM x := by
    have hpG : 3 * (C5 + C7) * cf ^ 4 ≤ CG := hCGge 4
    have heq : (h ^ d)⁻¹ * (3 * (C5 + C7) * (lowerSaddleEta s d m θ C cf x) ^ 4 * μ ^ 2 * N ^ (-d)) =
        (3 * (C5 + C7) * cf ^ 4) * lowerSaddleEnergyOne s d m θ C τM x := by
      unfold lowerSaddleEnergyOne; change _ = (3 * (C5 + C7) * cf ^ 4) * (x ^ (2 : ℕ) * h ^ (d + 4 * s) * N ^ (-d))
      rw [he, show μ = x * h ^ d from rfl, Real.rpow_add hh]; field_simp
    rw [heq]; exact mul_le_mul_of_nonneg_right hpG (by unfold lowerSaddleEnergyOne; have := lowerSaddleN_positive s d m θ C τM x; positivity)
  have ha' : (h ^ d)⁻¹ * (3 * C6 * (lowerSaddleEta s d m θ C cf x) ^ 4 * (Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) * N ^ (4 - d)) *
        (C6 * μ) ^ (lowerSaddleM m x + 1) / (lowerSaddleM m x + 1).factorial) ≤
      CG * lowerSaddleEnergyTwo s d m θ C CG τM x := by
    have hC6G : C6 ≤ CG := hCGge 1
    have haG : 3 * C6 ^ 2 * cf ^ 4 ≤ CG := hCGge 5
    have hr := factorial_succ_energy_reduction (mu := μ) (F := Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) * N ^ (4 - d))
      hv rfl hx0 hcf (Real.rpow_nonneg hh.le _) he hC6 hC6G
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (lowerSaddleN_positive s d m θ C τM x).le _)) (lowerSaddleM m x)
    have h1 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3 * C6)
    have h2 := mul_le_mul_of_nonneg_right haG (by
      show 0 ≤ x * h ^ (4 * s) * Real.exp (2 * τM (lowerSaddleM m x) * lowerSaddleM m x) * N ^ (4 - d) * (CG * μ) ^ lowerSaddleM m x / (lowerSaddleM m x + 1).factorial
      have hN := lowerSaddleN_positive s d m θ C τM x; have hμ : 0 ≤ μ := by change 0 ≤ x * h ^ d; positivity
      positivity)
    apply le_trans (by convert h1 using 1 <;> ring)
    exact (by convert h2 using 1 <;> [ring; (unfold lowerSaddleEnergyTwo; ring)])
  have ht : (h ^ d)⁻¹ * (Real.exp ch * (lowerSaddleEta s d m θ C cf x) ^ 4 * (Bl + 1) ^ 2 *
        (ch * μ) ^ (lowerSaddleD d m x + 1) / (lowerSaddleD d m x + 1).factorial) ≤
      CG * lowerSaddleEnergyThree s d m θ C CG τM x := by
    have hchG : ch ≤ CG := hCGge 2
    have htG : Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2 ≤ CG := hCGge 6
    have hr := factorial_succ_energy_reduction (mu := μ) (F := 1) hv rfl hx0 hcf (Real.rpow_nonneg hh.le _) he hch hchG zero_le_one (lowerSaddleD d m x)
    have h1 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ Real.exp ch * (Bl + 1) ^ 2)
    have hab' : (Bl + 1) ^ 2 ≤ (CB + 1) ^ 2 * B ^ 2 := by
      rw [← mul_pow]; exact (sq_le_sq₀ (by linarith) (by positivity)).mpr (by nlinarith)
    have hμ : 0 ≤ μ := by change 0 ≤ x * h ^ d; positivity
    have h2 := mul_le_mul_of_nonneg_right hab' (by positivity : 0 ≤ Real.exp ch * ch * cf ^ 4 * x * h ^ (4 * s) * (CG * μ) ^ lowerSaddleD d m x / (lowerSaddleD d m x + 1).factorial)
    have h3 := mul_le_mul_of_nonneg_right htG (by
      show 0 ≤ x * h ^ (4 * s) * B ^ 2 * (CG * μ) ^ lowerSaddleD d m x / (lowerSaddleD d m x + 1).factorial; positivity)
    apply le_trans (by convert h1 using 1 <;> ring)
    apply le_trans (by convert h2 using 1 <;> ring)
    exact (by convert h3 using 1 <;> [ring; (unfold lowerSaddleEnergyThree; ring)])
  have hscaled := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hv.le)
  rw [Real.rpow_neg hh.le]
  have hcomb : 1 + Bl ^ 2 + (h ^ d)⁻¹ * E ≤ CG * (B ^ 2 + lowerSaddleEnergyOne s d m θ C τM x +
      lowerSaddleEnergyTwo s d m θ C CG τM x + lowerSaddleEnergyThree s d m θ C CG τM x) := by
    unfold lowerSaddleRawEnergyBound at hscaled; dsimp only at hscaled; nlinarith only [hscaled, hbase, hp, ha', ht]
  exact hcomb.trans hx

theorem lowerSaddle_cost_risk_reduction {s d m θ C cf x den CG ctr : ℝ}
    (τM : ℕ → ℝ) (hden : 0 < den) (hCG : 0 < CG) (hctr : 0 ≤ ctr)
    (hcost : den ≤ 3 * CG * (lowerSaddleActivity s d m θ C τM x) ^ 2) :
    ctr / (3 * CG) * (lowerSaddleRisk s d m θ C cf τM x) ^ 2 ≤ ctr * (lowerSaddleEta s d m θ C cf x) ^ 4 / den := by
  have hB := lowerSaddleActivity_positive s d m θ C τM x
  exact (le_of_eq (by unfold lowerSaddleRisk; field_simp)).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ ctr * (lowerSaddleEta s d m θ C cf x) ^ 4) hden hcost)

theorem eventually_actual_lowerSaddle_penalized_rate_square
    {s d a b cf CG ctr cm Cmgf DV : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 < cf) (hCG : 0 < CG) (hctr : 0 < ctr) (hcm : 0 < cm) (hCmgf : 0 < Cmgf) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      (c * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b)) (lowerLogPower s d) x) ^ 2 ≤
      ctr / (3 * CG) * (lowerSaddleRisk s d m θ C cf τM x) ^ 2 -
        DV ^ 2 * lowerSaddleExceptionalTail d m θ C (cm ^ 2 / (8 * Cmgf)) x := by
  obtain ⟨c₀, _, hc₀, _, hbracket⟩ := actual_lowerSaddleRisk_rate_bracket hs hd ha hab hcf C
  let α := ctr / (3 * CG); let q := α * c₀ ^ 2 / 2
  have hα : 0 < α := by positivity
  have hq : 0 < q := by positivity
  refine ⟨Real.sqrt q, Real.sqrt_pos.mpr hq, ?_⟩
  filter_upwards [hbracket, (actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero hs hd ha hab hcm hCmgf C).eventually
    (eventually_lt_nhds (by positivity : 0 < q / (DV ^ 2 + 1)))] with x hb hx
  dsimp only at hb hx ⊢
  let S := rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b)) (lowerLogPower s d) x
  have hS : 0 < S := rateScale_pos ..
  have hR := lowerSaddleRisk_positive (s := s) (d := d) (m := lowerSaddleCoefficient s d (densityIntervalExponent a b))
    (θ := lowerSaddleTheta s d (densityIntervalExponent a b)) (C := C) (x := x) hcf (shrunkDensityExponent a b)
  have hsq : (c₀ * S) ^ 2 ≤ (lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
      (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x) ^ 2 :=
    (sq_le_sq₀ (by positivity) hR.le).mpr hb.1
  have hε := (div_le_iff₀ (sq_pos_of_pos hS)).mp hx.le
  have hfrac : DV ^ 2 * (q / (DV ^ 2 + 1)) ≤ q := by
    rw [show DV ^ 2 * (q / (DV ^ 2 + 1)) = DV ^ 2 * q / (DV ^ 2 + 1) by ring]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hpen : DV ^ 2 * lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
      (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm ^ 2 / (8 * Cmgf)) x ≤ q * S ^ 2 :=
    (mul_le_mul_of_nonneg_left hε (sq_nonneg DV)).trans (by nlinarith [mul_le_mul_of_nonneg_right hfrac (sq_nonneg S)])
  rw [mul_pow, Real.sq_sqrt hq.le]
  have hmain := mul_le_mul_of_nonneg_left hsq hα.le
  change q * S ^ 2 ≤ α * _ - _
  dsimp only [q] at hpen ⊢; nlinarith only [hpen, hmain]

theorem minimaxRMS_lower_of_squared_lower {d n : ℕ} (C : ModelConstants d)
    {r : ℝ} (hr : 0 ≤ r) (h : ENNReal.ofReal (r ^ 2) ≤ minimaxRisk C n) :
    ENNReal.ofReal r ≤ minimaxRMS C n := by
  rw [ENNReal.ofReal_pow hr] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast_mul] at hh
  norm_num only [Nat.cast_ofNat, mul_one_div_cancel, ENNReal.rpow_one] at hh
  exact hh

end NearlyMinimax
