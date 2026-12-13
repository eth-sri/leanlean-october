/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Set Topology

/-! # Smooth cutoffs for the Ward rational function `g(x) = x (x − 1)/(z − x)`

For `z : ℂ` the rational function `bpzG z x = x (x − 1)/(z − x)` has a simple pole at `z` and
vanishes at `0` and `1`. We build smooth compactly supported cutoffs `bpzCutoffSeq z n`, vanishing
near `0`, `1` and `z` and equal to `1` near every fixed point of the regular region `bpzReg z`
once `n` is large, such that the truncations `g χ_n` are smooth with gradient and
difference-quotient bounds governed by the weight `1 + ‖ξ − z‖ ^ (-2)`, uniformly in `n`.

## Construction

Fix the smooth bump `ψ = bpzPsi` on `ℂ` (a `ContDiffBump` with radii `1 < 2`: `ψ = 1` on the unit
disc, `ψ = 0` off the disc of radius `2`, `0 ≤ ψ ≤ 1`). For `m = n + 1`,
`χ_n(x) = (1 − ψ(m (x − z))) (1 − ψ(m x)) (1 − ψ(m (x − 1))) ψ(x / m)`.

Each factor has values in `[0, 1]`, and its gradient is bounded by `2 ‖dψ‖_∞ / d` where `d` is
the distance to its centre, because it is non-constant only where `m d ≤ 2` (resp. `‖x‖ ≤ 2m`).
Hence `‖∇χ_n(ξ)‖ ≲ 1/‖ξ − z‖ + 1/‖ξ‖ + 1/‖ξ − 1‖`, uniformly in `n`; against `g` this is at
most a constant times `1 + ‖ξ − z‖ ^ (-2)`.

## Remarks

* Smoothness is `C^∞`, written `ContDiff ℝ (⊤ : ℕ∞)`. (With `⊤ : WithTop ℕ∞` the statement
  `ContDiff ℝ ⊤ f` means *analyticity* in the current Mathlib, which no nonzero compactly
  supported function on `ℂ` satisfies.)
* None of the estimates needs `z ≠ 0` or `z ≠ 1`; where these hypotheses appear in a statement
  they are kept, as unused `_hz0 _hz1`, for interface uniformity. -/

/-- The rational function of the Ward identity: `g(x) = x (x − 1)/(z − x)`. -/
def bpzG (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

/-- The open region away from `0`, `1`, `z`. -/
def bpzReg (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

/-! ### Elementary real inequalities -/

theorem bpz_rpow_neg_two {t : ℝ} (ht : 0 ≤ t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  simp

theorem bpz_rpow_neg_two_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t ^ (-2 : ℝ) :=
  Real.rpow_nonneg ht _

theorem bpz_rpow_neg_two_le_four_mul {t s : ℝ} (ht : 0 < t) (hs : t / 2 ≤ s) :
    s ^ (-2 : ℝ) ≤ 4 * t ^ (-2 : ℝ) := by
  rw [bpz_rpow_neg_two (lt_of_lt_of_le (by positivity) hs).le, bpz_rpow_neg_two ht.le]
  refine le_of_le_of_eq (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs 2)) ?_
  field_simp
  norm_num

/-- Comparison of `X` with the singular weight `1 + t ^ (-2)`, in polynomial form. -/
theorem bpz_le_mul_one_add_rpow {t X K : ℝ} (ht : 0 < t) (h : X * t ^ 2 ≤ K * (t ^ 2 + 1)) :
    X ≤ K * (1 + t ^ (-2 : ℝ)) := by
  rw [bpz_rpow_neg_two ht.le]
  conv_rhs => equals K * (t ^ 2 + 1) / t ^ 2 => field_simp
  rw [le_div_iff₀ (by positivity)]
  exact h

theorem bpz_norm_sub_ge (x y c : ℂ) : ‖x - c‖ - ‖y - x‖ ≤ ‖y - c‖ := by
  refine le_of_eq_of_le (b := ‖(y - c) - (y - x)‖ - ‖y - x‖) ?_ ?_
  · ring
  linarith [norm_sub_le (y - c) (y - x)]

theorem bpz_norm_le_add (z ξ : ℂ) : ‖ξ‖ ≤ ‖ξ - z‖ + ‖z‖ := by
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  ring

theorem bpz_norm_sub_one_le_add (z ξ : ℂ) : ‖ξ - 1‖ ≤ ‖ξ - z‖ + ‖z - 1‖ := by
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  ring

/-! ### Estimates for `g` -/

theorem norm_bpzG_eq (z ξ : ℂ) : ‖bpzG z ξ‖ = ‖ξ‖ * ‖ξ - 1‖ / ‖ξ - z‖ := by
  rw [bpzG, norm_div, norm_mul, norm_sub_rev z ξ]

/-- `g(x) = −(x + z − 1) + z (z − 1)/(z − x)` has complex derivative `−1 + z (z − 1)/(z − x)²`. -/
theorem hasDerivAt_bpzG {z x : ℂ} (h : x ≠ z) :
    HasDerivAt (bpzG z) (-1 + z * (z - 1) / (z - x) ^ 2) x := by
  have hd : z - x ≠ 0 := sub_ne_zero.2 h.symm
  have h1 : HasDerivAt (fun y => y * (y - 1)) (1 * (x - 1) + x * 1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
  have h2 : HasDerivAt (z - ·) (-1) x := (hasDerivAt_id x).const_sub z
  refine (h1.div h2 hd).congr_deriv ?_
  field_simp
  ring

theorem contDiffAt_bpzG {z ξ : ℂ} (h : ξ ≠ z) {n : WithTop ℕ∞} : ContDiffAt ℝ n (bpzG z) ξ := by
  exact ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 h.symm)).restrict_scalars ℝ

theorem bpz_exists_norm_fderiv_bpzG_le (z : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℂ, ξ ≠ z → ‖fderiv ℝ (bpzG z) ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  refine ⟨1 + ‖z * (z - 1)‖, by positivity, fun ξ hξ => ?_⟩
  have h : ‖fderiv ℝ (bpzG z) ξ‖ ≤ 1 + ‖z * (z - 1)‖ * ‖ξ - z‖ ^ (-2 : ℝ) := by
    rw [(hasDerivAt_bpzG hξ).complexToReal_fderiv.fderiv, norm_smul, norm_one, mul_one]
    refine le_of_le_of_eq (norm_add_le _ _) ?_
    rw [norm_neg, norm_one, norm_div, norm_pow, norm_sub_rev,
      bpz_rpow_neg_two (norm_nonneg _), div_eq_mul_inv]
  have hs : 0 ≤ ‖ξ - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  linarith [norm_nonneg (z * (z - 1)), mul_nonneg (norm_nonneg (z * (z - 1))) hs]

theorem bpz_mul_norm_le (z ξ : ℂ) :
    ‖ξ‖ * ‖ξ - 1‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (‖ξ - z‖ ^ 2 + 1) := by
  have hp := bpz_norm_le_add z ξ
  have hq := bpz_norm_sub_one_le_add z ξ
  have ha : 0 ≤ ‖z‖ := norm_nonneg _
  have hb : 0 ≤ ‖z - 1‖ := norm_nonneg _
  refine le_trans (mul_le_mul hp hq (norm_nonneg _) (by positivity)) ?_
  linarith [mul_nonneg ha (sq_nonneg (‖ξ - z‖ - 1 / 2)),
    mul_nonneg hb (sq_nonneg (‖ξ - z‖ - 1 / 2)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖ξ - z‖)]

/-- Growth of `g` relative to the distance to `z`; there are no exceptional points. -/
theorem norm_bpzG_le {z ξ : ℂ} (hξ : ξ ≠ z) :
    ‖bpzG z ξ‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) * ‖ξ - z‖ := by
  have ht := norm_pos_iff.2 (sub_ne_zero.2 hξ)
  rw [bpz_rpow_neg_two ht.le, norm_bpzG_eq, div_le_iff₀ ht]
  have e : (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + (‖ξ - z‖ ^ 2)⁻¹) * ‖ξ - z‖ * ‖ξ - z‖ =
      (1 + ‖z‖) * (1 + ‖z - 1‖) * (‖ξ - z‖ ^ 2 + 1) := by
    field_simp
  exact e ▸ bpz_mul_norm_le z ξ

theorem bpz_exists_norm_bpzG_div_le (z : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℂ, ξ ≠ z → ξ ≠ 0 → ξ ≠ 1 →
      ‖bpzG z ξ‖ / ‖ξ - z‖ + ‖bpzG z ξ‖ / ‖ξ‖ + ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤
        A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  refine ⟨(1 + ‖z‖) * (1 + ‖z - 1‖) + (1 + ‖z - 1‖) + (1 + ‖z‖), by positivity,
    fun ξ hξz hξ0 hξ1 => ?_⟩
  have h1 := norm_bpzG_le hξz
  rw [← div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hξz))] at h1
  /- `‖g ξ‖ / ‖ξ‖ = ‖ξ - 1‖ / ‖ξ - z‖` against the singular weight. -/
  have h2 : ‖bpzG z ξ‖ / ‖ξ‖ ≤ (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    have ht := norm_pos_iff.2 (sub_ne_zero.2 hξz)
    have hb : 0 ≤ ‖z - 1‖ := norm_nonneg _
    apply bpz_le_mul_one_add_rpow ht
    rw [norm_bpzG_eq]
    conv_lhs => equals ‖ξ - 1‖ * ‖ξ - z‖ => field_simp
    refine le_trans (mul_le_mul_of_nonneg_right (bpz_norm_sub_one_le_add z ξ) ht.le) ?_
    linarith [mul_nonneg hb (sq_nonneg (‖ξ - z‖ - 1 / 2))]
  /- `‖g ξ‖ / ‖ξ - 1‖ = ‖ξ‖ / ‖ξ - z‖` against the singular weight. -/
  have h3 : ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤ (1 + ‖z‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    have ht := norm_pos_iff.2 (sub_ne_zero.2 hξz)
    have hq := norm_pos_iff.2 (sub_ne_zero.2 hξ1)
    have ha : 0 ≤ ‖z‖ := norm_nonneg _
    apply bpz_le_mul_one_add_rpow ht
    rw [norm_bpzG_eq]
    conv_lhs => equals ‖ξ‖ * ‖ξ - z‖ => field_simp
    refine le_trans (mul_le_mul_of_nonneg_right (bpz_norm_le_add z ξ) ht.le) ?_
    linarith [mul_nonneg ha (sq_nonneg (‖ξ - z‖ - 1 / 2))]
  bound

/-- Growth of `g` relative to the singular weight. -/
theorem norm_bpzG_div_le {z : ℂ} (_hz0 : z ≠ 0) (_hz1 : z ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℂ, ξ ≠ z → ξ ≠ 0 → ξ ≠ 1 →
      ‖bpzG z ξ‖ / ‖ξ - z‖ + ‖bpzG z ξ‖ / ‖ξ‖ + ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤
        A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) :=
  bpz_exists_norm_bpzG_div_le z

theorem bpz_exists_norm_bpzG_le (z : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ ξ : ℂ, ξ ≠ z → ‖bpzG z ξ‖ ≤ K * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) * ‖ξ - z‖ :=
  ⟨(1 + ‖z‖) * (1 + ‖z - 1‖), by positivity, fun _ hξ => norm_bpzG_le hξ⟩

/-! ### The fixed bump function and its rescalings -/

/-- A fixed smooth bump on `ℂ`: `1` on the closed unit disc and `0` outside the disc of
radius `2`. -/
def bpzBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The underlying function `ψ` of the fixed bump `bpzBump`. -/
def bpzPsi : ℂ → ℝ := bpzBump

theorem contDiff_bpzPsi : ContDiff ℝ (⊤ : ℕ∞) bpzPsi := bpzBump.contDiff

theorem bpzPsi_eq_one {w : ℂ} (h : ‖w‖ ≤ 1) : bpzPsi w = 1 :=
  bpzBump.one_of_mem_closedBall (by simpa [bpzBump] using h)

theorem bpzPsi_eq_zero {w : ℂ} (h : 2 ≤ ‖w‖) : bpzPsi w = 0 :=
  bpzBump.zero_of_le_dist (by simpa [bpzBump] using h)

theorem hasCompactSupport_bpzPsi : HasCompactSupport bpzPsi := bpzBump.hasCompactSupport

theorem fderiv_bpzPsi_eq_zero {w : ℂ} (h : 2 < ‖w‖) : fderiv ℝ bpzPsi w = 0 := by
  have hev : bpzPsi =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds h)] with v hv using bpzPsi_eq_zero hv.le
  simp [hev.fderiv_eq]

theorem exists_norm_fderiv_bpzPsi_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖fderiv ℝ bpzPsi w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_bpzPsi.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hasCompactSupport_bpzPsi.fderiv ℝ)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The rescaled and recentred bump `x ↦ ψ (r (x − c))`. -/
def bpzBumpAt (r : ℝ) (c x : ℂ) : ℝ := bpzPsi (r • (x - c))

theorem contDiff_bpzBumpAt (r : ℝ) (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (bpzBumpAt r c) :=
  contDiff_bpzPsi.comp ((contDiff_id.sub contDiff_const).const_smul r)

theorem bpzBumpAt_nonneg (r : ℝ) (c x : ℂ) : 0 ≤ bpzBumpAt r c x := bpzBump.nonneg

theorem bpzBumpAt_le_one (r : ℝ) (c x : ℂ) : bpzBumpAt r c x ≤ 1 := bpzBump.le_one

theorem bpzBumpAt_eq_one {r : ℝ} {c x : ℂ} (hr : 0 ≤ r) (h : r * ‖x - c‖ ≤ 1) :
    bpzBumpAt r c x = 1 := by
  apply bpzPsi_eq_one
  rwa [norm_smul, Real.norm_of_nonneg hr]

theorem bpzBumpAt_eq_zero {r : ℝ} {c x : ℂ} (hr : 0 ≤ r) (h : 2 ≤ r * ‖x - c‖) :
    bpzBumpAt r c x = 0 := by
  apply bpzPsi_eq_zero
  rwa [norm_smul, Real.norm_of_nonneg hr]

/-- The gradient of a rescaled bump is controlled by the inverse distance to its centre. -/
theorem norm_fderiv_bpzBumpAt_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ w, ‖fderiv ℝ bpzPsi w‖ ≤ C)
    {r : ℝ} (hr : 0 ≤ r) {c x : ℂ} (hx : x ≠ c) :
    ‖fderiv ℝ (bpzBumpAt r c) x‖ ≤ 2 * C / ‖x - c‖ := by
  have hasFDerivAt_bpzBumpAt :
      HasFDerivAt (bpzBumpAt r c)
        ((fderiv ℝ bpzPsi (r • (x - c))).comp (r • ContinuousLinearMap.id ℝ ℂ)) x := by
    exact ((contDiff_bpzPsi.differentiable (by simp)) _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const c).const_smul r)
  rw [(hasFDerivAt_bpzBumpAt).fderiv]
  by_cases h2 : 2 < r * ‖x - c‖
  · rw [fderiv_bpzPsi_eq_zero (by rwa [norm_smul, Real.norm_of_nonneg hr])]
    simp only [ContinuousLinearMap.zero_comp, norm_zero]
    positivity
  · refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    trans C * r
    · refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
      calc ‖r • ContinuousLinearMap.id ℝ ℂ‖ = ‖r‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ :=
            norm_smul _ _
        _ ≤ r := by
            rw [Real.norm_of_nonneg hr]
            exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le
    rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hx))]
    linarith only [mul_le_mul_of_nonneg_left (not_lt.1 h2) hC0]

/-! ### The cutoff -/

/-- The cutoff at scale `m`: the product of the three inner cutoffs `1 - ψ(m (x - c))`, for
`c ∈ {z, 0, 1}`, and the outer cutoff `ψ(x / m)`. -/
def bpzCut (m : ℝ) (z x : ℂ) : ℝ :=
  (1 - bpzBumpAt m z x) * (1 - bpzBumpAt m 0 x) * (1 - bpzBumpAt m 1 x) * bpzBumpAt m⁻¹ 0 x

/-- The cutoff sequence
`χ_n(x) = (1 − ψ(m (x − z))) (1 − ψ(m x)) (1 − ψ(m (x − 1))) ψ(x / m)` with `m = n + 1`. -/
def bpzCutoffSeq (z : ℂ) (n : ℕ) : ℂ → ℝ := bpzCut ((n : ℝ) + 1) z

theorem contDiff_bpzCut (m : ℝ) (z : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (bpzCut m z) := by
  have h : ∀ r c, ContDiff ℝ (⊤ : ℕ∞) (1 - bpzBumpAt r c ·) := fun r c =>
    contDiff_const.sub (contDiff_bpzBumpAt r c)
  exact (((h m z).mul (h m 0)).mul (h m 1)).mul (contDiff_bpzBumpAt m⁻¹ 0)

theorem bpzCut_nonneg (m : ℝ) (z x : ℂ) : 0 ≤ bpzCut m z x := by
  have h : ∀ r c, 0 ≤ 1 - bpzBumpAt r c x := fun r c => sub_nonneg.2 (bpzBumpAt_le_one r c x)
  exact mul_nonneg (mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)) (bpzBumpAt_nonneg _ _ _)

theorem bpzCut_le_one (m : ℝ) (z x : ℂ) : bpzCut m z x ≤ 1 := by
  have h : ∀ r c, 0 ≤ 1 - bpzBumpAt r c x := fun r c => sub_nonneg.2 (bpzBumpAt_le_one r c x)
  have h' : ∀ r c, 1 - bpzBumpAt r c x ≤ 1 := fun r c => by linarith [bpzBumpAt_nonneg r c x]
  exact (mul_le_of_le_one_left (bpzBumpAt_nonneg _ _ _) ((mul_le_of_le_one_left (h _ _) ((mul_le_of_le_one_left (h _ _) (h' _ _)).trans (h' _ _))).trans (h' _ _))).trans (bpzBumpAt_le_one _ _ _)

theorem bpzCut_eq_zero_of_le_z {m : ℝ} (hm : 0 ≤ m) {z x : ℂ} (h : m * ‖x - z‖ ≤ 1) :
    bpzCut m z x = 0 := by
  simp [bpzCut, bpzBumpAt_eq_one hm h]

theorem bpzCut_eq_zero_of_le_zero {m : ℝ} (hm : 0 ≤ m) {z x : ℂ} (h : m * ‖x‖ ≤ 1) :
    bpzCut m z x = 0 := by
  have h' : m * ‖x - 0‖ ≤ 1 := by simpa using h
  simp [bpzCut, bpzBumpAt_eq_one hm h']

theorem bpzCut_eq_one_of_far {m : ℝ} (hm : 0 < m) {z x : ℂ} (h1 : 2 ≤ m * ‖x - z‖)
    (h2 : 2 ≤ m * ‖x‖) (h3 : 2 ≤ m * ‖x - 1‖) (h4 : ‖x‖ ≤ m) : bpzCut m z x = 1 := by
  have e2 : bpzBumpAt m 0 x = 0 := bpzBumpAt_eq_zero hm.le (by simpa using h2)
  have e4 : bpzBumpAt m⁻¹ 0 x = 1 :=
    bpzBumpAt_eq_one (inv_nonneg.2 hm.le) (by rw [sub_zero, inv_mul_le_iff₀ hm]; linarith)
  simp [bpzCut, bpzBumpAt_eq_zero hm.le h1, e2, bpzBumpAt_eq_zero hm.le h3, e4]

theorem bpzCut_support_subset {m : ℝ} (hm : 0 < m) (z : ℂ) :
    Function.support (bpzCut m z) ⊆
      {x | 1 ≤ m * ‖x - z‖ ∧ 1 ≤ m * ‖x‖ ∧ 1 ≤ m * ‖x - 1‖ ∧ ‖x‖ ≤ 2 * m} := by
  intro x hx
  have hx' := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    exact hx' (bpzCut_eq_zero_of_le_z hm.le (not_le.1 h).le)
  · by_contra h
    exact hx' (bpzCut_eq_zero_of_le_zero hm.le (not_le.1 h).le)
  · by_contra h
    exact hx' (by simp [bpzCut, bpzBumpAt_eq_one hm.le (not_le.1 h).le])
  · by_contra h
    exact hx' (by
        simp [bpzCut, bpzBumpAt_eq_zero (inv_nonneg.2 hm.le) (by
          rw [sub_zero, inv_mul_eq_div, le_div_iff₀ hm]
          linarith)])

theorem isClosed_bpzCutSet (m : ℝ) (z : ℂ) :
    IsClosed {x : ℂ | 1 ≤ m * ‖x - z‖ ∧ 1 ≤ m * ‖x‖ ∧ 1 ≤ m * ‖x - 1‖ ∧ ‖x‖ ≤ 2 * m} := by
  have h1 : IsClosed {x : ℂ | 1 ≤ m * ‖x - z‖} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {x : ℂ | 1 ≤ m * ‖x‖} := isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {x : ℂ | 1 ≤ m * ‖x - 1‖} := isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {x : ℂ | ‖x‖ ≤ 2 * m} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem tsupport_bpzCut_subset {m : ℝ} (hm : 0 < m) (z : ℂ) :
    tsupport (bpzCut m z) ⊆
      {x | 1 ≤ m * ‖x - z‖ ∧ 1 ≤ m * ‖x‖ ∧ 1 ≤ m * ‖x - 1‖ ∧ ‖x‖ ≤ 2 * m} :=
  closure_minimal (bpzCut_support_subset hm z) (isClosed_bpzCutSet m z)

theorem tsupport_bpzCut_subset_reg {m : ℝ} (hm : 0 < m) (z : ℂ) :
    tsupport (bpzCut m z) ⊆ bpzReg z := by
  intro x hx
  obtain ⟨h1, h2, h3, -⟩ := tsupport_bpzCut_subset hm z hx
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    norm_num at h2
  · rintro rfl
    norm_num at h3
  · rintro rfl
    norm_num at h1

theorem hasCompactSupport_bpzCut {m : ℝ} (hm : 0 < m) (z : ℂ) : HasCompactSupport (bpzCut m z) :=
  (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _) fun x hx => by
    simpa using (tsupport_bpzCut_subset hm z hx).2.2.2

theorem bpzCut_eventuallyEq_one {z x : ℂ} (hx : x ∈ bpzReg z) :
    ∃ R : ℝ, ∀ m : ℝ, R ≤ m → bpzCut m z =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨hx0, hx1, hxz⟩ := hx
  obtain ⟨d, hdpos, hdz, hd0, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ ‖x - z‖ ∧ d ≤ ‖x‖ ∧ d ≤ ‖x - 1‖ :=
    ⟨min ‖x - z‖ (min ‖x‖ ‖x - 1‖), lt_min (norm_pos_iff.2 (sub_ne_zero.2 hxz)) (lt_min (norm_pos_iff.2 hx0) (norm_pos_iff.2 (sub_ne_zero.2 hx1))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨max (4 / d) (2 * ‖x‖), fun m hm => ?_⟩
  have hm1 := (le_max_left _ _).trans hm
  have hm2 := (le_max_right _ _).trans hm
  have hmpos := lt_of_lt_of_le (by positivity) hm1
  have hmd : 4 ≤ m * d := by
    have := (div_le_iff₀ hdpos).1 hm1
    linarith
  filter_upwards [Metric.ball_mem_nhds x (half_pos hdpos)] with y hy
  have hyx := hy
  simp [dist_eq_norm] at hyx
  refine bpzCut_eq_one_of_far hmpos ?_ ?_ ?_ ?_
  · have := bpz_norm_sub_ge x y z
    have hle : d / 2 ≤ ‖y - z‖ := by linarith
    have := mul_le_mul_of_nonneg_left hle hmpos.le
    linarith
  · have := bpz_norm_sub_ge x y 0
    simp only [sub_zero] at this
    nlinarith
  · have := bpz_norm_sub_ge x y 1
    have hle : d / 2 ≤ ‖y - 1‖ := by linarith
    have := mul_le_mul_of_nonneg_left hle hmpos.le
    linarith
  · have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      refine le_of_eq_of_le ?_ (norm_add_le _ _)
      ring
    linarith

/-! ### Gradient of the cutoff -/

theorem bpz_norm_fderiv_mul_le {f g : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hf1 : |f x| ≤ 1) (hg1 : |g x| ≤ 1) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  refine le_trans (norm_add_le _ _) ?_
  simp [norm_smul, Real.norm_eq_abs]
  refine le_of_le_of_eq (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hf1)
    (mul_le_of_le_one_left (norm_nonneg _) hg1)) ?_
  exact add_comm _ _

theorem bpz_norm_fderiv_one_sub_bumpAt {r : ℝ} {c ξ : ℂ} :
    ‖fderiv ℝ (1 - bpzBumpAt r c ·) ξ‖ = ‖fderiv ℝ (bpzBumpAt r c) ξ‖ := by
  rw [fderiv_const_sub, norm_neg]

theorem bpz_abs_one_sub_bumpAt_le (r : ℝ) (c x : ℂ) : |1 - bpzBumpAt r c x| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.2 (bpzBumpAt_le_one r c x))]
  linarith [bpzBumpAt_nonneg r c x]

theorem bpz_abs_bumpAt_le (r : ℝ) (c x : ℂ) : |bpzBumpAt r c x| ≤ 1 := by
  rw [abs_of_nonneg (bpzBumpAt_nonneg r c x)]
  exact bpzBumpAt_le_one r c x

/-! ### The truncated function `g χ_n` -/

theorem bpz_mul_ofReal_eq_smul (a : ℂ) (r : ℝ) : a * r = r • a := by
  rw [Complex.real_smul, mul_comm]

theorem contDiff_bpzG_mul_bpzCut {m : ℝ} (hm : 0 < m) (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => bpzG z x * bpzCut m z x) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = z
  · subst hξ
    have hev : (fun x => bpzG ξ x * bpzCut m ξ x) =ᶠ[𝓝 ξ] fun _ => 0 := by
      have hmem : {x : ℂ | m * ‖x - ξ‖ < 1} ∈ 𝓝 ξ :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      filter_upwards [hmem] with x hx
      simp [bpzCut_eq_zero_of_le_z hm.le hx.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (contDiffAt_bpzG hξ).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiff_bpzCut m z).contDiffAt)

/-- The truncated function. -/
theorem contDiff_bpzG_mul_cutoff (z : ℂ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => bpzG z x * bpzCutoffSeq z n x) :=
  contDiff_bpzG_mul_bpzCut (Nat.cast_add_one_pos n) z

/-- Uniform gradient bound for the truncations, at any scale `m > 0`. -/
theorem bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le (z : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℝ, 0 < m → ∀ ξ : ℂ, ξ ≠ z →
      ‖fderiv ℝ (fun x => bpzG z x * (bpzCut m z x : ℂ)) ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_bpzPsi_le
  obtain ⟨A₁, hA₁0, hA₁⟩ := bpz_exists_norm_fderiv_bpzG_le z
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_exists_norm_bpzG_div_le z
  refine ⟨A₁ + 4 * C * A₂, by positivity, fun m hm ξ hξ => ?_⟩
  have h1 :
      ‖fderiv ℝ (fun x => bpzG z x * bpzCut m z x) ξ‖ ≤
        ‖fderiv ℝ (bpzG z) ξ‖ + ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖ := by
    rw [funext fun x => bpz_mul_ofReal_eq_smul _ _, ((((contDiff_bpzCut m z).differentiable (by simp)) ξ).hasFDerivAt.fun_smul ((contDiffAt_bpzG hξ (n := (⊤ : ℕ∞))).differentiableAt (by simp)).hasFDerivAt).fderiv]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
      abs_of_nonneg (bpzCut_nonneg m z ξ), mul_comm ‖fderiv ℝ (bpzCut m z) ξ‖]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (bpzCut_le_one m z ξ)) le_rfl
  have hg' := hA₁ ξ hξ
  by_cases h01 : ξ = 0 ∨ ξ = 1
  · rw [show bpzG z ξ = 0 by
      rcases h01 with rfl | rfl
      · simp [bpzG]
      · simp [bpzG],
      norm_zero, zero_mul, add_zero] at h1
    have : 0 ≤ 4 * C * A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by positivity
    linarith
  · push Not at h01
    obtain ⟨h0, h1'⟩ := h01
    have hdiv := hA₂ ξ hξ h0 h1'
    have hx : 0 ≤ ‖bpzG z ξ‖ / ‖ξ - z‖ := by positivity
    have hw : 0 ≤ ‖bpzG z ξ‖ / ‖ξ - 1‖ := by positivity
    have hy : 0 ≤ ‖bpzG z ξ‖ / ‖ξ‖ := by positivity
    have h2 : ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖ ≤
        2 * C * (2 * (A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)))) := by
      /- Gradient bound for the cutoff at a point away from `0`, `1`, `z`. -/
      have norm_fderiv_bpzCut_le :
          ‖fderiv ℝ (bpzCut m z) ξ‖ ≤ 2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖) := by
        have hB : ∀ r c, Differentiable ℝ (bpzBumpAt r c) := fun r c =>
          (contDiff_bpzBumpAt r c).differentiable (by simp)
        have hF : ∀ r c, DifferentiableAt ℝ (1 - bpzBumpAt r c ·) ξ := fun r c =>
          ((hB r c) ξ).const_sub 1
        have hd12 := (hF m z).mul (hF m 0)
        have v12 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ)| ≤ 1 := by
          simpa using (mul_le_of_le_one_left (abs_nonneg _) (bpz_abs_one_sub_bumpAt_le _ _ _)).trans
            (bpz_abs_one_sub_bumpAt_le _ _ _)
        have v123 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ) * (1 - bpzBumpAt m 1 ξ)| ≤ 1 := by
          simpa using (mul_le_of_le_one_left (abs_nonneg _) v12).trans (bpz_abs_one_sub_bumpAt_le _ _ _)
        refine le_of_le_of_eq (b := 2 * C / ‖ξ - z‖ + 2 * C / ‖ξ‖ + 2 * C / ‖ξ - 1‖ + 2 * C / ‖ξ‖) ?_ ?_
        · exact le_trans ((bpz_norm_fderiv_mul_le (hd12.mul (hF m 1)) ((hB m⁻¹ 0) ξ) v123 (bpz_abs_bumpAt_le _ _ _)).trans (add_le_add ((bpz_norm_fderiv_mul_le hd12 (hF m 1) v12 (bpz_abs_one_sub_bumpAt_le _ _ _)).trans (add_le_add (bpz_norm_fderiv_mul_le (hF m z) (hF m 0) (bpz_abs_one_sub_bumpAt_le _ _ _)
            (bpz_abs_one_sub_bumpAt_le _ _ _)) le_rfl)) le_rfl)) (add_le_add (add_le_add (add_le_add (by
            rw [bpz_norm_fderiv_one_sub_bumpAt]
            exact norm_fderiv_bpzBumpAt_le hC0 hC hm.le hξ) (by
            rw [bpz_norm_fderiv_one_sub_bumpAt]
            simpa using norm_fderiv_bpzBumpAt_le hC0 hC hm.le h0)) (by
            rw [bpz_norm_fderiv_one_sub_bumpAt]
            exact norm_fderiv_bpzBumpAt_le hC0 hC hm.le h1')) (by
            simpa using norm_fderiv_bpzBumpAt_le hC0 hC (inv_nonneg.2 hm.le) h0))
        ring
      calc ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖
          ≤ ‖bpzG z ξ‖ * (2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖)) :=
            mul_le_mul_of_nonneg_left (norm_fderiv_bpzCut_le) (norm_nonneg _)
        _ = 2 * C * (‖bpzG z ξ‖ / ‖ξ - z‖ + 2 * (‖bpzG z ξ‖ / ‖ξ‖) +
              ‖bpzG z ξ‖ / ‖ξ - 1‖) := by ring
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-! ### Uniform difference-quotient bound -/

/-- A gradient bound with the singular weight yields a difference-quotient bound for points that
are close compared to their distance to `z`. -/
theorem bpz_norm_sub_le_near {z : ℂ} {H : ℂ → ℂ} {A : ℝ} (hA0 : 0 ≤ A)
    (hH : Differentiable ℝ H)
    (hA : ∀ ξ : ℂ, ξ ≠ z → ‖fderiv ℝ H ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ))) {x y : ℂ}
    (hx : x ≠ z) (hxy : ‖x - y‖ ≤ ‖x - z‖ / 2) :
    ‖H x - H y‖ ≤ 4 * A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
  have ht := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hbound : ∀ w ∈ Metric.closedBall x (‖x - z‖ / 2),
      ‖fderiv ℝ H w‖ ≤ A * (1 + 4 * ‖x - z‖ ^ (-2 : ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hwz : ‖x - z‖ / 2 ≤ ‖w - z‖ := by
      have := bpz_norm_sub_ge x w z
      linarith
    refine le_trans (hA w ?_) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (bpz_rpow_neg_two_le_four_mul ht hwz)) hA0)
    rintro rfl
    simp only [sub_self, norm_zero] at hwz
    linarith
  rw [norm_sub_rev (H x)]
  refine le_trans ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hH w) hbound (Metric.mem_closedBall_self (by positivity)) (by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hxy)) ?_
  rw [norm_sub_rev y x]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith

theorem bpz_norm_bpzG_mul_bpzCut_le (m : ℝ) (z x : ℂ) :
    ‖bpzG z x * bpzCut m z x‖ ≤ ‖bpzG z x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bpzCut_nonneg m z x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bpzCut_le_one m z x)

/-- Uniform difference-quotient bound. -/
theorem norm_bpzG_mul_cutoff_sub_le {z : ℂ} (_hz0 : z ≠ 0) (_hz1 : z ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x y : ℂ), x ≠ z → y ≠ z →
      ‖bpzG z x * bpzCutoffSeq z n x - bpzG z y * bpzCutoffSeq z n y‖ ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le z
  obtain ⟨K, hK0, hK⟩ := bpz_exists_norm_bpzG_le z
  refine ⟨4 * A₂ + 4 * K, by positivity, fun n x y hx hy => ?_⟩
  have hm : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have hH := (contDiff_bpzG_mul_bpzCut hm z).differentiable (by simp)
  have hA := hA₂ _ hm
  have sx : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have sy : 0 ≤ ‖y - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
  show ‖bpzG z x * bpzCut (n + 1) z x - bpzG z y * bpzCut (n + 1) z y‖ ≤
    (4 * A₂ + 4 * K) * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖
  by_cases h1 : ‖x - y‖ ≤ ‖x - z‖ / 2
  · refine (bpz_norm_sub_le_near hA₂0 hH hA hx h1).trans ?_
    bound
  by_cases h2 : ‖y - x‖ ≤ ‖y - z‖ / 2
  · have h := bpz_norm_sub_le_near hA₂0 hH hA hy h2
    rw [norm_sub_rev, norm_sub_rev y x] at h
    refine h.trans ?_
    bound
  · have h1' : ‖x - z‖ < 2 * ‖x - y‖ := by linarith
    have h2' : ‖y - z‖ < 2 * ‖x - y‖ := by
      have := not_le.1 h2
      rw [norm_sub_rev y x] at this
      linarith
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add (bpz_norm_bpzG_mul_bpzCut_le _ _ _) (bpz_norm_bpzG_mul_bpzCut_le _ _ _)) ?_
    refine le_trans (add_le_add (hK x hx) (hK y hy)) ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1'.le (by positivity)) (mul_le_mul_of_nonneg_left h2'.le (by positivity))) ?_
    linarith [mul_nonneg hK0 (mul_nonneg hd sx), mul_nonneg hK0 (mul_nonneg hd sy),
      mul_nonneg hA₂0 (mul_nonneg hd (add_nonneg (add_nonneg zero_le_one sx) sy)),
      mul_nonneg hK0 hd]

/-! # The explicit profile `A₀ (φ(u) + ρ u^κ ψ(u))` near `0⁺`

For `φ, ψ` of class `C²` on `(-1, 1)` and `1 < κ < 2`, the profile has explicit first and second
derivatives on `(0, 1)`; the profile and its first derivative have limits at `0⁺`, the second
derivative is integrable near `0`, and the Taylor remainder `φ(t) - φ(0) - φ'(0) t` is
`o(t^κ)`. -/

/-- First and second derivatives of a `C²` function on `(-1, 1)` at interior points. -/
theorem bpzEP_hasDerivAt {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1)) {u : ℝ}
    (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt φ (deriv φ u) u ∧ HasDerivAt (deriv φ) (deriv (deriv φ) u) u := by
  have hmem : Ioo (-1) 1 ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
  have h1 : DifferentiableAt ℝ φ u :=
    (hφ.differentiableOn (by norm_num)).differentiableAt hmem
  have hd : ContDiffOn ℝ 1 (deriv φ) (Ioo (-1) 1) :=
    hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ⟨h1.hasDerivAt, ((hd.differentiableOn (by norm_num)).differentiableAt hmem).hasDerivAt⟩

/-- Continuity of `φ`, `φ'` and `φ''` on `(-1, 1)`. -/
theorem bpzEP_continuousOn {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1)) :
    ContinuousOn φ (Ioo (-1) 1) ∧ ContinuousOn (deriv φ) (Ioo (-1) 1) ∧
      ContinuousOn (deriv (deriv φ)) (Ioo (-1) 1) := by
  have hd : ContDiffOn ℝ 1 (deriv φ) (Ioo (-1) 1) :=
    hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd : ContDiffOn ℝ 0 (deriv (deriv φ)) (Ioo (-1) 1) :=
    hd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ⟨hφ.continuousOn, hd.continuousOn, hdd.continuousOn⟩

/-- The first derivative of the profile. -/
theorem bpzEP_hasDerivAt_profile {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) (A₀ ρ κ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)))
      (A₀ * (deriv φ u + ρ * (κ * u ^ (κ - 1) * ψ u + u ^ κ * deriv ψ u))) u := by
  have hu : u ∈ Ioo (-1) 1 := ⟨by linarith, hu1⟩
  exact ((bpzEP_hasDerivAt hφ hu).1.add (((Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).mul (bpzEP_hasDerivAt hψ hu).1).const_mul ρ)).const_mul A₀

/-- The second derivative of the profile. -/
theorem bpzEP_hasDerivAt_profile' {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) (A₀ ρ κ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
      (A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u))) u := by
  have hu : u ∈ Ioo (-1) 1 := ⟨by linarith, hu1⟩
  obtain ⟨hψ1, hψ2⟩ := bpzEP_hasDerivAt hψ hu
  refine (((bpzEP_hasDerivAt hφ hu).2.add (((((Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul κ).mul hψ1).add ((Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).mul hψ2)).const_mul ρ)).const_mul A₀).congr_deriv ?_
  ring

/-- The profile tends to `A₀ φ(0)` at `0⁺` (for `κ > 0`). -/
theorem bpzEP_tendsto_profile {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) (A₀ ρ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v))) (𝓝[>] 0) (𝓝 (A₀ * φ 0)) := by
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  simpa using (((((bpzEP_continuousOn hφ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds).add ((((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hκ).mul (((bpzEP_continuousOn hψ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds)).const_mul ρ)).const_mul A₀)

/-- The first derivative of the profile tends to `A₀ φ'(0)` at `0⁺` (for `κ > 1`). -/
theorem bpzEP_tendsto_profile' {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) (A₀ ρ : ℝ) {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
      (𝓝[>] 0) (𝓝 (A₀ * deriv φ 0)) := by
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hφc : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (deriv φ 0)) :=
    ((bpzEP_continuousOn hφ).2.1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
  have hψc : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    ((bpzEP_continuousOn hψ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
  have hψ'c : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 (deriv ψ 0)) :=
    ((bpzEP_continuousOn hψ).2.1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  have hpow1 : Tendsto (fun v : ℝ => v ^ (κ - 1)) (𝓝[>] 0) (𝓝 0) :=
    hid.rpow_const_nhds_zero (by linarith)
  have h := (hφc.add ((((hpow1.const_mul κ).mul hψc).add ((hid.rpow_const_nhds_zero (by linarith)).mul hψ'c)).const_mul ρ)).const_mul
    A₀
  simpa using h

/-- The second derivative of the profile is integrable on `(0, t]` (for `κ > 1`, `t < 1`). -/
theorem bpzEP_integrableOn_profile'' {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) (A₀ ρ : ℝ) {κ : ℝ} (hκ : 1 < κ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    IntegrableOn (fun u => A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u))) (Ioc 0 t) := by
  have hK : Icc 0 t ⊆ Ioo (-1) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hψc, hψ'c, hψ''c⟩ := bpzEP_continuousOn hψ
  have hφ''c := (bpzEP_continuousOn hφ).2.2
  have hcomp : IsCompact (Icc 0 t) := isCompact_Icc
  have hsub : Ioc 0 t ⊆ Icc 0 t := Ioc_subset_Icc_self
  -- bounded continuous pieces
  have hpowc1 : ContinuousOn (· ^ (κ - 1)) (Icc 0 t) := fun x _ =>
    (Real.continuousAt_rpow_const x _ (Or.inr (by linarith))).continuousWithinAt
  have hpowc : ContinuousOn (· ^ κ) (Icc 0 t) := fun x _ =>
    (Real.continuousAt_rpow_const x κ (Or.inr (by linarith))).continuousWithinAt
  -- the singular piece
  have hc4 : IntegrableOn (fun u => κ * (κ - 1) * u ^ (κ - 2) * ψ u) (Ioc 0 t) := by
    have e : (fun u => κ * (κ - 1) * u ^ (κ - 2) * ψ u) =
        fun u => κ * (κ - 1) * (u ^ (κ - 2) * ψ u) := by
      funext u; ring
    refine e ▸ (IntegrableOn.mul_continuousOn_of_subset ?_ (hψc.mono hK) measurableSet_Ioc hcomp hsub).const_mul _
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff ht0).mpr (by linarith)
  have hsum := (((hφ''c.mono hK).integrableOn_compact hcomp).mono_set hsub).add (((hc4.add (((((hpowc1.const_smul κ).mul (hψ'c.mono hK)).const_smul (2 : ℝ)).integrableOn_compact
    hcomp).mono_set hsub)).add (((hpowc.mul (hψ''c.mono hK)).integrableOn_compact hcomp).mono_set hsub)).const_mul ρ)
  exact hsum.const_mul A₀

/-- The Taylor remainder `φ(t) - φ(0) - φ'(0) t` is `o(t^κ)` at `0⁺` for `κ < 2`. -/
theorem bpzEP_tendsto_taylor {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1)) {κ : ℝ}
    (hκ : κ < 2) :
    Tendsto (fun t => (φ t - φ 0 - deriv φ 0 * t) / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
  have hK : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨-, hφ'c, hφ''c⟩ := bpzEP_continuousOn hφ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ''c.mono hK)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩)
  -- `|φ'(s) - φ'(0)| ≤ C s` on `[0, 1/2]`
  have h1 : ∀ s ∈ Icc 0 (1 / 2), ‖deriv φ s - deriv φ 0‖ ≤ C * (s - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv φ)
      (f' := deriv (deriv φ)) (fun x hx => ?_) (fun x hx => hC x (Ico_subset_Icc_self hx))
    exact ((bpzEP_hasDerivAt hφ (hK hx)).2).hasDerivWithinAt
  -- `|φ(t) - φ(0) - φ'(0) t| ≤ C t²` on `[0, 1/2]`
  have h2 : ∀ t ∈ Icc 0 (1 / 2), ‖φ t - φ 0 - deriv φ 0 * t‖ ≤ C * t * t := by
    intro t ht
    have hseg : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun s => φ s - φ 0 - deriv φ 0 * s)
        (deriv φ x - deriv φ 0) (Icc 0 t) x := by
      intro x hx
      have hx' : x ∈ Icc 0 (1 / 2) := ⟨hx.1, hx.2.trans ht.2⟩
      convert (((bpzEP_hasDerivAt hφ (hK hx')).1.sub_const (φ 0)).sub
        ((hasDerivAt_id' x).const_mul (deriv φ 0))).hasDerivWithinAt using 1
      ring
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' hseg (by
      intro x hx
      have hx' : x ∈ Icc 0 (1 / 2) := ⟨hx.1, hx.2.le.trans ht.2⟩
      refine le_trans (h1 x hx') ?_
      gcongr; linarith [hx.2]) t ⟨ht.1, le_rfl⟩
  -- squeeze
  have hlim : Tendsto (C * · ^ (2 - κ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left
      nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / 2 by norm_num)] with t ht
  have htk := Real.rpow_pos_of_pos ht.1 κ
  rw [norm_div, Real.norm_of_nonneg htk.le, div_le_iff₀ htk]
  refine le_of_le_of_eq (h2 t ⟨ht.1.le, ht.2.le⟩) ?_
  have e : t ^ (2 - κ) * t ^ κ = t * t := by
    rw [← Real.rpow_add ht.1, sub_add_cancel, Real.rpow_two, sq]
  grind

/-! # Gauss-parameter algebra for the BPZ equation

For `χ = γ/2` or `χ = 2/γ`, the scalar Ward relation among `J`, `E₁`, `D₁`, `D₂` (hypothesis
`hward` of `bpz_gauss_of_ward`) implies the Gauss hypergeometric relation
`W2 + (C - z (A + B + 1)) / (z (1 - z)) W1 - A B / (z (1 - z)) T = 0`, where `A`, `B`, `C` are
the physical Gauss parameters. The argument is pure algebra. After clearing the denominator
`z (1 - z)`, the defect is an explicit combination of the Ward relation and four scalar
identities in `γ`, `χ`, `α₁`, `α₂`, `α₃`: the relation `χ Q = χ² + 1`, which gives `C` and
`A + B + 1` in closed form, the vanishing of `(χ² - γ χ / 2) (1 - γ χ / 2)`, and the
`J`-coefficient identity. -/

/-- Clearing the common denominator in a three-term combination. -/
theorem bpz_gauss_div_combo {d W2 X W1 Y T : ℂ} (hd : d ≠ 0)
    (h : d * W2 + X * W1 - Y * T = 0) : W2 + X / d * W1 - Y / d * T = 0 := by
  grind

/-- The quadratic relation `χ Q = χ² + 1` for both degenerate values of `χ`. -/
theorem bpz_gauss_chi_relation {γ χ : ℝ} (hγ : γ ≠ 0) (hχ : χ = γ / 2 ∨ χ = 2 / γ) :
    χ * Q γ = χ ^ 2 + 1 := by
  rcases hχ with rfl | rfl
  · unfold Q
    field_simp
    ring
  · unfold Q
    field_simp

/-- The `z`-independent Gauss parameter `C` in terms of `χ`. -/
theorem bpz_gauss_C_eq {γ χ α₁ : ℝ} (hQ : χ * Q γ = χ ^ 2 + 1) :
    gaussParameterC γ χ α₁ = χ * (α₁ - χ) := by
  unfold gaussParameterC
  linear_combination (-1) * hQ

/-- The combination `A + B + 1` of Gauss parameters in terms of `χ`. -/
theorem bpz_gauss_sum_eq {γ χ α₁ α₂ α₃ : ℝ} (hQ : χ * Q γ = χ ^ 2 + 1) :
    gaussParameterA γ χ α₁ α₂ α₃ + gaussParameterB γ χ α₁ α₂ α₃ + 1 =
      χ * (α₁ + α₂ - 2 * χ) := by
  unfold gaussParameterA gaussParameterB
  linear_combination (-1) * hQ

/-- The factor identity that kills the `D₁` residual: either `χ = γ / 2` or `γ χ / 2 = 1`. -/
theorem bpz_gauss_factor {γ χ : ℝ} (hγ : γ ≠ 0) (hχ : χ = γ / 2 ∨ χ = 2 / γ) :
    (χ ^ 2 - γ * χ / 2) * (1 - γ * χ / 2) = 0 := by
  grind

/-- The Gauss hypergeometric relation from the Ward identity. Multiplying the target by
`z (1 - z)`, the defect equals `-s K χ²` times the Ward relation, plus multiples of the scalar
identities `bpz_gauss_factor`, `bpz_gauss_C_eq`, `bpz_gauss_sum_eq` and `bpz_gauss_J_coeff`. -/
theorem bpz_gauss_of_ward {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (K J T : ℝ) (E₁ D₁ D₂ W1 W2 : ℂ)
    (hT : T = K * J)
    (hW1 : W1 = -((fourPointSExp γ (-χ) α₁ α₂ α₃ * K * (γ * χ / 2) : ℝ) : ℂ) * E₁)
    (hW2 : W2 = ((fourPointSExp γ (-χ) α₁ α₂ α₃ * (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) * K *
        (γ * χ / 2) ^ 2 : ℝ) : ℂ) * D₂ -
      ((fourPointSExp γ (-χ) α₁ α₂ α₃ * K * (γ * χ / 2) * (γ * χ / 2 - 1) : ℝ) : ℂ) * D₁)
    (hward : ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) * (J : ℂ) +
        (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) -
          ((γ * α₂ / 2 : ℝ) : ℂ) * z) * E₁ +
        ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) * D₁ =
      ((fourPointSExp γ (-χ) α₁ α₂ α₃ + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) *
        ((J : ℂ) - z * (z - 1) * D₂)) :
    W2 + (((gaussParameterC γ χ α₁ : ℝ) : ℂ) - z * (((gaussParameterA γ χ α₁ α₂ α₃ : ℝ) : ℂ) +
        ((gaussParameterB γ χ α₁ α₂ α₃ : ℝ) : ℂ) + 1)) / (z * (1 - z)) * W1 -
      ((gaussParameterA γ χ α₁ α₂ α₃ : ℝ) : ℂ) * ((gaussParameterB γ χ α₁ α₂ α₃ : ℝ) : ℂ) /
        (z * (1 - z)) * (T : ℂ) = 0 := by
  /- The `J`-coefficient identity `-s χ² ((s + 1) γ² / 4 - c₀) - A B = 0`, where
`s = fourPointSExp γ (-χ) α₁ α₂ α₃` and `c₀ = -1 - γ χ / 2 + γ (α₁ + α₂) / 2`. -/
  have bpz_gauss_J_coeff :
      -(fourPointSExp γ (-χ) α₁ α₂ α₃ * χ ^ 2) *
        ((fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) * (γ ^ 2 / 4) -
          (-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2)) -
        gaussParameterA γ χ α₁ α₂ α₃ * gaussParameterB γ χ α₁ α₂ α₃ = 0 := by
    rcases hχ with rfl | rfl <;>
    · unfold fourPointSExp gaussParameterA gaussParameterB Q
      field_simp
      ring
  have hγ0 := hγ.ne'
  have hQ := bpz_gauss_chi_relation hγ0 hχ
  have hC := congrArg (fun x : ℝ => (x : ℂ)) (bpz_gauss_C_eq (α₁ := α₁) hQ)
  have hAB := congrArg (fun x : ℝ => (x : ℂ)) (bpz_gauss_sum_eq (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) hQ)
  have hF := congrArg (fun x : ℝ => (x : ℂ)) (bpz_gauss_factor hγ0 hχ)
  have hJ := congrArg (fun x : ℝ => (x : ℂ)) (bpz_gauss_J_coeff)
  push_cast at hC hAB hF hJ
  refine bpz_gauss_div_combo (mul_ne_zero hz0 (sub_ne_zero.mpr (Ne.symm hz1))) ?_
  subst hT hW1 hW2
  push_cast at hward ⊢
  linear_combination (-(↑(fourPointSExp γ (-χ) α₁ α₂ α₃) * (K : ℂ) * (χ : ℂ) ^ 2)) * hward +
    (↑(fourPointSExp γ (-χ) α₁ α₂ α₃) * (K : ℂ) * (z * (z - 1)) * D₁) * hF +
    (↑(fourPointSExp γ (-χ) α₁ α₂ α₃) * (K : ℂ) * E₁ * (-((γ : ℂ) * χ / 2))) * hC +
    (↑(fourPointSExp γ (-χ) α₁ α₂ α₃) * (K : ℂ) * E₁ * ((γ : ℂ) * χ / 2) * z) * hAB +
    ((K : ℂ) * J) * hJ

end DOZZ.Proofs
