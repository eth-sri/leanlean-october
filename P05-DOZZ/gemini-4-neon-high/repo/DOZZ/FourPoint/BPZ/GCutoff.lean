/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Smooth cutoffs for the Ward rational function `g(x) = x (x − 1)/(z − x)` -/

@[expose] public section

open Filter Topology

namespace DOZZ.Proofs

/-- The rational function of the Ward identity: `g(x) = x (x − 1)/(z − x)`. -/
noncomputable def bpzG (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

/-- The open region away from `0`, `1`, `z`. -/
def bpzReg (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

theorem bpz_rpow_neg_two {t : ℝ} (ht : 0 ≤ t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  rw [Real.rpow_neg ht, Real.rpow_two]

theorem bpz_rpow_neg_two_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t ^ (-2 : ℝ) :=
  Real.rpow_nonneg ht _

private lemma bpz_norm_sub_ge (x y c : ℂ) : ‖x - c‖ - ‖y - x‖ ≤ ‖y - c‖ := by
  have := norm_sub_le (y - c) (y - x)
  rw [show (y - c) - (y - x) = x - c by ring] at this; linarith

private lemma bpz_le_mul_one_add_rpow {t X K : ℝ} (ht : 0 < t)
    (h : X * t ^ 2 ≤ K * (t ^ 2 + 1)) : X ≤ K * (1 + t ^ (-2 : ℝ)) := by
  rw [bpz_rpow_neg_two ht.le, show K * (1 + (t ^ 2)⁻¹) = K * (t ^ 2 + 1) / t ^ 2 by field_simp,
    le_div_iff₀ (sq_pos_of_pos ht)]
  exact h

private lemma norm_bpzG_le {z ξ : ℂ} (hξ : ξ ≠ z) :
    ‖bpzG z ξ‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) * ‖ξ - z‖ := by
  have ht : 0 < ‖ξ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hξ)
  have hp : ‖ξ‖ ≤ ‖ξ - z‖ + ‖z‖ := by simpa using norm_add_le (ξ - z) z
  have hq : ‖ξ - 1‖ ≤ ‖ξ - z‖ + ‖z - 1‖ := by simpa using norm_add_le (ξ - z) (z - 1)
  rw [bpz_rpow_neg_two ht.le, bpzG, norm_div, norm_mul, norm_sub_rev z ξ, div_le_iff₀ ht,
    show (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + (‖ξ - z‖ ^ 2)⁻¹) * ‖ξ - z‖ * ‖ξ - z‖ =
      (1 + ‖z‖) * (1 + ‖z - 1‖) * (‖ξ - z‖ ^ 2 + 1) by field_simp]
  refine (mul_le_mul hp hq (norm_nonneg _) (by positivity)).trans ?_
  have ha := norm_nonneg z; have hb := norm_nonneg (z - 1)
  linarith [mul_nonneg ha (sq_nonneg (‖ξ - z‖ - 1 / 2)),
    mul_nonneg hb (sq_nonneg (‖ξ - z‖ - 1 / 2)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖ξ - z‖)]

/-- Growth of `g` relative to the singular weight. -/
theorem norm_bpzG_div_le {z : ℂ} (_hz0 : z ≠ 0) (_hz1 : z ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : ℂ, ξ ≠ z → ξ ≠ 0 → ξ ≠ 1 →
      ‖bpzG z ξ‖ / ‖ξ - z‖ + ‖bpzG z ξ‖ / ‖ξ‖ + ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤
        A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  refine ⟨(1 + ‖z‖) * (1 + ‖z - 1‖) + (1 + ‖z - 1‖) + (1 + ‖z‖), by positivity,
    fun ξ hξz hξ0 hξ1 => ?_⟩
  have ht : 0 < ‖ξ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hξz)
  have h1 : ‖bpzG z ξ‖ / ‖ξ - z‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) :=
    (div_le_iff₀ ht).mpr (norm_bpzG_le hξz)
  have hdiv : ∀ (c d : ℂ), ξ ≠ c → ‖bpzG z ξ‖ = ‖ξ - c‖ * ‖ξ - d‖ / ‖ξ - z‖ →
      ‖bpzG z ξ‖ / ‖ξ - c‖ ≤ (1 + ‖z - d‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := fun c d hξc heq => by
    have hc : 0 < ‖ξ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hξc)
    apply bpz_le_mul_one_add_rpow ht
    rw [heq, show ‖ξ - c‖ * ‖ξ - d‖ / ‖ξ - z‖ / ‖ξ - c‖ * ‖ξ - z‖ ^ 2 = ‖ξ - d‖ * ‖ξ - z‖ by field_simp]
    have hnd : ‖ξ - d‖ ≤ ‖ξ - z‖ + ‖z - d‖ := by simpa using norm_add_le (ξ - z) (z - d)
    have hzd := norm_nonneg (z - d)
    exact (mul_le_mul_of_nonneg_right hnd ht.le).trans <| by
      linarith [mul_nonneg hzd (sq_nonneg (‖ξ - z‖ - 1 / 2))]
  have hg : ‖bpzG z ξ‖ = ‖ξ‖ * ‖ξ - 1‖ / ‖ξ - z‖ := by rw [bpzG, norm_div, norm_mul, norm_sub_rev z ξ]
  have h2 : ‖bpzG z ξ‖ / ‖ξ‖ ≤ (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    simpa using hdiv 0 1 hξ0 (by simpa using hg)
  have h3 : ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤ (1 + ‖z‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    simpa using hdiv 1 0 hξ1 (by simpa [mul_comm] using hg)
  linarith

private lemma contDiffAt_bpzG {z ξ : ℂ} (h : ξ ≠ z) {n : WithTop ℕ∞} : ContDiffAt ℝ n (bpzG z) ξ :=
  ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div
    (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 h.symm)).restrict_scalars ℝ

/-- Fixed bump and rescaled cutoff sequence. -/
noncomputable def bpzBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def bpzBumpAt (r : ℝ) (c x : ℂ) : ℝ := bpzBump (r • (x - c))

/-- The cutoff sequence
`χ_n(x) = (1 − ψ(m (x − z))) (1 − ψ(m x)) (1 − ψ(m (x − 1))) ψ(x / m)` with `m = n + 1`. -/
noncomputable def bpzCutoffSeq (z : ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  let m : ℝ := (n : ℝ) + 1
  (1 - bpzBumpAt m z x) * (1 - bpzBumpAt m 0 x) * (1 - bpzBumpAt m 1 x) * bpzBumpAt m⁻¹ 0 x

private lemma contDiff_bpzBumpAt (r : ℝ) (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (bpzBumpAt r c) :=
  bpzBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r)

private lemma bpzBumpAt_eq_one {r : ℝ} {c x : ℂ} (hr : 0 ≤ r) (h : r * ‖x - c‖ ≤ 1) :
    bpzBumpAt r c x = 1 :=
  bpzBump.one_of_mem_closedBall (by simpa [bpzBump, norm_smul, Real.norm_of_nonneg hr] using h)

private lemma bpzBumpAt_eq_zero {r : ℝ} {c x : ℂ} (hr : 0 ≤ r) (h : 2 ≤ r * ‖x - c‖) :
    bpzBumpAt r c x = 0 :=
  bpzBump.zero_of_le_dist (by simpa [bpzBump, norm_smul, Real.norm_of_nonneg hr] using h)

private lemma bpzCutoffSeq_eq_zero_of_le_z {z x : ℂ} {n : ℕ}
    (h : ((n : ℝ) + 1) * ‖x - z‖ ≤ 1) : bpzCutoffSeq z n x = 0 := by
  simp [bpzCutoffSeq, bpzBumpAt_eq_one (Nat.cast_add_one_pos n).le h]

/-- The cutoffs are nonnegative. -/
theorem bpzCutoffSeq_nonneg (z : ℂ) (n : ℕ) (x : ℂ) : 0 ≤ bpzCutoffSeq z n x :=
  mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 bpzBump.le_one) (sub_nonneg.2 bpzBump.le_one))
    (sub_nonneg.2 bpzBump.le_one)) bpzBump.nonneg

/-- The cutoffs are at most `1`. -/
theorem bpzCutoffSeq_le_one (z : ℂ) (n : ℕ) (x : ℂ) : bpzCutoffSeq z n x ≤ 1 := by
  have h1 : ∀ w, 0 ≤ 1 - bpzBump w := fun _ => sub_nonneg.2 bpzBump.le_one
  have h2 : ∀ w, 1 - bpzBump w ≤ 1 := fun w => by linarith [bpzBump.nonneg (x := w)]
  unfold bpzCutoffSeq bpzBumpAt
  refine (mul_le_of_le_one_left bpzBump.nonneg ?_).trans bpzBump.le_one
  exact (mul_le_of_le_one_left (h1 _) ((mul_le_of_le_one_left (h1 _) (h2 _)).trans (h2 _))).trans (h2 _)

private lemma tsupport_bpzCutoffSeq_subset_box (z : ℂ) (n : ℕ) :
    tsupport (bpzCutoffSeq z n) ⊆
      {x | 1 ≤ ((n : ℝ) + 1) * ‖x - z‖ ∧ 1 ≤ ((n : ℝ) + 1) * ‖x‖ ∧
        1 ≤ ((n : ℝ) + 1) * ‖x - 1‖ ∧ ‖x‖ ≤ 2 * ((n : ℝ) + 1)} := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  refine closure_minimal (fun x hx => ?_) ?_
  · have hx' : bpzCutoffSeq z n x ≠ 0 := hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h; exact hx' (bpzCutoffSeq_eq_zero_of_le_z (not_le.1 h).le)
    · by_contra h
      have h' : ((n : ℝ) + 1) * ‖x - 0‖ ≤ 1 := by simpa using (not_le.1 h).le
      exact hx' (by simp [bpzCutoffSeq, bpzBumpAt_eq_one hm.le h'])
    · by_contra h; exact hx' (by simp [bpzCutoffSeq, bpzBumpAt_eq_one hm.le (not_le.1 h).le])
    · by_contra h
      have h' : 2 ≤ ((n : ℝ) + 1)⁻¹ * ‖x - 0‖ := by
        rw [sub_zero, inv_mul_eq_div, le_div_iff₀ hm]; linarith [not_le.1 h]
      exact hx' (by simp [bpzCutoffSeq, bpzBumpAt_eq_zero (inv_nonneg.2 hm.le) h'])
  · have h1 : IsClosed {x : ℂ | 1 ≤ ((n : ℝ) + 1) * ‖x - z‖} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {x : ℂ | 1 ≤ ((n : ℝ) + 1) * ‖x‖} := isClosed_le continuous_const (by fun_prop)
    have h3 : IsClosed {x : ℂ | 1 ≤ ((n : ℝ) + 1) * ‖x - 1‖} := isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {x : ℂ | ‖x‖ ≤ 2 * ((n : ℝ) + 1)} := isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))

/-- The cutoffs have compact support. -/
theorem hasCompactSupport_bpzCutoffSeq (z : ℂ) (n : ℕ) : HasCompactSupport (bpzCutoffSeq z n) :=
  (isCompact_closedBall (0 : ℂ) (2 * ((n : ℝ) + 1))).of_isClosed_subset (isClosed_tsupport _)
    fun _ hx => by simpa using (tsupport_bpzCutoffSeq_subset_box z n hx).2.2.2

/-- The cutoffs are supported in the region away from `0`, `1`, `z`. -/
theorem tsupport_bpzCutoffSeq_subset (z : ℂ) (n : ℕ) :
    tsupport (bpzCutoffSeq z n) ⊆ bpzReg z := fun _ hx => by
  obtain ⟨h1, h2, h3, -⟩ := tsupport_bpzCutoffSeq_subset_box z n hx
  exact ⟨by rintro rfl; norm_num at h2, by rintro rfl; norm_num at h3, by rintro rfl; norm_num at h1⟩

/-- The cutoffs equal `1` near any fixed point of the regular region, for `n` large. -/
theorem bpzCutoffSeq_eventually_eq_one {z x : ℂ} (hx : x ∈ bpzReg z) :
    ∀ᶠ n in atTop, bpzCutoffSeq z n =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨hx0, hx1, hxz⟩ := hx
  set d := min ‖x - z‖ (min ‖x‖ ‖x - 1‖)
  have hd : 0 < d := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hxz))
    (lt_min (norm_pos_iff.2 hx0) (norm_pos_iff.2 (sub_ne_zero.2 hx1)))
  have hdz : d ≤ ‖x - z‖ := min_le_left _ _
  have hd0 : d ≤ ‖x‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ ‖x - 1‖ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 / d) (2 * ‖x‖))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hm : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hNm : max (4 / d) (2 * ‖x‖) ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmd : 4 ≤ ((n : ℝ) + 1) * d := by linarith [(div_le_iff₀ hd).1 ((le_max_left _ _).trans hNm)]
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with y hy
  have hyx : ‖y - x‖ < d / 2 := by simpa [dist_eq_norm] using hy
  have hfar : ∀ c, d ≤ ‖x - c‖ → 2 ≤ ((n : ℝ) + 1) * ‖y - c‖ := fun c hc => by
    have := mul_le_mul_of_nonneg_left (show d / 2 ≤ ‖y - c‖ by linarith [bpz_norm_sub_ge x y c]) hm.le
    linarith
  have hy_le : ‖y‖ ≤ (n : ℝ) + 1 := by
    have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    linarith [(le_max_right _ _).trans hNm]
  have e4 : bpzBumpAt ((n : ℝ) + 1)⁻¹ 0 y = 1 :=
    bpzBumpAt_eq_one (inv_nonneg.2 hm.le) (by rw [sub_zero, inv_mul_le_iff₀ hm]; linarith)
  simp [bpzCutoffSeq, bpzBumpAt_eq_zero hm.le (hfar z hdz),
    bpzBumpAt_eq_zero hm.le (hfar 0 (by simpa using hd0)),
    bpzBumpAt_eq_zero hm.le (hfar 1 hd1), e4]

/-- The truncated function. -/
theorem contDiff_bpzG_mul_cutoff (z : ℂ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => bpzG z x * (bpzCutoffSeq z n x : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = z
  · subst hξ
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hmem : {x : ℂ | ((n : ℝ) + 1) * ‖x - ξ‖ < 1} ∈ 𝓝 ξ :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [hmem] with x hx
    simp [bpzCutoffSeq_eq_zero_of_le_z hx.le]
  · have hcut : ContDiff ℝ (⊤ : ℕ∞) (bpzCutoffSeq z n) := by
      have h : ∀ r c, ContDiff ℝ (⊤ : ℕ∞) fun x => 1 - bpzBumpAt r c x :=
        fun r c => contDiff_const.sub (contDiff_bpzBumpAt r c)
      exact (((h _ z).mul (h _ 0)).mul (h _ 1)).mul (contDiff_bpzBumpAt _ 0)
    exact (contDiffAt_bpzG hξ).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hcut.contDiffAt)

/-- Uniform gradient bound, singular only at `z`. -/
theorem norm_fderiv_bpzG_mul_cutoff_le {z : ℂ} (_hz0 : z ≠ 0) (_hz1 : z ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (ξ : ℂ), ξ ≠ z →
      ‖fderiv ℝ (fun x => bpzG z x * (bpzCutoffSeq z n x : ℂ)) ξ‖ ≤
        A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨C, hC⟩ := ((bpzBump.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (bpzBump.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_bpzG_div_le _hz0 _hz1
  set A₁ : ℝ := 1 + ‖z * (z - 1)‖
  have hA₁ : ∀ ξ : ℂ, ξ ≠ z → ‖fderiv ℝ (bpzG z) ξ‖ ≤ A₁ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := fun ξ hξ => by
    have hd0 : z - ξ ≠ 0 := sub_ne_zero.2 hξ.symm
    have hd : HasDerivAt (bpzG z) (-1 + z * (z - 1) / (z - ξ) ^ 2) ξ := by
      show HasDerivAt (fun y : ℂ => y * (y - 1) / (z - y)) _ ξ
      have h1 : HasDerivAt (fun y : ℂ => y * (y - 1)) (1 * (ξ - 1) + ξ * 1) ξ :=
        (hasDerivAt_id ξ).mul ((hasDerivAt_id ξ).sub_const 1)
      refine (h1.div ((hasDerivAt_id ξ).const_sub z) hd0).congr_deriv ?_
      simp only [id_eq]; field_simp; ring
    rw [hd.complexToReal_fderiv.fderiv, norm_smul, norm_one, mul_one]
    have h1 := norm_add_le (-1 : ℂ) (z * (z - 1) / (z - ξ) ^ 2)
    rw [norm_neg, norm_one, norm_div, norm_pow, norm_sub_rev z ξ] at h1
    rw [bpz_rpow_neg_two (norm_nonneg _), ← one_div]
    have h1' : ‖-1 + z * (z - 1) / (z - ξ) ^ 2‖ ≤ 1 + ‖z * (z - 1)‖ * (1 / ‖ξ - z‖ ^ 2) := by
      convert h1 using 2; ring
    nlinarith [norm_nonneg (z * (z - 1)), one_div_nonneg.mpr (sq_nonneg ‖ξ - z‖)]
  have hfbump : ∀ {r : ℝ}, 0 ≤ r → ∀ {c ξ : ℂ}, ξ ≠ c →
      ‖fderiv ℝ (bpzBumpAt r c) ξ‖ ≤ 2 * C / ‖ξ - c‖ := fun {r} hr {c ξ} hx => by
    have ht : 0 < ‖ξ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hfd : HasFDerivAt (bpzBumpAt r c)
        ((fderiv ℝ bpzBump (r • (ξ - c))).comp (r • ContinuousLinearMap.id ℝ ℂ)) ξ :=
      (((bpzBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) _).hasFDerivAt.comp ξ
        (((hasFDerivAt_id ξ).sub_const c).const_smul r)
    rw [hfd.fderiv]
    by_cases h2 : 2 < r * ‖ξ - c‖
    · have hmem : {v : ℂ | 2 < ‖v‖} ∈ 𝓝 (r • (ξ - c)) :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (by show 2 < ‖r • (ξ - c)‖; rwa [norm_smul, Real.norm_of_nonneg hr])
      have hev : (bpzBump : ℂ → ℝ) =ᶠ[𝓝 (r • (ξ - c))] fun _ => 0 :=
        Filter.eventually_of_mem hmem fun v hv => bpzBump.zero_of_le_dist (by simpa [bpzBump] using hv.le)
      rw [hev.fderiv_eq]; simp; positivity
    · calc _ ≤ ‖fderiv ℝ bpzBump (r • (ξ - c))‖ * ‖r • ContinuousLinearMap.id ℝ ℂ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * r := mul_le_mul (hC _) (by
            rw [norm_smul, Real.norm_of_nonneg hr]
            exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le) (norm_nonneg _) hC0
        _ ≤ 2 * C / ‖ξ - c‖ := (le_div_iff₀ ht).mpr (by linarith [mul_le_mul_of_nonneg_left (not_lt.1 h2) hC0])
  have hmul_fd : ∀ {f g : ℂ → ℝ} {ξ : ℂ}, DifferentiableAt ℝ f ξ → DifferentiableAt ℝ g ξ →
      |f ξ| ≤ 1 → |g ξ| ≤ 1 → ‖fderiv ℝ (fun y => f y * g y) ξ‖ ≤ ‖fderiv ℝ f ξ‖ + ‖fderiv ℝ g ξ‖ :=
    fun {f g ξ} hf hg hf1 hg1 => by
      rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hg1)
        (mul_le_of_le_one_left (norm_nonneg _) hf1)
  refine ⟨A₁ + 4 * C * A₂, by positivity, fun n ξ hξ => ?_⟩
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := Nat.cast_add_one_pos n
  have hB : ∀ r c, Differentiable ℝ (bpzBumpAt r c) := fun r c =>
    (contDiff_bpzBumpAt r c).differentiable (by simp)
  have hF : ∀ r c, DifferentiableAt ℝ (fun y => 1 - bpzBumpAt r c y) ξ := fun r c =>
    ((hB r c) ξ).const_sub 1
  have hcutD : DifferentiableAt ℝ (bpzCutoffSeq z n) ξ :=
    (((hF m z).mul (hF m 0)).mul (hF m 1)).mul (hB m⁻¹ 0 ξ)
  have h1 : ‖fderiv ℝ (fun x => bpzG z x * (bpzCutoffSeq z n x : ℂ)) ξ‖ ≤
      ‖fderiv ℝ (bpzG z) ξ‖ + ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCutoffSeq z n) ξ‖ := by
    have hfun : (fun x => bpzG z x * (bpzCutoffSeq z n x : ℂ)) = fun x => bpzCutoffSeq z n x • bpzG z x :=
      funext fun x => by rw [Complex.real_smul, mul_comm]
    have hg : HasFDerivAt (bpzG z) (fderiv ℝ (bpzG z) ξ) ξ :=
      ((contDiffAt_bpzG hξ (n := (⊤ : ℕ∞))).differentiableAt (by simp)).hasFDerivAt
    rw [hfun, (hcutD.hasFDerivAt.fun_smul hg).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bpzCutoffSeq_nonneg z n ξ),
      ContinuousLinearMap.norm_smulRight_apply, mul_comm ‖fderiv ℝ (bpzCutoffSeq z n) ξ‖]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (bpzCutoffSeq_le_one z n ξ)) le_rfl
  by_cases h01 : ξ = 0 ∨ ξ = 1
  · have hg0 : bpzG z ξ = 0 := by rcases h01 with rfl | rfl <;> simp [bpzG]
    rw [hg0, norm_zero, zero_mul, add_zero] at h1
    have : 0 ≤ 4 * C * A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by positivity
    linarith [h1, hA₁ ξ hξ]
  · push Not at h01
    have h1a : ∀ r c, |1 - bpzBumpAt r c ξ| ≤ 1 := fun r c => by
      unfold bpzBumpAt; rw [abs_of_nonneg (sub_nonneg.2 bpzBump.le_one)]; linarith [bpzBump.nonneg (x := r • (ξ - c))]
    have hba : |bpzBumpAt m⁻¹ 0 ξ| ≤ 1 := by
      unfold bpzBumpAt; rw [abs_of_nonneg bpzBump.nonneg]; exact bpzBump.le_one
    have v12 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (h1a _ _)).trans (h1a _ _)
    have v123 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ) * (1 - bpzBumpAt m 1 ξ)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) v12).trans (h1a _ _)
    have hχ : ‖fderiv ℝ (bpzCutoffSeq z n) ξ‖ ≤ 2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖) := by
      have s1 := hmul_fd (((hF m z).mul (hF m 0)).mul (hF m 1)) (hB m⁻¹ 0 ξ) v123 hba
      have s2 := hmul_fd ((hF m z).mul (hF m 0)) (hF m 1) v12 (h1a _ _)
      have s3 := hmul_fd (hF m z) (hF m 0) (h1a _ _) (h1a _ _)
      have b1 : ‖fderiv ℝ (fun y => 1 - bpzBumpAt m z y) ξ‖ ≤ 2 * C / ‖ξ - z‖ := by
        rw [fderiv_const_sub, norm_neg]; exact hfbump hm.le hξ
      have b2 : ‖fderiv ℝ (fun y => 1 - bpzBumpAt m 0 y) ξ‖ ≤ 2 * C / ‖ξ‖ := by
        rw [fderiv_const_sub, norm_neg]; simpa using hfbump hm.le h01.1
      have b3 : ‖fderiv ℝ (fun y => 1 - bpzBumpAt m 1 y) ξ‖ ≤ 2 * C / ‖ξ - 1‖ := by
        rw [fderiv_const_sub, norm_neg]; exact hfbump hm.le h01.2
      have b4 : ‖fderiv ℝ (bpzBumpAt m⁻¹ 0) ξ‖ ≤ 2 * C / ‖ξ‖ := by
        simpa using hfbump (inv_nonneg.2 hm.le) h01.1
      change ‖fderiv ℝ (fun y => (1 - bpzBumpAt m z y) * (1 - bpzBumpAt m 0 y) *
        (1 - bpzBumpAt m 1 y) * bpzBumpAt m⁻¹ 0 y) ξ‖ ≤ _
      exact (s1.trans (add_le_add (s2.trans (add_le_add s3 le_rfl)) le_rfl)).trans
        ((add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans_eq (by ring))
    have hdiv := hA₂ ξ hξ h01.1 h01.2
    have h2 : ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCutoffSeq z n) ξ‖ ≤ 4 * C * A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
      calc _ ≤ ‖bpzG z ξ‖ * (2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖)) :=
            mul_le_mul_of_nonneg_left hχ (norm_nonneg _)
        _ = 2 * C * (‖bpzG z ξ‖ / ‖ξ - z‖ + 2 * (‖bpzG z ξ‖ / ‖ξ‖) + ‖bpzG z ξ‖ / ‖ξ - 1‖) := by ring
        _ ≤ 2 * C * (2 * (A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)))) := by
            have := div_nonneg (norm_nonneg (bpzG z ξ)) (norm_nonneg (ξ - z))
            have := div_nonneg (norm_nonneg (bpzG z ξ)) (norm_nonneg ξ)
            have := div_nonneg (norm_nonneg (bpzG z ξ)) (norm_nonneg (ξ - 1))
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * C * A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by ring
    linarith [h1, hA₁ ξ hξ, h2]

/-- Uniform difference-quotient bound. -/
theorem norm_bpzG_mul_cutoff_sub_le {z : ℂ} (_hz0 : z ≠ 0) (_hz1 : z ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x y : ℂ), x ≠ z → y ≠ z →
      ‖bpzG z x * (bpzCutoffSeq z n x : ℂ) - bpzG z y * (bpzCutoffSeq z n y : ℂ)‖ ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_fderiv_bpzG_mul_cutoff_le _hz0 _hz1
  set K : ℝ := (1 + ‖z‖) * (1 + ‖z - 1‖)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 * A₂ + 4 * K, by positivity, fun n x y hx hy => ?_⟩
  let H : ℂ → ℂ := fun u => bpzG z u * (bpzCutoffSeq z n u : ℂ)
  have hH : Differentiable ℝ H := (contDiff_bpzG_mul_cutoff z n).differentiable (by simp)
  have hnear : ∀ u v : ℂ, u ≠ z → ‖u - v‖ ≤ ‖u - z‖ / 2 →
      ‖H u - H v‖ ≤ 4 * A₂ * (1 + ‖u - z‖ ^ (-2 : ℝ)) * ‖u - v‖ := fun u v hu huv => by
    have ht : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    have hbd : ∀ w ∈ Metric.closedBall u (‖u - z‖ / 2),
        ‖fderiv ℝ H w‖ ≤ A₂ * (1 + 4 * ‖u - z‖ ^ (-2 : ℝ)) := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hwz : ‖u - z‖ / 2 ≤ ‖w - z‖ := by linarith [bpz_norm_sub_ge u w z]
      have hwz0 : w ≠ z := by rintro rfl; simp at hwz; linarith
      have hrp : ‖w - z‖ ^ (-2 : ℝ) ≤ 4 * ‖u - z‖ ^ (-2 : ℝ) := by
        rw [bpz_rpow_neg_two (by linarith), bpz_rpow_neg_two ht.le]
        have h1 : (‖u - z‖ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hwz 2
        exact (inv_anti₀ (by positivity) h1).trans_eq (by field_simp; norm_num)
      exact (hA₂ n w hwz0).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrp) hA₂0)
    have hmv := (convex_closedBall u (‖u - z‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hH w) hbd (Metric.mem_closedBall_self (by positivity))
      (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact huv)
    rw [norm_sub_rev (H u)]; rw [norm_sub_rev v u] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have sx : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have sy : 0 ≤ ‖y - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  have hd : 0 ≤ ‖x - y‖ := norm_nonneg _
  by_cases h1 : ‖x - y‖ ≤ ‖x - z‖ / 2
  · exact (hnear x y hx h1).trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)
  by_cases h2 : ‖y - x‖ ≤ ‖y - z‖ / 2
  · have h := hnear y x hy h2
    rw [norm_sub_rev (H y), norm_sub_rev y x] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)
  · have h1' : ‖x - z‖ ≤ 2 * ‖x - y‖ := by linarith [not_le.1 h1]
    have h2' : ‖y - z‖ ≤ 2 * ‖x - y‖ := by
      have := not_le.1 h2; rw [norm_sub_rev y x] at this; linarith
    have hle : ∀ u, ‖H u‖ ≤ ‖bpzG z u‖ := fun u => by
      dsimp [H]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bpzCutoffSeq_nonneg z n u)]
      exact mul_le_of_le_one_right (norm_nonneg _) (bpzCutoffSeq_le_one z n u)
    have hxK := (hle x).trans (norm_bpzG_le hx)
    have hyK := (hle y).trans (norm_bpzG_le hy)
    have hsub := norm_sub_le (H x) (H y)
    have hKx : 0 ≤ K * (1 + ‖x - z‖ ^ (-2 : ℝ)) := by positivity
    have hKy : 0 ≤ K * (1 + ‖y - z‖ ^ (-2 : ℝ)) := by positivity
    have h1'' := mul_le_mul_of_nonneg_left h1' hKx
    have h2'' := mul_le_mul_of_nonneg_left h2' hKy
    have hfinal : K * (1 + ‖x - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) +
        K * (1 + ‖y - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) ≤
        (4 * A₂ + 4 * K) * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
      rw [show K * (1 + ‖x - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) +
        K * (1 + ‖y - z‖ ^ (-2 : ℝ)) * (2 * ‖x - y‖) =
        (2 * K * (2 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) * ‖x - y‖ by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hd
    linarith

end DOZZ.Proofs
