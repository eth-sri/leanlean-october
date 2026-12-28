module

public import Erdos408.OneSided.Major.Mellin.Smooth
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The major-arc kernel in logarithmic coordinates

For `w, w' ∈ [1, 16]` put `ζ = X log(w/w')` and `z = log w'`, so that
`X(w - w') = y(ζ, z) = X e^z (e^{ζ/X} - 1)`. The cut-off kernel
`Φ(ζ, z) = φ(y(ζ, z)) ψ(ζ/4) ψ(z/4)` is smooth, supported in the ball of radius `20`, and agrees
with `φ(X(w - w'))` on that range when `φ` vanishes outside `(-5, 5)`.

* `exists_norm_iteratedFDeriv_gapKernel_le`: `‖D^n Φ‖ ≤ B K` for `n ≤ 4`, uniformly in `X ≥ 2`,
  when `‖D^i φ‖ ≤ K` for `i ≤ 4`.
* `gapKernel_log`: `Φ(X log(w/w'), log w') = φ(X(w - w'))`.
-/

@[expose] public section

namespace Erdos408.OneSided.Mellin

open ContDiff Real

/-- `y(ζ, z) = X e^z (e^{ζ/X} - 1)`, so that `y(X log(w/w'), log w') = X(w - w')`. -/
noncomputable def logGap (X) (p : ℝ × ℝ)  := exp p.2 * (X * (exp (p.1 / X) - 1))

/-- The cut-off kernel `Φ(ζ, z) = φ(y(ζ, z)) ψ(ζ/4) ψ(z/4)`. -/
noncomputable def gapKernel (φ : ℝ → ℂ) (X) (p)  :=
  φ (logGap X p) * (plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ)

/-- `y` is smooth. -/
theorem contDiff_logGap (X) : ContDiff ℝ ∞ (logGap X) :=
  (contDiff_exp.comp contDiff_snd).mul (contDiff_const.mul
    ((contDiff_exp.comp (contDiff_fst.div_const X)).sub contDiff_const))

/-- Composing with a projection does not increase the derivatives. -/
theorem norm_iteratedFDeriv_comp_clm_le {L : ℝ × ℝ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (j) (p) :
    ‖iteratedFDeriv ℝ j (h ∘ L) p‖ ≤ ‖iteratedDeriv j h (L p)‖ := by
  rw [L.iteratedFDeriv_comp_right hh p (by exact_mod_cast le_top),
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)

/-- `|e^t - 1| ≤ |t| e^{|t|}`. -/
theorem abs_exp_sub_one_le_mul (t) : |exp t - 1| ≤ |t| * exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [add_one_le_exp t])]
    have h := add_one_le_exp (-t)
    rw [exp_neg] at h
    have : (-t + 1) * exp t ≤ 1 := by
      calc _ ≤ _ := by gcongr
        _ = 1 := inv_mul_cancel₀ (exp_pos t).ne'
    nlinarith
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith [exp_le_one_iff.2 ht])]
    nlinarith [add_one_le_exp t, one_le_exp (neg_nonneg.2 ht)]

/-- The derivatives of `g(ζ) = X(e^{ζ/X} - 1)` are at most `20 e^{10}` for `|ζ| ≤ 20`. -/
theorem norm_iteratedDeriv_gap_le {X } (hX : 2 ≤ X) (j) {ζ } (hζ : |ζ| ≤ 20) :
    ‖iteratedDeriv j (fun ζ => X * (exp (ζ / X) - 1)) ζ‖ ≤ 20 * exp 10 := by
  have hX0 : 0 < X := by linarith
  have hq : |ζ| / X ≤ 10 := by
    rw [div_le_iff₀ hX0]
    linarith
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hX0]
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul _) hX0.le).trans ?_
    rw [abs_div, abs_of_pos hX0, ← mul_assoc, mul_div_cancel₀ _ hX0.ne']
    gcongr
  | succ m =>
    -- `g' = e^{ζ/X}`
    rw [iteratedDeriv_succ', show deriv (fun ζ => X * (exp (ζ / X) - 1)) = fun ζ => exp (X⁻¹ * ζ) by
        funext ζ
        rw [((((hasDerivAt_id' ζ).div_const X).exp.sub_const 1).const_mul X).deriv]
        field_simp, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (exp_pos _), abs_pow, abs_inv, abs_of_pos hX0]
    have h1 : X⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h2 : exp (X⁻¹ * ζ) ≤ exp 10 := by
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rwa [abs_mul, abs_inv, abs_of_pos hX0, inv_mul_eq_div]
    calc _ ≤ 1 * exp 10 := by gcongr
      _ ≤ 20 * exp 10 := by nlinarith [exp_pos 10]

/-- `Φ` vanishes outside the ball of radius `20`. -/
theorem gapKernel_eq_zero (φ) (X) {p } (hp : 20 < ‖p‖) :
    gapKernel φ X p = 0 := by
  rcases lt_max_iff.1 hp with h | h
  · have : 5 ≤ |p.1 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num)]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]
  · have : 5 ≤ |p.2 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ (by norm_num)]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]
