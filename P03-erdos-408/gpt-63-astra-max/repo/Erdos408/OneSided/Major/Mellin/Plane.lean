module

public import Erdos408.OneSided.Analysis.Divisor
public import Erdos408.OneSided.Setup
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Derivative bounds for the Mellin kernels

Tools for bounding iterated derivatives of the smooth kernels in
`Erdos408.OneSided.Major.Mellin`.

* `norm_iteratedFDeriv_fderiv_apply_le`: `‖D^k ∂_d f‖ ≤ ‖d‖ ‖D^{k + 1} f‖`.
* `iteratedDeriv_two_comp_line`: the second derivative along `t ↦ a + t d` is `∂_d ∂_d f`.
* `exists_norm_iteratedFDeriv_le`: a smooth function with compact support has bounded derivatives.
* `norm_iteratedFDeriv_twist_le`: `‖D^i [φ(y) e(c y)]‖ ≤ 2^i P (2π(1 + |c|))^i` when the first
  `i` derivatives of `φ` are bounded by `P`.
* `contDiff_plateau`: the plateau `ψ` is smooth.
-/

@[expose] public section

namespace Erdos408.OneSided.Mellin

section
open ContDiff Real
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

section
variable {f : E → F}

section
variable (hf : ContDiff ℝ ∞ f) (d : E)
include hf

/-- A directional derivative of a smooth function is smooth. -/
theorem contDiff_fderiv_apply :
    ContDiff ℝ ∞ fun x => fderiv ℝ f x d :=
  hf.fderiv_right (by exact_mod_cast le_rfl) |>.clm_apply contDiff_const

/-- `‖D^k ∂_d f‖ ≤ ‖d‖ ‖D^{k + 1} f‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le (k : ℕ)
    (x : E) :
    ‖iteratedFDeriv ℝ k (fderiv ℝ f · d) x‖ ≤ ‖d‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  have h := ContinuousLinearMap.apply ℝ F d |>.norm_iteratedFDeriv_comp_left (n := k)
    (hf.fderiv_right (m := ∞) (by exact_mod_cast le_rfl) |>.contDiffAt (x := x))
    <| by exact_mod_cast le_top
  rw [norm_iteratedFDeriv_fderiv] at h
  refine h.trans <| mul_le_mul_of_nonneg_right ?_ <| norm_nonneg _
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact L.le_opNorm d

end

/-- The derivative along the line `t ↦ a + t d` is the directional derivative. -/
theorem deriv_comp_line (hf : Differentiable ℝ f) (a d : E) (t : ℝ) :
    deriv (fun t => f <| a + t • d) t = fderiv ℝ f (a + t • d) d := by
  have h := hasDerivAt_id t |>.smul_const d |>.const_add a
  rw [one_smul] at h
  exact hf _ |>.hasFDerivAt.comp_hasDerivAt t h |>.deriv

/-- The second derivative along the line `t ↦ a + t d` is `∂_d ∂_d f`. -/
theorem iteratedDeriv_two_comp_line (hf : ContDiff ℝ ∞ f) (a d : E) (t : ℝ) :
    iteratedDeriv 2 (fun t => f <| a + t • d) t =
      fderiv ℝ (fderiv ℝ f · d) (a + t • d) d := by
  have hd : ∀ {g : E → F}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun hg =>
    hg.differentiable <| by simp
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h :=
    funext <| deriv_comp_line (hd hf) a d
  rw [h]
  exact deriv_comp_line (f := fun x => fderiv ℝ f x d) (hd <| contDiff_fderiv_apply hf d) a d t

/-- A smooth function with compact support has bounded derivatives up to any order. -/
theorem exists_norm_iteratedFDeriv_le (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (n : ℕ) : ∃ P : ℝ, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ P := by
  have hb := fun j =>
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top) |>.bounded_above_of_compact_support
      <| hc.iteratedFDeriv j
  induction n with
  | zero =>
    obtain ⟨P, hP⟩ := hb 0
    exact ⟨P, fun j hj x => by rw [Nat.le_zero.1 hj]; exact hP x⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := hb <| n + 1
    refine ⟨max P Q, fun j hj x => ?_⟩
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · bound
    · bound

end

/-- The derivatives of the twist `e(c y)`. -/
theorem iteratedDeriv_twist (c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => Complex.exp <| 2 * π * Complex.I * ((c * y : ℝ) : ℂ)) =
      fun y => (2 * π * Complex.I * c) ^ k *
        Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h : HasDerivAt (fun y : ℝ => 2 * π * Complex.I * ((c * y : ℝ) : ℂ))
        (2 * π * Complex.I * c) y := by
      simpa using (hasDerivAt_id y |>.const_mul c |>.ofReal_comp.const_mul <| 2 * π * Complex.I)
    rw [h.cexp.const_mul _ |>.deriv]
    ring

/-- `‖D^i [φ(y) e(c y)]‖ ≤ 2^i P (2π(1 + |c|))^i` when `‖D^j φ‖ ≤ P` for `j ≤ i`. -/
theorem norm_iteratedFDeriv_twist_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {P : ℝ} {i : ℕ}
    (hP : ∀ j ≤ i, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ P) (c y : ℝ) :
    ‖iteratedFDeriv ℝ i
        (fun y => φ y * Complex.exp (2 * π * Complex.I * ((c * y : ℝ) : ℂ))) y‖ ≤
      2 ^ i * P * (2 * π * (1 + |c|)) ^ i := by
  have he : ContDiff ℝ ∞ fun y : ℝ => Complex.exp <| 2 * π * Complex.I * ((c * y : ℝ) : ℂ) :=
    Complex.contDiff_exp.comp <| contDiff_const.mul <| Complex.ofRealCLM.contDiff.comp
      <| contDiff_const.mul contDiff_id
  have hb : 1 ≤ 2 * π * (1 + |c|) := by
    nlinarith [two_le_pi, abs_nonneg c]
  refine norm_iteratedFDeriv_mul_le hφ he y (by exact_mod_cast le_top) |>.trans ?_
  -- each term is at most `C(i, j) P (2π(1 + |c|))^i`
  have hterm : ∀ j ∈ Finset.range <| i + 1, (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j φ y‖ *
      ‖iteratedFDeriv ℝ (i - j) (fun y : ℝ =>
        Complex.exp <| 2 * π * Complex.I * ((c * y : ℝ) : ℂ)) y‖ ≤
      (i.choose j : ℝ) * (P * (2 * π * (1 + |c|)) ^ i) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 <| Finset.mem_range.1 hj
    have he' : ‖iteratedFDeriv ℝ (i - j) (fun y : ℝ =>
        Complex.exp <| 2 * π * Complex.I * ((c * y : ℝ) : ℂ)) y‖ = (2 * π * |c|) ^ (i - j) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_twist, norm_mul, norm_pow,
        Complex.norm_exp]
      simp [abs_of_pos pi_pos]
    rw [he', mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hP j hj' y) ?_ (by positivity)
      <| norm_nonneg _ |>.trans <| hP 0 (Nat.zero_le _) y) <| Nat.cast_nonneg _
    exact le_trans (by
          gcongr
          linarith)
      <| pow_le_pow_right₀ hb <| Nat.sub_le i j
  refine Finset.sum_le_sum hterm |>.trans <| le_of_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

/-- The plateau `ψ(t) = s(5 - t) s(5 + t)`. -/
theorem plateau_eq_mul (t : ℝ) :
    plateau t = smoothTransition (5 - t) * smoothTransition (5 + t) := by
  rcases le_total 0 t with ht | ht
  · rw [plateau, abs_of_nonneg ht, smoothTransition.one_of_one_le (x := 5 + t) <| by linarith,
      mul_one]
  · rw [plateau, abs_of_nonpos ht, smoothTransition.one_of_one_le (x := 5 - t) <| by linarith,
      one_mul, sub_neg_eq_add]

/-- The plateau `ψ` is smooth. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau := by
  rw [funext plateau_eq_mul]
  fun_prop

/-- `ψ(t) = 1` for `|t| ≤ 4`. -/
theorem plateau_eq_one {t : ℝ} (ht : |t| ≤ 4) : plateau t = 1 :=
  smoothTransition.one_of_one_le <| by linarith

/-- `ψ(t) = 0` for `5 ≤ |t|`. -/
theorem plateau_eq_zero {t : ℝ} (ht : 5 ≤ |t|) : plateau t = 0 :=
  smoothTransition.zero_of_nonpos <| by linarith

end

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

section
open ContDiff Real

section
variable (φ : ℝ → ℂ) (X : ℝ) (p : ℝ × ℝ)

/-- `y(ζ, z) = X e^z (e^{ζ/X} - 1)`, so that `y(X log(w/w'), log w') = X(w - w')`. -/
noncomputable def logGap : ℝ := exp p.2 * (X * (exp (p.1 / X) - 1))

/-- The cut-off kernel `Φ(ζ, z) = φ(y(ζ, z)) ψ(ζ/4) ψ(z/4)`. -/
noncomputable def gapKernel : ℂ :=
  φ (logGap X p) * ((plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ) : ℂ)

end

/-- `y` is smooth. -/
theorem contDiff_logGap (X : ℝ) : ContDiff ℝ ∞ <| logGap X :=
  contDiff_exp.comp contDiff_snd |>.mul <| contDiff_const.mul
    <| contDiff_exp.comp (contDiff_fst.div_const X) |>.sub contDiff_const

/-- Composing with a projection does not increase the derivatives. -/
theorem norm_iteratedFDeriv_comp_clm_le {L : ℝ × ℝ →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (j : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (h ∘ L) p‖ ≤ ‖iteratedDeriv j h <| L p‖ := by
  rw [L.iteratedFDeriv_comp_right hh p <| by exact_mod_cast le_top,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _ |>.trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    <| Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL

/-- `|e^t - 1| ≤ |t| e^{|t|}`. -/
theorem abs_exp_sub_one_le_mul (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg <| by linarith [add_one_le_exp t]]
    have h := add_one_le_exp <| -t
    have h' := exp_pos t
    rw [exp_neg] at h
    have : (-t + 1) * exp t ≤ 1 := le_of_le_of_eq (by gcongr) <| inv_mul_cancel₀ h'.ne'
    nlinarith
  · rw [abs_of_nonpos ht, abs_of_nonpos <| by linarith [exp_le_one_iff.2 ht]]
    nlinarith [add_one_le_exp t, one_le_exp (neg_nonneg.2 ht)]

section
variable {X : ℝ} (hX : 2 ≤ X)
include hX

/-- The derivatives of `g(ζ) = X(e^{ζ/X} - 1)` are at most `20 e^{10}` for `|ζ| ≤ 20`. -/
theorem norm_iteratedDeriv_gap_le (j : ℕ) {ζ : ℝ} (hζ : |ζ| ≤ 20) :
    ‖iteratedDeriv j (fun ζ => X * (exp (ζ / X) - 1)) ζ‖ ≤ 20 * exp 10 := by
  have hX0 : 0 < X := by linarith
  have hq : |ζ| / X ≤ 10 := by
    rw [div_le_iff₀ hX0]
    linarith
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hX0]
    refine mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul _) hX0.le |>.trans ?_
    rw [abs_div, abs_of_pos hX0, ← mul_assoc, mul_div_cancel₀ _ hX0.ne']
    gcongr
  | succ m =>
    -- `g' = e^{ζ/X}`
    rw [iteratedDeriv_succ', show deriv (fun ζ => X * (exp (ζ / X) - 1)) = fun ζ => exp <| X⁻¹ * ζ by
      funext ζ
      have h := hasDerivAt_id' ζ |>.div_const X |>.exp.sub_const 1 |>.const_mul X
      rw [h.deriv]
      field_simp, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos <| exp_pos _, abs_pow, abs_inv, abs_of_pos hX0]
    have h1 : (X⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) <| inv_le_one_of_one_le₀ <| by linarith
    have h2 : exp (X⁻¹ * ζ) ≤ exp 10 := by
      refine exp_le_exp.2 <| le_abs_self _ |>.trans ?_
      rw [abs_mul, abs_inv, abs_of_pos hX0, inv_mul_eq_div]
      exact hq
    bound

/-- The derivatives of `y` are at most `A = 16 e^{20} (20 e^{10})` on the ball of radius `20`. -/
theorem norm_iteratedFDeriv_logGap_le {i : ℕ} (hi : i ≤ 4)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ 20) :
    ‖iteratedFDeriv ℝ i (logGap X) p‖ ≤ 16 * exp 20 * (20 * exp 10) := by
  have h1 := le_max_left _ _ |>.trans hp
  have h2 := le_max_right _ _ |>.trans hp
  have hg : ContDiff ℝ ∞ fun ζ => X * (exp (ζ / X) - 1) :=
    contDiff_const.mul <| contDiff_exp.comp (contDiff_id.div_const X) |>.sub contDiff_const
  -- `y = (exp ∘ snd) (g ∘ fst)`
  have hy : logGap X = fun p => (exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p *
      ((fun ζ => X * (exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p := rfl
  rw [hy]
  refine norm_iteratedFDeriv_mul_le (contDiff_exp.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)
    (hg.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff) p (by exact_mod_cast le_top) |>.trans ?_
  have hterm : ∀ j ∈ Finset.range <| i + 1, (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (exp ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ *
      ‖iteratedFDeriv ℝ (i - j)
        ((fun ζ => X * (exp (ζ / X) - 1)) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤
      (i.choose j : ℝ) * (exp 20 * (20 * exp 10)) := by
    intro j _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
      <| Nat.cast_nonneg _
    · refine norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
        contDiff_exp j p |>.trans ?_
      rw [iteratedDeriv_eq_iterate, iter_deriv_exp, Real.norm_eq_abs, abs_of_pos <| exp_pos _]
      exact exp_le_exp.2 <| le_abs_self _ |>.trans h2
    · exact norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hg _ p |>.trans
        <| norm_iteratedDeriv_gap_le hX _ h1
  refine Finset.sum_le_sum hterm |>.trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h16 : (2 : ℝ) ^ i ≤ 16 := le_of_le_of_eq (pow_le_pow_right₀ (by norm_num) hi) <| by norm_num
  push_cast
  rw [mul_assoc 16]
  gcongr

end

/-- `Φ` is smooth when `φ` is. -/
theorem contDiff_gapKernel {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (X : ℝ) :
    ContDiff ℝ ∞ <| gapKernel φ X :=
  hφ.comp (contDiff_logGap X) |>.mul <| Complex.ofRealCLM.contDiff.comp
    <| contDiff_plateau.comp (contDiff_fst.div_const 4) |>.mul
      <| contDiff_plateau.comp <| contDiff_snd.div_const 4

/-- `Φ` vanishes outside the ball of radius `20`. -/
theorem gapKernel_eq_zero (φ : ℝ → ℂ) (X : ℝ) {p : ℝ × ℝ} (hp : 20 < ‖p‖) :
    gapKernel φ X p = 0 := by
  rcases lt_max_iff.1 hp with h | h
  · have : 5 ≤ |p.1 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ <| by norm_num]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]
  · have : 5 ≤ |p.2 / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), le_div_iff₀ <| by norm_num]
      rw [Real.norm_eq_abs] at h
      linarith
    simp [gapKernel, plateau_eq_zero this]

/-- `‖D^n Φ‖ ≤ B K` for `n ≤ 4`, uniformly in `X ≥ 2`, when `‖D^i φ‖ ≤ K` for `i ≤ 4`. -/
theorem exists_norm_iteratedFDeriv_gapKernel_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℂ) (X K : ℝ),
    ContDiff ℝ ∞ φ → 2 ≤ X → (∀ i ≤ 4, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ K) →
      ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n (gapKernel φ X) p‖ ≤ B * K := by
  -- the cutoff has bounded derivatives
  set c : ℝ × ℝ → ℂ := fun p => ((plateau (p.1 / 4) * plateau (p.2 / 4) : ℝ) : ℂ) with hc
  have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
    <| (contDiff_plateau.comp (contDiff_fst.div_const 4)).mul
      <| contDiff_plateau.comp <| contDiff_snd.div_const 4
  have hcs : HasCompactSupport c := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 20) fun p hp => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    have h := gapKernel_eq_zero (fun _ => 1) 0 hp
    simp only [gapKernel, one_mul] at h
    exact h
  obtain ⟨Q, hQ⟩ := exists_norm_iteratedFDeriv_le hcd hcs 4
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans <| hQ 0 (Nat.zero_le _) 0
  set A : ℝ := 16 * exp 20 * (20 * exp 10) with hA
  have hA1 : 1 ≤ A := by
    have h20 := add_one_le_exp 20
    have h10 := add_one_le_exp 10
    calc (1 : ℝ) ≤ 16 * 1 * (20 * 1) := by norm_num
      _ ≤ 16 * exp 20 * (20 * exp 10) := by gcongr <;> linarith
  refine ⟨16 * (24 * A ^ 4) * Q, by positivity, fun φ X K hφ hX hK n hn p => ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans <| hK 0 (Nat.zero_le _) 0
  rcases le_or_gt ‖p‖ 20 with hp | hp
  · -- Faà di Bruno for `φ ∘ y`
    have hcomp : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ ≤ 24 * A ^ 4 * K := by
      intro j hj
      refine (norm_iteratedFDeriv_comp_le hφ (contDiff_logGap X)
        (by exact_mod_cast le_top) p (fun i hi => hK i (hi.trans hj) _)
        fun i hi1 hi => (norm_iteratedFDeriv_logGap_le hX (hi.trans hj) hp).trans
          <| le_self_pow₀ hA1 <| by omega).trans ?_
      have hf : (j.factorial : ℝ) ≤ 24 := by
        have : j.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hj
        exact_mod_cast this
      have hAj : A ^ j ≤ A ^ 4 := pow_le_pow_right₀ hA1 hj
      calc (j.factorial : ℝ) * K * A ^ j ≤ 24 * K * A ^ 4 := by gcongr
        _ = 24 * A ^ 4 * K := by ring
    -- Leibniz for the product with the cutoff
    have hk : gapKernel φ X = fun p => (φ ∘ logGap X) p * c p := rfl
    rw [hk]
    refine (norm_iteratedFDeriv_mul_le (hφ.comp <| contDiff_logGap X)
      hcd p (by exact_mod_cast le_top)).trans ?_
    have hterm : ∀ j ∈ Finset.range <| n + 1, (n.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (φ ∘ logGap X) p‖ *
        ‖iteratedFDeriv ℝ (n - j) c p‖ ≤ (n.choose j : ℝ) * (24 * A ^ 4 * K * Q) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.1 <| Finset.mem_range.1 hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hcomp j <| hj'.trans hn)
        (hQ _ ((Nat.sub_le n j).trans hn) p) (norm_nonneg _) <| by positivity) <| Nat.cast_nonneg _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h16 : (2 : ℝ) ^ n ≤ 16 := by
      calc (2 : ℝ) ^ n ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
        _ = 16 := by norm_num
    push_cast
    calc (2 : ℝ) ^ n * (24 * A ^ 4 * K * Q) ≤ 16 * (24 * A ^ 4 * K * Q) :=
          mul_le_mul_of_nonneg_right h16 <| by positivity
      _ = 16 * (24 * A ^ 4) * Q * K := by ring
  · -- outside the ball `Φ` vanishes near `p`
    have h : gapKernel φ X =ᶠ[nhds p] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp)
        fun q hq => gapKernel_eq_zero φ X hq
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

/-- `|log w - log w'| ≤ |w - w'|` for `w, w' ≥ 1`. -/
theorem abs_log_sub_log_le {w w' : ℝ} (hw : 1 ≤ w) (hw' : 1 ≤ w') :
    |log w - log w'| ≤ |w - w'| := by
  have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → log a - log b ≤ |a - b| := fun a b ha hb => by
    rw [← log_div (by positivity) <| by positivity]
    refine log_le_sub_one_of_pos (by positivity) |>.trans ?_
    rw [div_sub_one <| by positivity, div_le_iff₀ <| by positivity]
    rcases le_total 0 <| a - b with hab | hab
    · rw [abs_of_nonneg hab]
      nlinarith
    · nlinarith [abs_nonneg (a - b)]
  grind

/-- For `w, w' ≥ 1` and `w' ≤ 16`, the cut-off kernel is `φ(X(w - w'))`, when `φ` vanishes
outside `(-5, 5)`. -/
theorem gapKernel_log {φ : ℝ → ℂ} (hφ : ∀ y, 5 ≤ |y| → φ y = 0) {X : ℝ} (hX : 0 < X)
    {w w' : ℝ} (hw : 1 ≤ w) (hw' : 1 ≤ w') (hw'16 : w' ≤ 16) :
    gapKernel φ X (X * (log w - log w'), log w') = φ (X * (w - w')) := by
  -- `y(X log(w/w'), log w') = X(w - w')`
  have hy : logGap X (X * (log w - log w'), log w') = X * (w - w') := by
    simp only [logGap]
    rw [mul_div_cancel_left₀ _ hX.ne', exp_sub, exp_log <| by positivity,
      exp_log <| by positivity]
    field_simp
  have hz : plateau (log w' / 4) = 1 := by
    refine plateau_eq_one ?_
    have h0 : 0 ≤ log w' := log_nonneg hw'
    have h1 : log w' ≤ w' - 1 := log_le_sub_one_of_pos <| by positivity
    rw [abs_of_nonneg <| by positivity]
    linarith
  rw [gapKernel, hy, hz, mul_one]
  by_cases h : φ (X * (w - w')) = 0
  · rw [h, zero_mul]
  · -- `|ζ| ≤ X |w - w'| < 5`
    have h5 : |X * (w - w')| < 5 := by
      by_contra h'
      exact h <| hφ _ <| not_lt.1 h'
    have hζ : plateau (X * (log w - log w') / 4) = 1 := by
      refine plateau_eq_one ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hX]
      rw [abs_mul, abs_of_pos hX] at h5
      have := mul_le_mul_of_nonneg_left (abs_log_sub_log_le hw hw') hX.le
      linarith
    rw [hζ, Complex.ofReal_one, mul_one]

end

/-!
# The Fourier transform on the plane

The iterated transform `ft2 F v s = ∫∫ e(-ζ v - z s) F(ζ, z) dζ dz` of a smooth function `F`
supported in the ball `‖(ζ, z)‖ ≤ R` (sup norm), built from the 1-D transform `ft`.

* `ft2_swap`: the two integrations commute.
* `norm_ft2_mul_le`: if `‖D^n F‖ ≤ M` for `n ≤ 4`, then
  `(1 + |v|)² (1 + |s|)² |ft2 F v s| ≤ 64 R² M`.
* `continuous_ft2`: `ft2 F` is jointly continuous.
* `ft2_inversion`: `F(ζ, z) = ∫ e(ζ v) ∫ e(z s) ft2 F v s ds dv`.
-/

open MeasureTheory ContDiff Real

/-- The iterated transform `ft2 F v s = ∫ e(-z s) ∫ e(-ζ v) F(ζ, z) dζ dz`. -/
noncomputable def ft2 (F : ℝ × ℝ → ℂ) (v s : ℝ) : ℂ :=
  ft (fun z => ft (fun ζ => F (ζ, z)) v) s

/-! ### One-dimensional inputs -/

/-- Differentiating `k` times multiplies the transform by `(2πiξ)^k`. -/
theorem ft_iteratedDeriv {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f) {R : ℝ}
    (hsupp : ∀ x, R < |x| → f x = 0) (ξ : ℝ) :
    ft (iteratedDeriv k f) ξ = (2 * π * Complex.I * ξ) ^ k * ft f ξ := by
  -- the derivatives are continuous with compact support, hence integrable
  have hk := congrFun (Real.fourier_iteratedDeriv (N := k) hf (fun n hn =>
    hf.continuous_iteratedDeriv n (by exact_mod_cast hn) |>.integrable_of_hasCompactSupport
      <| hasCompactSupport_of_lt_abs <| iteratedDeriv_eq_zero_of_lt_abs hsupp n) le_rfl) ξ
  rw [ft_eq_fourier, ft_eq_fourier, hk, smul_eq_mul]

/-- The scaled trivial bound: `c |ft g ξ| ≤ 2 R M` when `c |g| ≤ M` and `g` vanishes outside
`[-R, R]`. -/
theorem mul_norm_ft_le {g : ℝ → ℂ} {R M c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hsupp : ∀ x, R < |x| → g x = 0) (hM : ∀ x, c * ‖g x‖ ≤ M) (ξ : ℝ) :
    c * ‖ft g ξ‖ ≤ 2 * R * M := by
  rcases hc.eq_or_lt with rfl | hc
  · have := mul_nonneg hc (norm_nonneg <| g 0) |>.trans <| hM 0
    rw [zero_mul]
    positivity
  · have h := norm_ft_le hR hsupp (fun x => le_div_iff₀' hc |>.2 <| hM x) ξ
    rw [mul_div_assoc', le_div_iff₀' hc] at h
    linarith

/-- A transform with continuous dependence on a parameter is jointly continuous. -/
theorem continuous_ft_param {f : ℝ → ℝ → ℂ} (hf : Continuous <| Function.uncurry f) {R : ℝ}
    (hsupp : ∀ t x, R < |x| → f t x = 0) :
    Continuous fun q : ℝ × ℝ => ft (f q.1) q.2 := by
  -- restrict the integral to `[-R, R]`
  have h : (fun q : ℝ × ℝ => ft (f q.1) q.2) = fun q => ∫ x in Set.Icc (-R) R,
      Complex.exp (-(2 * π * Complex.I * (x : ℂ) * (q.2 : ℂ))) * f q.1 x := by
    funext q
    rw [ft, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    rw [hsupp q.1 x ?_, mul_zero]
    by_contra h
    exact hx <| abs_le.1 <| not_lt.1 h
  rw [h]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  fun_prop

/-! ### Slices -/

variable {F : ℝ × ℝ → ℂ} {R M : ℝ}

/-- A function vanishing outside the ball of radius `R` has vanishing directional
derivatives there. -/
theorem fderiv_apply_eq_zero (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (d : ℝ × ℝ) :
    ∀ p : ℝ × ℝ, R < ‖p‖ → fderiv ℝ F p d = 0 := by
  intro p hp
  have h : F =ᶠ[nhds p] fun _ => 0 :=
    Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hp)
      fun q hq => hsupp q hq
  rw [h.fderiv_eq, fderiv_const_apply, zero_apply]

/-- The bounds on a horizontal slice `ζ ↦ F(ζ, z)`. -/
theorem slice_fst {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (z : ℝ) :
    ContDiff ℝ 2 (fun ζ => F (ζ, z)) ∧ (∀ ζ, R < |ζ| → F (ζ, z) = 0) ∧
      ∀ ζ, ‖iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  have hl : (fun ζ => F (ζ, z)) = fun ζ => F <| (0, z) + ζ • (1, 0) := by
    funext ζ
    simp
  refine ⟨hF.comp (contDiff_id.prodMk contDiff_const) |>.of_le <| by simp,
    fun ζ hζ => hsupp _ <| hζ.trans_le <| le_max_left _ _, fun ζ => ?_⟩
  rw [hl, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) 0
    <| (0, z) + ζ • (1, 0)
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) 1 <| (0, z) + ζ • (1, 0)
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp

/-- The bounds on a vertical slice `z ↦ F(ζ, z)`. -/
theorem slice_snd {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (ζ : ℝ) :
    ContDiff ℝ 2 (fun z => F (ζ, z)) ∧ (∀ z, R < |z| → F (ζ, z) = 0) ∧
      ∀ z, ‖iteratedDeriv 2 (fun z => F (ζ, z)) z‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  have hl : (fun z => F (ζ, z)) = fun z => F <| (ζ, 0) + z • (0, 1) := by
    funext z
    simp
  refine ⟨hF.comp (contDiff_const.prodMk contDiff_id) |>.of_le <| by simp,
    fun z hz => hsupp _ <| hz.trans_le <| le_max_right _ _, fun z => ?_⟩
  rw [hl, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (0, 1)) (0, 1) 0
    <| (ζ, 0) + z • (0, 1)
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (0, 1) 1 <| (ζ, 0) + z • (0, 1)
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_right zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp

/-- A slice of a function vanishing outside the ball of radius `R` has vanishing transform
outside `[-R, R]`. -/
theorem ft_slice_eq_zero (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (v z : ℝ) (hz : R < |z|) :
    ft (fun ζ => F (ζ, z)) v = 0 := by
  have h : ∀ ζ, F (ζ, z) = 0 := fun ζ => hsupp _ <| hz.trans_le <| le_max_right _ _
  simp [ft, h]

/-! ### The plane transform -/

/-- The two integrations in `ft2` commute. -/
theorem ft2_swap (hF : Continuous F) (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (v s : ℝ) :
    ft2 F v s = ft (fun ζ => ft (fun z => F (ζ, z)) s) v := by
  -- the integrand on the plane is continuous with compact support
  have hi : Integrable (Function.uncurry fun z ζ : ℝ =>
      Complex.exp (-(2 * π * Complex.I * (z : ℂ) * (s : ℂ))) *
        (Complex.exp (-(2 * π * Complex.I * (ζ : ℂ) * (v : ℂ))) * F (ζ, z)))
      <| volume.prod volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · fun_prop
    · refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun p hp => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
      have hp' : R < ‖(p.2, p.1)‖ := by
        rwa [Prod.norm_def, max_comm, ← Prod.norm_def]
      grind
  simp only [ft2, ft, ← integral_const_mul]
  rw [integral_integral_swap hi]
  congr 1 with ζ
  congr 1 with z
  ring

/-- The basic bounds on `ft2 F`, from two derivatives in each variable separately. -/
theorem norm_ft2_le (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R) (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0)
    (hM : ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M) (v s : ℝ) :
    ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧ (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧
      (2 * π * |s|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M := by
  have hM₀ := fun p => by
    simpa using hM 0 (Nat.zero_le _) p
  -- the inner transforms in `ζ`
  have hH₀ := fun z =>
    norm_ft_le hR (slice_fst hF hsupp z).2.1 (fun ζ => hM₀ _) v
  have hH₂ := fun z =>
    norm_ft_mul_le (slice_fst hF hsupp z).1 hR (slice_fst hF hsupp z).2.1
      (fun ζ => slice_fst hF hsupp z |>.2.2 ζ |>.trans <| hM 2 le_rfl _) v
  -- the inner transforms in `z`
  have hK₂ := fun ζ =>
    norm_ft_mul_le (slice_snd hF hsupp ζ).1 hR (slice_snd hF hsupp ζ).2.1
      (fun z => slice_snd hF hsupp ζ |>.2.2 z |>.trans <| hM 2 le_rfl _) s
  have hKsupp : ∀ ζ, R < |ζ| → ft (fun z => F (ζ, z)) s = 0 := fun ζ hζ => by
    have h : ∀ z, F (ζ, z) = 0 := fun z => hsupp _ <| hζ.trans_le <| le_max_left _ _
    simp [ft, h]
  refine ⟨?_, ?_, ?_⟩
  · refine norm_ft_le hR (ft_slice_eq_zero hsupp v) hH₀ s |>.trans <| le_of_eq ?_
    ring
  · refine mul_norm_ft_le hR (by positivity) (ft_slice_eq_zero hsupp v) hH₂ s |>.trans
      <| le_of_eq ?_
    ring
  · rw [ft2_swap hF.continuous hsupp]
    refine mul_norm_ft_le hR (by positivity) hKsupp hK₂ v |>.trans <| le_of_eq ?_
    ring

/-- The second derivative of a horizontal slice is `∂₁∂₁F`. -/
theorem iteratedDeriv_slice_fst {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (ζ z : ℝ) :
    iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ =
      fderiv ℝ (fderiv ℝ F · (1, 0)) (ζ, z) (1, 0) := by
  rw [show (fun ζ => F (ζ, z)) = fun ζ => F <| (0, z) + ζ • (1, 0) by
    funext ζ
    simp, iteratedDeriv_two_comp_line hF]
  simp

/-- Order-two decay in both variables: `(1 + |v|)² (1 + |s|)² |ft2 F v s| ≤ 64 R² M` when
`‖D^n F‖ ≤ M` for `n ≤ 4`. -/
theorem norm_ft2_mul_le (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (v s : ℝ) : (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * ‖ft2 F v s‖ ≤ 64 * R ^ 2 * M := by
  -- the mixed term comes from `Ψ = ∂₁∂₁F`
  set Ψ : ℝ × ℝ → ℂ := fun p => fderiv ℝ (fderiv ℝ F · (1, 0)) p (1, 0) with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_fderiv_apply (contDiff_fderiv_apply hF _) _
  have hΨM : ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n Ψ p‖ ≤ M := by
    intro n hn p
    have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) n p
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) (n + 1) p
    simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] at h1 h2
    exact h1.trans <| h2.trans <| hM _ (by omega) p
  -- `ft2 Ψ = (2πiv)² ft2 F`
  have hid : ft2 Ψ v s = (2 * π * Complex.I * v) ^ 2 * ft2 F v s := by
    have h : ∀ z, ft (fun ζ => Ψ (ζ, z)) v =
        (2 * π * Complex.I * v) ^ 2 * ft (fun ζ => F (ζ, z)) v := fun z => by
      rw [← ft_iteratedDeriv (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1]
      congr 1 with ζ
      rw [iteratedDeriv_slice_fst hF]
    simp only [ft2, h]
    rw [ft, ft, ← integral_const_mul]
    congr 1 with z
    ring
  have hnorm : ‖ft2 Ψ v s‖ = (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ := by
    rw [hid, norm_mul, norm_pow]
    simp [abs_of_pos pi_pos]
  have hmix := norm_ft2_le hΨc hR (fderiv_apply_eq_zero (fderiv_apply_eq_zero hsupp _) _) hΨM v s |>.2.2
  rw [hnorm] at hmix
  obtain ⟨h0, hv, hs⟩ := norm_ft2_le hF hR hsupp (fun n hn => hM n <| by omega) v s
  -- combine the four bounds
  set N := ‖ft2 F v s‖
  have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [two_le_pi]
  have hv' : (1 + |v|) ^ 2 ≤ 2 * (1 + (2 * π * |v|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |v|), sq_nonneg |v|]
  have hs' : (1 + |s|) ^ 2 ≤ 2 * (1 + (2 * π * |s|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |s|), sq_nonneg |s|]
  calc _
      ≤ 2 * (1 + (2 * π * |v|) ^ 2) * (2 * (1 + (2 * π * |s|) ^ 2)) * N := by gcongr
    _ = 4 * (N + (2 * π * |v|) ^ 2 * N + (2 * π * |s|) ^ 2 * N +
        (2 * π * |s|) ^ 2 * ((2 * π * |v|) ^ 2 * N)) := by ring
    _ ≤ 4 * (4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M) := by gcongr
    _ = _ := by ring

/-- `ft2 F` is jointly continuous. -/
theorem continuous_ft2 (hF : Continuous F) (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) :
    Continuous fun q : ℝ × ℝ => ft2 F q.1 q.2 := by
  exact continuous_ft_param (f := fun v z => ft (fun ζ => F (ζ, z)) v) ((continuous_ft_param (f := fun z ζ => F (ζ, z)) (hF.comp continuous_swap)
      fun z ζ hζ => hsupp _ <| hζ.trans_le <| le_max_left _ _).comp continuous_swap)
    fun v z hz => ft_slice_eq_zero hsupp v z hz

/-- Inversion on the plane: `F(ζ, z) = ∫ e(ζ v) ∫ e(z s) ft2 F v s ds dv`. -/
theorem ft2_inversion (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R)
    (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (ζ z : ℝ) :
    ∫ v : ℝ, Complex.exp (2 * π * Complex.I * (ζ : ℂ) * (v : ℂ)) *
      ∫ s : ℝ, Complex.exp (2 * π * Complex.I * (z : ℂ) * (s : ℂ)) * ft2 F v s = F (ζ, z) := by
  -- invert in `ζ`
  conv_rhs => rw [← ft_inversion (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1 ζ]
  congr 1 with v
  congr 1
  -- then invert `H(z) = ft (F(·, z)) v` in `z`
  set H : ℝ → ℂ := fun z => ft (fun ζ => F (ζ, z)) v with hH
  have hc : Continuous H := (continuous_ft_param (f := fun z ζ => F (ζ, z))
    (hF.continuous.comp continuous_swap) fun z ζ hζ =>
      hsupp _ <| hζ.trans_le <| le_max_left _ _).comp <| continuous_id.prodMk continuous_const
  have hi : Integrable H :=
    hc.integrable_of_hasCompactSupport <| hasCompactSupport_of_lt_abs <| ft_slice_eq_zero hsupp v
  -- its transform is `ft2 F v`, which decays like `(1 + s²)⁻¹`
  have hFc : Continuous <| ft H :=
    (continuous_ft2 hF.continuous hsupp).comp <| continuous_const.prodMk continuous_id
  have hb : ∀ s, ‖ft H s‖ ≤ 64 * R ^ 2 * M * (1 + s ^ 2)⁻¹ := fun s => by
    have h := norm_ft2_mul_le hF hR hsupp hM v s
    have h1 : 1 ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
    have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    rw [← div_eq_mul_inv, le_div_iff₀ <| by positivity]
    exact le_of_eq_of_le (mul_comm _ _) <| le_trans (mul_le_mul_of_nonneg_right (by nlinarith) <| norm_nonneg _) h
  have hFi :=
    (integrable_inv_one_add_sq.const_mul _).mono' hFc.aestronglyMeasurable
      <| Filter.Eventually.of_forall hb
  rw [ft_eq_fourier] at hFi
  have hinv := congrFun (hc.fourierInv_fourier_eq hi hFi) z
  rw [fourierInv_eq_integral, ← ft_eq_fourier] at hinv
  exact hinv

end Erdos408.OneSided.Mellin
