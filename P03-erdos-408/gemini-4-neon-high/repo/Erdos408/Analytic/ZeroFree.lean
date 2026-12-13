module

public import Erdos408.Analytic.VKExpSum
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.SumCoeff

@[expose] public section

namespace Erdos408.ZeroFree

open Complex Metric DirichletCharacter MeasureTheory Filter Asymptotics
open scoped LSeries.notation Topology ComplexConjugate ArithmeticFunction.Moebius

/-! ### Shared elementary helpers -/

private lemma log_le_of_pow27 {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (2.7 : ℝ) ^ n) :
    Real.log x ≤ n := by
  rw [Real.log_le_iff_le_exp hx]
  calc x ≤ (2.7 : ℝ) ^ n := h
    _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
    _ = Real.exp n := by rw [← Real.exp_nat_mul]; simp

private lemma log_log_ge_of_three {y : ℝ} (hy : 3 ≤ y) :
    (105 / 100 : ℝ) ≤ Real.log y ∧ (1 / 25 : ℝ) ≤ Real.log (Real.log y) := by
  have hexp_inv : ∀ a : ℝ, a < 1 → Real.exp a ≤ 1 / (1 - a) := fun a ha ↦ by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos a).ne'] at h
    rw [le_div_iff₀ (by linarith)]; linarith
  have h1 : (105 / 100 : ℝ) ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := mul_le_mul Real.exp_one_lt_d9.le (hexp_inv (5 / 100) (by norm_num))
      (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_add] at this; norm_num at this; linarith
  refine ⟨h1, (?_ : (1 / 25 : ℝ) ≤ Real.log (105 / 100)).trans (Real.log_le_log (by norm_num) h1)⟩
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [hexp_inv (1 / 25) (by norm_num)]

private lemma log_log_mul_add_le {k : ℕ} {y c : ℝ} (hk : (1 : ℝ) ≤ k) (hy : 3 ≤ y)
    (hlog : (105 / 100 : ℝ) ≤ Real.log y) (hc0 : 0 < c) (hc4 : c ≤ 4) :
    Real.log (Real.log ((k : ℝ) * (c * y) + 2)) ≤ 3 + (Real.log k + Real.log (Real.log y)) := by
  have hky : 3 ≤ (k : ℝ) * y := by nlinarith
  have h1 : (k : ℝ) * (c * y) + 2 ≤ 6 * k * y := by nlinarith
  have h6 : Real.log (6 : ℝ) ≤ 2 := by simpa using log_le_of_pow27 (n := 2) (by norm_num) (by norm_num)
  have h2 : Real.log ((k : ℝ) * (c * y) + 2) ≤ (3 + Real.log k) * Real.log y := by
    calc Real.log ((k : ℝ) * (c * y) + 2)
        ≤ Real.log (6 * k * y) := Real.log_le_log (by positivity) h1
      _ = Real.log 6 + Real.log k + Real.log y := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 2 + Real.log k + Real.log y := by linarith
      _ ≤ (3 + Real.log k) * Real.log y := by nlinarith [Real.log_nonneg hk]
  have hpos : 0 < Real.log ((k : ℝ) * (c * y) + 2) :=
    Real.log_pos (by nlinarith)
  calc Real.log (Real.log ((k : ℝ) * (c * y) + 2))
      ≤ Real.log ((3 + Real.log k) * Real.log y) := Real.log_le_log hpos h2
    _ = Real.log (3 + Real.log k) + Real.log (Real.log y) :=
        Real.log_mul (by linarith [Real.log_nonneg hk]) (by linarith)
    _ ≤ 3 + (Real.log k + Real.log (Real.log y)) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith [Real.log_nonneg hk] : 0 < 3 + Real.log k)]

private lemma norm_euler_prod_le (k : ℕ) [NeZero k] {s : ℂ} (hs : 0 < s.re) :
    ‖∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ k := by
  rw [norm_prod]
  calc ∏ p ∈ k.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖
      ≤ ∏ p ∈ k.primeFactors, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ by
        have hp' := Nat.prime_of_mem_primeFactors hp
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_natCast_cpow_of_pos hp'.pos]
              gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_lt.le) (by simp; linarith)
          _ ≤ p := by exact_mod_cast hp'.two_le
    _ ≤ k := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (NeZero.pos k) (Nat.prod_primeFactors_dvd k)

private lemma neg_logDeriv_LFunction_eq {k : ℕ} [NeZero k] (ψ : DirichletCharacter ℂ k)
    {s : ℂ} (hs : 1 < s.re) :
    -(deriv (LFunction ψ) s / LFunction ψ s) = LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) s := by
  rw [deriv_LFunction_eq_deriv_LSeries ψ hs, LFunction_eq_LSeries ψ hs,
    LSeries_twist_vonMangoldt_eq ψ hs, neg_div]

private lemma le_norm_LFunction {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) {s : ℂ}
    (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖LFunction χ s‖ := by
  have hmul : LFunction χ s * LSeries (↗χ * ↗μ) s = 1 := by
    rw [LFunction_eq_LSeries χ hs]; exact LSeries.mul_mu_eq_one χ hs
  have hsum : LSeriesSummable (↗χ * ↗μ) s :=
    LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hζsum : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s.re := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have htsum : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re ≤ s.re / (s.re - 1) := by
    have hσ₀ : 0 < s.re := by linarith
    have hσ₁ : 0 < s.re - 1 := by linarith
    have h0 : 0 ≤ ZetaAsymptotics.termTSum s.re := tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) s.re
    rw [ZetaAsymptotics.termTSum_of_lt hs] at h0
    rw [le_div_iff₀ hσ₁]
    have h1 := mul_le_mul_of_nonneg_left (sub_nonneg.mp h0) (mul_nonneg hσ₀.le hσ₁.le)
    field_simp at h1; linarith
  have hM : ‖LSeries (↗χ * ↗μ) s‖ ≤ s.re / (s.re - 1) := by
    have hsh : Summable fun n : ℕ ↦ ‖LSeries.term (↗χ * ↗μ) s (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr hsum.norm
    rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine (norm_tsum_le_tsum_norm hsh).trans ((hsh.tsum_le_tsum (fun n ↦ ?_) hζsum).trans htsum)
    simp only [LSeries.norm_term_eq, Nat.add_one_ne_zero, ↓reduceIte, Pi.mul_apply, norm_mul]
    push_cast; gcongr
    calc ‖χ (n + 1)‖ * ‖(μ (n + 1) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (χ.norm_le_one _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hnorm : ‖LFunction χ s‖ * ‖LSeries (↗χ * ↗μ) s‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hMpos : 0 < ‖LSeries (↗χ * ↗μ) s‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hmul
  rw [eq_comm, ← div_eq_iff hMpos.ne'] at hnorm
  rw [← hnorm, ← one_div_div]
  exact one_div_le_one_div_of_le hMpos hM

private lemma le_norm_LFunction_div_two {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    {s : ℂ} {del : ℝ} (hdel0 : 0 < del) (hdel1 : del ≤ 1) (hre : s.re = 1 + del) :
    del / 2 ≤ ‖LFunction χ s‖ := by
  have h1 := le_norm_LFunction χ (s := s) (by linarith)
  rw [hre] at h1
  refine (?_ : del / 2 ≤ (1 + del - 1) / (1 + del)).trans h1
  rw [add_sub_cancel_left, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith

/-! ### Borel–Carathéodory for logarithmic derivatives -/

private lemma norm_logDeriv_le_of_norm_le {F : ℂ → ℂ} {c z : ℂ} {r₁ r₂ M : ℝ} (h₁ : 0 ≤ r₁)
    (h₁₂ : r₁ < r₂) (hM : 1 ≤ M) (hF : DifferentiableOn ℂ F (ball c r₂))
    (h0 : ∀ w ∈ ball c r₂, F w ≠ 0) (hFM : ∀ w ∈ ball c r₂, ‖F w‖ ≤ M * ‖F c‖)
    (hz : z ∈ closedBall c r₁) :
    ‖deriv F z / F z‖ ≤ 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 * Real.log M := by
  have h₂ : 0 < r₂ := h₁.trans_lt h₁₂
  have hc0 : F c ≠ 0 := h0 c (mem_ball_self h₂)
  have : ContractibleSpace (ball c r₂) := contractibleSpace_ball h₂
  obtain ⟨h₀, hh₀, hexp₀⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (inferInstance : SimplyConnectedSpace (ball c r₂)) isOpen_ball
    (hF.div_const _).continuousOn (by rintro ⟨w, hw, heq⟩; exact div_ne_zero (h0 w hw) hc0 heq)
  let h : ℂ → ℂ := fun w ↦ h₀ w - h₀ c
  have hh : DifferentiableOn ℂ h (ball c r₂) := by
    refine DifferentiableOn.sub_const (fun w hw ↦ ?_) _
    have hgc : ContinuousAt h₀ w := (hh₀ w hw).continuousAt (isOpen_ball.mem_nhds hw)
    have hGc : DifferentiableAt ℂ (fun v ↦ F v / F c) w := ((hF.div_const _) w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    have hs := Complex.hasStrictDerivAt_exp (h₀ w)
    let inv := hs.localInverse Complex.exp (Complex.exp (h₀ w)) (h₀ w) (Complex.exp_ne_zero _)
    have hi : DifferentiableAt ℂ inv (F w / F c) := by
      have hw' : Complex.exp (h₀ w) = F w / F c := hexp₀ hw
      rw [← hw']; exact (hs.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
    have heq : (fun v ↦ inv (F v / F c)) =ᶠ[nhds w] h₀ := by
      filter_upwards [hgc.eventually (hs.eventually_left_inverse (Complex.exp_ne_zero _)),
        isOpen_ball.mem_nhds hw] with v hv hvU
      simpa only [← hexp₀ hvU, Function.comp_apply] using hv
    exact ((hi.comp w hGc).congr_of_eventuallyEq heq.symm).differentiableWithinAt
  have hexp : Set.EqOn (Complex.exp ∘ h) (fun w ↦ F w / F c) (ball c r₂) := fun w hw ↦ by
    have hec : Complex.exp (h₀ c) = 1 := (hexp₀ (mem_ball_self h₂)).trans (div_self hc0)
    simp only [h, Function.comp_apply, Complex.exp_sub, hec, div_one]; exact hexp₀ hw
  have hre : ∀ w ∈ ball c r₂, (h w).re ≤ Real.log M := fun w hw ↦ by
    have hFc : 0 < ‖F c‖ := norm_pos_iff.mpr hc0
    rw [← Real.log_exp (h w).re, ← Complex.norm_exp,
      show Complex.exp (h w) = F w / F c from hexp hw, norm_div]
    exact Real.log_le_log (div_pos (norm_pos_iff.mpr (h0 w hw)) hFc) ((div_le_iff₀ hFc).mpr (hFM w hw))
  have hzb : z ∈ ball c r₂ := closedBall_subset_ball h₁₂ hz
  have hlogh : deriv F z / F z = deriv h z := by
    have hev : (fun w ↦ F w / F c) =ᶠ[nhds z] Complex.exp ∘ h := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw using (hexp hw).symm
    have hFF : logDeriv (fun w ↦ F w / F c) z = logDeriv F z := by
      simp_rw [div_eq_mul_inv]; exact logDeriv_mul_const z _ (inv_ne_zero hc0)
    rw [← logDeriv_apply, ← hFF, (logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_comp Complex.differentiableAt_exp (hh.differentiableAt (isOpen_ball.mem_nhds hzb)),
      Complex.logDeriv_exp, Pi.one_apply, one_mul]
  rw [hlogh]
  set r₃ := (r₁ + r₂) / 2 with hr₃
  set C := 2 * r₃ / (r₂ - r₃) / (r₃ - r₁)
  have hCeq : 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 = C := by
    have : r₂ - r₁ ≠ 0 := by linarith
    simp only [C]
    rw [show r₂ - r₃ = (r₂ - r₁) / 2 by linarith, show r₃ - r₁ = (r₂ - r₁) / 2 by linarith, hr₃]
    field_simp; ring
  have hCpos : 0 < C := by
    have : 0 < r₃ := by linarith
    have : 0 < r₂ - r₃ := by linarith
    have : 0 < r₃ - r₁ := by linarith
    positivity
  rw [hCeq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc : h c = 0 := sub_self _
  have hbc : ∀ w ∈ closedBall c r₃, ‖h w‖ ≤ 2 * (Real.log M + ε / C) * r₃ / (r₂ - r₃) := fun w hw ↦ by
    have hw' : ‖w - c‖ ≤ r₃ := by simpa [dist_eq_norm] using hw
    have hh' : DifferentiableOn ℂ (fun v ↦ h (c + v)) (ball 0 r₂) :=
      hh.comp (by fun_prop) fun v hv ↦ by simpa [mem_ball, dist_eq_norm] using hv
    have hb := Complex.borelCaratheodory (M := Real.log M + ε / C)
      (add_pos_of_nonneg_of_pos (Real.log_nonneg hM) (by positivity)) hh'
      (fun v hv ↦ (hre _ (by simpa [mem_ball, dist_eq_norm] using hv)).trans (le_add_of_nonneg_right (by positivity)))
      (by linarith) (show w - c ∈ ball 0 r₂ by simpa using hw'.trans_lt (by linarith : r₃ < r₂))
    simp only [add_sub_cancel, add_zero, hc, norm_zero, zero_mul, zero_div] at hb
    exact hb.trans (by
      have : 0 < r₂ - ‖w - c‖ := by linarith
      have : 0 ≤ Real.log M + ε / C := add_nonneg (Real.log_nonneg hM) (by positivity)
      have : 0 ≤ r₃ := by linarith
      have : 0 < r₂ - r₃ := by linarith
      gcongr)
  have hsub : closedBall z (r₃ - r₁) ⊆ closedBall c r₃ := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw hz ⊢
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ r₃ := by linarith
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
    (hh.diffContOnCl_ball (hsub.trans (closedBall_subset_ball (by linarith))))
    (fun w hw ↦ hbc w (hsub (sphere_subset_closedBall hw)))).trans (le_of_eq ?_)
  rw [show 2 * (Real.log M + ε / C) * r₃ / (r₂ - r₃) / (r₃ - r₁) = C * (Real.log M + ε / C) by simp only [C]; ring,
    mul_add, mul_div_cancel₀ _ hCpos.ne']

/-! ### Section 1: Truncated partial summation and VK bound on `L(s, χ)` -/

private lemma norm_sum_Icc_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ N := by
  let f : ℕ → ℂ := fun k ↦ χ k
  have h0 : ∑ k ∈ Finset.range N, f k = 0 := by
    rw [← χ.sum_eq_zero_of_ne_one hχ]
    exact Finset.sum_nbij' (fun k ↦ (k : ZMod N)) ZMod.val (by simp)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun k hk ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hk))
      (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
  have hper : ∑ k ∈ Finset.range N, f (k + 1) = 0 := by
    have h1 := Finset.sum_range_succ f N
    have h2 := Finset.sum_range_succ' f N
    have hN : f N = f 0 := by simp [f]
    linear_combination h1 - h2 + h0 + hN
  have hIcc : ∀ m, ∑ k ∈ Finset.Icc 1 m, f k = ∑ k ∈ Finset.range m, f (k + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  change ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ N
  rw [hIcc]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with hn | hn
    · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ χ.norm_le_one _).trans (by
        simp; exact_mod_cast hn.le))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Finset.sum_range_add, hper, zero_add]
      have hsh : ∀ k : ℕ, f (N + k + 1) = f (k + 1) := fun k ↦ by
        change χ ((N + k + 1 : ℕ) : ZMod N) = χ ((k + 1 : ℕ) : ZMod N)
        push_cast; rw [ZMod.natCast_self, zero_add]
      simp_rw [hsh]
      exact ih m (by have := NeZero.pos N; omega)

private lemma exists_LSeries_eq_sum_add {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {X : ℕ} (hX : 1 ≤ X)
    (a : ℂ) {B : ℝ}
    (hB : ∀ t : ℝ, (X : ℝ) ≤ t → ‖(∑ k ∈ Finset.Ioc X ⌊t⌋₊, f k) - a * (t - X)‖ ≤ B) :
    ∃ I : ℂ → ℂ, DifferentiableOn ℂ I {s | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → ‖I s‖ ≤ B * (X : ℝ) ^ (-s.re) / s.re) ∧
      ∀ s : ℂ, 1 < s.re →
        LSeries f s = (∑ n ∈ Finset.Icc 1 X, f n * (n : ℂ) ^ (-s)) +
          a * (X : ℂ) ^ (1 - s) / (s - 1) + s * I s := by
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB X le_rfl)
  let fTail : ℕ → ℂ := fun n ↦ if n ≤ X then 0 else f n
  let S : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Ioc X ⌊t⌋₊, f k
  let A : ℝ → ℂ := fun t ↦ S t - a * (t - X)
  let g : ℝ → ℂ := (Set.Ioi (X : ℝ)).indicator fun _ ↦ (1 : ℂ)
  let F : ℝ → ℂ := fun t ↦ g t * (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, fTail k) - g t * (a * (t - X))
  have hStail : ∀ t : ℝ, (X : ℝ) < t → ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, fTail k = S t := fun t ht ↦ by
    have hXfl : X ≤ ⌊t⌋₊ := Nat.le_floor ht.le
    have hsp : Finset.Icc 1 ⌊t⌋₊ = Finset.Icc 1 X ∪ Finset.Ioc X ⌊t⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp at h1 h2; omega),
      Finset.sum_eq_zero fun k hk ↦ if_pos (Finset.mem_Icc.mp hk).2, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ if_neg (not_le.mpr (Finset.mem_Ioc.mp hk).1)
  have hF (t : ℝ) : ‖F t‖ ≤ B := by
    by_cases ht : t ∈ Set.Ioi (X : ℝ)
    · simpa only [F, g, Set.indicator_of_mem ht, one_mul, hStail t ht] using hB t (Set.mem_Ioi.mp ht).le
    · simpa only [F, g, Set.indicator_of_notMem ht, zero_mul, sub_zero, norm_zero] using hB₀
  let I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (X : ℝ), A t * (t : ℂ) ^ (-(z + 1))
  have hImellin : I = fun z ↦ mellin F (-z) := funext fun z ↦ by
    have hint : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • F t) =
        (Set.Ioi (X : ℝ)).indicator (fun t ↦ A t * (t : ℂ) ^ (-(z + 1))) := funext fun t ↦ by
      rw [show -z - 1 = -(z + 1) by ring]
      by_cases ht : t ∈ Set.Ioi (X : ℝ)
      · simp [F, g, ht, hStail t ht, A, mul_comm, mul_sub]
      · simp only [F, g, Set.indicator_of_notMem ht, zero_mul, sub_zero, smul_zero]
    rw [mellin, hint, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.mpr hXpos.le]
  refine ⟨I, fun z hz ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hImellin]
    refine ((mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1) ?_
      (IsBigO.of_bound B (Eventually.of_forall fun t ↦ by simpa using hF t))
      (by simpa using (show 0 < z.re from hz)) ?_ (by simp)).comp z differentiableAt_id.neg).differentiableWithinAt
    · have hg : LocallyIntegrableOn g (Set.Ici 0) :=
        ((locallyIntegrable_const 1).indicator measurableSet_Ioi).locallyIntegrableOn _
      refine ((locallyIntegrableOn_mul_sum_Icc (m := 1) fTail le_rfl hg).mono_set
        Set.Ioi_subset_Ici_self).sub ?_
      rw [show (fun t : ℝ ↦ g t * (a * (t - X))) = (Set.Ioi (X : ℝ)).indicator fun t : ℝ ↦ a * (t - X) from
        funext fun t ↦ by by_cases ht : t ∈ Set.Ioi (X : ℝ) <;> simp [g, ht]]
      exact ((Continuous.locallyIntegrable (by fun_prop)).indicator measurableSet_Ioi).locallyIntegrableOn _
    · refine EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hXpos)] with t ht
      simp [F, g, not_lt.mpr (Set.mem_Iio.mp ht).le]
  · calc ‖I s‖ ≤ ∫ t in Set.Ioi (X : ℝ), B * t ^ (-s.re - 1) :=
          norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hXpos).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hXpos.trans ht),
                show (-(s + 1)).re = -s.re - 1 by simp; ring]
              exact mul_le_mul_of_nonneg_right (hB t (Set.mem_Ioi.mp ht).le) (Real.rpow_nonneg (hXpos.trans ht).le _))
      _ = B * (X : ℝ) ^ (-s.re) / s.re := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hXpos,
            show -s.re - 1 + 1 = -s.re by ring]; field_simp
  · have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    have hs₁ : s - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hft_le : ∀ n, ‖fTail n‖ ≤ 1 := fun n ↦ by simp only [fTail]; split_ifs <;> [simp; exact hf n]
    have hLsplit : LSeries f s = (∑ n ∈ Finset.Icc 1 X, f n * (n : ℂ) ^ (-s)) + LSeries fTail s := by
      have hsub := (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) hs).tsum_sub
        (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hft_le n) hs)
      have hdiff : ∀ n, LSeries.term f s n - LSeries.term fTail s n =
          if n ∈ Finset.Icc 1 X then f n * (n : ℂ) ^ (-s) else 0 := fun n ↦ by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · by_cases hnX : n ≤ X <;>
            simp [Finset.mem_Icc, LSeries.term_of_ne_zero hn0, fTail, hnX, Nat.one_le_iff_ne_zero.mpr hn0, cpow_neg, div_eq_mul_inv]
      have hds : LSeries f s - LSeries fTail s = ∑ n ∈ Finset.Icc 1 X, f n * (n : ℂ) ^ (-s) := by
        rw [LSeries, LSeries, ← hsub]; simp_rw [hdiff]
        rw [tsum_eq_sum fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        exact Finset.sum_congr rfl fun n hn ↦ if_pos hn
      linear_combination hds
    rw [hLsplit]
    have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖fTail k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), Real.rpow_one, Real.norm_natCast, one_mul]
        exact (Finset.sum_le_sum fun k _ ↦ hft_le k).trans (by simp))
    rw [LSeries_eq_mul_integral' fTail zero_le_one hs hO]
    have hcut : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, fTail k) * (t : ℂ) ^ (-(s + 1)) =
        ∫ t in Set.Ioi (X : ℝ), S t * (t : ℂ) ^ (-(s + 1)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; funext t
      by_cases htX : t ∈ Set.Ioi (X : ℝ)
      · rw [Set.indicator_of_mem (Set.Ioi_subset_Ioi hX1 htX), Set.indicator_of_mem htX, hStail t htX]
      · rw [Set.indicator_of_notMem htX]
        by_cases ht1 : t ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem ht1, Finset.sum_eq_zero fun k hk ↦
            if_pos ((Finset.mem_Icc.mp hk).2.trans (Nat.floor_le_of_le (not_lt.mp htX))), zero_mul]
        · rw [Set.indicator_of_notMem ht1]
    rw [hcut]
    have hA : IntegrableOn (fun t : ℝ ↦ A t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (X : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hXpos).const_mul B).mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hXpos.trans ht),
            show (-(s + 1)).re = -s.re - 1 by simp; ring]
          exact mul_le_mul_of_nonneg_right (hB t (Set.mem_Ioi.mp ht).le) (Real.rpow_nonneg (hXpos.trans ht).le _))
      have hS : Measurable S :=
        (measurable_from_nat (f := fun n ↦ ∑ k ∈ Finset.Ioc X n, f k)).comp Nat.measurable_floor
      exact ((hS.sub (by fun_prop)).aestronglyMeasurable).mul (measurable_ofReal.pow_const _).aestronglyMeasurable
    have hpow1 : IntegrableOn (fun t : ℝ ↦ a * (t : ℂ) ^ (-s)) (Set.Ioi (X : ℝ)) :=
      (integrableOn_Ioi_cpow_of_lt (by simpa using hs) hXpos).const_mul _
    have hpow2 : IntegrableOn (fun t : ℝ ↦ a * (X : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (X : ℝ)) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith) hXpos).const_mul _
    have hpow12 : IntegrableOn (fun t : ℝ ↦ a * (t : ℂ) ^ (-s) - a * (X : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (X : ℝ)) :=
      hpow1.sub hpow2
    have hsplit : ∫ t in Set.Ioi (X : ℝ), S t * (t : ℂ) ^ (-(s + 1)) =
        ∫ t in Set.Ioi (X : ℝ), (A t * (t : ℂ) ^ (-(s + 1)) +
          (a * (t : ℂ) ^ (-s) - a * (X : ℂ) * (t : ℂ) ^ (-(s + 1)))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        have hcp : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
          rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ (ofReal_ne_zero.mpr (hXpos.trans ht).ne'), cpow_one]
        simp only [A, hcp]; ring
    have hmain1 : ∫ t in Set.Ioi (X : ℝ), (t : ℂ) ^ (-s) = (X : ℂ) ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_cpow_of_lt (by simpa using hs) hXpos, show -s + 1 = 1 - s by ring,
        show (1 - s : ℂ) = -(s - 1) by ring, ofReal_natCast]; field_simp
    have hmain2 : ∫ t in Set.Ioi (X : ℝ), (t : ℂ) ^ (-(s + 1)) = (X : ℂ) ^ (-s) / s := by
      rw [integral_Ioi_cpow_of_lt (by simp; linarith) hXpos, show -(s + 1) + 1 = -s by ring, ofReal_natCast]
      field_simp
    have hXcp : (X : ℂ) * (X : ℂ) ^ (-s) = (X : ℂ) ^ (1 - s) := by
      rw [show (1 - s : ℂ) = 1 + (-s) by ring, cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), cpow_one]
    rw [hsplit, integral_add hA hpow12, integral_sub hpow1 hpow2,
      integral_const_mul, integral_const_mul, hmain1, hmain2]
    have hcalc : s * (I s + (a * ((X : ℂ) ^ (1 - s) / (s - 1)) - a * (X : ℂ) * ((X : ℂ) ^ (-s) / s))) =
        a * (X : ℂ) ^ (1 - s) / (s - 1) + s * I s := by
      rw [show a * (X : ℂ) * ((X : ℂ) ^ (-s) / s) = a * (X : ℂ) ^ (1 - s) / s by rw [← hXcp]; ring]
      field_simp; ring
    rw [hcalc]; ring

private lemma norm_LFunction_sub_sum_le_of_ne_one {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hχ : χ ≠ 1) {X : ℕ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re) :
    ‖LFunction χ s - ∑ n ∈ Finset.Icc 1 X, χ n * (n : ℂ) ^ (-s)‖ ≤
      2 * k * ‖s‖ * (X : ℝ) ^ (-s.re) / s.re := by
  have hB : ∀ t : ℝ, (X : ℝ) ≤ t → ‖(∑ m ∈ Finset.Ioc X ⌊t⌋₊, χ m) - 0 * (t - X)‖ ≤ 2 * k := fun t ht ↦ by
    have hXfl : X ≤ ⌊t⌋₊ := Nat.le_floor ht
    have hsp : ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ m = (∑ m ∈ Finset.Icc 1 X, χ m) + ∑ m ∈ Finset.Ioc X ⌊t⌋₊, χ m := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp at h1 h2; omega)]
      congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [zero_mul, sub_zero, show ∑ m ∈ Finset.Ioc X ⌊t⌋₊, χ m =
      (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ m) - ∑ m ∈ Finset.Icc 1 X, χ m by linear_combination -hsp]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_sum_Icc_le hχ ⌊t⌋₊) (norm_sum_Icc_le hχ X)).trans (by ring_nf; rfl))
  obtain ⟨I, hI, hIb, hL⟩ := exists_LSeries_eq_sum_add (f := fun n ↦ χ n) (fun n ↦ χ.norm_le_one n) hX 0 hB
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.Icc 1 X, χ n * (n : ℂ) ^ (-z)
  have hP : DifferentiableOn ℂ P U := DifferentiableOn.fun_sum fun n hn ↦
    (differentiableOn_const _).mul ((differentiableOn_const _).cpow differentiableOn_id.neg
      fun _ _ ↦ Or.inl (by simp; exact Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1))
  have hEq : Set.EqOn (LFunction χ) (fun z ↦ P z + z * I z) U :=
    ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((hP.add (differentiableOn_id.mul hI)).analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp [U]) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
        rw [LFunction_eq_LSeries χ hz, hL z hz]; simp [P])
  rw [show LFunction χ s - P s = s * I s by linear_combination hEq hs, norm_mul]
  calc ‖s‖ * ‖I s‖ ≤ ‖s‖ * (2 * k * (X : ℝ) ^ (-s.re) / s.re) := by gcongr; exact hIb s hs
    _ = 2 * k * ‖s‖ * (X : ℝ) ^ (-s.re) / s.re := by ring

private lemma norm_riemannZeta_sub_sum_le {X : ℕ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 X, (n : ℂ) ^ (-s)‖ ≤
      (X : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * (X : ℝ) ^ (-s.re) / s.re := by
  have hB : ∀ t : ℝ, (X : ℝ) ≤ t → ‖(∑ _m ∈ Finset.Ioc X ⌊t⌋₊, (1 : ℕ → ℂ) _m) - 1 * (t - X)‖ ≤ 1 := fun t ht ↦ by
    have hXfl : X ≤ ⌊t⌋₊ := Nat.le_floor ht
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, one_mul]
    rw [Nat.cast_sub hXfl, show ((⌊t⌋₊ : ℂ) - X) - (t - X) = ((⌊t⌋₊ - t : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le (le_trans (Nat.cast_nonneg X) ht)]⟩
  obtain ⟨I, hI, hIb, hL⟩ := exists_LSeries_eq_sum_add (f := 1) (fun _ ↦ by simp) hX 1 hB
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.Icc 1 X, (n : ℂ) ^ (-z)
  have hP : DifferentiableOn ℂ P U := DifferentiableOn.fun_sum fun n hn ↦
    (differentiableOn_const _).cpow differentiableOn_id.neg
      fun _ _ ↦ Or.inl (by simp; exact Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
  have hXcp : DifferentiableOn ℂ (fun z : ℂ ↦ (X : ℂ) ^ (1 - z)) U :=
    (differentiableOn_const _).cpow ((differentiableOn_const 1).sub differentiableOn_id)
      fun _ _ ↦ Or.inl (by simp; exact Nat.cast_pos.mpr (by omega))
  have hEq : Set.EqOn (LFunctionTrivChar₁ 1) (fun z ↦ (z - 1) * P z + (X : ℂ) ^ (1 - z) + (z - 1) * z * I z) U :=
    ((differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (((((differentiableOn_id.sub_const 1).mul hP).add hXcp).add
        (((differentiableOn_id.sub_const 1).mul differentiableOn_id).mul hI)).analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp [U]) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
        have hz₁ : z - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
        rw [LFunctionTrivChar₁, Function.update_of_ne (sub_ne_zero.mp hz₁), LFunctionTrivChar,
          LFunction_modOne_eq, ← LSeries_one_eq_riemannZeta hz, hL z hz]
        simp only [Pi.one_apply, one_mul, P]; field_simp)
  have hζ : riemannZeta s - P s = (X : ℂ) ^ (1 - s) / (s - 1) + s * I s := by
    have h := hEq hs
    rw [LFunctionTrivChar₁, Function.update_of_ne hs₁, LFunctionTrivChar, LFunction_modOne_eq] at h
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
    field_simp; linear_combination h
  rw [hζ]
  calc ‖(X : ℂ) ^ (1 - s) / (s - 1) + s * I s‖
      ≤ ‖(X : ℂ) ^ (1 - s) / (s - 1)‖ + ‖s * I s‖ := norm_add_le _ _
    _ ≤ (X : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * (1 * (X : ℝ) ^ (-s.re) / s.re) := by
        rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        simp only [sub_re, one_re]; gcongr; exact hIb s hs
    _ = (X : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ * (X : ℝ) ^ (-s.re) / s.re := by ring

private lemma sum_Icc_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m / ((m + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hmpos.ne' (by positivity),
        show (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ by push_cast; field_simp; ring] at h1
      linarith [ih hm1]

private lemma norm_sum_Icc_abel {A B : ℕ} {w : ℕ → ℝ} {a : ℕ → ℂ} {M : ℝ} (hAB : A ≤ B)
    (hw_nn : ∀ m ∈ Finset.Icc A B, 0 ≤ w m) (hw_anti : ∀ m, A ≤ m → m < B → w (m + 1) ≤ w m)
    (hS : ∀ B' ∈ Finset.Icc A B, ‖∑ m ∈ Finset.Icc A B', a m‖ ≤ M) :
    ‖∑ m ∈ Finset.Icc A B, (w m : ℂ) * a m‖ ≤ w A * M := by
  let S : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.Icc A n, a m
  have hid : ∀ n, A ≤ n →
      ∑ m ∈ Finset.Icc A n, (w m : ℂ) * a m =
        (w n : ℂ) * S n + ∑ m ∈ Finset.Ico A n, ((w m - w (m + 1) : ℝ) : ℂ) * S m := fun n hn ↦ by
    induction n with
    | zero => obtain rfl : A = 0 := by omega
              simp [S]
    | succ k ih =>
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simp [S]
      · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Finset.sum_Ico_succ_top (by omega),
          show S (k + 1) = S k + a (k + 1) by simp [S, Finset.sum_Icc_succ_top (by omega)]]
        push_cast; ring
  have htel : w B + ∑ m ∈ Finset.Ico A B, (w m - w (m + 1)) = w A := by
    induction B with
    | zero => obtain rfl : A = 0 := by omega
              simp
    | succ k ih =>
      rcases eq_or_lt_of_le hAB with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega)]
        linarith [ih (by omega) (fun m hm ↦ hw_nn m (Finset.Icc_subset_Icc_right (by omega) hm))
          (fun m h1 h2 ↦ hw_anti m h1 (by omega))
          (fun m hm ↦ hS m (Finset.Icc_subset_Icc_right (by omega) hm))]
  rw [hid B hAB]
  calc ‖(w B : ℂ) * S B + ∑ m ∈ Finset.Ico A B, ((w m - w (m + 1) : ℝ) : ℂ) * S m‖
      ≤ ‖(w B : ℂ) * S B‖ + ∑ m ∈ Finset.Ico A B, ‖((w m - w (m + 1) : ℝ) : ℂ) * S m‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w B * M + ∑ m ∈ Finset.Ico A B, (w m - w (m + 1)) * M := add_le_add
        (by rw [norm_mul, norm_real, Real.norm_of_nonneg (hw_nn B (Finset.right_mem_Icc.mpr hAB))]
            exact mul_le_mul_of_nonneg_left (hS B (Finset.right_mem_Icc.mpr hAB)) (hw_nn B (Finset.right_mem_Icc.mpr hAB)))
        (Finset.sum_le_sum fun m hm ↦ by
          obtain ⟨hAm, hmB⟩ := Finset.mem_Ico.mp hm
          have hd : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hAm hmB)
          rw [norm_mul, norm_real, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (hS m (Finset.mem_Icc.mpr ⟨hAm, hmB.le⟩)) hd)
    _ = w A * M := by rw [← Finset.sum_mul, ← add_mul, htel]

private lemma norm_sum_dyadic_vk_le {C₀ c₀ : ℝ}
    (hvk : ∀ {H : ℝ} {k r A B : ℕ} {u : ℝ},
      1 ≤ k → 16 ≤ H / k → A ≤ B → H ≤ (k : ℝ) * A + r → (k : ℝ) * B + r ≤ 2 * H →
      (H / k) ^ (1 / 2 : ℝ) ≤ |u| →
      C₀ * (Real.log |u| / Real.log (H / k) + 2) ^ 4 *
        (Real.log (Real.log |u| / Real.log (H / k) + 2)) ^ 2 ≤ Real.log (H / k) →
      H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤
        8 * Real.exp (-c₀ * (Real.log (H / k)) ^ 3 /
          ((Real.log |u|) ^ 2 * Real.log (2 + Real.log |u| / Real.log (H / k)))))
    {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) {lo hi : ℕ} {s : ℂ}
    (hlo : 1 ≤ lo) (hhi : hi ≤ 2 * lo) (hM16 : 16 ≤ (lo : ℝ) / k) (hσ : 0 ≤ s.re)
    (hu_ge : ((lo : ℝ) / k) ^ (1 / 2 : ℝ) ≤ |s.im|)
    (hcond : C₀ * (Real.log |s.im| / Real.log ((lo : ℝ) / k) + 2) ^ 4 *
      (Real.log (Real.log |s.im| / Real.log ((lo : ℝ) / k) + 2)) ^ 2 ≤ Real.log ((lo : ℝ) / k)) :
    ‖∑ n ∈ Finset.Ioc lo hi, χ n * (n : ℂ) ^ (-s)‖ ≤
      8 * (k : ℝ) * (lo : ℝ) ^ (1 - s.re) *
        Real.exp (-c₀ * (Real.log ((lo : ℝ) / k)) ^ 3 /
          ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log ((lo : ℝ) / k)))) := by
  have hk1 : 1 ≤ k := NeZero.pos k
  have hlopos : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  set E := Real.exp (-c₀ * (Real.log ((lo : ℝ) / k)) ^ 3 /
    ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log ((lo : ℝ) / k))))
  have hpart : ∑ n ∈ Finset.Ioc lo hi, χ n * (n : ℂ) ^ (-s) =
      ∑ r ∈ Finset.range k, χ r * ∑ n ∈ (Finset.Ioc lo hi).filter (fun n ↦ n % k = r), (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ n % k)
      (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hk1))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(ZMod.natCast_eq_natCast_iff n r k).mpr (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]; exact (Finset.mem_filter.mp hn).2)]
  rw [hpart]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Finset.range k, ‖χ r * ∑ n ∈ (Finset.Ioc lo hi).filter (fun n ↦ n % k = r), (n : ℂ) ^ (-s)‖
      ≤ ∑ _r ∈ Finset.range k, 8 * (lo : ℝ) ^ (1 - s.re) * E := Finset.sum_le_sum fun r hr ↦ by
        have hrk : r < k := Finset.mem_range.mp hr
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one r)).trans ?_
        set S_r := (Finset.Ioc lo hi).filter (fun n ↦ n % k = r)
        by_cases hne : S_r.Nonempty
        · have hdiv : ∀ n ∈ S_r, k * (n / k) + r = n := fun n hn ↦ by
            have := (Finset.mem_filter.mp hn).2; have := Nat.div_add_mod n k; omega
          let A := (S_r.min' hne) / k
          let B := (S_r.max' hne) / k
          have hAB : A ≤ B := Nat.div_le_div_right (Finset.min'_le S_r _ (Finset.max'_mem S_r hne))
          have hmin : k * A + r = S_r.min' hne := hdiv _ (Finset.min'_mem S_r hne)
          have hmax : k * B + r = S_r.max' hne := hdiv _ (Finset.max'_mem S_r hne)
          have hmin_m := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem S_r hne)).1
          have hmax_m := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.max'_mem S_r hne)).1
          have hbij : ∑ n ∈ S_r, (n : ℂ) ^ (-s) = ∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ (-s) :=
            Finset.sum_nbij' (· / k) (fun m ↦ k * m + r)
              (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (Finset.min'_le S_r n hn),
                Nat.div_le_div_right (Finset.le_max' S_r n hn)⟩)
              (fun m hm ↦ by
                obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
                · nlinarith
                · nlinarith
                · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrk])
              hdiv (fun m _ ↦ by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrk, add_zero])
              (fun n hn ↦ by rw [hdiv n hn])
          have hsplit_pow : ∀ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ (-s) =
              (((((k * m + r : ℕ) : ℝ) ^ (-s.re) : ℝ)) : ℂ) * ((k * m + r : ℕ) : ℂ) ^ (((-s.im : ℝ) : ℂ) * I) := fun m hm ↦ by
            have hAm := (Finset.mem_Icc.mp hm).1
            have hne0 : (((k * m + r : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
            rw [show -s = ((-s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp,
              Complex.cpow_add _ _ hne0]
            congr 1; rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]
          rw [hbij, Finset.sum_congr rfl hsplit_pow]
          have hA_ge : (lo : ℝ) ≤ (k : ℝ) * A + r := by exact_mod_cast (show lo ≤ k * A + r by omega)
          have hB_le : (k : ℝ) * B + r ≤ 2 * (lo : ℝ) := by exact_mod_cast (show k * B + r ≤ 2 * lo by omega)
          refine (norm_sum_Icc_abel hAB (w := fun m ↦ ((k * m + r : ℕ) : ℝ) ^ (-s.re))
            (M := 8 * (lo : ℝ) * E) (fun _ _ ↦ by positivity)
            (fun m hAm _ ↦ Real.rpow_le_rpow_of_nonpos
              (by have : (A : ℝ) ≤ m := by exact_mod_cast hAm
                  push_cast; nlinarith)
              (by push_cast; linarith) (by linarith))
            (fun B' hB' ↦ by
              obtain ⟨hAB', hB'B⟩ := Finset.mem_Icc.mp hB'
              have hv := hvk (H := (lo : ℝ)) (k := k) (r := r) (A := A) (B := B') (u := -s.im)
                hk1 hM16 hAB' hA_ge (by have : (B' : ℝ) ≤ B := by exact_mod_cast hB'B
                                        nlinarith)
                (by simpa [abs_neg] using hu_ge) (by simpa [abs_neg] using hcond)
              simp only [abs_neg] at hv
              have hmul := mul_le_mul_of_nonneg_left hv hlopos.le
              rw [← mul_assoc, mul_inv_cancel₀ hlopos.ne', one_mul] at hmul
              linarith)).trans ?_
          have hwA : ((k * A + r : ℕ) : ℝ) ^ (-s.re) ≤ (lo : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos hlopos (by push_cast; exact hA_ge) (by linarith)
          calc ((k * A + r : ℕ) : ℝ) ^ (-s.re) * (8 * (lo : ℝ) * E)
              ≤ (lo : ℝ) ^ (-s.re) * (8 * (lo : ℝ) * E) := by gcongr
            _ = 8 * (lo : ℝ) ^ (1 - s.re) * E := by
                rw [show (1 - s.re : ℝ) = -s.re + 1 by ring, Real.rpow_add hlopos, Real.rpow_one]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
    _ = 8 * (k : ℝ) * (lo : ℝ) ^ (1 - s.re) * E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma exists_vk_threshold (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ T₁ : ℝ, 16 ≤ T₁ ∧ ∀ t M : ℝ, T₁ ≤ t →
      (1 / 2) * Real.exp ((Real.log t) ^ (6 / 7 : ℝ)) ≤ M → M ≤ t ^ 2 →
      16 ≤ M ∧
      C₀ * (Real.log t / Real.log M + 2) ^ 4 * (Real.log (Real.log t / Real.log M + 2)) ^ 2 ≤ Real.log M ∧
      (Real.log t) ^ (-(6 / 7 : ℝ)) * Real.log M ≤
        c₀ * (Real.log M) ^ 3 / ((Real.log t) ^ 2 * Real.log (2 + Real.log t / Real.log M)) := by
  set A := max (max (1000 : ℝ) (16 * C₀)) (16 / c₀)
  refine ⟨max 16 (Real.exp ((100 * A) ^ (7 : ℕ))), le_max_left _ _, fun t M ht hMlo _ ↦ ?_⟩
  have hA : 1000 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have htpos : 0 < t := by linarith [le_max_left (16 : ℝ) (Real.exp ((100 * A) ^ (7 : ℕ)))]
  set Lt := Real.log t
  have hL_ge : (100 * A) ^ (7 : ℕ) ≤ Lt := (Real.le_log_iff_exp_le htpos).mpr ((le_max_right _ _).trans ht)
  have hLpos : 0 < Lt := lt_of_lt_of_le (by positivity) hL_ge
  set u := Lt ^ (1 / 7 : ℝ)
  have hu_ge : 100 * A ≤ u := by
    calc 100 * A = ((100 * A) ^ (7 : ℝ)) ^ (1 / 7 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ u := Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hL_ge) (by norm_num)
  have hu_pos : 0 < u := by linarith
  have hLp6 : Lt ^ (6 / 7 : ℝ) = u ^ 6 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have hLp7 : Lt = u ^ 7 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMlo
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hM_log_ge : (1 / 2) * u ^ 6 ≤ Real.log M := by
    have h1 := Real.log_le_log (by positivity) (hLp6 ▸ hMlo)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h1
    have : (8 : ℝ) ≤ u ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ u) 6)
    linarith
  have hlogM_pos : 0 < Real.log M := by
    have : 0 < u ^ 6 := by positivity
    linarith
  have hM16 : 16 ≤ M := (Real.log_le_log_iff (by norm_num) hMpos).mp (by
    have h16 : Real.log (16 : ℝ) ≤ 4 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num; linarith
    have : (8 : ℝ) ≤ u ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ u) 6)
    linarith)
  set lam := Lt / Real.log M
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam2_le : lam + 2 ≤ 3 * u := by
    have hlam : lam ≤ 2 * u := (div_le_iff₀ hlogM_pos).mpr (by
      rw [hLp7]; calc u ^ 7 = (2 * u) * ((1 / 2) * u ^ 6) := by ring
        _ ≤ (2 * u) * Real.log M := by gcongr)
    linarith
  have hlog_lam2_le : Real.log (lam + 2) ≤ u ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) * 3 ^ (1 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
      have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by simp)
      calc 4 * (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 12 := by linarith
        _ = ((12 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ u ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    calc Real.log (lam + 2) ≤ (lam + 2) ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div (by linarith) (by norm_num)
      _ = 4 * (lam + 2) ^ (1 / 4 : ℝ) := by ring
      _ ≤ 4 * (3 * u) ^ (1 / 4 : ℝ) := by gcongr
      _ = (4 * 3 ^ (1 / 4 : ℝ)) * u ^ (1 / 4 : ℝ) := by rw [Real.mul_rpow (by norm_num) hu_pos.le]; ring
      _ ≤ u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by gcongr
      _ = u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
  refine ⟨hM16, ?_, ?_⟩
  · have hC₀_le : 162 * C₀ ≤ u := by
      have : 16 * C₀ ≤ A := (le_max_right (1000 : ℝ) (16 * C₀)).trans (le_max_left _ (16 / c₀))
      linarith
    have h2 : (Real.log (lam + 2)) ^ 2 ≤ u :=
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_lam2_le 2).trans
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num)
    calc C₀ * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2
        ≤ C₀ * (3 * u) ^ 4 * u := by gcongr
      _ = (162 * C₀) * ((1 / 2) * u ^ 5) := by ring
      _ ≤ u * ((1 / 2) * u ^ 5) := by gcongr
      _ = (1 / 2) * u ^ 6 := by ring
      _ ≤ Real.log M := hM_log_ge
  · have hlog2lam_pos : 0 < Real.log (2 + lam) := Real.log_pos (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have h4 : Real.log (2 + lam) ≤ u := (by rwa [add_comm] : Real.log (2 + lam) ≤ u ^ (1 / 2 : ℝ)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by simp))
    have hsq : (1 / 4) * u ^ 12 ≤ (Real.log M) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hM_log_ge 2; linarith [show ((1 / 2) * u ^ 6) ^ 2 = (1 / 4) * u ^ 12 by ring]
    have h7 : 4 ≤ c₀ * u ^ 3 := by
      have hu3 : u ≤ u ^ 3 := by
        calc u = u * 1 * 1 := by ring
          _ ≤ u * u * u := by gcongr <;> linarith
          _ = u ^ 3 := by ring
      have : 16 / c₀ ≤ u ^ 3 := (le_max_right _ _).trans (by linarith)
      have := (div_le_iff₀ hc₀).mp this; linarith
    have hkey : Lt ^ (-(6 / 7 : ℝ)) * (Lt ^ 2 * Real.log (2 + lam)) ≤ c₀ * (Real.log M) ^ 2 := by
      rw [Real.rpow_neg hLpos.le, hLp6, hLp7]
      calc (u ^ 6)⁻¹ * ((u ^ 7) ^ 2 * Real.log (2 + lam))
          = u ^ 8 * Real.log (2 + lam) := by field_simp
        _ ≤ u ^ 8 * u := by gcongr
        _ = (1 / 4) * (4 * u ^ 9) := by ring
        _ ≤ (1 / 4) * ((c₀ * u ^ 3) * u ^ 9) := by gcongr
        _ = c₀ * ((1 / 4) * u ^ 12) := by ring
        _ ≤ c₀ * (Real.log M) ^ 2 := by gcongr
    calc Lt ^ (-(6 / 7 : ℝ)) * Real.log M * (Lt ^ 2 * Real.log (2 + lam))
        = (Lt ^ (-(6 / 7 : ℝ)) * (Lt ^ 2 * Real.log (2 + lam))) * Real.log M := by ring
      _ ≤ (c₀ * (Real.log M) ^ 2) * Real.log M := by gcongr
      _ = c₀ * (Real.log M) ^ 3 := by ring

private lemma norm_sum_Ioc_le_dyadic {g : ℕ → ℂ} {a b : ℕ} {B : ℝ} (ha : 1 ≤ a) (hB : 0 ≤ B)
    (hblock : ∀ lo hi : ℕ, a ≤ lo → hi ≤ b → hi ≤ 2 * lo → ‖∑ n ∈ Finset.Ioc lo hi, g n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc a b, g n‖ ≤ ((Nat.log 2 b + 1 : ℕ) : ℝ) * B := by
  have hrec : ∀ n c : ℕ, a ≤ c → c ≤ b → c ≤ a * 2 ^ n → ‖∑ m ∈ Finset.Ioc a c, g m‖ ≤ (n : ℝ) * B := fun n ↦ by
    induction n with
    | zero =>
      intro c hac _ hca
      obtain rfl : c = a := by omega
      simp
    | succ n ih =>
      intro c hac hcb hc
      by_cases hle : c ≤ a * 2 ^ n
      · exact (ih c hac hcb hle).trans (by push_cast; linarith)
      · have hlo_ge : a ≤ a * 2 ^ n := Nat.le_mul_of_pos_right a (by positivity)
        rw [← Finset.sum_Ioc_consecutive g hlo_ge (by omega)]
        exact (norm_add_le _ _).trans ((add_le_add (ih _ hlo_ge (by omega) le_rfl)
          (hblock _ c hlo_ge hcb (by rw [pow_succ'] at hc; linarith))).trans
          (by push_cast; linarith))
  by_cases hab : b ≤ a
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hab), Finset.sum_empty, norm_zero]; positivity
  · exact hrec (Nat.log 2 b + 1) b (by omega) le_rfl
      ((Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b).le.trans (Nat.le_mul_of_pos_left _ ha))

private lemma norm_LFunction_vk_large {C₀ c₀ T₁ : ℝ}
    (hvk : ∀ {H : ℝ} {k r A B : ℕ} {u : ℝ},
      1 ≤ k → 16 ≤ H / k → A ≤ B → H ≤ (k : ℝ) * A + r → (k : ℝ) * B + r ≤ 2 * H →
      (H / k) ^ (1 / 2 : ℝ) ≤ |u| →
      C₀ * (Real.log |u| / Real.log (H / k) + 2) ^ 4 *
        (Real.log (Real.log |u| / Real.log (H / k) + 2)) ^ 2 ≤ Real.log (H / k) →
      H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤
        8 * Real.exp (-c₀ * (Real.log (H / k)) ^ 3 /
          ((Real.log |u|) ^ 2 * Real.log (2 + Real.log |u| / Real.log (H / k)))))
    (hT₁16 : 16 ≤ T₁)
    (hT₁ : ∀ t M : ℝ, T₁ ≤ t → (1 / 2) * Real.exp ((Real.log t) ^ (6 / 7 : ℝ)) ≤ M → M ≤ t ^ 2 →
      16 ≤ M ∧
      C₀ * (Real.log t / Real.log M + 2) ^ 4 * (Real.log (Real.log t / Real.log M + 2)) ^ 2 ≤ Real.log M ∧
      (Real.log t) ^ (-(6 / 7 : ℝ)) * Real.log M ≤
        c₀ * (Real.log M) ^ 3 / ((Real.log t) ^ 2 * Real.log (2 + Real.log t / Real.log M)))
    {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hψ_case : ψ ≠ 1 ∨ m = 1)
    {s : ℂ} (htT₁ : T₁ ≤ |s.im|) (hσ_34 : 3 / 4 ≤ s.re)
    (hσ_vk : 1 - (Real.log |s.im|) ^ (-(6 / 7 : ℝ)) ≤ s.re) (hσ_two : s.re ≤ 2) :
    ‖LFunction ψ s‖ ≤ 200 * (m : ℝ) ^ 2 * Real.log (m * |s.im| + 2) := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have ht16 : 16 ≤ |s.im| := hT₁16.trans htT₁
  have htpos : 0 < |s.im| := by linarith
  have hLpos : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hlogm1 : 1 ≤ Real.log ((m : ℝ) * |s.im| + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by nlinarith [Real.exp_one_lt_d9])
  set X := ⌊(m : ℝ) * |s.im| ^ 2⌋₊
  have hX_real_ge : (1 / 2) * ((m : ℝ) * |s.im| ^ 2) ≤ (X : ℝ) := by
    nlinarith [Nat.lt_floor_add_one ((m : ℝ) * |s.im| ^ 2)]
  have hX_le : (X : ℝ) ≤ (m : ℝ) * |s.im| ^ 2 := Nat.floor_le (by positivity)
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by nlinarith)
  have hlogX_le : Real.log (X : ℝ) ≤ 2 * Real.log (m * |s.im| + 2) := by
    calc Real.log (X : ℝ) ≤ Real.log (((m : ℝ) * |s.im| + 2) ^ 2) :=
          Real.log_le_log (by positivity) (hX_le.trans (by nlinarith))
      _ = 2 * Real.log (m * |s.im| + 2) := by rw [Real.log_pow]; norm_num
  have htrunc : ‖LFunction ψ s - ∑ n ∈ Finset.Icc 1 X, ψ n * (n : ℂ) ^ (-s)‖ ≤ 20 * (m : ℝ) := by
    have hnorm_s : ‖s‖ ≤ 2 * |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith)] at this; linarith
    have hXpow : (X : ℝ) ^ (-s.re) ≤ 2 * (m : ℝ) ^ (-(3 / 4 : ℝ)) * |s.im| ^ (-(3 / 2 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans (by simp)
      calc (X : ℝ) ^ (-s.re) ≤ (X : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by linarith)
        _ ≤ ((1 / 2) * ((m : ℝ) * |s.im| ^ 2)) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_real_ge (by norm_num)
        _ = (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (m : ℝ) ^ (-(3 / 4 : ℝ)) * |s.im| ^ (-(3 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast |s.im| 2, ← Real.rpow_mul htpos.le]; norm_num; ring
        _ ≤ 2 * (m : ℝ) ^ (-(3 / 4 : ℝ)) * |s.im| ^ (-(3 / 2 : ℝ)) := by gcongr
    have hm_pow : (m : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ m := by
      simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hm_real (by norm_num)) (by positivity : (0 : ℝ) ≤ m)
    have ht_pow : |s.im| * |s.im| ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      rw [show |s.im| * |s.im| ^ (-(3 / 2 : ℝ)) = |s.im| ^ (1 + -(3 / 2 : ℝ)) by rw [Real.rpow_add htpos, Real.rpow_one]]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rcases hψ_case with hψne | rfl
    · refine (norm_LFunction_sub_sum_le_of_ne_one hψne hX1 (by linarith)).trans ?_
      calc 2 * (m : ℝ) * ‖s‖ * (X : ℝ) ^ (-s.re) / s.re
          ≤ 2 * (m : ℝ) * (2 * |s.im|) * (2 * (m : ℝ) ^ (-(3 / 4 : ℝ)) * |s.im| ^ (-(3 / 2 : ℝ))) / (3 / 4) := by gcongr
        _ = (32 / 3) * ((m : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ))) * (|s.im| * |s.im| ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ (32 / 3) * (m : ℝ) * 1 := by gcongr
        _ ≤ 20 * (m : ℝ) := by linarith
    · obtain rfl : ψ = 1 := Subsingleton.elim _ _
      rw [LFunction_modOne_eq, show ∑ n ∈ Finset.Icc 1 X, (1 : DirichletCharacter ℂ 1) n * (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Icc 1 X, (n : ℂ) ^ (-s) from Finset.sum_congr rfl fun n _ ↦ by simp [Subsingleton.elim (n : ZMod 1) 1]]
      have hs₁ : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at ht16; linarith
      have hs1_ge : |s.im| ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
      refine (norm_riemannZeta_sub_sum_le hX1 (by linarith) hs₁).trans ?_
      have hpole : (X : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 1 := by
        calc (X : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ (X : ℝ) ^ (1 / 4 : ℝ) / |s.im| := by
              gcongr; exact_mod_cast hX1; linarith
          _ ≤ (|s.im| ^ 2) ^ (1 / 4 : ℝ) / |s.im| := by gcongr; simpa using hX_le
          _ = |s.im| ^ (1 / 2 : ℝ) / |s.im| := by rw [← Real.rpow_natCast |s.im| 2, ← Real.rpow_mul htpos.le]; norm_num
          _ ≤ 1 := (div_le_one htpos).mpr ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by simp))
      have htail : ‖s‖ * (X : ℝ) ^ (-s.re) / s.re ≤ 6 := by
        have hXp' : (X : ℝ) ^ (-s.re) ≤ 2 * |s.im| ^ (-(3 / 2 : ℝ)) := by simpa using hXpow
        calc ‖s‖ * (X : ℝ) ^ (-s.re) / s.re ≤ (2 * |s.im|) * (2 * |s.im| ^ (-(3 / 2 : ℝ))) / (3 / 4) := by gcongr
          _ = (16 / 3) * (|s.im| * |s.im| ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ 6 := by nlinarith
      push_cast; linarith
  set N₀ := min X ⌊(m : ℝ) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ))⌋₊
  have hN₀_ge_1 : 1 ≤ N₀ := le_min hX1 (Nat.le_floor (by
    push_cast; nlinarith [Real.one_le_exp (by positivity : 0 ≤ (Real.log |s.im|) ^ (6 / 7 : ℝ))]))
  have hhead : ‖∑ n ∈ Finset.Icc 1 N₀, ψ n * (n : ℂ) ^ (-s)‖ ≤ 9 * (m : ℝ) * Real.log (m * |s.im| + 2) := by
    have hN₀_pow : (N₀ : ℝ) ^ (1 - s.re) ≤ 3 * (m : ℝ) := by
      by_cases h1s : 0 ≤ 1 - s.re
      · calc (N₀ : ℝ) ^ (1 - s.re)
            ≤ ((m : ℝ) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ))) ^ (1 - s.re) :=
              Real.rpow_le_rpow (by positivity)
                ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))) h1s
          _ = (m : ℝ) ^ (1 - s.re) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ) * (1 - s.re)) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
          _ ≤ (m : ℝ) * Real.exp 1 := mul_le_mul
              ((Real.rpow_le_rpow_of_exponent_le hm_real (by linarith : 1 - s.re ≤ 1)).trans (by simp))
              (Real.exp_le_exp.mpr (by
                have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - s.re ≤ (Real.log |s.im|) ^ (-(6 / 7 : ℝ)))
                  (by positivity : 0 ≤ (Real.log |s.im|) ^ (6 / 7 : ℝ))
                rwa [← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero] at hmul))
              (by positivity) (by positivity)
          _ ≤ 3 * (m : ℝ) := by nlinarith [Real.exp_one_lt_d9]
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀_ge_1) (le_of_not_ge h1s)).trans (by linarith)
    calc ‖∑ n ∈ Finset.Icc 1 N₀, ψ n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N₀, (3 * (m : ℝ)) * (n : ℝ)⁻¹ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
          refine (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one n)).trans ?_
          rw [show (-s.re : ℝ) = (1 - s.re) + (-1) by ring, Real.rpow_add (by positivity), Real.rpow_neg_one]
          gcongr
          by_cases h1s : 0 ≤ 1 - s.re
          · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) h1s).trans hN₀_pow
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (le_of_not_ge h1s)).trans (by linarith))
      _ = 3 * (m : ℝ) * ∑ n ∈ Finset.Icc 1 N₀, (n : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (m : ℝ) * (1 + Real.log N₀) := by gcongr; exact sum_Icc_inv_le N₀ hN₀_ge_1
      _ ≤ 9 * (m : ℝ) * Real.log (m * |s.im| + 2) := by
          have hlogN₀ : Real.log N₀ ≤ 2 * Real.log (m * |s.im| + 2) :=
            (Real.log_le_log (by positivity) (Nat.cast_le.mpr (min_le_left _ _))).trans hlogX_le
          nlinarith only [hm_real, hlogN₀, hlogm1]
  have hbody : ‖∑ n ∈ Finset.Ioc N₀ X, ψ n * (n : ℂ) ^ (-s)‖ ≤ 150 * (m : ℝ) ^ 2 * Real.log (m * |s.im| + 2) := by
    by_cases hNX : X ≤ N₀
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hNX), Finset.sum_empty, norm_zero]; positivity
    · have hN₀_lb : (1 / 2) * (m : ℝ) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ)) ≤ (N₀ : ℝ) := by
        rw [show N₀ = ⌊(m : ℝ) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ))⌋₊ from min_eq_right (by omega)]
        have h1 : (1 : ℝ) ≤ (Real.log |s.im|) ^ (6 / 7 : ℝ) := Real.one_le_rpow
          ((Real.le_log_iff_exp_le htpos).mpr (by linarith [Real.exp_one_lt_d9])) (by norm_num)
        have hexp2 : 2 ≤ Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ)) :=
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr h1)
        nlinarith [Nat.lt_floor_add_one ((m : ℝ) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ)))]
      have hdyad := norm_sum_Ioc_le_dyadic (g := fun n ↦ ψ n * (n : ℂ) ^ (-s)) (a := N₀) (b := X)
        (B := 8 * (m : ℝ) ^ 2) hN₀_ge_1 (by positivity) fun lo hi hlo_ge hhi_le hhi_2lo ↦ by
        by_cases hloh : hi ≤ lo
        · rw [Finset.Ioc_eq_empty (not_lt.mpr hloh), Finset.sum_empty, norm_zero]; positivity
        · set M := (lo : ℝ) / m
          have hMlo : (1 / 2) * Real.exp ((Real.log |s.im|) ^ (6 / 7 : ℝ)) ≤ M :=
            (le_div_iff₀ (by positivity)).mpr (by
              have : (N₀ : ℝ) ≤ lo := by exact_mod_cast hlo_ge
              linarith)
          have hMhi : M ≤ |s.im| ^ 2 :=
            (div_le_iff₀ (by positivity)).mpr (by
              have : (lo : ℝ) ≤ X := by exact_mod_cast (by omega : lo ≤ X)
              linarith)
          obtain ⟨hM16, hcond, hsave⟩ := hT₁ |s.im| M htT₁ hMlo hMhi
          have hu_ge : M ^ (1 / 2 : ℝ) ≤ |s.im| :=
            (Real.rpow_le_rpow (by positivity) hMhi (by norm_num)).trans
              (by rw [← Real.rpow_natCast |s.im| 2, ← Real.rpow_mul htpos.le]; norm_num)
          refine (norm_sum_dyadic_vk_le hvk ψ (hN₀_ge_1.trans hlo_ge) hhi_2lo hM16 (by linarith) hu_ge hcond).trans ?_
          have hMpos : 0 < M := by linarith
          have hM_can : M ^ (1 - s.re) * Real.exp (-c₀ * (Real.log M) ^ 3 /
              ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log M))) ≤ 1 := by
            rw [Real.rpow_def_of_pos hMpos, ← Real.exp_add]
            apply Real.exp_le_one_iff.mpr
            have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 - s.re ≤ (Real.log |s.im|) ^ (-(6 / 7 : ℝ)))
              (Real.log_nonneg (by linarith : 1 ≤ M))
            rw [mul_comm (Real.log M), show -c₀ * (Real.log M) ^ 3 /
              ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log M)) =
              -(c₀ * (Real.log M) ^ 3 / ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log M))) by ring]
            linarith
          have hlo_eq : (lo : ℝ) = (m : ℝ) * M := by simp only [M]; field_simp
          have hm_p : (m : ℝ) ^ (1 - s.re) ≤ m :=
            (Real.rpow_le_rpow_of_exponent_le hm_real (by linarith : 1 - s.re ≤ 1)).trans (by simp)
          set E' := Real.exp (-c₀ * (Real.log M) ^ 3 /
            ((Real.log |s.im|) ^ 2 * Real.log (2 + Real.log |s.im| / Real.log M)))
          calc 8 * (m : ℝ) * (lo : ℝ) ^ (1 - s.re) * E'
              = 8 * (m : ℝ) * ((m : ℝ) ^ (1 - s.re) * (M ^ (1 - s.re) * E')) := by
                rw [hlo_eq, Real.mul_rpow (by positivity) hMpos.le]; ring
            _ ≤ 8 * (m : ℝ) * ((m : ℝ) * 1) := by gcongr
            _ = 8 * (m : ℝ) ^ 2 := by ring
      have hlogX : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 18 * Real.log (m * |s.im| + 2) := by
        have h1 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
          rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
        push_cast; nlinarith [Real.log_two_gt_d9, h1, hlogX_le, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      nlinarith [hdyad, hlogX, sq_nonneg (m : ℝ)]
  have hsp : ∑ n ∈ Finset.Icc 1 X, ψ n * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 N₀, ψ n * (n : ℂ) ^ (-s)) + ∑ n ∈ Finset.Ioc N₀ X, ψ n * (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp at h1 h2; omega)]
    congr 1; ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_real]
  calc ‖LFunction ψ s‖
      = ‖(LFunction ψ s - ∑ n ∈ Finset.Icc 1 X, ψ n * (n : ℂ) ^ (-s)) +
          ((∑ n ∈ Finset.Icc 1 N₀, ψ n * (n : ℂ) ^ (-s)) + ∑ n ∈ Finset.Ioc N₀ X, ψ n * (n : ℂ) ^ (-s))‖ := by
        rw [← hsp]; ring_nf
    _ ≤ ‖LFunction ψ s - ∑ n ∈ Finset.Icc 1 X, ψ n * (n : ℂ) ^ (-s)‖ +
          (‖∑ n ∈ Finset.Icc 1 N₀, ψ n * (n : ℂ) ^ (-s)‖ + ‖∑ n ∈ Finset.Ioc N₀ X, ψ n * (n : ℂ) ^ (-s)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 20 * (m : ℝ) + (9 * (m : ℝ) * Real.log (m * |s.im| + 2) + 150 * (m : ℝ) ^ 2 * Real.log (m * |s.im| + 2)) := by gcongr
    _ ≤ 200 * (m : ℝ) ^ 2 * Real.log (m * |s.im| + 2) := by nlinarith only [hmm, hm_real, hlogm1]

private lemma norm_LFunction_vk_bound :
    ∃ C_vk : ℝ, 0 < C_vk ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (s : ℂ),
      2 ≤ |s.im| → 1 / 2 ≤ s.re → 1 - (Real.log |s.im|) ^ (-(6 / 7 : ℝ)) ≤ s.re → s.re ≤ 2 →
      ‖LFunction χ s‖ ≤ C_vk * (k : ℝ) ^ 2 * Real.log (k * |s.im| + 2) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hvk⟩ := Erdos408.Analytic.VKExpSum.norm_sum_Icc_cpow_vk
  obtain ⟨T₁, hT₁16, hT₁⟩ := exists_vk_threshold C₀ c₀ hC₀ hc₀
  set T₂ := max T₁ (Real.exp (4 ^ (7 / 6 : ℝ)))
  refine ⟨max (4 * (T₂ + 3)) 200, by positivity, fun k _ χ s ht2 hσ_half hσ_vk hσ_two ↦ ?_⟩
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hlog_ge : 1 ≤ Real.log ((k : ℝ) * |s.im| + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by nlinarith [Real.exp_one_lt_d9])
  have hs₁ : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at ht2; linarith
  by_cases htsmall : |s.im| ≤ T₂
  · have hns : ‖s‖ / s.re ≤ 1 + 2 * |s.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith)] at h
      rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg s.im]
    have hpoly : ‖LFunction χ s‖ ≤ 4 * (k : ℝ) * (|s.im| + 3) := by
      rcases eq_or_ne χ 1 with rfl | hχ
      · rw [← LFunctionTrivChar, LFunctionTrivChar_eq_mul_riemannZeta hs₁, norm_mul]
        have hζ1 := norm_riemannZeta_sub_sum_le (X := 1) le_rfl (by linarith) hs₁
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, Real.one_rpow, mul_one] at hζ1
        have h1s : 1 ≤ ‖s - 1‖ := by have := abs_im_le_norm (s - 1); simp at this; linarith
        have hζ : ‖riemannZeta s‖ ≤ 4 * (|s.im| + 3) := by
          have := norm_sub_norm_le (riemannZeta s) 1
          rw [norm_one] at this
          have : 1 / ‖s - 1‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact h1s
          linarith
        exact (mul_le_mul (norm_euler_prod_le k (by linarith)) hζ (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
      · have hL1 := norm_LFunction_sub_sum_le_of_ne_one hχ (X := 1) le_rfl (by linarith)
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_cpow, mul_one, Real.one_rpow] at hL1
        have := norm_sub_norm_le (LFunction χ s) (χ 1)
        have hχ1 : ‖χ 1‖ ≤ 1 := χ.norm_le_one 1
        rw [show 2 * (k : ℝ) * ‖s‖ / s.re = 2 * k * (‖s‖ / s.re) by ring] at hL1
        nlinarith
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc ‖LFunction χ s‖ ≤ 4 * (k : ℝ) * (|s.im| + 3) := hpoly
      _ ≤ 4 * (k : ℝ) * (T₂ + 3) := by gcongr
      _ = (4 * (T₂ + 3)) * (k : ℝ) * 1 := by ring
      _ ≤ max (4 * (T₂ + 3)) 200 * (k : ℝ) ^ 2 * Real.log (k * |s.im| + 2) := by
          gcongr; exact le_max_left _ _
  · push Not at htsmall
    have htT₁ : T₁ ≤ |s.im| := (le_max_left _ _).trans htsmall.le
    have hL_ge : 4 ^ (7 / 6 : ℝ) ≤ Real.log |s.im| :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans htsmall.le)
    have hLpos : 0 < Real.log |s.im| := lt_of_lt_of_le (by positivity) hL_ge
    have hL_neg_le : (Real.log |s.im|) ^ (-(6 / 7 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hLpos.le, inv_le_comm₀ (by positivity) (by norm_num),
        show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num,
        show (4 : ℝ) = (4 ^ (7 / 6 : ℝ)) ^ (6 / 7 : ℝ) by rw [← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) hL_ge (by norm_num)
    have hσ_34 : 3 / 4 ≤ s.re := by linarith
    rcases eq_or_ne χ 1 with rfl | hχ
    · rw [← LFunctionTrivChar, LFunctionTrivChar_eq_mul_riemannZeta hs₁, norm_mul]
      have hζ := norm_LFunction_vk_large hvk hT₁16 hT₁ (1 : DirichletCharacter ℂ 1) (Or.inr rfl)
        htT₁ hσ_34 hσ_vk hσ_two
      rw [LFunction_modOne_eq] at hζ
      have hlog1_nn : 0 ≤ Real.log ((1 : ℕ) * |s.im| + 2) := Real.log_nonneg (by push_cast; linarith)
      have hlog_mono : Real.log ((1 : ℕ) * |s.im| + 2) ≤ Real.log (k * |s.im| + 2) :=
        Real.log_le_log (by positivity) (by push_cast; nlinarith)
      calc ‖∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
          ≤ (k : ℝ) * (200 * (1 : ℝ) ^ 2 * Real.log ((1 : ℕ) * |s.im| + 2)) :=
            mul_le_mul (norm_euler_prod_le k (by linarith)) (by simpa using hζ) (norm_nonneg _) (by positivity)
        _ ≤ (k : ℝ) * (200 * (k : ℝ) * Real.log (k * |s.im| + 2)) := by
            gcongr; nlinarith
        _ = 200 * (k : ℝ) ^ 2 * Real.log (k * |s.im| + 2) := by ring
        _ ≤ max (4 * (T₂ + 3)) 200 * (k : ℝ) ^ 2 * Real.log (k * |s.im| + 2) := by gcongr; exact le_max_right _ _
    · exact (norm_LFunction_vk_large hvk hT₁16 hT₁ χ (Or.inl hχ) htT₁ hσ_34 hσ_vk hσ_two).trans
        (by gcongr; exact le_max_right _ _)

/-! ### Section 2: Landau's lemma and the 3-4-1 inequality -/

private lemma re_logDeriv_canonicalFactor_zero {R₁ : ℝ} {u : ℂ} (hR₁ : 0 < R₁) (hu : u ≠ 0) :
    (logDeriv (canonicalFactor R₁ u) 0).re = u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) := by
  have hcf : HasDerivAt (canonicalFactor R₁ u)
      ((-conj u * ((R₁ : ℂ) * ((0 : ℂ) - u)) - ((R₁ : ℂ) ^ 2 - conj u * 0) * R₁) /
        ((R₁ : ℂ) * ((0 : ℂ) - u)) ^ 2) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul (conj u)).const_sub _ |>.congr_deriv (by ring)).div
      (((hasDerivAt_id (0 : ℂ)).sub_const u).const_mul (R₁ : ℂ) |>.congr_deriv (by ring))
      (mul_ne_zero (ofReal_ne_zero.mpr hR₁.ne') (by simp [hu]))
  have hld : logDeriv (canonicalFactor R₁ u) 0 = -(conj u) / (R₁ : ℂ) ^ 2 + 1 / u := by
    have : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR₁.ne'
    rw [logDeriv_apply, hcf.deriv, canonicalFactor_apply]; field_simp; ring
  rw [hld, add_re, neg_div, neg_re, one_div, inv_re,
    show (conj u / (R₁ : ℂ) ^ 2).re = u.re / R₁ ^ 2 by
      rw [show (R₁ : ℂ) ^ 2 = ((R₁ ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re, conj_re],
    Complex.normSq_eq_norm_sq]
  ring

private lemma landau_neg_re_logDeriv_le {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hf : DifferentiableOn ℂ f (ball s₀ R)) (hf0 : f s₀ ≠ 0)
    (hFM : ∀ w ∈ ball s₀ R, ‖f w‖ ≤ M * ‖f s₀‖)
    (hzeros : ∀ ρ ∈ ball s₀ R, f ρ = 0 → ρ.re < s₀.re)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (R / 8) ∧ f ρ = 0) :
    -(deriv f s₀ / f s₀).re ≤
      (6 / R) * Real.log M - (15 / 16) * ∑ ρ ∈ S, (1 / (s₀ - ρ)).re := by
  let F : ℂ → ℂ := fun z ↦ f (s₀ + z)
  have hF_an : AnalyticOnNhd ℂ F (ball 0 R) :=
    (hf.comp (differentiableOn_id.const_add s₀) fun z hz ↦ by simpa [mem_ball, dist_eq_norm] using hz).analyticOnNhd isOpen_ball
  have hF0 : F 0 ≠ 0 := by simpa [F] using hf0
  have hF_mer78 : MeromorphicOn F (closedBall 0 (7 * R / 8)) :=
    (hF_an.mono (closedBall_subset_ball (by linarith))).meromorphicOn
  have hfin78 := hF_mer78.divisor_ball_support_finite
  obtain ⟨R₁, ⟨hR₁_lo, hR₁_hi⟩, hR₁_not⟩ :=
    (Set.Ioo_infinite (show 3 * R / 4 < 7 * R / 8 by linarith)).exists_notMem_finset (hfin78.toFinset.image norm)
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_lt_R : R₁ < R := by linarith
  have hF_an_cl : AnalyticOnNhd ℂ F (closedBall 0 R₁) := hF_an.mono (closedBall_subset_ball hR₁_lt_R)
  have hF_mer_cl : MeromorphicOn F (closedBall 0 R₁) := hF_an_cl.meromorphicOn
  have h0cl : (0 : ℂ) ∈ closedBall 0 R₁ := mem_closedBall_self hR₁_pos.le
  have hF_ne_top : ∀ u : closedBall (0 : ℂ) R₁, meromorphicOrderAt F u ≠ ⊤ :=
    (hF_mer_cl.exists_meromorphicOrderAt_ne_top_iff_forall (Metric.isConnected_closedBall hR₁_pos.le)).mp
      ⟨⟨0, h0cl⟩, by simp [(hF_an_cl 0 h0cl).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF0]⟩
  have hdiv_ne_zero : ∀ (r : ℝ) (z : ℂ), r < R → z ∈ ball (0 : ℂ) r →
      MeromorphicOn F (closedBall 0 r) → F z = 0 → meromorphicOrderAt F z ≠ ⊤ →
      MeromorphicOn.divisor F (ball 0 r) z ≠ 0 := fun r z hr hz hmer hFz hnt ↦ by
    rw [MeromorphicOn.divisor_apply (hmer.mono_set ball_subset_closedBall) hz, ne_eq, WithTop.untop₀_eq_zero]
    exact not_or.mpr ⟨(hF_an z (ball_subset_ball hr.le hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr hFz), hnt⟩
  obtain ⟨g, D⟩ := hF_mer_cl.exists_ecanonicalDecomp hF_ne_top
  have hdiv_sph : MeromorphicOn.divisor F (sphere 0 R₁) = 0 := by
    ext z
    by_cases hz : z ∈ sphere (0 : ℂ) R₁
    · have hFz : F z ≠ 0 := fun h0 ↦ hR₁_not (by
        have hz78 : z ∈ ball (0 : ℂ) (7 * R / 8) := by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hR₁_hi
        rw [← mem_sphere_zero_iff_norm.mp hz]
        exact Finset.mem_image_of_mem norm (hfin78.mem_toFinset.mpr
          (hdiv_ne_zero _ _ (by linarith) hz78 hF_mer78 h0 (hF_ne_top ⟨z, sphere_subset_closedBall hz⟩))))
      rw [MeromorphicOn.divisor_apply (hF_mer_cl.mono_set sphere_subset_closedBall) hz]
      simp [(hF_an_cl z (sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hFz]
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
  set d := MeromorphicOn.divisor F (ball 0 R₁)
  have hZfin : d.support.Finite := hF_mer_cl.divisor_ball_support_finite
  set Z : Finset ℂ := hZfin.toFinset
  have hZ_ball : ∀ u ∈ Z, u ∈ ball (0 : ℂ) R₁ := fun u hu ↦ d.supportWithinDomain (hZfin.mem_toFinset.mp hu)
  have hZ_pos : ∀ u ∈ Z, 1 ≤ d u := fun u hu ↦ by
    have hne : d u ≠ 0 := hZfin.mem_toFinset.mp hu
    have hnn : 0 ≤ d u := by
      rw [show d u = MeromorphicOn.divisor F (ball 0 R₁) u from rfl,
        MeromorphicOn.divisor_apply (hF_mer_cl.mono_set ball_subset_closedBall) (hZ_ball u hu)]
      exact WithTop.untop₀_nonneg.mpr (hF_an_cl u (ball_subset_closedBall (hZ_ball u hu))).meromorphicOrderAt_nonneg
    omega
  have hZ_zero : ∀ u ∈ Z, F u = 0 := fun u hu ↦ by
    have hne : d u ≠ 0 := hZfin.mem_toFinset.mp hu
    rw [MeromorphicOn.divisor_apply (hF_mer_cl.mono_set ball_subset_closedBall) (hZ_ball u hu),
      ne_eq, WithTop.untop₀_eq_zero] at hne
    exact not_not.mp ((hF_an_cl u (ball_subset_closedBall (hZ_ball u hu))).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mp (not_or.mp hne).1)
  have hZ_ne0 : ∀ u ∈ Z, u ≠ 0 := fun u hu h0 ↦ hF0 (h0 ▸ hZ_zero u hu)
  have hZ_re_neg : ∀ u ∈ Z, u.re < 0 := fun u hu ↦ by
    have hlt := hzeros (s₀ + u) (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (mem_ball_zero_iff.mp (hZ_ball u hu)).trans hR₁_lt_R) (hZ_zero u hu)
    simp only [add_re] at hlt; linarith
  let B : ℂ → ℂ := fun z ↦ ∏ u ∈ Z, (canonicalFactor R₁ u z) ^ (-d u)
  have hEv : F =ᶠ[codiscreteWithin (closedBall 0 R₁)] fun z ↦ B z * g z := by
    filter_upwards [D.eventuallyEq] with z hz
    have hBfin : B z = (∏ᶠ u, (canonicalFactor R₁ u) ^ (-d u)) z := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (fun u hu ↦ hZfin.mem_toFinset.mpr fun hdu ↦
        (Function.mem_mulSupport.mp hu) (by funext x; simp [hdu]))]
      simp [B, Z]
    rw [hz, hdiv_sph]
    have h1 : (∏ᶠ v, (· - v) ^ ((0 : Function.locallyFinsuppWithin (sphere (0 : ℂ) R₁) ℤ) v)) = 1 := by simp [finprod_one]
    simp only [Pi.mul_apply, h1, mul_one, smul_eq_mul, hBfin]; rfl
  have hB_an : ∀ z ∈ closedBall (0 : ℂ) R₁, z ∉ Z → AnalyticAt ℂ B z := fun z hzcl hz ↦
    Finset.analyticAt_fun_prod Z fun u hu ↦
      (analyticOnNhd_canonicalFactor R₁ u z (fun h ↦ hz (h ▸ hu))).zpow
        (canonicalFactor_ne_zero (hZ_ball u hu) hzcl (fun h ↦ hz (h ▸ hu)))
  have hEv_nhds : ∀ z ∈ closedBall (0 : ℂ) R₁, z ∉ Z → F =ᶠ[𝓝 z] fun w ↦ B w * g w := fun z hzcl hz ↦ by
    have hBg_an : AnalyticAt ℂ (fun w ↦ B w * g w) z := (hB_an z hzcl hz).mul (D.analyticOnNhd z hzcl)
    have hEvNE := (hF_mer_cl z hzcl).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hBg_an.meromorphicAt hzcl (by rw [← closure_ball 0 hR₁_pos.ne']; exact isOpen_ball.perfect_closure.2) hEv
    have hval : F z = B z * g z := tendsto_nhds_unique ((hF_an_cl z hzcl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hBg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEvNE.symm)
    filter_upwards [eventually_nhdsWithin_iff.mp hEvNE] with w hw
    by_cases hwz : w = z
    · subst hwz; exact hval
    · exact hw hwz
  have h0notZ : (0 : ℂ) ∉ Z := fun h ↦ hZ_ne0 0 h rfl
  have hF0_le_g0 : ‖F 0‖ ≤ ‖g 0‖ := by
    rw [(hEv_nhds 0 h0cl h0notZ).eq_of_nhds, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    simp only [B, norm_prod, norm_zpow]
    refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun u hu ↦ zpow_le_one_of_nonpos₀ ?_ (by linarith [hZ_pos u hu])
    have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp (hZ_ball u hu)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hZ_ne0 u hu)
    rw [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow, norm_mul,
      norm_neg, norm_real, Real.norm_of_nonneg hR₁_pos.le, one_le_div (by positivity)]
    nlinarith
  have hg_ball : ∀ z ∈ ball (0 : ℂ) R₁, ‖g z‖ ≤ M * ‖g 0‖ := fun z hz ↦
    (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (D.analyticOnNhd.differentiableOn.diffContOnCl_ball subset_rfl)
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) hR₁_pos.ne'] at hw
        have hwnZ : w ∉ Z := fun h ↦ by linarith [mem_ball_zero_iff.mp (hZ_ball w h), mem_sphere_zero_iff_norm.mp hw]
        have hBw : ‖B w‖ = 1 := by
          simp only [B, norm_prod, norm_zpow]
          exact Finset.prod_eq_one fun u hu ↦ by rw [norm_canonicalFactor_eval_circle_eq_one (hZ_ball u hu) hw, one_zpow]
        have hFw : ‖F w‖ = ‖g w‖ := by rw [(hEv_nhds w (sphere_subset_closedBall hw) hwnZ).eq_of_nhds, norm_mul, hBw, one_mul]
        rw [← hFw]
        simpa [F] using hFM (s₀ + w) (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, mem_sphere_zero_iff_norm.mp hw]; exact hR₁_lt_R))
      (subset_closure hz)).trans (mul_le_mul_of_nonneg_left hF0_le_g0 (by linarith))
  have hg_ld : ‖deriv g 0 / g 0‖ ≤ (4 / R₁) * Real.log M :=
    (norm_logDeriv_le_of_norm_le le_rfl hR₁_pos hM (D.analyticOnNhd.differentiableOn.mono ball_subset_closedBall)
      (fun w hw ↦ D.ne_zero w (ball_subset_closedBall hw)) hg_ball (mem_closedBall_self le_rfl)).trans
      (le_of_eq (by rw [zero_add, sub_zero, sq]; field_simp))
  have hlogDeriv_B : logDeriv B 0 = ∑ u ∈ Z, (-d u : ℂ) * logDeriv (canonicalFactor R₁ u) 0 := by
    have hfun : B = ∏ u ∈ Z, fun z ↦ (canonicalFactor R₁ u z) ^ (-d u) := funext fun z ↦ by simp [B]
    rw [hfun, logDeriv_prod (s := Z) (f := fun u z ↦ (canonicalFactor R₁ u z) ^ (-d u)) (x := 0)
      (fun u hu ↦ zpow_ne_zero _ (canonicalFactor_ne_zero (hZ_ball u hu) h0cl (hZ_ne0 u hu).symm))
      (fun u hu ↦ ((analyticOnNhd_canonicalFactor R₁ u 0 (hZ_ne0 u hu).symm).zpow
        (canonicalFactor_ne_zero (hZ_ball u hu) h0cl (hZ_ne0 u hu).symm)).differentiableAt)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hcomp := logDeriv_comp (f := fun w : ℂ ↦ w ^ (-d u)) (g := canonicalFactor R₁ u) (x := 0)
      (differentiableAt_zpow.mpr (Or.inl (canonicalFactor_ne_zero (hZ_ball u hu) h0cl (hZ_ne0 u hu).symm)))
      (analyticOnNhd_canonicalFactor R₁ u 0 (hZ_ne0 u hu).symm).differentiableAt
    rw [logDeriv_zpow, div_mul_eq_mul_div, mul_div_assoc, ← logDeriv_apply] at hcomp
    simpa [Function.comp_def] using hcomp
  have hF_ld : deriv f s₀ / f s₀ = logDeriv B 0 + deriv g 0 / g 0 := by
    have hd : deriv F 0 = deriv f s₀ := by
      have h1 : HasDerivAt f (deriv f s₀) (s₀ + 0) := by
        simpa using (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ ↦ s₀ + z) 1 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_add s₀
      simpa [F, Function.comp_def] using (h1.comp (0 : ℂ) h2).deriv
    rw [show deriv f s₀ / f s₀ = logDeriv F 0 by rw [logDeriv_apply, hd]; simp [F],
      (logDeriv_congr_nhds (hEv_nhds 0 h0cl h0notZ)).eq_of_nhds]
    change logDeriv (B * g) 0 = logDeriv B 0 + deriv g 0 / g 0
    rw [logDeriv_mul (f := B) (g := g) (x := 0)
        (Finset.prod_ne_zero_iff.mpr fun u hu ↦ zpow_ne_zero _ (canonicalFactor_ne_zero (hZ_ball u hu) h0cl (hZ_ne0 u hu).symm))
        (D.ne_zero 0 h0cl) (hB_an 0 h0cl h0notZ).differentiableAt (D.analyticOnNhd 0 h0cl).differentiableAt]
    simp only [logDeriv_apply]
  have hre_id : -(deriv f s₀ / f s₀).re =
      -(deriv g 0 / g 0).re + ∑ u ∈ Z, (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) := by
    rw [hF_ld, hlogDeriv_B, add_re, neg_add]
    have hsr : -(∑ u ∈ Z, (-(d u : ℂ)) * logDeriv (canonicalFactor R₁ u) 0).re =
        ∑ u ∈ Z, (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) := by
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [neg_mul, neg_re, neg_neg, show (d u : ℂ) = ((d u : ℝ) : ℂ) by norm_cast,
        Complex.re_ofReal_mul, re_logDeriv_canonicalFactor_zero hR₁_pos (hZ_ne0 u hu)]; ring
    linarith
  set S' : Finset ℂ := S.image (fun ρ ↦ ρ - s₀)
  have hS'_sub : S' ⊆ Z := fun u hu ↦ by
    obtain ⟨ρ, hρS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hρcl, hρ0⟩ := hS ρ hρS
    have hub : ρ - s₀ ∈ ball (0 : ℂ) R₁ := by
      have hdist : ‖ρ - s₀‖ ≤ R / 8 := by simpa [mem_closedBall, dist_eq_norm] using hρcl
      rw [mem_ball_zero_iff]; linarith
    exact hZfin.mem_toFinset.mpr (hdiv_ne_zero _ _ hR₁_lt_R hub hF_mer_cl (by simpa [F] using hρ0)
      (hF_ne_top ⟨ρ - s₀, ball_subset_closedBall hub⟩))
  have hsum_drop : ∑ u ∈ Z, (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) ≤
      -(15 / 16) * ∑ ρ ∈ S, (1 / (s₀ - ρ)).re := by
    have hnp : ∑ u ∈ Z \ S', (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun u hu ↦ by
        have huZ := (Finset.mem_sdiff.mp hu).1
        have hd1 : (0 : ℝ) < d u := by exact_mod_cast (show 0 < d u by linarith [hZ_pos u huZ])
        have hup : 0 < ‖u‖ := norm_pos_iff.mpr (hZ_ne0 u huZ)
        have hlt : ‖u‖ < R₁ := mem_ball_zero_iff.mp (hZ_ball u huZ)
        have hdiff : 0 < 1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2 := by
          rw [sub_pos, one_div_lt_one_div (sq_pos_of_pos hR₁_pos) (sq_pos_of_pos hup)]; nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd1.le (hZ_re_neg u huZ).le) hdiff.le
    calc ∑ u ∈ Z, (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2)
        ≤ ∑ u ∈ S', (d u : ℝ) * u.re * (1 / ‖u‖ ^ 2 - 1 / R₁ ^ 2) := by rw [← Finset.sum_sdiff hS'_sub]; linarith
      _ = ∑ ρ ∈ S, (d (ρ - s₀) : ℝ) * (ρ - s₀).re * (1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2) :=
          Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      _ ≤ -(15 / 16) * ∑ ρ ∈ S, (1 / (s₀ - ρ)).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ρ hρS ↦ ?_
          have huZ := hS'_sub (Finset.mem_image_of_mem _ hρS)
          have hd1 : (1 : ℝ) ≤ d (ρ - s₀) := by exact_mod_cast hZ_pos _ huZ
          have hdist : ‖ρ - s₀‖ ≤ R / 8 := by simpa [mem_closedBall, dist_eq_norm] using (hS ρ hρS).1
          have hup : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (hZ_ne0 _ huZ)
          have hinv_ge : (15 / 16 : ℝ) / ‖ρ - s₀‖ ^ 2 ≤ 1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2 := by
            have h1 : 1 / R₁ ^ 2 ≤ (1 / 16 : ℝ) / ‖ρ - s₀‖ ^ 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hR₁_pos) (sq_pos_of_pos hup)]; nlinarith
            linarith [show (1 : ℝ) / ‖ρ - s₀‖ ^ 2 - (1 / 16 : ℝ) / ‖ρ - s₀‖ ^ 2 = (15 / 16 : ℝ) / ‖ρ - s₀‖ ^ 2 by ring]
          rw [show (1 / (s₀ - ρ)).re = -(ρ - s₀).re / ‖ρ - s₀‖ ^ 2 by
            rw [one_div, inv_re, Complex.normSq_eq_norm_sq, norm_sub_rev, sub_re, sub_re]; ring]
          have hdiff_nn : 0 ≤ 1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2 := le_trans (by positivity) hinv_ge
          have hre_neg := hZ_re_neg _ huZ
          have h1 : (d (ρ - s₀) : ℝ) * (ρ - s₀).re * (1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2) ≤
              (ρ - s₀).re * (1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) hdiff_nn
          have h2 : (ρ - s₀).re * (1 / ‖ρ - s₀‖ ^ 2 - 1 / R₁ ^ 2) ≤ (ρ - s₀).re * ((15 / 16 : ℝ) / ‖ρ - s₀‖ ^ 2) :=
            mul_le_mul_of_nonpos_left hinv_ge hre_neg.le
          exact (h1.trans h2).trans (le_of_eq (by ring))
  have hg_re : -(deriv g 0 / g 0).re ≤ (6 / R) * Real.log M :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
      (hg_ld.trans (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hR₁_pos hR).mpr (by linarith)) (Real.log_nonneg hM)))
  linarith

private lemma trig_three_four_one_logDeriv {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    {del : ℝ} (hdel : 0 < del) (t : ℝ) :
    0 ≤ 3 * (-(deriv (LFunction (1 : DirichletCharacter ℂ k)) (1 + del) /
            LFunction (1 : DirichletCharacter ℂ k) (1 + del))).re +
        4 * (-(deriv (LFunction χ) (1 + del + t * I) / LFunction χ (1 + del + t * I))).re +
        (-(deriv (LFunction (χ ^ 2)) (1 + del + (2 * t : ℝ) * I) /
            LFunction (χ ^ 2) (1 + del + (2 * t : ℝ) * I))).re := by
  have hs : ∀ τ : ℝ, 1 < ((1 : ℂ) + del + τ * I).re := fun τ ↦ by simp [hdel]
  have heq : ∀ (ψ : DirichletCharacter ℂ k) (s : ℂ), 1 < s.re →
      (-(deriv (LFunction ψ) s / LFunction ψ s)).re =
        ∑' n : ℕ, (LSeries.term (↗ψ * ↗ArithmeticFunction.vonMangoldt) s n).re := fun ψ s h ↦ by
    rw [neg_logDeriv_LFunction_eq ψ h, LSeries]
    exact Complex.reCLM.map_tsum (LSeriesSummable_twist_vonMangoldt ψ h)
  have hsum : ∀ (ψ : DirichletCharacter ℂ k) (s : ℂ), 1 < s.re →
      Summable fun n ↦ (LSeries.term (↗ψ * ↗ArithmeticFunction.vonMangoldt) s n).re := fun ψ s h ↦
    Complex.reCLM.summable (LSeriesSummable_twist_vonMangoldt ψ h)
  rw [heq 1 _ (by simpa using hs 0), heq χ _ (hs t), heq (χ ^ 2) _ (hs (2 * t)),
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((hsum 1 _ (by simpa using hs 0)).mul_left 3).tsum_add ((hsum χ _ (hs t)).mul_left 4),
    ← (((hsum 1 _ (by simpa using hs 0)).mul_left 3).add ((hsum χ _ (hs t)).mul_left 4)).tsum_add
      (hsum (χ ^ 2) _ (hs (2 * t)))]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hterm : ∀ (ψ : DirichletCharacter ℂ k) (τ : ℝ),
      (LSeries.term (↗ψ * ↗ArithmeticFunction.vonMangoldt) (1 + del + (τ : ℝ) * I) n).re =
        (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + del)) * (ψ n * (n : ℂ) ^ (-(τ : ℂ) * I)).re := fun ψ τ ↦ by
    rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv,
      show ((n : ℂ) ^ (1 + (del : ℂ) + (τ : ℂ) * I))⁻¹ =
        (((n : ℝ) ^ (1 + del) : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(τ : ℂ) * I) by
        rw [show (1 + (del : ℂ) + (τ : ℂ) * I) = ((1 + del : ℝ) : ℂ) + (τ : ℂ) * I by push_cast; ring,
          Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), mul_inv,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.cpow_neg, neg_mul],
      show ψ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((((n : ℝ) ^ (1 + del) : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ (-(τ : ℂ) * I)) =
        (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + del) : ℝ) : ℂ)) *
          (ψ n * (n : ℂ) ^ (-(τ : ℂ) * I)) by push_cast; ring,
      Complex.re_ofReal_mul]
  have ht0 := hterm 1 0; simp only [ofReal_zero, zero_mul, add_zero, neg_zero, cpow_zero, mul_one] at ht0
  rw [ht0, hterm χ t, hterm (χ ^ 2) (2 * t),
    show ∀ (a b c d : ℝ), 3 * (a * b) + 4 * (a * c) + a * d = a * (3 * b + 4 * c + d) by intros; ring]
  refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) ?_
  by_cases hu : IsUnit (n : ZMod k)
  · set z : ℂ := χ n * (n : ℂ) ^ (-(t : ℂ) * I)
    have hz : ‖z‖ = 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show (-(t : ℂ) * I).re = 0 by simp, Real.rpow_zero, mul_one]
      obtain ⟨u, hu_eq⟩ := hu
      have hpow : (χ n) ^ Fintype.card (ZMod k)ˣ = 1 := by
        rw [← hu_eq, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hcard : 0 < Fintype.card (ZMod k)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').mp (by rw [← norm_pow, hpow, norm_one])
    have hz2 : (χ ^ 2) n * (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = z ^ 2 := by
      simp only [z, mul_pow]
      congr 1
      · rw [sq, MulChar.mul_apply, sq]
      · rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]; congr 1; push_cast; ring
    rw [MulChar.one_apply hu, one_re, mul_one, hz2]
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, hz, one_pow] at h; nlinarith
    have hz2re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, mul_re]; ring
    rw [hz2re]; nlinarith [sq_nonneg (1 + z.re)]
  · simp [MulChar.map_nonunit _ hu]

private lemma neg_re_logDeriv_one_le :
    ∃ C_ζ : ℝ, 0 < C_ζ ∧ ∀ (k : ℕ) [NeZero k] {del : ℝ}, 0 < del → del ≤ 1 →
      (-(deriv (LFunction (1 : DirichletCharacter ℂ k)) (1 + del) /
        LFunction (1 : DirichletCharacter ℂ k) (1 + del))).re ≤ 1 / del + C_ζ := by
  let F : ℂ → ℂ := LFunctionTrivChar₁ 1
  have hF_diff : Differentiable ℂ F := differentiable_LFunctionTrivChar₁ 1
  have hF_ne : ∀ σ ∈ Set.Icc (1 : ℝ) 2, F σ ≠ 0 := fun σ hσ ↦ by
    rcases eq_or_ne σ 1 with rfl | hσ1
    · simp [F, LFunctionTrivChar₁]
    · have hc : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1
      rw [show F σ = (σ - 1) * riemannZeta σ by simp [F, LFunctionTrivChar₁, Function.update_of_ne hc, LFunctionTrivChar, LFunction_modOne_eq]]
      exact mul_ne_zero (sub_ne_zero.mpr hc) (riemannZeta_ne_zero_of_one_le_re (by simpa using hσ.1))
  have hcont : ContinuousOn (fun σ : ℝ ↦ ‖deriv F σ / F σ‖) (Set.Icc 1 2) :=
    ContinuousOn.norm (ContinuousOn.div
      (fun σ _ ↦ ((hF_diff.analyticAt (σ : ℂ)).deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt)
      (hF_diff.continuous.continuousOn.comp Complex.continuous_ofReal.continuousOn (Set.mapsTo_univ _ _)) hF_ne)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, by positivity, fun k _ del hdel hdel1 ↦ ?_⟩
  have hs : (1 : ℝ) < (1 + (del : ℂ)).re := by simp [hdel]
  have h1k : (-(deriv (LFunction (1 : DirichletCharacter ℂ k)) (1 + del) /
      LFunction (1 : DirichletCharacter ℂ k) (1 + del))).re ≤
      (-(deriv riemannZeta (1 + del) / riemannZeta (1 + del))).re := by
    rw [neg_logDeriv_LFunction_eq 1 hs, show -(deriv riemannZeta (1 + del) / riemannZeta (1 + del)) =
      LSeries ↗ArithmeticFunction.vonMangoldt (1 + del) by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div], LSeries, LSeries]
    change Complex.reCLM _ ≤ Complex.reCLM _
    rw [Complex.reCLM.map_tsum (LSeriesSummable_twist_vonMangoldt 1 hs),
      Complex.reCLM.map_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (Complex.reCLM.summable (LSeriesSummable_twist_vonMangoldt 1 hs))
      (Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs))
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    change (LSeries.term _ _ _).re ≤ (LSeries.term _ _ _).re
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply,
      show ((n : ℂ) ^ (1 + (del : ℂ))) = (((n : ℝ) ^ (1 + del) : ℝ) : ℂ) by
        rw [show (1 + (del : ℂ)) = ((1 + del : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)],
      div_ofReal_re, div_ofReal_re, ofReal_re, mul_comm _ (ArithmeticFunction.vonMangoldt n : ℂ), Complex.re_ofReal_mul]
    have h1le : ((1 : DirichletCharacter ℂ k) n).re ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod k)
      · rw [MulChar.one_apply hu]; simp
      · rw [MulChar.map_nonunit _ hu]; simp
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + del) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    rw [mul_comm, mul_div_assoc]; exact mul_le_of_le_one_left hnn h1le
  have hζ_id : -(deriv riemannZeta (1 + del) / riemannZeta (1 + del)) =
      1 / (del : ℂ) - deriv F (1 + del) / F (1 + del) := by
    have h1del_ne : (1 : ℂ) + del ≠ 1 := by simp [ofReal_ne_zero.mpr hdel.ne']
    have hEv : F =ᶠ[𝓝 ((1 : ℂ) + del)] fun z ↦ (z - 1) * riemannZeta z := by
      filter_upwards [eventually_ne_nhds h1del_ne] with z hz
      simp [F, LFunctionTrivChar₁, Function.update_of_ne hz, LFunctionTrivChar, LFunction_modOne_eq]
    have hlog := (logDeriv_congr_nhds hEv).eq_of_nhds
    change logDeriv F (1 + del) = logDeriv ((fun z : ℂ ↦ z - 1) * riemannZeta) (1 + del) at hlog
    rw [logDeriv_mul (f := fun z : ℂ ↦ z - 1) (g := riemannZeta) (x := (1 : ℂ) + del)
      (sub_ne_zero.mpr h1del_ne) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta h1del_ne),
      logDeriv_apply, logDeriv_apply, logDeriv_apply,
      show deriv (fun z : ℂ ↦ z - 1) (1 + del) = 1 from ((hasDerivAt_id _).sub_const 1).deriv] at hlog
    simp only [add_sub_cancel_left] at hlog
    linear_combination hlog
  refine h1k.trans ?_
  rw [hζ_id, sub_re, show (1 / (del : ℂ)).re = 1 / del by
    rw [show (1 : ℂ) / (del : ℂ) = ((1 / del : ℝ) : ℂ) by push_cast; rfl, ofReal_re]]
  have hbound : ‖deriv F (1 + del) / F (1 + del)‖ ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (1 + del) ⟨by linarith, by linarith⟩
  linarith [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hbound), le_max_left C 1]

/-! ### Section 3: Vinogradov–Korobov zero-free region and `L'/L` bound for `|im s| ≥ 3` -/

/-- **Vinogradov–Korobov zero-free region** for `|im s| ≥ 3`:
there is an absolute constant `c₁ ∈ (0, 1/8]` such that `L(s, χ) ≠ 0` whenever `|im s| ≥ 3` and
`re s ≥ 1 - c₁ / ((log |im s|)^(6/7) * (log k + log log |im s|))`. -/
theorem vk_zero_free :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (s : ℂ),
      3 ≤ |s.im| →
      1 - c₁ / ((Real.log |s.im|) ^ (6 / 7 : ℝ) *
        (Real.log k + Real.log (Real.log |s.im|))) ≤ s.re →
      LFunction χ s ≠ 0 := by
  obtain ⟨C_vk, _, hvk⟩ := norm_LFunction_vk_bound
  obtain ⟨C_ζ, hC_ζ_pos, hζ⟩ := neg_re_logDeriv_one_le
  set C_M := max C_vk 1
  set K_B := max (1000 : ℝ) (6 * C_ζ + 60 * Real.log (2 * C_M) + 2000)
  have hKB_ge : 1000 ≤ K_B := le_max_left _ _
  refine ⟨1 / (16000 * K_B), by positivity, by rw [div_le_iff₀ (by positivity)]; linarith,
    fun k _ χ s ht3 hσ hL0 ↦ ?_⟩
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inr fun h ↦ by rw [h, one_im, abs_zero] at ht3; linarith) hs1 hL0
  push_neg at hs1
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  set γ := s.im; set β := s.re
  obtain ⟨hlogγ_ge, hloglogγ_ge⟩ := log_log_ge_of_three ht3
  set D := Real.log k + Real.log (Real.log |γ|)
  have hD_ge : (1 / 25 : ℝ) ≤ D := by linarith [Real.log_nonneg hk_real]
  set R := (1 / 4 : ℝ) * (Real.log (4 * |γ|)) ^ (-(6 / 7 : ℝ))
  have hlog4γ_ge : 2 ≤ Real.log (4 * |γ|) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hR_pos : 0 < R := by positivity
  have hR_le : R ≤ 1 / 4 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ Real.log (4 * |γ|)) (by norm_num : -(6 / 7 : ℝ) ≤ 0)
    simp only [R]; linarith
  have hR_inv_le : R⁻¹ ≤ 12 * (Real.log |γ|) ^ (6 / 7 : ℝ) := by
    have hlog4 : Real.log (4 * |γ|) ≤ 3 * Real.log |γ| := by
      have h4 : Real.log (4 : ℝ) ≤ 2 := by simpa using log_le_of_pow27 (n := 2) (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    rw [show R⁻¹ = 4 * (Real.log (4 * |γ|)) ^ (6 / 7 : ℝ) by
      simp only [R, mul_inv, Real.rpow_neg (by linarith : (0 : ℝ) ≤ Real.log (4 * |γ|)), inv_inv]; norm_num]
    calc 4 * (Real.log (4 * |γ|)) ^ (6 / 7 : ℝ)
        ≤ 4 * (3 * Real.log |γ|) ^ (6 / 7 : ℝ) := by gcongr
      _ = 4 * (3 ^ (6 / 7 : ℝ) * (Real.log |γ|) ^ (6 / 7 : ℝ)) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ 4 * (3 * (Real.log |γ|) ^ (6 / 7 : ℝ)) := by
          gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (6 / 7 : ℝ) ≤ 1)).trans (by simp)
      _ = 12 * (Real.log |γ|) ^ (6 / 7 : ℝ) := by ring
  set B := 25 * K_B * R⁻¹ * D
  have hB_pos : 0 < B := by positivity
  have hBR : 30 ≤ B * R := by
    have h1 : B * R = 25 * K_B * D := by simp only [B]; field_simp
    nlinarith only [h1, hKB_ge, hD_ge]
  set del := 1 / (8 * B)
  have hdel_pos : 0 < del := by positivity
  have hdel_le_R16 : del ≤ R / 16 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hBR])
  have h1mβ_lt_B : 1 - β < 1 / (40 * B) := by
    have h1 : 1 - β ≤ 1 / (16000 * K_B * ((Real.log |γ|) ^ (6 / 7 : ℝ) * D)) := by
      rw [← div_div]; linarith only [hσ]
    have h40B : 40 * B < 16000 * K_B * ((Real.log |γ|) ^ (6 / 7 : ℝ) * D) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_inv_le (by positivity : 0 ≤ 40 * (25 * K_B))) (by linarith only [hD_ge] : 0 ≤ D)
      have hpos : 0 < K_B * ((Real.log |γ|) ^ (6 / 7 : ℝ) * D) := by positivity
      linarith only [hmul, hpos, show 40 * (25 * K_B) * R⁻¹ * D = 40 * B by simp only [B]; ring]
    exact h1.trans_lt (one_div_lt_one_div_of_lt (by positivity) h40B)
  set M := (2 / del) * C_M * (k : ℝ) ^ 2 * Real.log (k * (4 * |γ|) + 2)
  have hlog4k_ge : 1 ≤ Real.log ((k : ℝ) * (4 * |γ|) + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by nlinarith only [hk_real, ht3, Real.exp_one_lt_d9])
  have hM_ge1 : 1 ≤ M := by
    have h2d : 2 ≤ 2 / del := (le_div_iff₀ hdel_pos).mpr (by linarith only [hdel_le_R16, hR_le])
    have hCM1 : 1 ≤ C_M := le_max_right _ _
    have h1 : 1 ≤ (2 / del) * C_M := by nlinarith only [h2d, hCM1]
    have h2 : 1 ≤ (k : ℝ) ^ 2 * Real.log (k * (4 * |γ|) + 2) := by nlinarith only [hk_real, hlog4k_ge]
    have hMeq : M = ((2 / del) * C_M) * ((k : ℝ) ^ 2 * Real.log (k * (4 * |γ|) + 2)) := by simp only [M]; ring
    nlinarith only [hMeq, h1, h2]
  -- Key estimate: `3 * C_ζ + (30 / R) * Real.log M ≤ B`
  have hB_dom : 3 * C_ζ + (30 / R) * Real.log M ≤ B := by
    have hlogM_sum : Real.log M = Real.log (2 * C_M) + Real.log (8 * B) + 2 * Real.log k +
        Real.log (Real.log (k * (4 * |γ|) + 2)) := by
      rw [show M = (2 * C_M) * (8 * B) * (k : ℝ) ^ 2 * Real.log (k * (4 * |γ|) + 2) by simp only [M, del]; field_simp,
        Real.log_mul (by positivity) (by linarith only [hlog4k_ge]), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog8B : Real.log (8 * B) ≤ Real.log K_B + 9 + Real.log (Real.log |γ|) + Real.log D := by
      have h1 : (Real.log |γ|) ^ (6 / 7 : ℝ) ≤ Real.log |γ| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogγ_ge]) (by norm_num : (6 / 7 : ℝ) ≤ 1)).trans (by simp)
      have h8B : 8 * B ≤ K_B * (2400 * Real.log |γ| * D) := by
        calc 8 * B = (200 * K_B) * R⁻¹ * D := by simp only [B]; ring
          _ ≤ (200 * K_B) * (12 * Real.log |γ|) * D := by gcongr; linarith only [hR_inv_le, h1]
          _ = K_B * (2400 * Real.log |γ| * D) := by ring
      have h2400 : Real.log (2400 : ℝ) ≤ 9 := by simpa using log_le_of_pow27 (n := 9) (by norm_num) (by norm_num)
      calc Real.log (8 * B) ≤ Real.log (K_B * (2400 * Real.log |γ| * D)) := Real.log_le_log (by positivity) h8B
        _ = Real.log K_B + Real.log 2400 + Real.log (Real.log |γ|) + Real.log D := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by linarith only [hD_ge]),
              Real.log_mul (by norm_num) (by linarith only [hlogγ_ge])]; ring
        _ ≤ Real.log K_B + 9 + Real.log (Real.log |γ|) + Real.log D := by linarith only [h2400]
    have hlogD := (Real.log_le_sub_one_of_pos (by linarith only [hD_ge] : 0 < D)).trans (sub_le_self _ zero_le_one)
    have hloglog := log_log_mul_add_le hk_real ht3 hlogγ_ge (by norm_num) (by norm_num : (4 : ℝ) ≤ 4)
    have hlogM_le : Real.log M ≤ 25 * (Real.log (2 * C_M) + 20 + Real.log K_B) * D := by
      have hnn : 0 ≤ Real.log (2 * C_M) + 12 + Real.log K_B := by
        linarith only [Real.log_nonneg (show 1 ≤ 2 * C_M by linarith only [le_max_right C_vk 1]),
          Real.log_nonneg (show 1 ≤ K_B by linarith only [hKB_ge])]
      have hDdef : D = Real.log k + Real.log (Real.log |γ|) := rfl
      have hsum1 : Real.log M ≤ (Real.log (2 * C_M) + 12 + Real.log K_B) + 5 * D := by
        linarith only [hlogM_sum, hlog8B, hlogD, hloglog, hDdef, Real.log_nonneg hk_real, hloglogγ_ge]
      nlinarith only [hsum1, hnn, hD_ge]
    have hlogKB_le : 30 * Real.log K_B ≤ K_B / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < K_B / 1000 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have h1000 : Real.log (1000 : ℝ) ≤ 7 := by simpa using log_le_of_pow27 (n := 7) (by norm_num) (by norm_num)
      linarith only [h1, h1000, hKB_ge]
    have hcoeff : 3 * C_ζ + 30 * (Real.log (2 * C_M) + 20 + Real.log K_B) ≤ K_B := by
      linarith only [le_max_right (1000 : ℝ) (6 * C_ζ + 60 * Real.log (2 * C_M) + 2000), hlogKB_le]
    have h1R : 1 ≤ R⁻¹ := (one_le_inv₀ hR_pos).mpr (by linarith only [hR_le])
    have h1RD : 1 ≤ 25 * R⁻¹ * D := by nlinarith only [h1R, hD_ge]
    have h3Cζ : 3 * C_ζ ≤ 25 * (3 * C_ζ) * R⁻¹ * D := by nlinarith only [h1RD, hC_ζ_pos]
    calc 3 * C_ζ + (30 / R) * Real.log M
        ≤ 25 * (3 * C_ζ) * R⁻¹ * D + 30 * R⁻¹ * (25 * (Real.log (2 * C_M) + 20 + Real.log K_B) * D) := by
          rw [div_eq_mul_inv]; exact add_le_add h3Cζ (by gcongr)
      _ = 25 * (3 * C_ζ + 30 * (Real.log (2 * C_M) + 20 + Real.log K_B)) * R⁻¹ * D := by ring
      _ ≤ 25 * K_B * R⁻¹ * D := by gcongr
  -- Landau helper on `ball (1 + del + i τ) R` for `|γ| ≤ |τ| ≤ 2 |γ|`
  have hlandau : ∀ (ψ : DirichletCharacter ℂ k) (τ : ℝ) (S : Finset ℂ),
      |γ| ≤ |τ| → |τ| ≤ 2 * |γ| →
      (∀ ρ ∈ S, ρ ∈ closedBall (1 + del + τ * I) (R / 8) ∧ LFunction ψ ρ = 0) →
      -(deriv (LFunction ψ) (1 + del + τ * I) / LFunction ψ (1 + del + τ * I)).re ≤
        (6 / R) * Real.log M - (15 / 16) * ∑ ρ ∈ S, (1 / ((1 : ℂ) + del + τ * I - ρ)).re := fun ψ τ S hτ_lo hτ_hi hS ↦ by
    set c : ℂ := 1 + del + τ * I
    have hcre : c.re = 1 + del := by simp [c]
    have hball : ∀ w ∈ ball c R, 2 ≤ |w.im| ∧ |w.im| ≤ 4 * |γ| ∧ 1 / 2 ≤ w.re ∧
        1 - (Real.log |w.im|) ^ (-(6 / 7 : ℝ)) ≤ w.re ∧ w.re ≤ 2 := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw
      have hre : |w.re - (1 + del)| < R := lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (w - c)) hw
      have him : |w.im - τ| < R := lt_of_le_of_lt (by simpa [c] using Complex.abs_im_le_norm (w - c)) hw
      have hlo : 2 ≤ |w.im| := by linarith only [abs_sub_abs_le_abs_sub τ w.im, abs_sub_comm τ w.im, him, hR_le, hτ_lo, ht3]
      have hhi : |w.im| ≤ 4 * |γ| := by linarith only [abs_sub_abs_le_abs_sub w.im τ, him, hR_le, hτ_hi, ht3]
      refine ⟨hlo, hhi, by linarith only [neg_abs_le (w.re - (1 + del)), hre, hdel_pos, hR_le], ?_,
        by linarith only [le_abs_self (w.re - (1 + del)), hre, hdel_le_R16, hR_le]⟩
      have hpow : (Real.log (4 * |γ|)) ^ (-(6 / 7 : ℝ)) ≤ (Real.log |w.im|) ^ (-(6 / 7 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith only [hlo])) (Real.log_le_log (by linarith only [hlo]) hhi) (by norm_num)
      have hR_le_p : R ≤ (Real.log (4 * |γ|)) ^ (-(6 / 7 : ℝ)) := by
        have hpos : 0 < (Real.log (4 * |γ|)) ^ (-(6 / 7 : ℝ)) := Real.rpow_pos_of_pos (by linarith only [hlog4γ_ge]) _
        have hRd : R = (1 / 4 : ℝ) * (Real.log (4 * |γ|)) ^ (-(6 / 7 : ℝ)) := rfl
        linarith only [hRd, hpos]
      linarith only [neg_abs_le (w.re - (1 + del)), hre, hdel_pos, hR_le_p, hpow]
    refine landau_neg_re_logDeriv_le hR_pos hM_ge1
      (fun w hw ↦ (differentiableAt_LFunction ψ w (Or.inl fun h ↦ by
        have := (hball w hw).1; rw [h, one_im, abs_zero] at this; linarith)).differentiableWithinAt)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ
        (Or.inr fun h ↦ by have := congrArg Complex.re h; rw [hcre] at this; simp at this; linarith)
        (by linarith))
      (fun w hw ↦ by
        obtain ⟨hw_lo, hw_hi, hw_h, hw_vk, hw_2⟩ := hball w hw
        have hlogw_nn : 0 ≤ Real.log ((k : ℝ) * |w.im| + 2) := Real.log_nonneg (by nlinarith only [hk_real, hw_lo])
        have hlog_mono : Real.log ((k : ℝ) * |w.im| + 2) ≤ Real.log ((k : ℝ) * (4 * |γ|) + 2) :=
          Real.log_le_log (by positivity) (by nlinarith only [hk_real, hw_hi])
        calc ‖LFunction ψ w‖ ≤ C_vk * (k : ℝ) ^ 2 * Real.log (k * |w.im| + 2) := hvk k ψ w hw_lo hw_h hw_vk hw_2
          _ ≤ C_M * (k : ℝ) ^ 2 * Real.log (k * (4 * |γ|) + 2) := by
              gcongr; exact le_max_left C_vk 1
          _ = M * (del / 2) := by simp only [M]; field_simp
          _ ≤ M * ‖LFunction ψ c‖ := mul_le_mul_of_nonneg_left (le_norm_LFunction_div_two ψ hdel_pos (by linarith only [hdel_le_R16, hR_le]) hcre) (by linarith only [hM_ge1]))
      (fun ρ hρ hLρ ↦ by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ
          (Or.inr fun h ↦ by have := (hball ρ hρ).1; rw [h, one_im, abs_zero] at this; linarith only [this]) (by linarith only [hge, hcre, hdel_pos]) hLρ)
      S hS
  have hs_mem : s ∈ closedBall (1 + del + γ * I) (R / 8) := by
    rw [mem_closedBall, dist_eq_norm, show s - (1 + del + γ * I) = ((β - (1 + del) : ℝ) : ℂ) by apply Complex.ext <;> simp [β, γ],
      norm_real, Real.norm_eq_abs, abs_of_neg (by linarith only [hs1, hdel_pos])]
    have h40R : 1 / (40 * B) ≤ R / 16 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hBR])
    linarith only [h1mβ_lt_B, h40R, hdel_le_R16]
  have hL1 := hlandau χ γ {s} le_rfl (by linarith) (fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; exact ⟨hs_mem, hL0⟩)
  have hL2 := hlandau (χ ^ 2) (2 * γ) ∅ (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]) (fun _ h ↦ by simp at h)
  have hL0' := hζ k hdel_pos (by linarith)
  have htrig := trig_three_four_one_logDeriv χ hdel_pos γ
  have hre_s : (1 / ((1 : ℂ) + del + γ * I - s)).re = 1 / (1 + del - β) := by
    rw [show (1 : ℂ) + del + γ * I - s = ((1 + del - β : ℝ) : ℂ) by apply Complex.ext <;> simp [β, γ],
      show (1 : ℂ) / ((1 + del - β : ℝ) : ℂ) = ((1 / (1 + del - β) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  simp only [Finset.sum_singleton, hre_s, Finset.sum_empty, mul_zero, sub_zero] at hL1 hL2
  simp only [neg_re] at htrig hL0'
  have hcomb : (15 / 4 : ℝ) * (1 / (1 + del - β)) ≤ 25 * B := by
    have : 3 * (1 / del) + B = 25 * B := by simp only [del]; field_simp; ring
    linarith [show 5 * (6 / R * Real.log M) = (30 / R) * Real.log M by ring]
  have hpos_den : 0 < 1 + del - β := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hpos_den.le
  rw [mul_assoc, one_div_mul_cancel hpos_den.ne', mul_one] at hmul
  have hlt : 25 * B * (1 + del - β) < 15 / 4 := by
    calc 25 * B * (1 + del - β) < 25 * B * (1 / (8 * B) + 1 / (40 * B)) :=
          mul_lt_mul_of_pos_left (by simp only [del]; linarith) (by positivity)
      _ = 15 / 4 := by field_simp; ring
  linarith

/-- **Vinogradov–Korobov log-derivative bound** for `|im s| ≥ 4`:
on `1 - c₂ / ((log |im s|)^(6/7) * (log k + log log |im s|)) ≤ re s ≤ 2`,
`‖L'/L(s, χ)‖ ≤ C₂ * (log |im s|)^(6/7) * (log k + log log |im s|)^2`. -/
theorem norm_logDeriv_LFunction_vk_le :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 16 ∧ 0 < C₂ ∧
      ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) (s : ℂ),
        4 ≤ |s.im| →
        1 - c₂ / ((Real.log |s.im|) ^ (6 / 7 : ℝ) *
          (Real.log k + Real.log (Real.log |s.im|))) ≤ s.re →
        s.re ≤ 2 →
        ‖deriv (LFunction χ) s / LFunction χ s‖ ≤
          C₂ * (Real.log |s.im|) ^ (6 / 7 : ℝ) *
            (Real.log k + Real.log (Real.log |s.im|)) ^ 2 := by
  obtain ⟨c₁, hc₁_pos, hc₁_le, hzf⟩ := vk_zero_free
  obtain ⟨C_vk, _, hvk⟩ := norm_LFunction_vk_bound
  obtain ⟨C_ζ, hC_ζ_pos, hζ⟩ := neg_re_logDeriv_one_le
  set C_M := max C_vk 1
  set c₂ := c₁ / 128
  set K_C := max (1000 : ℝ) (C_ζ + Real.log (128 * C_M / c₁) + 200)
  have hKC_ge : 1000 ≤ K_C := le_max_left _ _
  refine ⟨c₂, 1000000 * K_C / c₁, by positivity, by simp only [c₂]; linarith, by positivity,
    fun k _ χ s ht4 hσ hσ2 ↦ ?_⟩
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  set t := s.im
  obtain ⟨hlogt_ge, hloglogt_ge⟩ := log_log_ge_of_three (by linarith : 3 ≤ |t|)
  set D := Real.log k + Real.log (Real.log |t|)
  have hD_ge : (1 / 25 : ℝ) ≤ D := by linarith [Real.log_nonneg hk_real]
  have hL67_ge1 : 1 ≤ (Real.log |t|) ^ (6 / 7 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  set r := c₁ / (16 * (Real.log |t|) ^ (6 / 7 : ℝ) * D)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  by_cases hright : 1 + r / 4 ≤ s.re
  · have hs1 : 1 < s.re := by linarith
    have hser : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤
        (-(deriv (LFunction (1 : DirichletCharacter ℂ 1)) (1 + ((s.re - 1 : ℝ) : ℂ)) /
          LFunction (1 : DirichletCharacter ℂ 1) (1 + ((s.re - 1 : ℝ) : ℂ)))).re := by
      have hcast : (1 : ℂ) + ((s.re - 1 : ℝ) : ℂ) = (s.re : ℂ) := by push_cast; ring
      rw [← norm_neg, neg_logDeriv_LFunction_eq χ hs1, hcast, neg_logDeriv_LFunction_eq 1 (by simpa using hs1),
        LSeries, LSeries]
      change _ ≤ Complex.reCLM _
      rw [Complex.reCLM.map_tsum (LSeriesSummable_twist_vonMangoldt 1 (by simpa using hs1))]
      refine (norm_tsum_le_tsum_norm (LSeriesSummable_twist_vonMangoldt χ hs1).norm).trans
        (Summable.tsum_le_tsum (fun n ↦ ?_) (LSeriesSummable_twist_vonMangoldt χ hs1).norm
          (Complex.reCLM.summable (LSeriesSummable_twist_vonMangoldt 1 (by simpa using hs1))))
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      change ‖LSeries.term _ _ _‖ ≤ (LSeries.term _ _ _).re
      rw [LSeries.norm_term_eq, if_neg hn, LSeries.term_of_ne_zero hn, Pi.mul_apply, Pi.mul_apply,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (1 : DirichletCharacter ℂ 1) n = 1 by simp [Subsingleton.elim (n : ZMod 1) 1],
        one_mul, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n), div_ofReal_re, ofReal_re]
      gcongr; exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
    have hinv : 1 / (s.re - 1) ≤ 64 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D := by
      rw [show 64 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D = 4 / r by simp only [r]; field_simp; ring]
      exact (div_le_div_iff₀ (by linarith) hr_pos).mpr (by linarith)
    have hKC : C_ζ ≤ K_C := by
      have : 0 ≤ Real.log (128 * C_M / c₁) := Real.log_nonneg ((one_le_div hc₁_pos).mpr (by linarith [le_max_right C_vk 1]))
      linarith [le_max_right (1000 : ℝ) (C_ζ + Real.log (128 * C_M / c₁) + 200)]
    have h1 : 64 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ≤ 1600 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by
      calc 64 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ≤ 64 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * (25 * D ^ 2) := by
            gcongr; nlinarith
        _ = 1600 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by ring
    have h2 : C_ζ ≤ 625 * K_C / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by
      have hK1 : K_C ≤ K_C / c₁ := (le_div_iff₀ hc₁_pos).mpr (by nlinarith)
      calc C_ζ ≤ (K_C / c₁) * 1 := by linarith
        _ ≤ (K_C / c₁) * ((Real.log |t|) ^ (6 / 7 : ℝ) * (625 * D ^ 2)) := by gcongr; nlinarith
        _ = 625 * K_C / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by ring
    have hdiv : 1600 / c₁ + 625 * K_C / c₁ ≤ 1000000 * K_C / c₁ := by rw [← add_div]; gcongr; linarith
    have hcomb := (hser.trans (hζ 1 (by linarith) (by linarith))).trans (add_le_add hinv le_rfl)
    have hpos_all : 0 ≤ (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hdiv hpos_all]
  push Not at hright
  set c : ℂ := 1 + r / 4 + t * I
  have hcre : c.re = 1 + r / 4 := by simp [c]
  have hs_cl : s ∈ closedBall c (3 * r / 8) := by
    rw [mem_closedBall, dist_eq_norm, show s - c = ((s.re - (1 + r / 4) : ℝ) : ℂ) by apply Complex.ext <;> simp [c, t],
      norm_real, Real.norm_eq_abs, abs_of_neg (by linarith only [hright])]
    have h1 : r / 8 = c₂ / ((Real.log |t|) ^ (6 / 7 : ℝ) * D) := by simp only [r, c₂]; ring
    linarith only [hσ, h1, hright]
  have hball : ∀ w ∈ ball c (r / 2), 3 ≤ |w.im| ∧ |w.im| ≤ 2 * |t| ∧ 1 / 2 ≤ w.re ∧
      1 - (Real.log |w.im|) ^ (-(6 / 7 : ℝ)) ≤ w.re ∧ w.re ≤ 2 ∧ LFunction χ w ≠ 0 := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have hre : |w.re - (1 + r / 4)| < r / 2 := lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (w - c)) hw
    have him : |w.im - t| < r / 2 := lt_of_le_of_lt (by simpa [c] using Complex.abs_im_le_norm (w - c)) hw
    have hw_lo : 3 ≤ |w.im| := by linarith only [abs_sub_abs_le_abs_sub t w.im, abs_sub_comm t w.im, him, hr_le, ht4]
    have hw_hi : |w.im| ≤ 2 * |t| := by linarith only [abs_sub_abs_le_abs_sub w.im t, him, hr_le, ht4]
    have hw_re_lo : 1 - r / 4 ≤ w.re := by linarith only [neg_abs_le (w.re - (1 + r / 4)), hre]
    have hlogw_le : Real.log |w.im| ≤ 2 * Real.log |t| := by
      calc Real.log |w.im| ≤ Real.log (2 * |t|) := Real.log_le_log (by linarith only [hw_lo]) hw_hi
        _ = Real.log 2 + Real.log |t| := Real.log_mul (by norm_num) (by linarith only [ht4])
        _ ≤ 2 * Real.log |t| := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hlogt_ge]
    have hlogw_pos : 0 < Real.log |w.im| := Real.log_pos (by linarith only [hw_lo])
    have h2pow : (2 : ℝ) ^ (6 / 7 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (6 / 7 : ℝ) ≤ 1)).trans (by simp)
    refine ⟨hw_lo, hw_hi, by linarith only [hw_re_lo, hr_le], ?_, by linarith only [le_abs_self (w.re - (1 + r / 4)), hre, hr_le], ?_⟩
    · have h1 : (2 * Real.log |t|) ^ (-(6 / 7 : ℝ)) ≤ (Real.log |w.im|) ^ (-(6 / 7 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlogw_pos hlogw_le (by norm_num)
      have h2 : r / 4 ≤ (2 * Real.log |t|) ^ (-(6 / 7 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by linarith only [hlogt_ge]), Real.rpow_neg (by norm_num),
          Real.rpow_neg (by linarith only [hlogt_ge]),
          show r / 4 = (c₁ / (64 * D)) * ((Real.log |t|) ^ (6 / 7 : ℝ))⁻¹ by simp only [r]; field_simp; ring]
        gcongr
        calc c₁ / (64 * D) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hc₁_le, hD_ge])
          _ ≤ ((2 : ℝ) ^ (6 / 7 : ℝ))⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) h2pow
      linarith only [hw_re_lo, h1, h2]
    · refine hzf k χ w hw_lo ?_
      have h1 : (Real.log |w.im|) ^ (6 / 7 : ℝ) ≤ 2 * (Real.log |t|) ^ (6 / 7 : ℝ) := by
        calc (Real.log |w.im|) ^ (6 / 7 : ℝ) ≤ (2 * Real.log |t|) ^ (6 / 7 : ℝ) :=
              Real.rpow_le_rpow hlogw_pos.le hlogw_le (by norm_num)
          _ = 2 ^ (6 / 7 : ℝ) * (Real.log |t|) ^ (6 / 7 : ℝ) := Real.mul_rpow (by norm_num) (by linarith only [hlogt_ge])
          _ ≤ 2 * (Real.log |t|) ^ (6 / 7 : ℝ) := by gcongr
      have h2 : Real.log k + Real.log (Real.log |w.im|) ≤ 26 * D := by
        have hll : Real.log (Real.log |w.im|) ≤ Real.log 2 + Real.log (Real.log |t|) := by
          rw [← Real.log_mul (by norm_num) (by linarith only [hlogt_ge])]; exact Real.log_le_log hlogw_pos hlogw_le
        have hDdef : D = Real.log k + Real.log (Real.log |t|) := rfl
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hll, hDdef, hD_ge]
      have hdw_pos : 0 < Real.log k + Real.log (Real.log |w.im|) := by
        have : 1 < Real.log |w.im| := (Real.lt_log_iff_exp_lt (by linarith only [hw_lo])).mpr (by linarith only [Real.exp_one_lt_d9, hw_lo])
        linarith only [Real.log_nonneg hk_real, Real.log_pos this]
      have hprod : (Real.log |w.im|) ^ (6 / 7 : ℝ) * (Real.log k + Real.log (Real.log |w.im|)) ≤
          64 * ((Real.log |t|) ^ (6 / 7 : ℝ) * D) := by
        have hmul := mul_le_mul h1 h2 hdw_pos.le (by positivity)
        have hpos : 0 ≤ (Real.log |t|) ^ (6 / 7 : ℝ) * D := by positivity
        linarith only [hmul, hpos]
      have hdiv_le : r / 4 ≤ c₁ / ((Real.log |w.im|) ^ (6 / 7 : ℝ) * (Real.log k + Real.log (Real.log |w.im|))) := by
        have hr4 : r / 4 = c₁ / (64 * ((Real.log |t|) ^ (6 / 7 : ℝ) * D)) := by simp only [r]; ring
        rw [hr4]
        exact div_le_div_of_nonneg_left hc₁_pos.le (by positivity) hprod
      linarith only [hw_re_lo, hdiv_le]
  set M := (8 / r) * C_M * (k : ℝ) ^ 2 * Real.log (k * (2 * |t|) + 2)
  have hlog2k_ge : 1 ≤ Real.log ((k : ℝ) * (2 * |t|) + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by nlinarith only [hk_real, ht4, Real.exp_one_lt_d9])
  have hM_ge1 : 1 ≤ M := by
    have h8r : 1 ≤ 8 / r := (one_le_div hr_pos).mpr (by linarith only [hr_le])
    have hCM1 : 1 ≤ C_M := le_max_right _ _
    have h1 : 1 ≤ (8 / r) * C_M := by nlinarith only [h8r, hCM1]
    have h2 : 1 ≤ (k : ℝ) ^ 2 * Real.log (k * (2 * |t|) + 2) := by nlinarith only [hk_real, hlog2k_ge]
    have hMeq : M = ((8 / r) * C_M) * ((k : ℝ) ^ 2 * Real.log (k * (2 * |t|) + 2)) := by simp only [M]; ring
    nlinarith only [hMeq, h1, h2]
  have hbc := norm_logDeriv_le_of_norm_le (F := LFunction χ) (c := c) (z := s) (r₁ := 3 * r / 8) (r₂ := r / 2)
    (M := M) (by positivity) (by linarith) hM_ge1
    (fun w hw ↦ (differentiableAt_LFunction χ w (Or.inl fun h ↦ by
      have := (hball w hw).1; rw [h, one_im, abs_zero] at this; linarith)).differentiableWithinAt)
    (fun w hw ↦ (hball w hw).2.2.2.2.2)
    (fun w hw ↦ by
      obtain ⟨hw3, hw_hi, hw_h, hw_vk, hw_2, _⟩ := hball w hw
      have hlogw_nn : 0 ≤ Real.log ((k : ℝ) * |w.im| + 2) := Real.log_nonneg (by nlinarith only [hk_real, hw3])
      have hlog_mono : Real.log ((k : ℝ) * |w.im| + 2) ≤ Real.log ((k : ℝ) * (2 * |t|) + 2) :=
        Real.log_le_log (by positivity) (by nlinarith only [hk_real, hw_hi])
      have hlb : r / 8 ≤ ‖LFunction χ c‖ := by
        have h := le_norm_LFunction_div_two χ (by positivity : 0 < r / 4) (by linarith only [hr_le]) hcre
        linarith only [h]
      calc ‖LFunction χ w‖ ≤ C_vk * (k : ℝ) ^ 2 * Real.log (k * |w.im| + 2) := hvk k χ w (by linarith only [hw3]) hw_h hw_vk hw_2
        _ ≤ C_M * (k : ℝ) ^ 2 * Real.log (k * (2 * |t|) + 2) := by
            gcongr; exact le_max_left C_vk 1
        _ = M * (r / 8) := by simp only [M]; field_simp
        _ ≤ M * ‖LFunction χ c‖ := mul_le_mul_of_nonneg_left hlb (by linarith only [hM_ge1]))
    hs_cl
  have hlogM_le : Real.log M ≤ 25 * K_C * D := by
    have hlogM_sum : Real.log M = Real.log (128 * C_M / c₁) + (6 / 7 : ℝ) * Real.log (Real.log |t|) +
        Real.log D + 2 * Real.log k + Real.log (Real.log (k * (2 * |t|) + 2)) := by
      rw [show M = (128 * C_M / c₁) * (Real.log |t|) ^ (6 / 7 : ℝ) * D * (k : ℝ) ^ 2 * Real.log (k * (2 * |t|) + 2) by
            simp only [M, r]; field_simp; ring,
        Real.log_mul (by positivity) (by linarith only [hlog2k_ge]), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by linarith only [hD_ge]), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by linarith only [hlogt_ge]), Real.log_pow]
      push_cast; ring
    have hlogD := (Real.log_le_sub_one_of_pos (by linarith only [hD_ge] : 0 < D)).trans (sub_le_self _ zero_le_one)
    have hloglog := log_log_mul_add_le hk_real (by linarith only [ht4] : 3 ≤ |t|) hlogt_ge (by norm_num) (by norm_num : (2 : ℝ) ≤ 4)
    have hconst : Real.log (128 * C_M / c₁) + 3 ≤ K_C - 100 := by
      linarith only [le_max_right (1000 : ℝ) (C_ζ + Real.log (128 * C_M / c₁) + 200), hC_ζ_pos]
    have hDdef : D = Real.log k + Real.log (Real.log |t|) := rfl
    have h1 : K_C - 100 ≤ 25 * (K_C - 100) * D := by nlinarith only [hKC_ge, hD_ge]
    rw [hlogM_sum]
    linarith only [h1, hconst, hlogD, hloglog, hDdef, Real.log_nonneg hk_real, hloglogt_ge, hD_ge]
  rw [show 4 * (3 * r / 8 + r / 2) / (r / 2 - 3 * r / 8) ^ 2 = 3584 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D by
    have : 4 * (3 * r / 8 + r / 2) / (r / 2 - 3 * r / 8) ^ 2 = 224 / r := by field_simp; ring
    rw [this]; simp only [r]; field_simp; ring] at hbc
  calc ‖deriv (LFunction χ) s / LFunction χ s‖
      ≤ 3584 / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D * (25 * K_C * D) := hbc.trans (by gcongr)
    _ = 89600 * K_C / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by ring
    _ ≤ 1000000 * K_C / c₁ * (Real.log |t|) ^ (6 / 7 : ℝ) * D ^ 2 := by gcongr; linarith

end Erdos408.ZeroFree
