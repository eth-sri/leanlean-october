module
public import WrittenDensity.RightDensity
public import WrittenDensity.RightHalasz
public import LaterPairs.NativeSharpRows78
public import MathCollab.Density.Stronger.ShortPoweredHeight
public import MathCollab.Density.Stronger.ShortZeroCount
public import MathCollab.Density.DensityDyadicSummation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Real Complex MeasureTheory Set Filter Finset
open MathCollab.Density MathCollab.Density.Contour MathCollab.Density.ZetaGrowth
open MathCollab.Density.Stronger
open scoped BigOperators Topology

namespace Montgomery.WrittenDensity

/-! # Zero-density bound P10 (`3(1-σ)/(10σ-7)`) on `[17/19, 1)` without `OAI` -/

/-- Relating `detectingPolynomial` to a standard Dirichlet polynomial `∑ a_n n^{-it}`. -/
private lemma norm_detectingPolynomial_eq_dirichletSum {M : ℕ} (hM : 0 < M)
    (a : ℕ → ℂ) (t : ℝ) :
    ‖detectingPolynomial M a t‖ =
      ‖∑ n ∈ Finset.Ioc M (2 * M), starRingEnd ℂ (a n) * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hphase : ∀ n ∈ Finset.Ioc M (2 * M),
      starRingEnd ℂ (dirichletPhase ((n : ℝ) / M) t) =
        Complex.exp (I * ((t * Real.log (M : ℝ) : ℝ) : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    intro n hn
    have hnPos : (0 : ℝ) < n := by exact_mod_cast (lt_trans hM (Finset.mem_Ioc.mp hn).1)
    have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
    unfold dirichletPhase
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [Complex.cpow_def_of_ne_zero hnNe, ← Complex.exp_add]
    congr 1
    rw [Real.log_div hnPos.ne' hMpos.ne', ← Complex.ofReal_natCast, ← Complex.ofReal_log hnPos.le]
    push_cast; ring
  have hconj : starRingEnd ℂ (detectingPolynomial M a t) =
      Complex.exp (I * ((t * Real.log (M : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Ioc M (2 * M), starRingEnd ℂ (a n) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    unfold detectingPolynomial
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [map_mul, hphase n hn]; ring
  rw [← RCLike.norm_conj (detectingPolynomial M a t), hconj, norm_mul]
  have hunit : ‖Complex.exp (I * ((t * Real.log (M : ℝ) : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, mul_re, I_re, I_im, ofReal_re, ofReal_im]; norm_num
  rw [hunit, one_mul]

private lemma integrable_sq_mul_exp_neg_abs :
    Integrable (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-|t|)) volume := by
  refine (integrable_inv_one_add_sq.const_mul 24).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have ht0 := abs_nonneg t
  have h4 : (1 + |t|) ^ 4 ≤ 24 * Real.exp |t| := by
    have h := Real.sum_le_exp_of_nonneg ht0 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have hsq := sq_abs t
    nlinarith [sq_nonneg |t|, sq_nonneg (|t| ^ 2)]
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h1t : (1 + |t|) ^ 2 * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
    have hsq := sq_abs t
    nlinarith [sq_nonneg (1 + |t|), sq_nonneg |t|]
  linarith

/-- Uniform Gamma decay on a vertical line `Re(s) = a ∈ [-1/2, -c]` (`c > 0`). -/
private lemma norm_Gamma_neg_strip_le {a c : ℝ} (ha_lo : -(1 / 2 : ℝ) ≤ a) (ha_hi : a ≤ -c)
    (hc : 0 < c) (t : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * I)‖ ≤ (12 / c) * (1 + |t|) * Real.exp (-|t|) := by
  set s : ℂ := (a : ℂ) + (t : ℂ) * I
  have hs_ne : s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hs_norm : c ≤ ‖s‖ := by
    have hre := Complex.abs_re_le_norm s
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hre
    rw [abs_of_neg (by linarith)] at hre
    linarith
  have hgam_eq : Complex.Gamma s = Complex.Gamma (s + 1) / s := by
    rw [Complex.Gamma_add_one s hs_ne, mul_div_cancel_left₀ _ hs_ne]
  have hgam_hi : ‖Complex.Gamma (s + 1)‖ ≤ 12 * (1 + |t|) * Real.exp (-|t|) := by
    have h := GammaBounds.norm_Gamma_positive_strip_le_exp (s := a + 1) (t := t)
      (by linarith) (by linarith)
    have hs1 : GammaBounds.stripPoint (a + 1) t = s + 1 := by
      unfold GammaBounds.stripPoint; push_cast; ring
    rwa [hs1] at h
  rw [hgam_eq, norm_div]
  calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
      ≤ (12 * (1 + |t|) * Real.exp (-|t|)) / c :=
        div_le_div₀ (by positivity) hgam_hi hc hs_norm
    _ = (12 / c) * (1 + |t|) * Real.exp (-|t|) := by ring

/-- Shifting the detector contour from `Re(s) = 1/2` to `Re(s) = α - Re(ρ)` for any
    `1/2 ≤ α < Re(ρ) < 1`, assuming a polynomial zeta bound on `Re(z) = α`. -/
private theorem smoothedDetector_contour_shift_alpha {ρ : ℂ} {X Y α q Cζ : ℝ}
    (hY : 1 ≤ Y) (hβ : 3 / 4 ≤ ρ.re) (hα : 1 / 2 ≤ α) (hαβ : α < ρ.re) (hβ' : ρ.re < 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hCζ : 0 < Cζ)
    (hZeta : ∀ t : ℝ, ‖riemannZeta ((α : ℂ) + (t : ℂ) * I)‖ ≤ Cζ * (1 + |t|) ^ q)
    (hZero : riemannZeta ρ = 0) :
    smoothedDetector ρ X (1 / Y) = detectorResidue ρ X Y +
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        detectorKernel ρ X Y (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)) := by
  let a : ℝ := α - ρ.re
  let F := detectorKernel ρ X Y
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hleft_int : Integrable (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)) := by
    have he : ∀ t : ℝ, ρ + ((a : ℂ) + (t : ℂ) * I) = (α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I := fun t => by
      apply Complex.ext <;> simp [a]
    have hcont : Continuous (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)) := by
      unfold F detectorKernel
      refine Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_
      · exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simpa using hYpos))
      · refine continuous_iff_continuousAt.mpr fun t => (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
        intro m hm; have := congrArg Complex.re hm; simp at this
        rcases m with _ | m
        · simp at this; linarith
        · have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          linarith
      · exact continuous_iff_continuousAt.mpr fun t =>
          (differentiableAt_zetaMollifier X _).continuousAt.comp (by fun_prop)
      · refine continuous_iff_continuousAt.mpr fun t => (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
        rw [he]; intro h; have := congrArg Complex.re h; simp at this; linarith
    refine (integrable_sq_mul_exp_neg_abs.const_mul
        (Y ^ a * (12 / (ρ.re - α)) * (⌊X⌋₊ : ℝ) * (Cζ * (1 + |ρ.im|)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    dsimp [F, detectorKernel]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos,
      show ((a : ℂ) + (t : ℂ) * I).re = a by simp]
    have hgam := norm_Gamma_neg_strip_le (a := a) (c := ρ.re - α) (by linarith) (by dsimp [a]; linarith) (by linarith) t
    have hmoll := norm_zetaMollifier_le_cutoff X (s := ρ + ((a : ℂ) + (t : ℂ) * I)) (by rw [he]; simp; linarith)
    have hzeta : ‖riemannZeta (ρ + ((a : ℂ) + (t : ℂ) * I))‖ ≤ Cζ * (1 + |ρ.im|) * (1 + |t|) := by
      rw [he]
      have h1 : (1 + |ρ.im + t|) ^ q ≤ 1 + |ρ.im + t| := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (ρ.im + t)]) hq1
      have h2 : 1 + |ρ.im + t| ≤ (1 + |ρ.im|) * (1 + |t|) := by
        have := abs_add_le ρ.im t; nlinarith [abs_nonneg ρ.im, abs_nonneg t]
      exact (hZeta (ρ.im + t)).trans ((mul_le_mul_of_nonneg_left (h1.trans h2) hCζ.le).trans_eq (by ring))
    calc Y ^ a * ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * I)‖ *
          ‖zetaMollifier X (ρ + ((a : ℂ) + (t : ℂ) * I))‖ *
          ‖riemannZeta (ρ + ((a : ℂ) + (t : ℂ) * I))‖
        ≤ Y ^ a * ((12 / (ρ.re - α)) * (1 + |t|) * Real.exp (-|t|)) * (⌊X⌋₊ : ℝ) *
            (Cζ * (1 + |ρ.im|) * (1 + |t|)) := by gcongr
      _ = _ := by ring
  rw [smoothedDetector_eq_rightContour hYpos hβ]
  exact vertical_contour_shift_of_rectangle F a (1 / 2) (detectorResidue ρ X Y)
    hleft_int (integrable_detectorKernel_right hYpos hβ)
    (fun sgn hsgn => tendsto_detector_horizontal_integral_alpha hY hα (by linarith) hβ'.le hsgn)
    ((eventually_gt_atTop |ρ.im|).mono fun R hR => detector_finite_rectangle_kernel_alpha hYpos hα hαβ hβ' hR hZero)

/-- Generalized zero detector: if `δ/2 + q < y * (σ - α)` and `‖ζ(α + it)‖ ≤ Cζ (1+|t|)^q`,
    then for all sufficiently large `T` every zero `ρ` with `σ ≤ Re(ρ) < 1, T ≤ |Im(ρ)| ≤ 2T`
    has `‖detectorTail ρ (T^δ) (T^y)‖ ≥ 1/2`. -/
private theorem detectorTail_eventually_large_alpha {σ α q Cζ y δ : ℝ}
    (hσ : 3 / 4 < σ) (hσ1 : σ < 1) (hα : 1 / 2 ≤ α) (hασ : α < σ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hCζ : 0 < Cζ)
    (hy0 : 0 < y) (hy1 : y < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmargin : δ / 2 + q < y * (σ - α))
    (hZeta : ∀ t : ℝ, ‖riemannZeta ((α : ℂ) + (t : ℂ) * I)‖ ≤ Cζ * (1 + |t|) ^ q) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2 * T → riemannZeta ρ = 0 →
      (1 / 2 : ℝ) ≤ ‖detectorTail ρ (T ^ δ) (T ^ y)‖ := by
  have hG_int : Integrable (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-|t|)) volume :=
    integrable_sq_mul_exp_neg_abs
  set G : ℝ := ∫ t : ℝ, (1 + |t|) ^ 2 * Real.exp (-|t|)
  set C_int : ℝ := (72 / (σ - α)) * Cζ * G
  set gap : ℝ := y * (σ - α) - (δ / 2 + q)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hsmall_int : ∀ᶠ T : ℝ in atTop, C_int * T ^ (-gap) < 1 / 8 := by
    have ht := (tendsto_rpow_neg_atTop hgap).const_mul C_int
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  have hsmall_res : ∀ᶠ T : ℝ in atTop, 72 * T ^ 3 * Real.exp (-T) < 1 / 8 := by
    have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 72
    simpa only [mul_zero, mul_assoc] using hp.eventually (gt_mem_nhds (by norm_num))
  have hY4 : ∀ᶠ T : ℝ in atTop, (4 : ℝ) ≤ T ^ y :=
    (tendsto_rpow_atTop hy0).eventually (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hY4, hsmall_int, hsmall_res]
    with T hT hY4_T hint_sm hres_sm
  intro ρ hβ hβ' hγ hγ' hzero
  have hTpos : 0 < T := by linarith
  have hX1  := Real.one_le_rpow hT hδ0.le
  have hXT : T ^ δ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hδ1.le
  have hY1 : 1 ≤ T ^ y := by linarith
  have hYT : T ^ y ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT hy1.le
  have hβ34 : 3 / 4 ≤ ρ.re := hσ.le.trans hβ
  -- Contour shift to α:
  have hshift := smoothedDetector_contour_shift_alpha (X := T ^ δ) (Y := T ^ y) (α := α)
    hY1 hβ34 hα (lt_of_lt_of_le hασ hβ) hβ' hq hq1 hCζ hZeta hzero
  -- Bound the residue:
  have hres_bd : ‖detectorResidue ρ (T ^ δ) (T ^ y)‖ < 1 / 8 :=
    (norm_residue_le hT (by linarith) hXT hY1 hYT hβ34 hβ'.le hγ hγ').trans_lt hres_sm
  -- Bound the shifted vertical integral:
  have hint_bd : ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      detectorKernel ρ (T ^ δ) (T ^ y) (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ < 1 / 8 := by
    rw [norm_mul]
    have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have he : ∀ t : ℝ, ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) =
        (α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I := by
      intro t; apply Complex.ext <;> simp
    have hpt : ∀ t : ℝ,
        ‖detectorKernel ρ (T ^ δ) (T ^ y) (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          ((72 / (σ - α)) * Cζ * T ^ (-gap)) * ((1 + |t|) ^ 2 * Real.exp (-|t|)) := by
      intro t
      dsimp [detectorKernel]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < T ^ y)]
      have hre : (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I).re = α - ρ.re := by simp
      rw [hre]
      have hYpow : (T ^ y) ^ (α - ρ.re) ≤ T ^ (-(y * (σ - α))) := by
        rw [← Real.rpow_mul hTpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hT (by nlinarith)
      have hgam := norm_Gamma_neg_strip_le (a := α - ρ.re) (c := σ - α)
        (by linarith) (by linarith) (by linarith) t
      have hmoll : ‖zetaMollifier (T ^ δ) (ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
          2 * T ^ (δ / 2) := by
        have h := norm_zetaMollifier_le_two_sqrt (X := T ^ δ)
          (s := ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)) (by linarith) (by rw [he]; simp; linarith)
        have hsq : Real.sqrt (T ^ δ) = T ^ (δ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; congr 1; ring
        rwa [hsq] at h
      have hzeta : ‖riemannZeta (ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
          3 * Cζ * T ^ q * (1 + |t|) := by
        rw [he]
        have hz := hZeta (ρ.im + t)
        have h1 : (1 + |ρ.im + t|) ^ q ≤ 3 * T ^ q * (1 + |t|) :=
          detector_shifted_rpow_le hT hγ' hq hq1
        calc ‖riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖
            ≤ Cζ * (1 + |ρ.im + t|) ^ q := hz
          _ ≤ Cζ * (3 * T ^ q * (1 + |t|)) := mul_le_mul_of_nonneg_left h1 hCζ.le
          _ = 3 * Cζ * T ^ q * (1 + |t|) := by ring
      have hexp_comb : T ^ (-(y * (σ - α))) * T ^ (δ / 2) * T ^ q = T ^ (-gap) := by
        rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
        congr 1; ring
      calc (T ^ y) ^ (α - ρ.re) * ‖Complex.Gamma (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)‖ *
            ‖zetaMollifier (T ^ δ) (ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ *
            ‖riemannZeta (ρ + (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖
          ≤ T ^ (-(y * (σ - α))) * ((12 / (σ - α)) * (1 + |t|) * Real.exp (-|t|)) *
              (2 * T ^ (δ / 2)) * (3 * Cζ * T ^ q * (1 + |t|)) := by
            have hσa : 0 < σ - α := by linarith
            gcongr
        _ = ((72 / (σ - α)) * Cζ * (T ^ (-(y * (σ - α))) * T ^ (δ / 2) * T ^ q)) *
              ((1 + |t|) ^ 2 * Real.exp (-|t|)) := by ring
        _ = ((72 / (σ - α)) * Cζ * T ^ (-gap)) * ((1 + |t|) ^ 2 * Real.exp (-|t|)) := by
            rw [hexp_comb]
    have hdom_int := hG_int.const_mul ((72 / (σ - α)) * Cζ * T ^ (-gap))
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        detectorKernel ρ (T ^ δ) (T ^ y) (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)) volume := by
      refine Continuous.aestronglyMeasurable ?_
      unfold detectorKernel
      refine Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_
      · exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by positivity))
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        refine (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
        intro m hm; have := congrArg Complex.re hm; simp at this
        rcases m with _ | m
        · simp at this; linarith
        · have hge1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          linarith
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        exact (differentiableAt_zetaMollifier (T ^ δ) _).continuousAt.comp (by fun_prop)
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
        rw [he]; intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint_le : ‖∫ t : ℝ, detectorKernel ρ (T ^ δ) (T ^ y)
        (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_int * T ^ (-gap) := by
      calc _ ≤ ∫ t : ℝ, ‖detectorKernel ρ (T ^ δ) (T ^ y)
              (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, ((72 / (σ - α)) * Cζ * T ^ (-gap)) * ((1 + |t|) ^ 2 * Real.exp (-|t|)) :=
            integral_mono (hdom_int.mono' hmeas (Eventually.of_forall hpt)).norm hdom_int hpt
        _ = C_int * T ^ (-gap) := by rw [integral_const_mul]; ring
    exact ((mul_le_mul hc hint_le (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)).trans_lt hint_sm
  have hsm_lt : ‖smoothedDetector ρ (T ^ δ) (1 / T ^ y)‖ < 1 / 4 := by
    rw [hshift]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hd := detectorTail_decomposition hX1 (show 0 < T ^ y by linarith) (show 0 ≤ ρ.re by linarith)
  have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-1 / T ^ y) := by
    have hexp := Real.add_one_le_exp (-1 / T ^ y)
    have hinv : 1 / T ^ y ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [neg_div] at hexp ⊢; linarith
  have htri : ‖(Real.exp (-1 / T ^ y) : ℂ)‖ ≤
      ‖smoothedDetector ρ (T ^ δ) (1 / T ^ y)‖ + ‖detectorTail ρ (T ^ δ) (T ^ y)‖ := by
    have heq : (Real.exp (-1 / T ^ y) : ℂ) =
        smoothedDetector ρ (T ^ δ) (1 / T ^ y) - detectorTail ρ (T ^ δ) (T ^ y) := by
      rw [← hd]; ring
    rw [heq]; exact norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htri
  linarith

/-- Main theorem: `N(σ, T) ≤ C T^(3(1-σ)/(10σ-7) + ε)` for ALL `17/19 ≤ σ < 1` and `ε > 0`,
    proved natively via `TTY1` zero-detector contour shift + `halasz_twelfth_large_values`. -/
theorem density_p10_right {σ ε : ℝ} (hlo : 17 / 19 ≤ σ) (hhi : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (10 * σ - 7) + ε) := by
  classical
  have hσ34 : 3 / 4 < σ := by linarith
  have h10 : 0 < 10 * σ - 7 := by linarith
  -- Exponent pair TTY1 = (89/1282, 997/1282), α = l - k = 908/1282 = 454/641:
  set k₀ : ℝ := 89 / 1282
  set l₀ : ℝ := 997 / 1282
  set α : ℝ := l₀ - k₀
  have hα_val : α = 454 / 641 := by norm_num
  have hα_lo : 1 / 2 ≤ α := by rw [hα_val]; norm_num
  have hα_lt : α < σ := by rw [hα_val]; linarith
  -- Key window parameter a = 1 / (10*σ - 7):
  set a : ℝ := 1 / (10 * σ - 7)
  have ha_pos : 0 < a := by positivity
  have ha_hi : a ≤ 19 / 37 := by
    rw [div_le_iff₀ h10]; linarith
  -- Strict inequality k₀ / (σ - α) < 3 * a / 4 on [17/19, 1):
  have hwindow_gap : k₀ / (σ - α) < 3 * a / 4 := by
    have hσα : 0 < σ - α := by linarith
    dsimp [a, k₀]
    rw [hα_val]
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    field_simp [h10.ne', hσα.ne']
    nlinarith
  set y : ℝ := (k₀ / (σ - α) + 3 * a / 4) / 2
  have hy_lo : k₀ / (σ - α) < y := by dsimp [y]; linarith
  have hy_hi : y < 3 * a / 4 := by dsimp [y]; linarith
  have hy_pos : 0 < y := lt_trans (by dsimp [k₀]; positivity) hy_lo
  have hy_lt1 : y < 1 := lt_of_lt_of_le hy_hi (by linarith)
  -- Choose ε₁, δ > 0 so that δ/2 + k₀ + ε₁ < y * (σ - α):
  have hmargin0 : k₀ < y * (σ - α) := (div_lt_iff₀ (by linarith)).mp hy_lo
  set gap0 : ℝ := y * (σ - α) - k₀
  have hgap0 : 0 < gap0 := by dsimp [gap0]; linarith
  set ε₁ : ℝ := min (gap0 / 4) (1 / 100)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  set δ : ℝ := min (gap0 / 2) (1 / 100)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hq_lo : 0 ≤ k₀ + ε₁ := by dsimp [k₀]; positivity
  have hq_hi : k₀ + ε₁ ≤ 1 := by
    have : ε₁ ≤ 1 / 100 := min_le_right _ _
    dsimp [k₀]; linarith
  have hmargin : δ / 2 + (k₀ + ε₁) < y * (σ - α) := by
    have h1 : δ ≤ gap0 / 2 := min_le_left _ _
    have h2 : ε₁ ≤ gap0 / 4 := min_le_left _ _
    dsimp [gap0] at h1 h2; linarith
  -- Obtain the zeta bound on Re(s) = α from TTY1:
  obtain ⟨Cζ, hCζ, hZeta⟩ := ExponentPair.riemannZeta_bound
    TaoTrudgianYang2025.exponentPair_taoTrudgianYang_firstNew
    (by rw [show (997 / 1282 : ℝ) - 89 / 1282 = 454 / 641 by norm_num]; norm_num)
    (by rw [show (997 / 1282 : ℝ) - 89 / 1282 = 454 / 641 by norm_num]; norm_num)
    hε₁_pos
  -- Choose η > 0 and max power K:
  set η : ℝ := min (ε / 40) (1 / 100)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : 40 * η ≤ ε := by have := min_le_left (ε / 40) (1 / 100); linarith
  set K : ℕ := Nat.ceil (2 * a / δ) + 2
  -- Obtain twelfth-moment Halász–Montgomery large values constant and local multiplicity constant:
  obtain ⟨C_LV, hC_LV, hLV⟩ := halasz_twelfth_large_values hη_pos
  obtain ⟨C_loc, hC_loc, hloc⟩ := zeta_local_multiplicity_bound
  -- Eventual helper bounds on T:
  have hYlog_le : ∀ᶠ T : ℝ in atTop, T ^ y * (Real.log T) ^ 2 ≤ T ^ (3 * a / 4) := by
    have hd : 0 < 3 * a / 4 - y := by linarith
    have hl := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hd).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT hlt
    have hTpos : 0 < T := by linarith
    have hlog_sq : (Real.log T) ^ 2 ≤ T ^ (3 * a / 4 - y) := by
      rw [← Real.rpow_two]
      exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hTpos _)).mp hlt).le.trans_eq (one_mul _)
    calc T ^ y * (Real.log T) ^ 2
        ≤ T ^ y * T ^ (3 * a / 4 - y) :=
          mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hTpos.le _)
      _ = T ^ (3 * a / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
  have hXlow : ∀ᶠ T : ℝ in atTop, T ^ (δ / 2) ≤ T ^ δ / 4 := by
    have ht := (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with T hT h4
    have hTpos : 0 < T := by linarith
    rw [le_div_iff₀ (by norm_num)]
    calc T ^ (δ / 2) * 4 ≤ T ^ (δ / 2) * T ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hTpos.le _)
      _ = T ^ δ := by rw [← Real.rpow_add hTpos]; congr 1; ring
  have h2K_le : ∀ᶠ T : ℝ in atTop, (2 : ℝ) ^ K * T ^ (3 * a / 2) ≤ T ^ 2 := by
    have hd : 0 < 2 - 3 * a / 2 := by linarith
    have ht := (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((2 : ℝ) ^ K))
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with T hT hK2
    have hTpos : 0 < T := by linarith
    calc (2 : ℝ) ^ K * T ^ (3 * a / 2)
        ≤ T ^ (2 - 3 * a / 2) * T ^ (3 * a / 2) :=
          mul_le_mul_of_nonneg_right hK2 (Real.rpow_nonneg hTpos.le _)
      _ = T ^ 2 := by rw [← Real.rpow_add hTpos, show (2 - 3 * a / 2) + 3 * a / 2 = (2 : ℝ) by ring,
          Real.rpow_two]
  -- Absorb all log factors into T ^ η:
  have hlog_absorb : ∀ᶠ T : ℝ in atTop,
      (2 * C_loc * Real.log (2 * T)) * (144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
        (C_LV * ((2 : ℝ) ^ (2 * K) + 1)) ≤ T ^ η := by
    have hl := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη_pos).tendsto_div_nhds_zero
    set C_big : ℝ := 2 * C_loc * 2 * 144 * (K : ℝ) ^ 2 * (C_LV * ((2 : ℝ) ^ (2 * K) + 1))
    have hC_big : 0 < C_big := by positivity
    filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
      hl.eventually (gt_mem_nhds (one_div_pos.mpr hC_big))] with T hT hlog hlt
    have hTpos : 0 < T := by linarith
    have hlog2 : Real.log (2 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) hTpos.ne']
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hcube : (Real.log T) ^ 3 ≤ (1 / C_big) * T ^ η := by
      have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hTpos _)).mp hlt
      simpa only [Real.rpow_ofNat] using h.le
    calc (2 * C_loc * Real.log (2 * T)) * (144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
          (C_LV * ((2 : ℝ) ^ (2 * K) + 1))
        ≤ (2 * C_loc * (2 * Real.log T)) * (144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
            (C_LV * ((2 : ℝ) ^ (2 * K) + 1)) := by gcongr
      _ = C_big * (Real.log T) ^ 3 := by dsimp [C_big]; ring
      _ ≤ C_big * ((1 / C_big) * T ^ η) := mul_le_mul_of_nonneg_left hcube hC_big.le
      _ = T ^ η := by field_simp [hC_big.ne']
  -- Eventual slab bound:
  have hslab : ∀ᶠ T : ℝ in atTop,
      (zetaSlabCount σ T (2 * T) : ℝ) ≤ 1 * T ^ (3 * (1 - σ) / (10 * σ - 7) + ε) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 16,
      log_sq_eventually_le_height,
      shortTaylor_cutoff_error_eventually,
      detectorTail_eventually_large_alpha hσ34 hhi hα_lo hα_lt hq_lo hq_hi hCζ
        hy_pos hy_lt1 hδ_pos hδ_lt1 hmargin hZeta,
      exists_normalizedSmoothPowered_height hη_pos K,
      normalizedSmoothPoweredCoefficient_eventually hη_pos K,
      hYlog_le, hXlow, h2K_le, hlog_absorb]
      with T hT hlog16 hlogSq hsc hdet hpow_ht hpow_norm hYlog hXlo h2Kle habsorb
    have hT1 : 1 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    have hlog1 : 1 ≤ Real.log T := by linarith
    have hX0 : 0 ≤ T ^ δ := Real.rpow_nonneg hTpos.le _
    have hXT : T ^ δ ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hδ_lt1.le
    have hY1 : 1 ≤ T ^ y := Real.one_le_rpow hT1 hy_pos.le
    have hYT : T ^ y ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hy_lt1.le
    have hR : 1 ≤ T ^ y * (Real.log T) ^ 2 := by nlinarith
    have hRT : T ^ y * (Real.log T) ^ 2 ≤ T ^ 2 := by
      calc T ^ y * (Real.log T) ^ 2 ≤ T * T := mul_le_mul hYT hlogSq (sq_nonneg _) hTpos.le
        _ = T ^ 2 := by ring
    -- Build finite index set J of admissible powered tuples (j, e, r, k, l):
    let Jraw : Finset (((ℤ × ℕ) × ℕ) × ℕ × ℕ) :=
      (((smoothScaleIndices (T ^ y * (Real.log T) ^ 2)).product (Finset.range 2)).product
        (Finset.range (detectorTaylorCutoff T + 1))).product
        ((Finset.Icc 1 K).product (Finset.range K))
    let scaleOf : (((ℤ × ℕ) × ℕ) × ℕ × ℕ) → ℕ := fun q =>
      2 ^ q.2.2 * (smoothHalfScale q.1.1.1 q.1.1.2) ^ q.2.1
    let coeffOf : (((ℤ × ℕ) × ℕ) × ℕ × ℕ) → ℕ → ℂ := fun q =>
      normalizedSmoothPoweredCoefficient η T (T ^ δ) (T ^ y) q.1.1.1 q.1.1.2 q.1.2 q.2.1
    let J : Finset (((ℤ × ℕ) × ℕ) × ℕ × ℕ) := Jraw.filter fun q =>
      T ^ a ≤ (scaleOf q : ℝ) ∧
      (scaleOf q : ℝ) ≤ (2 : ℝ) ^ K * T ^ (3 * a / 2) ∧
      (2 * (smoothHalfScale q.1.1.1 q.1.1.2 : ℝ)) ^ q.2.1 ≤ T ^ 2
    -- Cardinality of J:
    have hJ_card : (J.card : ℝ) ≤ 144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2 := by
      have hsub : J.card ≤ Jraw.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hscale_card := smoothScaleIndices_card_le_log hT1 hlog1 hR hRT
      have hcut_card := detectorTaylorCutoff_le_log hlog1
      have hIcc_card : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by
        simp [Nat.card_Icc]
      calc (J.card : ℝ) ≤ (Jraw.card : ℝ) := by exact_mod_cast hsub
        _ = ((smoothScaleIndices (T ^ y * (Real.log T) ^ 2)).card : ℝ) * 2 *
              ((detectorTaylorCutoff T : ℝ) + 1) * (K : ℝ) * (K : ℝ) := by
            simp [Jraw, Nat.card_Icc]
            ring
        _ ≤ (6 * Real.log T) * 2 * (12 * Real.log T) * (K : ℝ) * (K : ℝ) := by
            have hcutR : (detectorTaylorCutoff T : ℝ) + 1 ≤ 12 * Real.log T := by
              exact_mod_cast hcut_card
            gcongr
        _ = 144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2 := by ring
    -- Every zero in zetaZeroFinset σ T (2*T) is covered by some q ∈ J:
    have hcover : ∀ ρ ∈ zetaZeroFinset σ T (2 * T), ∃ q ∈ J,
        (scaleOf q : ℝ) ^ σ * T ^ (-2 * η) ≤
          ‖detectingPolynomial (scaleOf q) (coeffOf q) ρ.im‖ := by
      intro ρ hρ
      have hz := mem_zetaZeroFinset.mp hρ
      have hβ : σ ≤ ρ.re := hz.2.1
      have hβ' : ρ.re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hz.1.1
      have hγ : T ≤ |ρ.im| := by rw [abs_of_nonneg (by linarith [hz.2.2.1])]; exact hz.2.2.1
      have hγ' : |ρ.im| ≤ 2 * T := by rw [abs_of_nonneg (by linarith [hz.2.2.1])]; exact hz.2.2.2
      have htail_large := hdet ρ hβ hβ' hγ hγ' hz.1.1
      have htail_small := smoothDetectorBlock_scale_tail_le_two_rpow hT1 hlog16 hX0 hXT hY1 hYT
        (by linarith : 0 ≤ ρ.re)
      have h2T : 2 * T ^ (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.rpow_neg hTpos.le, Real.rpow_two, show 2 * (T ^ 2)⁻¹ = 2 / T ^ 2 by ring]
        rw [div_le_iff₀ (sq_pos_of_pos hTpos)]; nlinarith
      obtain ⟨j, hj, h2j_lo, hblock_raw⟩ := exists_smoothDetectorBlock
        (by linarith : 0 < T ^ y) (by linarith : 0 ≤ ρ.re) hR (by norm_num : (0 : ℝ) < 1 / 2)
        htail_large (by simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using htail_small.trans h2T)
      have hcard_sc := smoothScaleIndices_card_le_log hT1 hlog1 hR hRT
      have hblock : (1 / (24 * Real.log T) : ℝ) ≤ ‖smoothDetectorBlock ρ (T ^ δ) (T ^ y) j‖ := by
        have hcpos : (0 : ℝ) < (smoothScaleIndices (T ^ y * (Real.log T) ^ 2)).card := by
          exact_mod_cast Finset.card_pos.mpr (smoothScaleIndices_nonempty hR)
        calc (1 / (24 * Real.log T) : ℝ)
            ≤ (1 / 2) / (2 * (smoothScaleIndices (T ^ y * (Real.log T) ^ 2)).card) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          _ ≤ _ := hblock_raw
      have h2j_hi : (2 : ℝ) ^ j ≤ T ^ y * (Real.log T) ^ 2 := (mem_smoothScaleIndices.mp hj).2
      have h2j_T2 : (2 : ℝ) ^ j ≤ T ^ 2 := h2j_hi.trans hRT
      obtain ⟨hjpos, e, he, r, hr, htay⟩ := exists_smoothBlock_Taylor_member
        (by linarith : 0 < T ^ y) hT1 (by positivity : 0 < 24 * Real.log T)
        (by linarith : 0 ≤ ρ.re) hβ'.le h2j_T2
        (by convert hsc.2.2 using 1; ring) hblock
      set N : ℕ := smoothHalfScale j e
      have hNpos : 0 < N := smoothHalfScale_pos j e
      have hN_bds := smoothHalfScale_bounds hjpos (Finset.mem_range.mp he)
      have hN_lo : T ^ (δ / 2) ≤ (N : ℝ) := hXlo.trans (by linarith [hN_bds.1])
      have hN_hi : (N : ℝ) ≤ T ^ (3 * a / 4) := (hN_bds.2.trans h2j_hi).trans hYlog
      have hN_gt1 : (1 : ℝ) < N := lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (by positivity)) hN_lo
      have htay_σ : (N : ℝ) ^ σ / (192 * Real.log T) ≤
          ‖genericTaylorPolynomial (smoothShortCoefficient (T ^ δ) (T ^ y) ((2 : ℝ) ^ j)) N r ρ.im‖ := by
        have hp : (N : ℝ) ^ σ ≤ (N : ℝ) ^ ρ.re :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) hβ
        exact (div_le_div_of_nonneg_right hp (by positivity)).trans (by convert htay using 1; ring)
      -- Choose integer power k = ⌈a / (log N / log T)⌉:
      set x : ℝ := Real.log (N : ℝ) / Real.log T
      have hlogT_pos : 0 < Real.log T := by linarith
      have hx_lo : δ / 2 ≤ x := by
        dsimp [x]; rw [le_div_iff₀ hlogT_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos hTpos _) hN_lo
        rwa [Real.log_rpow hTpos] at h
      have hx_hi : x ≤ 3 * a / 4 := by
        dsimp [x]; rw [div_le_iff₀ hlogT_pos]
        have h := Real.log_le_log (by exact_mod_cast hNpos) hN_hi
        rwa [Real.log_rpow hTpos] at h
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
      set k : ℕ := Nat.ceil (a / x)
      have hk_ge2 : 2 ≤ k := by
        have h43 : (4 / 3 : ℝ) ≤ a / x := by
          rw [le_div_iff₀ hx_pos]; linarith
        have hceil : (4 / 3 : ℝ) ≤ (k : ℝ) := h43.trans (Nat.le_ceil _)
        have hgt1 : (1 : ℝ) < (k : ℝ) := by linarith
        have : 1 < k := by exact_mod_cast hgt1
        omega
      have hk_leK : k ≤ K := by
        have hax : a / x ≤ 2 * a / δ := by
          rw [div_le_div_iff₀ hx_pos hδ_pos]; nlinarith
        have hceil : k ≤ Nat.ceil (2 * a / δ) := Nat.ceil_mono hax
        dsimp [K]; omega
      have hkx_lo : a ≤ (k : ℝ) * x := (div_le_iff₀ hx_pos).mp (Nat.le_ceil (a / x))
      have hkx_hi : (k : ℝ) * x ≤ 3 * a / 2 := by
        by_cases hk2 : k = 2
        · rw [hk2]; norm_num; linarith
        · have hk3 : 3 ≤ k := by omega
          have hlt : ((k - 1 : ℕ) : ℝ) < a / x := by
            have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ a / x)
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
            linarith
          have hkm1 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
          have hxm : ((k - 1 : ℕ) : ℝ) * x < a := (lt_div_iff₀ hx_pos).mp hlt
          have hx_half : x < a / 2 := by nlinarith
          have hlt2 : (k : ℝ) < a / x + 1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a / x)
          have hmul : (k : ℝ) * x < a + x := by
            have := mul_lt_mul_of_pos_right hlt2 hx_pos
            rwa [add_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul] at this
          linarith
      have hNk_eq : ((N : ℝ) ^ k) = T ^ ((k : ℝ) * x) := by
        rw [← Real.rpow_natCast (N : ℝ) k]
        have hN_eq : (N : ℝ) = T ^ x := by
          rw [Real.rpow_def_of_pos hTpos]
          dsimp [x]; rw [mul_div_cancel₀ _ hlogT_pos.ne', Real.exp_log (by exact_mod_cast hNpos)]
        conv_lhs => rw [hN_eq]
        rw [← Real.rpow_mul hTpos.le]; congr 1; ring
      have hNk_lo : T ^ a ≤ (N : ℝ) ^ k := by
        rw [hNk_eq]; exact Real.rpow_le_rpow_of_exponent_le hT1 hkx_lo
      have hNk_hi : (N : ℝ) ^ k ≤ T ^ (3 * a / 2) := by
        rw [hNk_eq]; exact Real.rpow_le_rpow_of_exponent_le hT1 hkx_hi
      -- Obtain powered dyadic piece l < k:
      obtain ⟨l, hl, hdet_M⟩ := hpow_ht σ (T ^ δ) (T ^ y) ρ.im j e r k hhi.le
        (by omega : 0 < k) hk_leK htay_σ
      have hl_ltK : l < K := lt_of_lt_of_le (Finset.mem_range.mp hl) hk_leK
      refine ⟨(((j, e), r), (k, l)), ?_, hdet_M⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hj, he⟩, hr⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 1 ≤ k by omega, hk_leK⟩, Finset.mem_range.mpr hl_ltK⟩⟩
      · dsimp only [scaleOf]; push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ k by positivity]
      · dsimp only [scaleOf]; push_cast
        have h2l : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hl_ltK.le
        exact mul_le_mul h2l hNk_hi (by positivity) (by positivity)
      · rw [mul_pow]
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk_leK
        exact (mul_le_mul h2k hNk_hi (by positivity) (by positivity)).trans h2Kle
    -- Extract 1-separated zeros with local multiplicity bound B = C_loc * log (2*T):
    set S := zetaZeroFinset σ T (2 * T)
    set B : ℝ := C_loc * Real.log (2 * T)
    have hB_nn : 0 ≤ B := mul_nonneg hC_loc.le (Real.log_nonneg (by linarith))
    have hbin : ∀ m : ℤ, (∑ ρ ∈ S.filter (fun ρ => ordinateBin ρ = m),
        (zetaMultiplicity ρ : ℝ)) ≤ B := fun m => hloc σ T (by linarith) (by linarith) m
    obtain ⟨R, hRsub, hRcard, hRsep, hRcount⟩ := weighted_separated_extraction S
      (fun ρ => (zetaMultiplicity ρ : ℝ)) hB_nn hbin
    let W : Finset ℝ := R.image Complex.im
    let Wq : (((ℤ × ℕ) × ℕ) × ℕ × ℕ) → Finset ℝ := fun q =>
      W.filter fun t => (scaleOf q : ℝ) ^ σ * T ^ (-2 * η) ≤
        ‖detectingPolynomial (scaleOf q) (coeffOf q) t‖
    have hW_sub : W ⊆ J.biUnion Wq := by
      intro t ht
      obtain ⟨ρ, hρR, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨q, hqJ, hqdet⟩ := hcover ρ (hRsub hρR)
      exact Finset.mem_biUnion.mpr ⟨q, hqJ, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨ρ, hρR, rfl⟩, hqdet⟩⟩
    -- Apply halasz_twelfth_large_values to each q ∈ J:
    have hWq_bd : ∀ q ∈ J, ((Wq q).card : ℝ) ≤
        C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η) := by
      intro q hqJ
      have hqmem := Finset.mem_filter.mp hqJ
      have hk_bds := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hqmem.1).2).1
      set M : ℕ := scaleOf q
      have hM_lo : T ^ a ≤ (M : ℝ) := hqmem.2.1
      have hM_hi : (M : ℝ) ≤ (2 : ℝ) ^ K * T ^ (3 * a / 2) := hqmem.2.2.1
      have h2N_T2 : (2 * (smoothHalfScale q.1.1.1 q.1.1.2 : ℝ)) ^ q.2.1 ≤ T ^ 2 := hqmem.2.2.2
      have hM1 : 1 ≤ M := by
        have h1 : (1 : ℝ) ≤ (M : ℝ) := (Real.one_le_rpow hT1 ha_pos.le).trans hM_lo
        exact_mod_cast h1
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      set V : ℝ := (M : ℝ) ^ σ * T ^ (-2 * η)
      have hVpos : 0 < V := by positivity
      have hcoeff_bd : ∀ n ∈ Finset.Ioc M (2 * M), ‖starRingEnd ℂ (coeffOf q n)‖ ≤ 1 := by
        intro n _
        rw [RCLike.norm_conj]
        exact hpow_norm (T ^ δ) (T ^ y) q.1.1.1 q.1.1.2 q.1.2 q.2.1
          (by linarith) hk_bds.2 h2N_T2 n
      have hWq_sep : oneSeparated (Wq q) := fun t ht u hu hne =>
        hRsep t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 hne
      have hWq_box : ∀ t ∈ Wq q, t ∈ Set.Icc T (T + T) := by
        intro t ht
        obtain ⟨ρ, hρR, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        have hz := mem_zetaZeroFinset.mp (hRsub hρR)
        exact ⟨hz.2.2.1, by linarith [hz.2.2.2]⟩
      have hWq_large : ∀ t ∈ Wq q,
          V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), starRingEnd ℂ (coeffOf q n) * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
        intro t ht
        rw [← norm_detectingPolynomial_eq_dirichletSum (show 0 < M by omega)]
        exact (Finset.mem_filter.mp ht).2
      have hlv := hLV M T T V (Wq q) (fun n => starRingEnd ℂ (coeffOf q n))
        hM1 hT1 hVpos hcoeff_bd hWq_sep hWq_box hWq_large
      -- Bound term 1: M^2 / V^2 ≤ (2^K)^2 * T^(3*(1-σ)/(10*σ - 7) + 4*η)
      have hterm1 : (M : ℝ) ^ 2 / V ^ 2 ≤
          (2 : ℝ) ^ (2 * K) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η) := by
        have hrew : (M : ℝ) ^ 2 / V ^ 2 = (M : ℝ) ^ (2 - 2 * σ) * T ^ (4 * η) := by
          dsimp only [V]
          rw [mul_pow, ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_natCast ((M : ℝ) ^ σ) 2,
            ← Real.rpow_mul hMpos.le, ← Real.rpow_natCast (T ^ (-2 * η)) 2, ← Real.rpow_mul hTpos.le]
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hMpos.le, ← Real.rpow_neg hTpos.le]
          calc (M : ℝ) ^ (2 : ℝ) * ((M : ℝ) ^ (-(σ * 2)) * T ^ (-(-2 * η * 2)))
              = ((M : ℝ) ^ (2 : ℝ) * (M : ℝ) ^ (-(σ * 2))) * T ^ (4 * η) := by
                rw [show -(-2 * η * 2) = 4 * η by ring]; ring
            _ = (M : ℝ) ^ (2 - 2 * σ) * T ^ (4 * η) := by
                rw [← Real.rpow_add hMpos]; congr 2; ring
        rw [hrew]
        have hMpow : (M : ℝ) ^ (2 - 2 * σ) ≤
            (2 : ℝ) ^ (2 * K) * T ^ (3 * (1 - σ) / (10 * σ - 7)) := by
          have h1 : (M : ℝ) ^ (2 - 2 * σ) ≤ ((2 : ℝ) ^ K * T ^ (3 * a / 2)) ^ (2 - 2 * σ) :=
            Real.rpow_le_rpow hMpos.le hM_hi (by linarith)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hTpos.le] at h1
          have h2pow : ((2 : ℝ) ^ K) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ (2 * K) := by
            have hle : ((2 : ℝ) ^ K) ^ (2 - 2 * σ) ≤ ((2 : ℝ) ^ K) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
            refine hle.trans_eq ?_
            rw [Real.rpow_two, ← pow_mul, mul_comm K 2]
          have hexp : 3 * a / 2 * (2 - 2 * σ) = 3 * (1 - σ) / (10 * σ - 7) := by
            dsimp [a]; field_simp
          rw [hexp] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
        have hTpow : T ^ (4 * η) ≤ T ^ (26 * η) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        calc (M : ℝ) ^ (2 - 2 * σ) * T ^ (4 * η)
            ≤ ((2 : ℝ) ^ (2 * K) * T ^ (3 * (1 - σ) / (10 * σ - 7))) * T ^ (26 * η) :=
              mul_le_mul hMpow hTpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * K) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η) := by
              rw [mul_assoc, ← Real.rpow_add hTpos]
      -- Bound term 2: T * M^10 / V^13 ≤ T^(3*(1-σ)/(10*σ - 7) + 26*η)
      have hterm2 : T * (M : ℝ) ^ 10 / V ^ 13 ≤ T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η) := by
        have hrew : T * (M : ℝ) ^ 10 / V ^ 13 = T * (M : ℝ) ^ (10 - 13 * σ) * T ^ (26 * η) := by
          dsimp only [V]
          rw [mul_pow, ← Real.rpow_natCast (M : ℝ) 10, ← Real.rpow_natCast ((M : ℝ) ^ σ) 13,
            ← Real.rpow_mul hMpos.le, ← Real.rpow_natCast (T ^ (-2 * η)) 13, ← Real.rpow_mul hTpos.le]
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hMpos.le, ← Real.rpow_neg hTpos.le]
          calc T * (M : ℝ) ^ (10 : ℝ) * ((M : ℝ) ^ (-(σ * 13)) * T ^ (-(-2 * η * 13)))
              = T * ((M : ℝ) ^ (10 : ℝ) * (M : ℝ) ^ (-(σ * 13))) * T ^ (26 * η) := by
                rw [show -(-2 * η * 13) = 26 * η by ring]; ring
            _ = T * (M : ℝ) ^ (10 - 13 * σ) * T ^ (26 * η) := by
                rw [← Real.rpow_add hMpos]; congr 3; ring
        rw [hrew]
        have hMneg : (M : ℝ) ^ (10 - 13 * σ) ≤ (T ^ a) ^ (10 - 13 * σ) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hTpos _) hM_lo (by linarith)
        rw [← Real.rpow_mul hTpos.le] at hMneg
        have hcomb : T * T ^ (a * (10 - 13 * σ)) * T ^ (26 * η) =
            T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η) := by
          rw [show T * T ^ (a * (10 - 13 * σ)) * T ^ (26 * η) =
            T ^ (1 : ℝ) * T ^ (a * (10 - 13 * σ)) * T ^ (26 * η) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
          congr 1; dsimp [a]; field_simp [h10.ne']; ring
        rw [← hcomb]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMneg hTpos.le) (by positivity)
      calc ((Wq q).card : ℝ)
          ≤ C_LV * T ^ η * ((M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13) := hlv
        _ ≤ C_LV * T ^ η * ((2 : ℝ) ^ (2 * K) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η) +
              T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
        _ = C_LV * ((2 : ℝ) ^ (2 * K) + 1) *
              (T ^ η * T ^ (3 * (1 - σ) / (10 * σ - 7) + 26 * η)) := by ring
        _ = C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η) := by
            rw [← Real.rpow_add hTpos]; congr 2; ring
    have hW_card : (W.card : ℝ) ≤
        (144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
          (C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η)) := by
      have hc : (W.card : ℝ) ≤ ∑ q ∈ J, ((Wq q).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hW_sub).trans Finset.card_biUnion_le
      calc (W.card : ℝ)
          ≤ ∑ _q ∈ J, (C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η)) :=
            hc.trans (Finset.sum_le_sum hWq_bd)
        _ = (J.card : ℝ) * (C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ_card (by positivity)
    rw [← hRcard] at hRcount
    have hslab_eq : (zetaSlabCount σ T (2 * T) : ℝ) = ∑ ρ ∈ S, (zetaMultiplicity ρ : ℝ) := by
      unfold zetaSlabCount; simp [S]
    rw [hslab_eq]
    calc ∑ ρ ∈ S, (zetaMultiplicity ρ : ℝ)
        ≤ 2 * B * (W.card : ℝ) := hRcount
      _ ≤ (2 * C_loc * Real.log (2 * T)) *
            ((144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
              (C_LV * ((2 : ℝ) ^ (2 * K) + 1) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η))) := by
          dsimp only [B]; rw [show 2 * (C_loc * Real.log (2 * T)) = 2 * C_loc * Real.log (2 * T) by ring]
          exact mul_le_mul_of_nonneg_left hW_card
            (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = ((2 * C_loc * Real.log (2 * T)) * (144 * (K : ℝ) ^ 2 * (Real.log T) ^ 2) *
            (C_LV * ((2 : ℝ) ^ (2 * K) + 1))) * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η) := by ring
      _ ≤ T ^ η * T ^ (3 * (1 - σ) / (10 * σ - 7) + 27 * η) :=
          mul_le_mul_of_nonneg_right habsorb (by positivity)
      _ = T ^ (3 * (1 - σ) / (10 * σ - 7) + 28 * η) := by
          rw [← Real.rpow_add hTpos]; congr 1; ring
      _ ≤ 1 * T ^ (3 * (1 - σ) / (10 * σ - 7) + ε) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hexp_pos : 0 < 3 * (1 - σ) / (10 * σ - 7) + ε := by
    have : 0 < 3 * (1 - σ) / (10 * σ - 7) := div_pos (by linarith) h10
    linarith
  obtain ⟨A, hA, hfinal⟩ := zetaDensity_bound_of_eventual_slabs hexp_pos one_pos hslab
  exact ⟨A, hA, hfinal⟩

end Montgomery.WrittenDensity
