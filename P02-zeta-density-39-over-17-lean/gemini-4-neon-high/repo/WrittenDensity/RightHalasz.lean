module
public import MathCollab.Density.DetectorIdentity
public import MathCollab.Density.Stronger.NativeMoment
public import MathCollab.Density.Stronger.SeparatedMoment
public import MathCollab.Density.Stronger.WeightedTwelfth
public import MathCollab.Density.Packing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Real Complex MeasureTheory Set Filter Finset
open MathCollab.Density MathCollab.Density.Contour MathCollab.Density.ZetaGrowth
open MathCollab.Density.Stronger
open scoped BigOperators Topology

namespace Montgomery.WrittenDensity

/-! # Cahen–Mellin kernel and Halász–Montgomery large-values bounds -/

private lemma mollifierCoefficient_one_eq_one {n : ℕ} (hn : 1 ≤ n) :
    mollifierCoefficient 1 n = 1 := by
  unfold mollifierCoefficient
  have h1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  rw [h1]
  have hfilt : n.divisors.filter (fun d => d ≤ 1) = {1} := by
    ext d
    simp
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hd1⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hne (zero_dvd_iff.mp hdvd)
      omega
    · rintro rfl
      exact ⟨⟨one_dvd n, by omega⟩, le_rfl⟩
  rw [hfilt, Finset.sum_singleton]
  simp

private lemma zetaMollifier_one (s : ℂ) : zetaMollifier 1 s = 1 := by
  unfold zetaMollifier
  have h1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  rw [h1, Finset.Icc_self, Finset.sum_singleton]
  simp

/-- The exponentially smoothed Dirichlet kernel `∑_{n ≥ 1} n^{-iτ} e^{-n/M}`. -/
def hmKernel (M τ : ℝ) : ℂ :=
  smoothedDetector ((τ : ℂ) * I) 1 (1 / M)

lemma hmKernel_eq_tsum {M : ℝ} (τ : ℝ) :
    hmKernel M τ =
      ∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (n : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(n : ℝ) / M) : ℂ) := by
  unfold hmKernel smoothedDetector
  apply tsum_congr
  intro n
  rw [LSeries.term_def₀ (mollifierDirichletCoeff_zero 1)]
  split_ifs with hn
  · subst hn; simp [mollifierDirichletCoeff_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp only [mollifierDirichletCoeff, mollifierCoefficient_one_eq_one hn1, Int.cast_one, one_mul]
    rw [Complex.ofReal_exp]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring

lemma norm_hmKernel_zero_le {M : ℝ} (hM : 1 ≤ M) :
    ‖hmKernel M 0‖ ≤ 2 * M := by
  rw [hmKernel_eq_tsum]
  have hMpos : 0 < M := by linarith
  let r : ℝ := Real.exp (-1 / M)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [one_div_pos.mpr hMpos])
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  have hle : ∀ n : ℕ,
      ‖if n = 0 then (0 : ℂ)
        else (n : ℂ) ^ (-(0 : ℂ) * I) * (Real.exp (-(n : ℝ) / M) : ℂ)‖ ≤ r ^ n := by
    intro n
    split_ifs with hn
    · simp; positivity
    · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [neg_zero, zero_mul, Complex.cpow_zero, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [← Real.exp_nat_mul]
      apply le_of_eq; congr 1; ring
  have hsum  :=
    hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hbound : ‖∑' n : ℕ, if n = 0 then (0 : ℂ)
      else (n : ℂ) ^ (-(0 : ℂ) * I) * (Real.exp (-(n : ℝ) / M) : ℂ)‖ ≤ (1 - r)⁻¹ := by
    calc _ ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ)
            else (n : ℂ) ^ (-(0 : ℂ) * I) * (Real.exp (-(n : ℝ) / M) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n : ℕ, r ^ n := hsum.tsum_le_tsum hle hgeom.summable
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
  refine hbound.trans ?_
  have h1mr : 1 / (2 * M) ≤ 1 - r := by
    -- e^{-x} ≤ 1 / (1 + x) for x = 1/M ≥ 0, so 1 - e^{-x} ≥ x/(1+x) ≥ x/2 for x ≤ 1
    have hx  := one_div_pos.mpr hMpos
    have hexp : 1 + 1 / M ≤ Real.exp (1 / M) := by linarith [Real.add_one_le_exp (1 / M)]
    have hinv : r ≤ (1 + 1 / M)⁻¹ := by
      dsimp only [r]
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp
    have hfrac : 1 / (2 * M) ≤ 1 - (1 + 1 / M)⁻¹ := by
      have : 1 - (1 + 1 / M)⁻¹ = 1 / (M + 1) := by field_simp; ring
      rw [this]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  rw [← one_div]
  exact (div_le_iff₀ (by linarith)).mpr (by
    have := mul_le_mul_of_nonneg_left h1mr (by positivity)
    have hcancel : 2 * M * (1 / (2 * M)) = 1 := by field_simp
    linarith)

private lemma hmKernel_eq_rightContour {M : ℝ} (hM : 0 < M) (τ : ℝ) :
    hmKernel M τ =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ,
        (M : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
          riemannZeta (((3 / 2 : ℝ) : ℂ) + ((τ + v : ℝ) : ℂ) * I)) := by
  change smoothedDetector ((τ : ℂ) * I) 1 (1 / M) = _
  rw [smoothedDetector_eq_rightContour_at hM (by norm_num) (by simp) (by simp; norm_num)]
  congr 1; apply integral_congr_ae; filter_upwards with v
  simp only [detectorKernel, zetaMollifier_one, mul_one]; congr 2; push_cast; ring

/-- Contour shift of `hmKernel M τ` from `Re(s) = 3/2` to `Re(s) = α` (`1/2 ≤ α < 1`). -/
theorem hmKernel_contour_shift {M α : ℝ} (hM : 1 ≤ M) (hα : 1 / 2 ≤ α) (hα1 : α < 1) (τ : ℝ) :
    hmKernel M τ =
      (M : ℂ) ^ (1 - (τ : ℂ) * I) * Complex.Gamma (1 - (τ : ℂ) * I) +
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ,
          (M : ℂ) ^ ((α : ℂ) + (v : ℂ) * I) *
            Complex.Gamma ((α : ℂ) + (v : ℂ) * I) *
            riemannZeta ((α : ℂ) + ((τ + v : ℝ) : ℂ) * I)) := by
  have hMpos : 0 < M := by linarith
  let ρ : ℂ := (τ : ℂ) * I
  let F : ℂ → ℂ := fun s => (M : ℂ) ^ s * Complex.Gamma s * riemannZeta (ρ + s)
  let p : ℂ := 1 - ρ
  let A  := (M : ℂ) ^ p * Complex.Gamma p
  let num : ℂ → ℂ := fun s => (M : ℂ) ^ s * Complex.Gamma s * regularizedRiemannZeta (ρ + s)
  let g  := dslope num p
  -- 1. Finite rectangle residue for R > |τ|:
  have hrect : ∀ R : ℝ, |τ| < R →
      RectangleIntegral' F ((α : ℂ) - (R : ℂ) * I) (((3 / 2 : ℝ) : ℂ) + (R : ℂ) * I) = A := by
    intro R hR
    let z  := (α : ℂ) - (R : ℂ) * I
    let w  := ((3 / 2 : ℝ) : ℂ) + (R : ℂ) * I
    have hzre : z.re = α := by simp [z]
    have hzim : z.im = -R := by simp [z]
    have hwre : w.re = 3 / 2 := by simp [w]
    have hwim : w.im = R := by simp [w]
    have hRpos  := (abs_nonneg τ).trans_lt hR
    have hpMem : Rectangle z w ∈ 𝓝 p := by
      rw [rectangle_mem_nhds_iff, Set.uIoo_of_le (by linarith),
        Set.uIoo_of_le (by linarith)]
      refine ⟨?_, ?_⟩
      · simp [p, ρ, hzre, hwre]; constructor <;> linarith
      · simp [p, ρ, hzim, hwim]; have := abs_lt.mp hR; constructor <;> linarith
    have hnumHolo : Contour.HolomorphicOn num (Rectangle z w) := by
      intro s hs
      have hsre : α ≤ s.re := by
        have := (mem_Rect (by linarith) (by linarith) s).mp hs
        linarith [hzre]
      have h1 : DifferentiableAt ℂ (fun u : ℂ => (M : ℂ) ^ u) s :=
        DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hMpos.ne'))
      have h2 : DifferentiableAt ℂ Complex.Gamma s := by
        apply Complex.differentiableAt_Gamma
        intro m hm; have := congrArg Complex.re hm; simp at this; linarith
      have h3  :=
        (differentiableAt_regularizedRiemannZeta (ρ + s)).comp s (differentiableAt_const ρ |>.add differentiableAt_id)
      exact ((h1.mul h2).mul h3).differentiableWithinAt
    have hgHolo  :=
      (Complex.differentiableOn_dslope hpMem).mpr hnumHolo
    have hnum_p : num p = A := by
      dsimp only [num, A]
      have hρp : ρ + p = 1 := by dsimp [p]; ring
      rw [hρp, regularizedRiemannZeta, Function.update_self, mul_one]
    have hpp : Set.EqOn (F - fun s => A / (s - p)) g (Rectangle z w \ {p}) := by
      intro s hs
      have hsp : s ≠ p := hs.2
      have hρs1 : ρ + s ≠ 1 := by
        intro h; apply hsp; dsimp [p]; linear_combination h
      simp only [Pi.sub_apply, g, dslope_of_ne num hsp, slope_def_field, hnum_p]
      dsimp only [F, num]
      rw [regularizedRiemannZeta, Function.update_of_ne hρs1]
      have hsub : ρ + s - 1 = s - p := by dsimp [p]; ring
      rw [hsub]
      field_simp [sub_ne_zero.mpr hsp]
    exact ResidueTheoremOnRectangleWithSimplePole (by linarith) (by linarith) hpMem hgHolo hpp
  -- 2. Integrability on left line Re(s) = α:
  have hleft_int : Integrable (fun v : ℝ => F ((α : ℂ) + (v : ℂ) * I)) := by
    have hcont : Continuous (fun v : ℝ => F ((α : ℂ) + (v : ℂ) * I)) := by
      unfold F
      apply Continuous.mul
      · apply Continuous.mul
        · exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simpa using hMpos))
        · apply continuous_iff_continuousAt.mpr; intro v
          apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
          intro m hm; have := congrArg Complex.re hm; simp at this; linarith
      · apply continuous_iff_continuousAt.mpr; intro v
        apply (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
        intro h; have := congrArg Complex.re h; simp [ρ] at this; linarith
    have hdom : Integrable (fun v : ℝ =>
        (M ^ α * 12 * (2 / (1 - α) + 2) * (2 + |τ|)) * ((1 + |v|) ^ 2 * Real.exp (-|v|))) := by
      have h0 := integrable_detectorGammaMajorant
      have hle : ∀ v : ℝ, (1 + |v|) ^ 2 * Real.exp (-|v|) ≤ detectorGammaMajorant v := by
        intro v; unfold detectorGammaMajorant; nlinarith [Real.exp_pos (-|v|), sq_nonneg (1 + |v|)]
      have hint : Integrable (fun v : ℝ => (1 + |v|) ^ 2 * Real.exp (-|v|)) :=
        h0.mono' (by fun_prop) (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hle v)
      exact hint.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    let s : ℂ := (α : ℂ) + (v : ℂ) * I
    have hsre : (ρ + s).re = α := by simp [ρ, s]
    have hsim : (ρ + s).im = τ + v := by simp [ρ, s]
    have hzeta : ‖riemannZeta (ρ + s)‖ ≤ (2 / (1 - α) + 2) * (2 + |τ|) * (1 + |v|) := by
      have hne1 : ρ + s ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hsre] at this; simp at this; linarith
      have hden : 1 - α ≤ ‖(ρ + s) - 1‖ := by
        have h := Complex.abs_re_le_norm ((ρ + s) - 1)
        simp only [sub_re, one_re, hsre] at h
        rw [abs_of_neg (by linarith)] at h; linarith
      have hrem := norm_abelZetaRemainder_le (s := ρ + s) (by rw [hsre]; linarith)
      rw [hsre] at hrem
      have hrem2 : ‖abelZetaRemainder (ρ + s)‖ ≤ 2 := hrem.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
      have hsn : ‖ρ + s‖ ≤ 1 + |τ| + |v| := by
        have h := Complex.norm_le_abs_re_add_abs_im (ρ + s)
        rw [hsre, hsim, abs_of_nonneg (by linarith)] at h
        have := abs_add_le τ v; linarith
      have hsn_prod : ‖ρ + s‖ ≤ (2 + |τ|) * (1 + |v|) := by
        nlinarith [abs_nonneg τ, abs_nonneg v]
      rw [riemannZeta_eq_abel (by rw [hsre]; linarith) hne1]
      calc ‖(ρ + s) / (ρ + s - 1) - (ρ + s) * abelZetaRemainder (ρ + s)‖
          ≤ ‖(ρ + s) / (ρ + s - 1)‖ + ‖(ρ + s) * abelZetaRemainder (ρ + s)‖ := norm_sub_le _ _
        _ = ‖ρ + s‖ / ‖ρ + s - 1‖ + ‖ρ + s‖ * ‖abelZetaRemainder (ρ + s)‖ := by rw [norm_div, norm_mul]
        _ ≤ ‖ρ + s‖ / (1 - α) + ‖ρ + s‖ * 2 := add_le_add
            (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hden)
            (mul_le_mul_of_nonneg_left hrem2 (norm_nonneg _))
        _ ≤ (2 / (1 - α) + 2) * ‖ρ + s‖ := by
            have : 0 ≤ ‖ρ + s‖ / (1 - α) := by positivity
            have : ‖ρ + s‖ / (1 - α) + ‖ρ + s‖ * 2 = (1 / (1 - α) + 2) * ‖ρ + s‖ := by ring
            rw [this]
            have h12 : 1 / (1 - α) ≤ 2 / (1 - α) := div_le_div_of_nonneg_right (by norm_num) (by linarith)
            nlinarith [norm_nonneg (ρ + s)]
        _ ≤ (2 / (1 - α) + 2) * ((2 + |τ|) * (1 + |v|)) :=
            mul_le_mul_of_nonneg_left hsn_prod (by positivity)
        _ = _ := by ring
    have hgamma := GammaBounds.norm_Gamma_positive_strip_le_exp (s := α) (t := v) (by linarith) (by linarith)
    have hpow : ‖(M : ℂ) ^ s‖ = M ^ α := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hMpos]; simp [s]
    rw [norm_mul, norm_mul, hpow]
    calc M ^ α * ‖Complex.Gamma s‖ * ‖riemannZeta (ρ + s)‖
        ≤ M ^ α * (12 * (1 + |v|) * Real.exp (-|v|)) * ((2 / (1 - α) + 2) * (2 + |τ|) * (1 + |v|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgamma (by positivity)) hzeta (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- 3. Integrability on right line Re(s) = 3/2:
  have hright_int : Integrable (fun v : ℝ => F (((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
    refine (integrable_detectorKernel_right_at (ρ := ρ) (X := 1) (Y := M) (c := 3 / 2)
      hMpos (by norm_num) (by simp [ρ]) (by simp [ρ]; norm_num)).congr ?_
    filter_upwards with v; simp [detectorKernel, zetaMollifier_one, F]
  -- 4. Horizontal edges vanish as R → ∞:
  have hhoriz : ∀ ε : ℝ, |ε| = 1 →
      Tendsto (fun R : ℝ => ∫ u in α..(3 / 2 : ℝ), F ((u : ℂ) + ((ε * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro ε hε
    let Ch : ℝ := 60 * M ^ (3 / 2 : ℝ) * (2 + |τ|)
    apply squeeze_zero_norm' _ (tendsto_detector_horizontal_majorant (2 * Ch))
    filter_upwards [eventually_ge_atTop (|τ| + 1)] with R hR
    have hRpos : 0 < R := by linarith [abs_nonneg τ]
    have he : |ε * R| = R := by rw [abs_mul, hε, one_mul, abs_of_pos hRpos]
    have hlen : |(3 / 2 : ℝ) - α| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hpt : ∀ u ∈ Set.uIoc α (3 / 2 : ℝ),
        ‖F ((u : ℂ) + ((ε * R : ℝ) : ℂ) * I)‖ ≤ Ch * (1 + R) ^ 3 * Real.exp (-R) := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      let s : ℂ := (u : ℂ) + ((ε * R : ℝ) : ℂ) * I
      have hre : (ρ + s).re = u := by simp [ρ, s]
      have him : 1 ≤ |(ρ + s).im| := by
        rw [show (ρ + s).im = τ + ε * R by simp [ρ, s]]
        have h2 := abs_add_le (τ + ε * R) (-τ)
        rw [show τ + ε * R + -τ = ε * R by ring, abs_neg, he] at h2; linarith
      have hz := norm_riemannZeta_le_five_mul_norm (s := ρ + s) (by rw [hre]; linarith [hu.1]) him
      have hnorm : ‖ρ + s‖ ≤ 2 + |τ| + R := by
        have h := Complex.norm_le_abs_re_add_abs_im (ρ + s)
        rw [hre, show (ρ + s).im = τ + ε * R by simp [ρ, s], abs_of_nonneg (by linarith [hu.1])] at h
        have := abs_add_le τ (ε * R); rw [he] at this; linarith [hu.2]
      have hz' : ‖riemannZeta (ρ + s)‖ ≤ 5 * (2 + |τ|) * (1 + R) := by nlinarith [abs_nonneg τ]
      have hg := norm_Gamma_contour_strip (a := u) (t := ε * R)
        (by linarith [hu.1]) (by linarith [hu.2]) (by rw [he]; linarith [abs_nonneg τ])
      rw [he] at hg
      have hp : ‖(M : ℂ) ^ s‖ ≤ M ^ (3 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
        exact Real.rpow_le_rpow_of_exponent_le hM (by simpa [s] using hu.2)
      rw [norm_mul, norm_mul]
      calc ‖(M : ℂ) ^ s‖ * ‖Complex.Gamma s‖ * ‖riemannZeta (ρ + s)‖
          ≤ M ^ (3 / 2 : ℝ) * (12 * (1 + R) ^ 2 * Real.exp (-R)) * (5 * (2 + |τ|) * (1 + R)) :=
            mul_le_mul (mul_le_mul hp hg (norm_nonneg _) (by positivity)) hz' (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans
      ((mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ Ch * (1 + R) ^ 3 * Real.exp (-R))).trans_eq (by ring))
  -- 5. Take R → ∞ in RectangleIntegral':
  have hshift := vertical_contour_shift_of_rectangle F α (3 / 2) A hleft_int hright_int hhoriz
    ((eventually_gt_atTop |τ|).mono hrect)
  rw [hmKernel_eq_rightContour hMpos τ]
  convert hshift using 2
  · apply integral_congr_ae; filter_upwards with v; dsimp [F, ρ]; congr 2; push_cast; ring
  · congr 1; apply integral_congr_ae; filter_upwards with v; dsimp [F, ρ]; congr 2; push_cast; ring

/-! ## Halász core Cauchy–Schwarz inequality -/

theorem halasz_core_inequality {M : ℕ} {V : ℝ} {W : Finset ℝ} {a : ℕ → ℂ}
    (hM : 1 ≤ M) (hV : 0 ≤ V)
    (ha : ∀ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ≤ 1)
    (hLarge : ∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) :
    (W.card : ℝ) ^ 2 * V ^ 2 ≤
      8 * (M : ℝ) * ∑ t ∈ W, ∑ u ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega)
  let c : ℝ → ℂ := fun t =>
    let S := ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)
    if S = 0 then 0 else starRingEnd ℂ S / (‖S‖ : ℂ)
  have hc_norm : ∀ t, ‖c t‖ ≤ 1 := by
    intro t; dsimp only [c]
    split_ifs with h
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h), div_self (norm_pos_iff.mpr h).ne']
  have hc_mul : ∀ t ∈ W, V ≤ (c t * ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)).re := by
    intro t ht
    let S := ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)
    have hSV : V ≤ ‖S‖ := hLarge t ht
    dsimp only [c]
    change V ≤ ((if S = 0 then 0 else starRingEnd ℂ S / (‖S‖ : ℂ)) * S).re
    split_ifs with h
    · rw [h, norm_zero] at hSV; simp; exact hSV
    · have hnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr h
      have heq : starRingEnd ℂ S / (‖S‖ : ℂ) * S = (‖S‖ : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp [hnorm_pos.ne']
      rw [heq, Complex.ofReal_re]
      exact hSV
  -- Sum over t ∈ W and swap sums:
  let w : ℕ → ℝ := fun n => Real.exp (-(n : ℝ) / (M : ℝ))
  have hw_pos : ∀ n, 0 < w n := fun n => Real.exp_pos _
  have hw_low : ∀ n ∈ Finset.Ioc M (2 * M), 1 / 8 ≤ w n := by
    intro n hn
    have hn2 : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have harg : -2 ≤ -(n : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]; linarith
    have he2 : Real.exp 2 ≤ 8 := by
      have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have he1_nn  := (Real.exp_pos 1).le
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hstep : 1 / 8 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) he2
    exact hstep.trans (Real.exp_le_exp.mpr harg)
  have hLHS : (W.card : ℝ) * V ≤
      ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ := by
    have h1 : (W.card : ℝ) * V ≤
        (∑ t ∈ W, c t * ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)).re := by
      rw [Complex.re_sum]
      calc (W.card : ℝ) * V = ∑ _t ∈ W, V := by simp
        _ ≤ _ := Finset.sum_le_sum hc_mul
    have hswap : ∑ t ∈ W, c t * ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I) =
        ∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _; apply Finset.sum_congr rfl; intro t _; ring
    rw [← hswap]
    exact h1.trans (Complex.re_le_norm _)
  -- Cauchy-Schwarz with weight w n:
  have hCS : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      (∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 / w n) *
        (∑ n ∈ Finset.Ioc M (2 * M), w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) := by
    have htri : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
        ∑ n ∈ Finset.Ioc M (2 * M),
          (‖a n‖ / Real.sqrt (w n)) * (Real.sqrt (w n) * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      have hsq  := (Real.sqrt_pos.mpr (hw_pos n)).ne'
      apply le_of_eq
      generalize ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ = X
      field_simp [hsq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine hsq.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1
    · apply Finset.sum_congr rfl; intro n _
      rw [div_pow, Real.sq_sqrt (hw_pos n).le]
    · apply Finset.sum_congr rfl; intro n _
      rw [mul_pow, Real.sq_sqrt (hw_pos n).le]
  have hA : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 / w n ≤ 8 * (M : ℝ) := by
    calc ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 / w n
        ≤ ∑ _n ∈ Finset.Ioc M (2 * M), (8 : ℝ) := Finset.sum_le_sum fun n hn => by
          have h1 : ‖a n‖ ^ 2 ≤ 1 := by nlinarith [ha n hn, norm_nonneg (a n)]
          have h2 := hw_low n hn
          rw [div_le_iff₀ (hw_pos n)]; linarith
      _ = 8 * (M : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M - M = M by omega]
          ring
  -- Extend finite sum over Ioc M (2*M) to tsum over all n ≥ 1, then swap with W × W:
  have hterm_nn : ∀ n : ℕ, 0 ≤ if n = 0 then (0 : ℝ) else
      w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw_pos n).le (sq_nonneg _)
  have hB_tsum : ∑ n ∈ Finset.Ioc M (2 * M), w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    have hsumm : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) := by
      have hgeom : Summable (fun n : ℕ => ((W.card : ℝ) ^ 2) * Real.exp ((n : ℝ) * (-(1 / (M : ℝ))))) :=
        (Real.summable_exp_nat_mul_iff.mpr (by linarith [one_div_pos.mpr hMpos])).mul_left _
      refine hgeom.of_nonneg_of_le hterm_nn (fun n => ?_)
      split_ifs with hn
      · exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
        have hsum_bd : ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ (W.card : ℝ) := by
          calc _ ≤ ∑ t ∈ W, ‖c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ := norm_sum_le _ _
            _ ≤ ∑ _t ∈ W, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
                rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnPos]
                simp [hc_norm t]
            _ = (W.card : ℝ) := by simp
        have hsq  :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_bd 2
        dsimp only [w]
        rw [show -(n : ℝ) / (M : ℝ) = (n : ℝ) * (-(1 / (M : ℝ))) by ring, mul_comm]
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hsub := hsumm.sum_le_tsum (Finset.Ioc M (2 * M)) (fun n _ => hterm_nn n)
    refine le_trans (le_of_eq ?_) hsub
    apply Finset.sum_congr rfl; intro n hn
    have : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp [this]
  -- Expand ‖∑_t c_t n^{-it}‖^2 = ∑_{t,u} c_t * conj(c_u) * n^{-i(t-u)} and swap with tsum:
  have hB_expand :
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) ≤
        ∑ t ∈ W, ∑ u ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ := by
    let term : ℝ → ℝ → ℕ → ℂ := fun t u n =>
      if n = 0 then 0 else c t * starRingEnd ℂ (c u) *
        ((n : ℂ) ^ (-((t - u : ℝ) : ℂ) * I) * (w n : ℂ))
    have hterm_summ : ∀ t u : ℝ, Summable (term t u) := by
      intro t u
      have hgeom : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(1 / (M : ℝ))))) :=
        Real.summable_exp_nat_mul_iff.mpr (by linarith [one_div_pos.mpr hMpos])
      apply Summable.of_norm
      refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      dsimp only [term]
      split_ifs with hn
      · rw [norm_zero]; exact (Real.exp_pos _).le
      · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
          Complex.norm_natCast_cpow_of_pos hnPos, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw_pos n)]
        simp only [neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, neg_zero, Real.rpow_zero, one_mul]
        dsimp only [w]
        rw [show -(n : ℝ) / (M : ℝ) = (n : ℝ) * (-(1 / (M : ℝ))) by ring]
        have hcc : ‖c t‖ * ‖c u‖ ≤ 1 := by nlinarith [hc_norm t, hc_norm u, norm_nonneg (c t), norm_nonneg (c u)]
        nlinarith [Real.exp_pos ((n : ℝ) * (-(1 / (M : ℝ))))]
    have hpt : ∀ n : ℕ,
        (((if n = 0 then (0 : ℝ) else w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) : ℝ) : ℂ) =
          ∑ t ∈ W, ∑ u ∈ W, term t u n := by
      intro n
      split_ifs with hn
      · simp [term, hn]
      · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
        have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro u _
        dsimp only [term]
        rw [ite_eq_right hn, map_mul]
        have hconj_cpow : starRingEnd ℂ ((n : ℂ) ^ (-(u : ℂ) * I)) = (n : ℂ) ^ ((u : ℂ) * I) := by
          have harg : ((n : ℝ) : ℂ).arg ≠ Real.pi := by
            rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]; exact Real.pi_ne_zero.symm
          have h := Complex.cpow_conj ((n : ℝ) : ℂ) (-(u : ℂ) * I) harg
          simp only [Complex.ofReal_natCast, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
            map_natCast] at h
          rw [← h]; congr 1; ring
        rw [hconj_cpow]
        have hadd : (n : ℂ) ^ (-(t : ℂ) * I) * (n : ℂ) ^ ((u : ℂ) * I) =
            (n : ℂ) ^ (-((t - u : ℝ) : ℂ) * I) := by
          rw [← Complex.cpow_add _ _ hnNe]; congr 1; push_cast; ring
        calc (w n : ℂ) * (starRingEnd ℂ (c u) * (n : ℂ) ^ ((u : ℂ) * I) * (c t * (n : ℂ) ^ (-(t : ℂ) * I)))
            = c t * starRingEnd ℂ (c u) * (((n : ℂ) ^ (-(t : ℂ) * I) * (n : ℂ) ^ ((u : ℂ) * I)) * (w n : ℂ)) := by ring
          _ = c t * starRingEnd ℂ (c u) * ((n : ℂ) ^ (-((t - u : ℝ) : ℂ) * I) * (w n : ℂ)) := by rw [hadd]
    have htsum_eq : (((∑' n : ℕ, if n = 0 then (0 : ℝ) else
        w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) : ℝ) : ℂ) =
        ∑ t ∈ W, ∑ u ∈ W, c t * starRingEnd ℂ (c u) * hmKernel (M : ℝ) (t - u) := by
      rw [Complex.ofReal_tsum]
      simp_rw [hpt]
      rw [Summable.tsum_finsetSum (fun t _ => summable_sum (fun u _ => hterm_summ t u))]
      apply Finset.sum_congr rfl; intro t _
      rw [Summable.tsum_finsetSum (fun u _ => hterm_summ t u)]
      apply Finset.sum_congr rfl; intro u _
      rw [hmKernel_eq_tsum, ← tsum_mul_left]
      apply tsum_congr; intro n
      dsimp only [term, w]; split_ifs <;> simp
    have hnn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
      tsum_nonneg hterm_nn
    calc _ = ‖(((∑' n : ℕ, if n = 0 then (0 : ℝ) else
            w n * ‖∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ t ∈ W, ∑ u ∈ W, c t * starRingEnd ℂ (c u) * hmKernel (M : ℝ) (t - u)‖ := by rw [htsum_eq]
      _ ≤ ∑ t ∈ W, ‖∑ u ∈ W, c t * starRingEnd ℂ (c u) * hmKernel (M : ℝ) (t - u)‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ W, ∑ u ∈ W, ‖c t * starRingEnd ℂ (c u) * hmKernel (M : ℝ) (t - u)‖ :=
          Finset.sum_le_sum fun t _ => norm_sum_le _ _
      _ ≤ ∑ t ∈ W, ∑ u ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => by
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            have hcc : ‖c t‖ * ‖c u‖ ≤ 1 := by
              nlinarith [hc_norm t, hc_norm u, norm_nonneg (c t), norm_nonneg (c u)]
            nlinarith [norm_nonneg (hmKernel (M : ℝ) (t - u))]
  have hLHS2 : (W.card : ℝ) ^ 2 * V ^ 2 ≤
      ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W, c t * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hV) hLHS 2
    rwa [mul_pow] at this
  exact hLHS2.trans (hCS.trans (mul_le_mul hA (hB_tsum.trans hB_expand) (by positivity) (by positivity)))

/-! # Twelfth-moment Halász–Montgomery large-values estimate -/

private lemma one_add_pow_le_factorial_mul_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
  have hbin : (1 + x) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro k _
    simp [mul_comm]
  rw [hbin]
  calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k
      ≤ ∑ k ∈ Finset.range (n + 1), (n.factorial : ℝ) * (x ^ k / (k.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hle  := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfac : n.choose k * k.factorial ≤ n.factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial hle
          have hpos : 1 ≤ (n - k).factorial := Nat.factorial_pos _
          nlinarith
        have hfacR : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast hfac
        have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        rw [mul_div_assoc', le_div_iff₀ hkpos]
        calc (n.choose k : ℝ) * x ^ k * (k.factorial : ℝ)
            = ((n.choose k : ℝ) * (k.factorial : ℝ)) * x ^ k := by ring
          _ ≤ (n.factorial : ℝ) * x ^ k :=
              mul_le_mul_of_nonneg_right hfacR (pow_nonneg hx k)
    _ = (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (n.factorial : ℝ) * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx (n + 1)) (Nat.cast_nonneg _)

private lemma finset_sum_pow_le {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) (hk : 1 ≤ k) :
    (∑ x ∈ S, f x) ^ k ≤ (S.card : ℝ) ^ (k - 1) * ∑ x ∈ S, (f x) ^ k := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : k ≠ 0)]
  have hcpos : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hconv := (convexOn_pow k).map_sum_le
    (t := S) (w := fun _ => (1 : ℝ) / S.card) (p := f)
    (fun _ _ => by positivity)
    (by simp [hcpos.ne'])
    (fun x hx => hf x hx)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  rw [mul_pow, one_div, inv_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hcpos.le k)
  have hL : (S.card : ℝ) ^ k * (((S.card : ℝ) ^ k)⁻¹ * (∑ x ∈ S, f x) ^ k) =
      (∑ x ∈ S, f x) ^ k := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hcpos.ne'), one_mul]
  have hR : (S.card : ℝ) ^ k * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ k) =
      (S.card : ℝ) ^ (k - 1) * ∑ x ∈ S, f x ^ k := by
    rw [show (S.card : ℝ) ^ k = (S.card : ℝ) ^ (k - 1) * (S.card : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [hcpos.ne']
  linarith

private lemma zetaMomentCriticalNorm_neg (t : ℝ) :
    zetaMomentCriticalNorm (-t) = zetaMomentCriticalNorm t := by
  unfold zetaMomentCriticalNorm
  have harg : ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I =
      starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [harg, _root_.riemannZeta_conj, RCLike.norm_conj]

private lemma integral_zetaMomentCriticalNorm_symm {B : ℝ} (hB : 0 ≤ B) :
    (∫ t in Set.Icc (-B) B, zetaMomentCriticalNorm t ^ 12) ≤
      2 * ∫ t in Set.Icc 0 B, zetaMomentCriticalNorm t ^ 12 := by
  have hcont : Continuous (fun t : ℝ => zetaMomentCriticalNorm t ^ 12) :=
    continuous_zetaMomentCriticalNorm.pow 12
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-B) 0) (hcont.intervalIntegrable 0 B)]
  have hneg : ∫ t in (-B)..0, zetaMomentCriticalNorm t ^ 12 =
      ∫ t in (0 : ℝ)..B, zetaMomentCriticalNorm t ^ 12 := by
    have h := intervalIntegral.integral_comp_neg (f := fun t => zetaMomentCriticalNorm t ^ 12)
      (a := -B) (b := 0)
    simp at h
    rw [← h]
    exact intervalIntegral.integral_congr fun t _ => by rw [zetaMomentCriticalNorm_neg]
  linarith

private lemma weightedCriticalTwelfth_tail_symm {T₀ γ : ℝ} (hT₀ : 1 ≤ T₀) (hγ : |γ| ≤ T₀) :
    (∫ t in (Set.Icc (-2 * T₀) (2 * T₀))ᶜ, momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12) ≤
      (16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2 := by
  have hInt : Integrable (fun t : ℝ => momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12) := by
    have h := integrable_weightedCriticalTwelfth 16 (by norm_num) γ
    simpa only [add_sub_cancel] using h.comp_sub_right γ
  have hdom_int : Integrable (fun t : ℝ => ((16 : ℝ) ^ 12 / T₀ ^ 2) * momentDecay 2 (t - γ)) :=
    ((integrable_momentDecay (A := 2) le_rfl).comp_sub_right γ).const_mul _
  have hpt : ∀ t ∈ (Set.Icc (-2 * T₀) (2 * T₀))ᶜ,
      momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12 ≤
        ((16 : ℝ) ^ 12 / T₀ ^ 2) * momentDecay 2 (t - γ) := by
    intro t ht
    have hgt : 2 * T₀ < |t| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hdiff_ge_half : |t| / 2 ≤ |t - γ| := by
      have htri := abs_sub_abs_le_abs_sub t γ
      linarith
    have hdiff_ge_T₀ : T₀ ≤ |t - γ| := by linarith
    have h1t : 1 + |t| ≤ 4 * (1 + |t - γ|) := by linarith
    have hz : zetaMomentCriticalNorm t ≤ 16 * (1 + |t - γ|) :=
      (zetaMomentCriticalNorm_le_linear t).trans (by linarith)
    have h1d : 0 < 1 + |t - γ| := by positivity
    unfold momentDecay
    calc (1 / (1 + |t - γ|) ^ 16) * zetaMomentCriticalNorm t ^ 12
        ≤ (1 / (1 + |t - γ|) ^ 16) * (16 * (1 + |t - γ|)) ^ 12 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zetaMomentCriticalNorm_nonneg t) hz 12) (by positivity)
      _ = (16 : ℝ) ^ 12 / (1 + |t - γ|) ^ 4 := by rw [mul_pow]; field_simp
      _ ≤ (16 : ℝ) ^ 12 / (T₀ ^ 2 * (1 + |t - γ|) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have hTle : T₀ ^ 2 ≤ (1 + |t - γ|) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          nlinarith [sq_nonneg (1 + |t - γ|)]
      _ = ((16 : ℝ) ^ 12 / T₀ ^ 2) * (1 / (1 + |t - γ|) ^ 2) := by field_simp
  calc ∫ t in (Set.Icc (-2 * T₀) (2 * T₀))ᶜ, momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12
      ≤ ∫ t in (Set.Icc (-2 * T₀) (2 * T₀))ᶜ, ((16 : ℝ) ^ 12 / T₀ ^ 2) * momentDecay 2 (t - γ) :=
        setIntegral_mono_on hInt.integrableOn hdom_int.integrableOn
          measurableSet_Icc.compl hpt
    _ ≤ ∫ t : ℝ, ((16 : ℝ) ^ 12 / T₀ ^ 2) * momentDecay 2 (t - γ) :=
        setIntegral_le_integral hdom_int (Eventually.of_forall fun _ => by
          exact mul_nonneg (by positivity) (momentDecay_pos 2 _).le)
    _ = ((16 : ℝ) ^ 12 / T₀ ^ 2) * ∫ t : ℝ, momentDecay 2 t := by
        rw [integral_const_mul, integral_sub_right_eq_self]
    _ ≤ ((16 : ℝ) ^ 12 / T₀ ^ 2) * Real.pi :=
        mul_le_mul_of_nonneg_left (momentDecay_mass_bounds (A := 2) le_rfl).2 (by positivity)
    _ = (16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2 := by ring

private lemma oneSeparated_image_sub {W : Finset ℝ} (hW : oneSeparated W) (u : ℝ) :
    oneSeparated (W.image (fun t => t - u)) := by
  intro x hx y hy hxy
  rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
  have hne : t₁ ≠ t₂ := fun h => hxy (by rw [h])
  have h := hW t₁ ht₁ t₂ ht₂ hne
  simpa using h

private lemma separated_card_le_add_one {W : Finset ℝ} {t₀ T : ℝ} (hT : 0 ≤ T)
    (hSep : oneSeparated W) (hBox : ∀ t ∈ W, t ∈ Set.Icc t₀ (t₀ + T)) :
    (W.card : ℝ) ≤ T + 1 := by
  have hspan : intervalSpan W ≤ T := by
    apply intervalSpan_le_of_forall hT
    intro u hu v hv
    have huu := hBox u hu
    have hvv := hBox v hv
    exact abs_le.mpr ⟨by linarith [huu.1, huu.2, hvv.1, hvv.2],
      by linarith [huu.1, huu.2, hvv.1, hvv.2]⟩
  have hc := separated_card_le_localDiameter hSep
  unfold localDiameter at hc
  linarith

/-- Twelfth-moment Halász–Montgomery large-values estimate (Heath-Brown 1979):
    for any `ε > 0`, there is `C > 0` such that for any `1`-separated set `W ⊆ [t₀, t₀ + T]`
    where `‖∑_{n ∈ (M, 2M]} a_n n^{-it}‖ ≥ V` (`|a_n| ≤ 1`),
    `#W ≤ C * T^ε * (M^2 / V^2 + T * M^10 / V^13)`. -/
theorem halasz_twelfth_large_values {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (M : ℕ) (T t₀ V : ℝ) (W : Finset ℝ) (a : ℕ → ℂ),
      1 ≤ M → 1 ≤ T → 0 < V →
      (∀ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ≤ 1) →
      oneSeparated W →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀ + T)) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
      (W.card : ℝ) ≤ C * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13) := by
  obtain ⟨K, hK, hmom_ev⟩ := zeta_twelfth_physical_native ε hε
  rw [Filter.eventually_atTop] at hmom_ev
  obtain ⟨H₀_raw, hmom⟩ := hmom_ev
  set H₀ : ℝ := max H₀_raw 1
  have hH₀_ge1 : 1 ≤ H₀ := le_max_right _ _
  have hH₀_pos : 0 < H₀ := by linarith
  have hsm_nn : 0 ≤ separationMass := by
    have h0 := separated_momentDecay_row (A := 2) le_rfl (U := {0}) (by
      intro a ha b hb hne; simp at ha hb; exact absurd (ha.trans hb.symm) hne) 0
    simp only [Finset.sum_singleton, sub_self] at h0
    exact (momentDecay_pos 2 0).le.trans h0
  set K_tw : ℝ := Real.pi ^ 11 * (separationMass * (2 * K) + 3 * (16 : ℝ) ^ 12 * Real.pi)
  set C₁ : ℝ := 16 * (2 + 12 * separationMass * 6)
  set C₂ : ℝ := (16 * (12 * (Nat.factorial 17 : ℝ))) ^ 12 * K_tw
  set C₃ : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  -- Step 1: single-interval bound for T₀ ≥ H₀.
  have hsingle : ∀ (M : ℕ) (T₀ t₀ V : ℝ) (W : Finset ℝ) (a : ℕ → ℂ),
      1 ≤ M → H₀ ≤ T₀ → 0 < V →
      (∀ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ≤ 1) →
      oneSeparated W →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀ + T₀)) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖) →
      (W.card : ℝ) ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := by
    intro M T₀ t₀ V W a hM hT₀ hV ha hSep hBox hLarge
    have hT₀1 : 1 ≤ T₀ := hH₀_ge1.trans hT₀
    have hT₀pos : 0 < T₀ := by linarith
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    -- Off-diagonal bound via contour shift to α = 1/2:
    have hoff : ∀ t ∈ W, ∀ u ∈ W, t ≠ u →
        ‖hmKernel (M : ℝ) (t - u)‖ ≤
          12 * (M : ℝ) * (1 + |t - u|) * Real.exp (-|t - u|) +
            12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
              weightedCriticalMean 16 (t - u) := by
      intro t ht u hu hne
      have hshift := hmKernel_contour_shift (M := (M : ℝ)) (τ := t - u) (α := 1 / 2)
        hM1 (by norm_num) (by norm_num)
      rw [hshift]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
        simp only [sub_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, sub_zero, Real.rpow_one]
        have hg := GammaBounds.norm_Gamma_positive_strip_le_exp (s := 1) (t := -(t - u))
          (by norm_num) (by norm_num)
        have he : 1 - ((t - u : ℝ) : ℂ) * I = ((1 : ℝ) : ℂ) + ((-(t - u) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [he]
        have hab : |-(t - u)| = |t - u| := abs_neg _
        rw [hab] at hg
        exact (mul_le_mul_of_nonneg_left hg hMpos.le).trans_eq (by ring)
      · rw [norm_mul]
        have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
        have hpt : ∀ v : ℝ,
            ‖((M : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ ≤
            (12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ))) *
              (‖riemannZeta ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ / (1 + |v|) ^ 16) := by
          intro v
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
          have hre : (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I).re = 1 / 2 := by simp
          rw [hre]
          have hgam := GammaBounds.norm_Gamma_positive_strip_le_exp (s := 1 / 2) (t := v)
            (by norm_num) (by norm_num)
          have hdecay : (1 + |v|) * Real.exp (-|v|) ≤ (Nat.factorial 17 : ℝ) / (1 + |v|) ^ 16 := by
            have h17 := one_add_pow_le_factorial_mul_exp 17 (abs_nonneg v)
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
            have hpow : (1 + |v|) * (1 + |v|) ^ 16 = (1 + |v|) ^ 17 := by ring
            linarith
          have hgam16 : ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
              12 * (Nat.factorial 17 : ℝ) / (1 + |v|) ^ 16 := by
            calc ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖
                ≤ 12 * ((1 + |v|) * Real.exp (-|v|)) := hgam.trans_eq (by ring)
              _ ≤ 12 * ((Nat.factorial 17 : ℝ) / (1 + |v|) ^ 16) :=
                  mul_le_mul_of_nonneg_left hdecay (by norm_num)
              _ = 12 * (Nat.factorial 17 : ℝ) / (1 + |v|) ^ 16 := by ring
          have hz_eq : (((1 / 2 : ℝ) : ℂ) + ((t - u + v : ℝ) : ℂ) * I) =
              ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I) := by push_cast; ring
          rw [hz_eq]
          have h1 := mul_le_mul_of_nonneg_left hgam16 (Real.rpow_nonneg hMpos.le (1 / 2 : ℝ))
          have h2 := mul_le_mul_of_nonneg_right h1
            (norm_nonneg (riemannZeta ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I)))
          calc _ ≤ (M : ℝ) ^ ((1 / 2 : ℝ)) * (12 * (Nat.factorial 17 : ℝ) / (1 + |v|) ^ 16) *
                  ‖riemannZeta ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ := h2
            _ = _ := by ring
        have hdom_int : Integrable (fun v : ℝ =>
            (12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ))) *
              (‖riemannZeta ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ / (1 + |v|) ^ 16)) :=
          (integrable_weightedCriticalMean 16 (by norm_num) (t - u)).const_mul _
        have hmeas : AEStronglyMeasurable (fun v : ℝ =>
            ((M : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t - u + v : ℝ) : ℂ) * I)) volume := by
          refine Continuous.aestronglyMeasurable ?_
          refine (Continuous.mul (Continuous.mul ?_ ?_) ?_)
          · exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simpa using hMpos))
          · refine continuous_iff_continuousAt.mpr fun v => ?_
            refine (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
            intro m hm; have := congrArg Complex.re hm; simp at this; linarith
          · refine continuous_iff_continuousAt.mpr fun v => ?_
            refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
            intro h1; have := congrArg Complex.re h1; norm_num at this
        have hint_bd : ‖∫ v : ℝ, ((M : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
              riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ ≤
            12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
              weightedCriticalMean 16 (t - u) := by
          calc _ ≤ ∫ v : ℝ, ‖((M : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
                  Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I) *
                  riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ v : ℝ, (12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ))) *
                  (‖riemannZeta ((1 / 2 : ℂ) + ((t - u + v : ℝ) : ℂ) * I)‖ / (1 + |v|) ^ 16) :=
                integral_mono (hdom_int.mono' hmeas (Eventually.of_forall hpt)).norm hdom_int hpt
            _ = _ := by rw [integral_const_mul]; rfl
        exact (mul_le_mul hc hint_bd (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    -- Bound (1 + |x|) * exp(-|x|) ≤ 6 * momentDecay 2 x:
    have hexp_decay : ∀ x : ℝ, (1 + |x|) * Real.exp (-|x|) ≤ 6 * momentDecay 2 x := by
      intro x
      unfold momentDecay
      have h1 : (1 + |x|) ^ 3 ≤ 6 * Real.exp |x| := by
        have h := Real.sum_le_exp_of_nonneg (abs_nonneg x) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        have hx := abs_nonneg x
        nlinarith [sq_abs x, sq_nonneg |x|]
      rw [Real.exp_neg, ← div_eq_mul_inv, show 6 * (1 / (1 + |x|) ^ 2) = 6 / (1 + |x|) ^ 2 by ring]
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [sq_nonneg (1 + |x|)]
    -- Row twelfth-moment bound for each u ∈ W:
    have hrow_mom : ∀ u ∈ W,
        (∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12 ≤
          (W.card : ℝ) ^ 11 * (K_tw * T₀ ^ (2 + ε)) := by
      intro u hu
      have hWmean_nn : ∀ t ∈ W, 0 ≤ weightedCriticalMean 16 (t - u) := fun t _ =>
        integral_nonneg fun _ => by positivity
      refine (finset_sum_pow_le W _ hWmean_nn 12 (by norm_num)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      set U : Finset ℝ := W.image (fun t => t - u)
      have hU_sep : oneSeparated U := oneSeparated_image_sub hSep u
      have hU_card3 : (U.card : ℝ) ≤ 3 * T₀ := by
        have hUbox : ∀ γ ∈ U, γ ∈ Set.Icc (-T₀) (-T₀ + 2 * T₀) := by
          intro γ hγ
          rcases Finset.mem_image.mp hγ with ⟨t, ht, rfl⟩
          have htt := hBox t ht; have huu := hBox u hu
          exact ⟨by linarith [htt.1, huu.2], by linarith [htt.2, huu.1]⟩
        have hc := separated_card_le_add_one (by linarith : 0 ≤ 2 * T₀) hU_sep hUbox
        linarith
      have hU_abs : ∀ γ ∈ U, |γ| ≤ T₀ := by
        intro γ hγ
        rcases Finset.mem_image.mp hγ with ⟨t, ht, rfl⟩
        have htt := hBox t ht; have huu := hBox u hu
        exact abs_le.mpr ⟨by linarith [htt.1, huu.2], by linarith [htt.2, huu.1]⟩
      have hsum_eq : ∑ t ∈ W, weightedCriticalMean 16 (t - u) ^ 12 =
          ∑ γ ∈ U, weightedCriticalMean 16 γ ^ 12 := by
        rw [Finset.sum_image]
        intro x _ y _ hxy; linarith
      rw [hsum_eq]
      have hmom_T₀ : (∫ t in Set.Icc 0 (3 * T₀), zetaMomentCriticalNorm t ^ 12) ≤
          K * T₀ ^ (2 + ε) := hmom T₀ (le_trans (le_max_left _ _) hT₀)
      have hIcc_le : (∫ t in Set.Icc (-2 * T₀) (2 * T₀), zetaMomentCriticalNorm t ^ 12) ≤
          2 * K * T₀ ^ (2 + ε) := by
        have h1 := integral_zetaMomentCriticalNorm_symm (by linarith : 0 ≤ 2 * T₀)
        rw [show -(2 * T₀) = -2 * T₀ by ring] at h1
        have hsub : Set.Icc (0 : ℝ) (2 * T₀) ⊆ Set.Icc 0 (3 * T₀) :=
          Set.Icc_subset_Icc_right (by linarith)
        have h2 : (∫ t in Set.Icc 0 (2 * T₀), zetaMomentCriticalNorm t ^ 12) ≤
            ∫ t in Set.Icc 0 (3 * T₀), zetaMomentCriticalNorm t ^ 12 :=
          setIntegral_mono_set
            ((continuous_zetaMomentCriticalNorm.pow 12).continuousOn.integrableOn_Icc)
            (Eventually.of_forall fun _ => by positivity)
            hsub.eventuallyLE
        linarith
      calc ∑ γ ∈ U, weightedCriticalMean 16 γ ^ 12
          ≤ ∑ γ ∈ U, Real.pi ^ 11 * weightedCriticalTwelfth 16 γ :=
            Finset.sum_le_sum fun γ _ => weightedCriticalMean_twelfth_le (by norm_num : 14 ≤ 16) γ
        _ = Real.pi ^ 11 * ∑ γ ∈ U, weightedCriticalTwelfth 16 γ := by rw [Finset.mul_sum]
        _ ≤ Real.pi ^ 11 * ∑ γ ∈ U,
              ((∫ t in Set.Icc (-2 * T₀) (2 * T₀),
                  momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12) +
                (16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun γ hγ => ?_
            rw [weightedCriticalTwelfth_eq_translated]
            have hInt : Integrable (fun t : ℝ =>
                momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12) := by
              have h := integrable_weightedCriticalTwelfth 16 (by norm_num) γ
              simpa only [add_sub_cancel] using h.comp_sub_right γ
            rw [← integral_add_compl measurableSet_Icc hInt]
            exact add_le_add le_rfl (weightedCriticalTwelfth_tail_symm hT₀1 (hU_abs γ hγ))
        _ = Real.pi ^ 11 * ((∑ γ ∈ U, ∫ t in Set.Icc (-2 * T₀) (2 * T₀),
              momentDecay 16 (t - γ) * zetaMomentCriticalNorm t ^ 12) +
              (U.card : ℝ) * ((16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.pi ^ 11 * (separationMass * (2 * K * T₀ ^ (2 + ε)) +
              (3 * T₀) * ((16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right hU_card3 (by positivity))
            exact (separated_critical_twelfth_on_interval (by norm_num : 2 ≤ 16) hU_sep
              (-2 * T₀) (2 * T₀)).trans (mul_le_mul_of_nonneg_left hIcc_le hsm_nn)
        _ ≤ Real.pi ^ 11 * (separationMass * (2 * K * T₀ ^ (2 + ε)) +
              3 * (16 : ℝ) ^ 12 * Real.pi * T₀ ^ (2 + ε)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add le_rfl
            have h1_le : (1 : ℝ) ≤ T₀ ^ (2 + ε) := Real.one_le_rpow hT₀1 (by linarith)
            have hdiv : 3 * T₀ * ((16 : ℝ) ^ 12 * Real.pi / T₀ ^ 2) =
                (3 * (16 : ℝ) ^ 12 * Real.pi) / T₀ := by field_simp
            rw [hdiv]
            have hle1 : (3 * (16 : ℝ) ^ 12 * Real.pi) / T₀ ≤ 3 * (16 : ℝ) ^ 12 * Real.pi :=
              div_le_self (by positivity) hT₀1
            nlinarith [show (0 : ℝ) < 3 * (16 : ℝ) ^ 12 * Real.pi by positivity]
        _ = K_tw * T₀ ^ (2 + ε) := by dsimp only [K_tw]; ring
    -- Sum ‖hmKernel (M) (t - u)‖ over t, u ∈ W:
    have hsum_ker : ∑ t ∈ W, ∑ u ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ ≤
        (W.card : ℝ) * (2 + 12 * separationMass * 6) * (M : ℝ) +
          12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
            ∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u) := by
      have hrow : ∀ u ∈ W, ∑ t ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ ≤
          (2 + 12 * separationMass * 6) * (M : ℝ) +
            12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
              ∑ t ∈ W, weightedCriticalMean 16 (t - u) := by
        intro u hu
        have hterm : ∀ t ∈ W, ‖hmKernel (M : ℝ) (t - u)‖ ≤
            (if t = u then 2 * (M : ℝ) else 0) +
              12 * (M : ℝ) * (6 * momentDecay 2 (t - u)) +
              12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                weightedCriticalMean 16 (t - u) := by
          intro t ht
          by_cases htu : t = u
          · subst htu
            rw [sub_self, ite_eq_left rfl]
            have h0 := norm_hmKernel_zero_le hM1
            have hnn1 : 0 ≤ 12 * (M : ℝ) * (6 * momentDecay 2 0) :=
              mul_nonneg (by positivity) (mul_nonneg (by norm_num) (momentDecay_pos 2 0).le)
            have hnn2 : 0 ≤ 12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                weightedCriticalMean 16 0 :=
              mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
            linarith
          · rw [ite_eq_right htu, zero_add]
            have ho := hoff t ht u hu htu
            have hd := hexp_decay (t - u)
            nlinarith [hMpos]
        calc ∑ t ∈ W, ‖hmKernel (M : ℝ) (t - u)‖
            ≤ ∑ t ∈ W, ((if t = u then 2 * (M : ℝ) else 0) +
                12 * (M : ℝ) * (6 * momentDecay 2 (t - u)) +
                12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                  weightedCriticalMean 16 (t - u)) := Finset.sum_le_sum hterm
          _ = (∑ t ∈ W, if t = u then 2 * (M : ℝ) else 0) +
              12 * (M : ℝ) * 6 * (∑ t ∈ W, momentDecay 2 (t - u)) +
              12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                (∑ t ∈ W, weightedCriticalMean 16 (t - u)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
          _ ≤ 2 * (M : ℝ) + 12 * (M : ℝ) * 6 * separationMass +
              12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                (∑ t ∈ W, weightedCriticalMean 16 (t - u)) := by
              rw [Finset.sum_ite_eq' W u (fun _ => 2 * (M : ℝ)), ite_eq_left hu]
              have hsep_row := separated_momentDecay_row (A := 2) le_rfl hSep u
              have hsym : ∑ t ∈ W, momentDecay 2 (t - u) = ∑ t ∈ W, momentDecay 2 (u - t) := by
                apply Finset.sum_congr rfl; intro t _; unfold momentDecay; rw [abs_sub_comm]
              rw [hsym]
              nlinarith [hsep_row]
          _ = _ := by ring
      rw [Finset.sum_comm]
      calc ∑ u ∈ W, ∑ t ∈ W, ‖hmKernel (M : ℝ) (t - u)‖
          ≤ ∑ u ∈ W, ((2 + 12 * separationMass * 6) * (M : ℝ) +
              12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
                ∑ t ∈ W, weightedCriticalMean 16 (t - u)) := Finset.sum_le_sum hrow
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hcore := (halasz_core_inequality hM hV.le ha hLarge).trans
      (mul_le_mul_of_nonneg_left hsum_ker (by positivity))
    -- Bound ∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u) in 12th power:
    have hdouble_12 : (∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12 ≤
        (W.card : ℝ) ^ 23 * (K_tw * T₀ ^ (2 + ε)) := by
      have hnn : ∀ u ∈ W, 0 ≤ ∑ t ∈ W, weightedCriticalMean 16 (t - u) := fun u _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      calc (∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12
          ≤ (W.card : ℝ) ^ 11 * ∑ u ∈ W, (∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12 :=
            finset_sum_pow_le W _ hnn 12 (by norm_num)
        _ ≤ (W.card : ℝ) ^ 11 * ∑ _u ∈ W, ((W.card : ℝ) ^ 11 * (K_tw * T₀ ^ (2 + ε))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow_mom) (by positivity)
        _ = (W.card : ℝ) ^ 23 * (K_tw * T₀ ^ (2 + ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    by_cases hW0 : W.card = 0
    · rw [hW0, Nat.cast_zero]; positivity
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Nat.pos_of_ne_zero hW0
    -- Split into which of the two terms on the RHS of hcore is larger:
    set A₁ : ℝ := 8 * (M : ℝ) * ((W.card : ℝ) * (2 + 12 * separationMass * 6) * (M : ℝ))
    set A₂ : ℝ := 8 * (M : ℝ) * (12 * (Nat.factorial 17 : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ)) *
      ∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u))
    have hcore' : (W.card : ℝ) ^ 2 * V ^ 2 ≤ A₁ + A₂ := by
      dsimp only [A₁, A₂]; linarith
    have hT₀eps_ge1 : 1 ≤ T₀ ^ ε := Real.one_le_rpow hT₀1 hε.le
    by_cases hcase : A₂ ≤ A₁
    · have h1 : (W.card : ℝ) ^ 2 * V ^ 2 ≤ 2 * A₁ := by linarith
      have hcard1 : (W.card : ℝ) ≤ C₁ * (M : ℝ) ^ 2 / V ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hV)]
        have hmul : (W.card : ℝ) * ((W.card : ℝ) * V ^ 2) ≤ (W.card : ℝ) * (C₁ * (M : ℝ) ^ 2) := by
          dsimp only [C₁, A₁] at h1 ⊢; linarith
        exact le_of_mul_le_mul_left hmul hWpos
      have hC13 : C₁ ≤ C₃ := le_max_left _ _
      calc (W.card : ℝ) ≤ C₁ * ((M : ℝ) ^ 2 / V ^ 2) := by rwa [mul_div_assoc] at hcard1
        _ ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2) := by
            have hle : C₁ ≤ C₃ * T₀ ^ ε := by nlinarith
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [show (0 : ℝ) ≤ (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24 by positivity]
    · have h2 : (W.card : ℝ) ^ 2 * V ^ 2 ≤ 2 * A₂ := by linarith
      -- Raise to the 12th power:
      have h2_pow := pow_le_pow_left₀ (by positivity) h2 12
      have hM_half_12 : ((M : ℝ) ^ ((1 / 2 : ℝ))) ^ 12 = (M : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
        norm_num
      have hRHS_bd : (2 * A₂) ^ 12 ≤
          C₂ * (M : ℝ) ^ 18 * (W.card : ℝ) ^ 23 * T₀ ^ (2 + ε) := by
        have hrew : (2 * A₂) ^ 12 =
            (16 * (12 * (Nat.factorial 17 : ℝ))) ^ 12 * ((M : ℝ) ^ 12 * ((M : ℝ) ^ ((1 / 2 : ℝ))) ^ 12) *
              (∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12 := by
          dsimp only [A₂]; ring
        rw [hrew, hM_half_12]
        calc (16 * (12 * (Nat.factorial 17 : ℝ))) ^ 12 * ((M : ℝ) ^ 12 * (M : ℝ) ^ 6) *
              (∑ u ∈ W, ∑ t ∈ W, weightedCriticalMean 16 (t - u)) ^ 12
            ≤ (16 * (12 * (Nat.factorial 17 : ℝ))) ^ 12 * ((M : ℝ) ^ 12 * (M : ℝ) ^ 6) *
                ((W.card : ℝ) ^ 23 * (K_tw * T₀ ^ (2 + ε))) :=
              mul_le_mul_of_nonneg_left hdouble_12 (by positivity)
          _ = C₂ * (M : ℝ) ^ 18 * (W.card : ℝ) ^ 23 * T₀ ^ (2 + ε) := by
              dsimp only [C₂]; ring
      have hcomb : (W.card : ℝ) ^ 24 * V ^ 24 ≤
          C₂ * (M : ℝ) ^ 18 * (W.card : ℝ) ^ 23 * T₀ ^ (2 + ε) := by
        have hL : ((W.card : ℝ) ^ 2 * V ^ 2) ^ 12 = (W.card : ℝ) ^ 24 * V ^ 24 := by ring
        linarith
      have hcard2 : (W.card : ℝ) ≤ C₂ * T₀ ^ ε * ((M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := by
        rw [mul_div_assoc', le_div_iff₀ (pow_pos hV 24)]
        have hTsplit : T₀ ^ (2 + ε) = T₀ ^ 2 * T₀ ^ ε := by
          rw [Real.rpow_add hT₀pos, Real.rpow_two]
        have hmul : (W.card : ℝ) ^ 23 * ((W.card : ℝ) * V ^ 24) ≤
            (W.card : ℝ) ^ 23 * (C₂ * T₀ ^ ε * ((M : ℝ) ^ 18 * T₀ ^ 2)) := by
          rw [hTsplit] at hcomb; linarith
        exact le_of_mul_le_mul_left hmul (pow_pos hWpos 23)
      have hC23 : C₂ ≤ C₃ := le_max_right _ _
      calc (W.card : ℝ) ≤ C₂ * T₀ ^ ε * ((M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := hcard2
        _ ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC23 (by positivity)) (by positivity)
        _ ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [show (0 : ℝ) ≤ (M : ℝ) ^ 2 / V ^ 2 by positivity]
  -- Step 2: 4-case subdivision for arbitrary T ≥ 1.
  set C : ℝ := max (4 * H₀) (max (4 * C₃) (2 * C₃ * H₀ ^ ε))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun M T t₀ V W a hM hT hV ha hSep hBox hLarge => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hTpos : 0 < T := by linarith
  have hTeps_ge1 : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  -- Case 0: V > M implies W = ∅.
  by_cases hVM : (M : ℝ) < V
  · have hW0 : W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have hbd : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ (M : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc M (2 * M), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
              have hnPos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnPos]
              simp [ha n hn]
          _ = (M : ℝ) := by
              simp [Nat.card_Ioc, show 2 * M - M = M by omega]
      linarith [hLarge t ht]
    rw [hW0, Finset.card_empty, Nat.cast_zero]; positivity
  push Not at hVM
  set L : ℝ := V ^ 11 / (M : ℝ) ^ 8
  have hLpos : 0 < L := by positivity
  -- Case 1: L ≤ 2 * H₀.
  by_cases hL1 : L ≤ 2 * H₀
  · have hcard : (W.card : ℝ) ≤ 2 * T := by
      have hc := separated_card_le_add_one (by linarith) hSep hBox
      linarith
    have h1_le : 1 ≤ 2 * H₀ * (M : ℝ) ^ 10 / V ^ 13 := by
      have hdiv : 1 ≤ 2 * H₀ * (M : ℝ) ^ 8 / V ^ 11 := by
        rw [le_div_iff₀ (pow_pos hV 11)]
        have hmul := (div_le_iff₀ (pow_pos hMpos 8)).mp hL1
        linarith
      have hVM2 : V ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hV.le hVM 2
      have hstep : 2 * H₀ * (M : ℝ) ^ 8 / V ^ 11 ≤ 2 * H₀ * (M : ℝ) ^ 10 / V ^ 13 := by
        rw [div_le_div_iff₀ (pow_pos hV 11) (pow_pos hV 13)]
        have hrew : 2 * H₀ * (M : ℝ) ^ 8 * V ^ 13 = (2 * H₀ * (M : ℝ) ^ 8 * V ^ 11) * V ^ 2 := by ring
        have hrew2 : 2 * H₀ * (M : ℝ) ^ 10 * V ^ 11 = (2 * H₀ * (M : ℝ) ^ 8 * V ^ 11) * (M : ℝ) ^ 2 := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_left hVM2 (by positivity)
      exact hdiv.trans hstep
    have hC1 : 4 * H₀ ≤ C := le_max_left _ _
    calc (W.card : ℝ) ≤ 2 * T := hcard
      _ ≤ 2 * T * (2 * H₀ * (M : ℝ) ^ 10 / V ^ 13) := by
          have := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * T)
          linarith
      _ = 4 * H₀ * (T * (M : ℝ) ^ 10 / V ^ 13) := by ring
      _ ≤ (4 * H₀) * T ^ ε * (T * (M : ℝ) ^ 10 / V ^ 13) := by
          have hle : 4 * H₀ ≤ 4 * H₀ * T ^ ε := by nlinarith
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ C * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13) := by
          have hle1 : 4 * H₀ * T ^ ε ≤ C * T ^ ε :=
            mul_le_mul_of_nonneg_right hC1 (by positivity)
          have hle2 : T * (M : ℝ) ^ 10 / V ^ 13 ≤
              (M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13 := by
            linarith [show (0 : ℝ) ≤ (M : ℝ) ^ 2 / V ^ 2 by positivity]
          exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
  push Not at hL1
  -- Case 2: 2 * H₀ < L ≤ T.
  by_cases hL2 : L ≤ T
  · set K_sub : ℕ := Nat.ceil (T / L)
    have hTL_ge1 : 1 ≤ T / L := (one_le_div hLpos).mpr hL2
    have hK_ge1 : 1 ≤ K_sub := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (T / L)
      rw [show Nat.ceil (T / L) = K_sub from rfl, h0, Nat.cast_zero] at this
      linarith)
    have hK_pos : (0 : ℝ) < K_sub := by exact_mod_cast hK_ge1
    have hK_lo : T / L ≤ (K_sub : ℝ) := Nat.le_ceil (T / L)
    have hK_hi : (K_sub : ℝ) ≤ 2 * (T / L) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ T / L)
      linarith
    set T₀ : ℝ := T / (K_sub : ℝ)
    have hT₀_le_L : T₀ ≤ L := by
      dsimp only [T₀]; rw [div_le_iff₀ hK_pos]
      have h := (div_le_iff₀ hLpos).mp hK_lo; linarith
    have hT₀_ge_halfL : L / 2 ≤ T₀ := by
      dsimp only [T₀]; rw [le_div_iff₀ hK_pos]
      have h := mul_le_mul_of_nonneg_left hK_hi (by positivity : 0 ≤ L / 2)
      have heq : L / 2 * (2 * (T / L)) = T := by field_simp
      linarith
    have hT₀_ge_H₀ : H₀ ≤ T₀ := by linarith
    have hT₀_le_T : T₀ ≤ T := hT₀_le_L.trans hL2
    -- Cover W by K_sub intervals of length T₀:
    let Wj : ℕ → Finset ℝ := fun j =>
      W.filter (fun t => t₀ + (j : ℝ) * T₀ ≤ t ∧ t ≤ t₀ + ((j + 1 : ℕ) : ℝ) * T₀)
    have hcov : W ⊆ (Finset.range K_sub).biUnion Wj := by
      intro t ht
      rw [Finset.mem_biUnion]
      have htt := hBox t ht
      by_cases htop : t = t₀ + T
      · refine ⟨K_sub - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_filter]
        refine ⟨ht, ?_, ?_⟩
        · have : ((K_sub - 1 : ℕ) : ℝ) ≤ (K_sub : ℝ) := by exact_mod_cast Nat.sub_le K_sub 1
          have hKT : (K_sub : ℝ) * T₀ = T := by dsimp only [T₀]; field_simp
          nlinarith [show 0 ≤ T₀ by linarith]
        · have hsub : K_sub - 1 + 1 = K_sub := Nat.sub_add_cancel hK_ge1
          rw [hsub]
          have hKT : (K_sub : ℝ) * T₀ = T := by dsimp only [T₀]; field_simp
          linarith
      · have ht_lt : t < t₀ + T := lt_of_le_of_ne htt.2 htop
        have hT₀pos : 0 < T₀ := by linarith
        set j : ℕ := Nat.floor ((t - t₀) / T₀)
        have hj_nonneg : 0 ≤ (t - t₀) / T₀ := div_nonneg (by linarith [htt.1]) hT₀pos.le
        have hj_lt : j < K_sub := by
          have hle := Nat.floor_le hj_nonneg
          have hlt2 : (t - t₀) / T₀ < (K_sub : ℝ) := by
            rw [div_lt_iff₀ hT₀pos]
            have hKT : (K_sub : ℝ) * T₀ = T := by dsimp only [T₀]; field_simp
            linarith
          have hR : (j : ℝ) < (K_sub : ℝ) := lt_of_le_of_lt hle hlt2
          exact_mod_cast hR
        refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨ht, ?_, ?_⟩
        · have hle := (le_div_iff₀ hT₀pos).mp (Nat.floor_le hj_nonneg)
          linarith
        · have hlt := (div_lt_iff₀ hT₀pos).mp (Nat.lt_floor_add_one ((t - t₀) / T₀))
          push_cast; linarith
    have hcard_le : (W.card : ℝ) ≤ ∑ j ∈ Finset.range K_sub, ((Wj j).card : ℝ) := by
      have h1 : W.card ≤ ((Finset.range K_sub).biUnion Wj).card := Finset.card_le_card hcov
      have h2 := Finset.card_biUnion_le (s := Finset.range K_sub) (t := Wj)
      exact_mod_cast h1.trans h2
    have hML_eq : (M : ℝ) ^ 18 * L ^ 2 / V ^ 24 = (M : ℝ) ^ 2 / V ^ 2 := by
      dsimp only [L]; field_simp
    have hpiece : ∀ j ∈ Finset.range K_sub,
        ((Wj j).card : ℝ) ≤ 2 * C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2) := by
      intro j _
      have hsubW : Wj j ⊆ W := Finset.filter_subset _ _
      have hWj_sep : oneSeparated (Wj j) := fun x hx y hy hne =>
        hSep x (hsubW hx) y (hsubW hy) hne
      have hWj_box : ∀ t ∈ Wj j, t ∈ Set.Icc (t₀ + (j : ℝ) * T₀) (t₀ + (j : ℝ) * T₀ + T₀) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩
        push_cast at h2
        exact ⟨h1, by linarith⟩
      have hbd := hsingle M T₀ (t₀ + (j : ℝ) * T₀) V (Wj j) a hM hT₀_ge_H₀ hV ha hWj_sep hWj_box
        (fun t ht => hLarge t (hsubW ht))
      have hT₀eps : T₀ ^ ε ≤ T ^ ε := Real.rpow_le_rpow (by linarith) hT₀_le_T hε.le
      have hT₀sq : (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24 ≤ (M : ℝ) ^ 2 / V ^ 2 := by
        rw [← hML_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by linarith) hT₀_le_L 2
      calc ((Wj j).card : ℝ)
          ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := hbd
        _ ≤ C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 2 / V ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT₀eps hC₃_pos.le)
              (add_le_add le_rfl hT₀sq) (by positivity) (by positivity)
        _ = 2 * C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2) := by ring
    have hC2 : 4 * C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc (W.card : ℝ)
        ≤ ∑ _j ∈ Finset.range K_sub, (2 * C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2)) :=
          hcard_le.trans (Finset.sum_le_sum hpiece)
      _ = (K_sub : ℝ) * (2 * C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (T / L)) * (2 * C₃ * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2)) :=
          mul_le_mul_of_nonneg_right hK_hi (by positivity)
      _ = 4 * C₃ * T ^ ε * (T * (M : ℝ) ^ 10 / V ^ 13) := by
          dsimp only [L]; field_simp; ring
      _ ≤ C * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13) := by
          have hle1 : 4 * C₃ * T ^ ε ≤ C * T ^ ε :=
            mul_le_mul_of_nonneg_right hC2 (by positivity)
          have hle2 : T * (M : ℝ) ^ 10 / V ^ 13 ≤
              (M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13 := by
            linarith [show (0 : ℝ) ≤ (M : ℝ) ^ 2 / V ^ 2 by positivity]
          exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
  -- Case 3: L > max (2 * H₀) T.
  push Not at hL2
  set T₀ : ℝ := max T H₀
  have hT₀_ge_H₀ : H₀ ≤ T₀ := le_max_right _ _
  have hT₀_ge_T : T ≤ T₀ := le_max_left _ _
  have hT₀_le_L : T₀ ≤ L := max_le hL2.le (by linarith)
  have hT₀_le_mul : T₀ ≤ H₀ * T := max_le (by nlinarith) (by nlinarith)
  have hML_eq : (M : ℝ) ^ 18 * L ^ 2 / V ^ 24 = (M : ℝ) ^ 2 / V ^ 2 := by
    dsimp only [L]; field_simp
  have hBox' : ∀ t ∈ W, t ∈ Set.Icc t₀ (t₀ + T₀) := fun t ht =>
    ⟨(hBox t ht).1, (hBox t ht).2.trans (by linarith)⟩
  have hbd := hsingle M T₀ t₀ V W a hM hT₀_ge_H₀ hV ha hSep hBox' hLarge
  have hT₀eps : T₀ ^ ε ≤ H₀ ^ ε * T ^ ε := by
    rw [← Real.mul_rpow hH₀_pos.le hTpos.le]
    exact Real.rpow_le_rpow (by linarith) hT₀_le_mul hε.le
  have hT₀sq : (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24 ≤ (M : ℝ) ^ 2 / V ^ 2 := by
    rw [← hML_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by linarith) hT₀_le_L 2
  have hC3 : 2 * C₃ * H₀ ^ ε ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc (W.card : ℝ)
      ≤ C₃ * T₀ ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 18 * T₀ ^ 2 / V ^ 24) := hbd
    _ ≤ C₃ * (H₀ ^ ε * T ^ ε) * ((M : ℝ) ^ 2 / V ^ 2 + (M : ℝ) ^ 2 / V ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT₀eps hC₃_pos.le)
          (add_le_add le_rfl hT₀sq) (by positivity) (by positivity)
    _ = (2 * C₃ * H₀ ^ ε) * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2) := by ring
    _ ≤ C * T ^ ε * ((M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13) := by
        have hle1 : (2 * C₃ * H₀ ^ ε) * T ^ ε ≤ C * T ^ ε :=
          mul_le_mul_of_nonneg_right hC3 (by positivity)
        have hle2 : (M : ℝ) ^ 2 / V ^ 2 ≤
            (M : ℝ) ^ 2 / V ^ 2 + T * (M : ℝ) ^ 10 / V ^ 13 := by
          linarith [show (0 : ℝ) ≤ T * (M : ℝ) ^ 10 / V ^ 13 by positivity]
        exact mul_le_mul hle1 hle2 (by positivity) (by positivity)

end Montgomery.WrittenDensity
