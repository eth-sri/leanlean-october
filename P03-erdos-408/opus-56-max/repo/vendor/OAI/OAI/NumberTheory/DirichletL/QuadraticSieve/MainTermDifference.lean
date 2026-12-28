module

public import OAI.NumberTheory.DirichletL.CubicSieve.CubeLabels

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal Set

open scoped FourierTransform ContDiff

namespace CubicReflectionKernel

section
variable (a b : ℝ)

def realBeta  :=
  ∫ x : ℝ in 0..1, x ^ (a - 1) * (1 - x) ^ (b - 1)

theorem betaIntegral_ofReal :
    Complex.betaIntegral a b = realBeta a b := by
  rw [Complex.betaIntegral, realBeta, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_pos.mpr hx.2).le]
  push_cast
  rfl

end

theorem norm_betaIntegral_le (u v) :
    ‖Complex.betaIntegral u v‖ ≤ realBeta u.re v.re := by
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, show 1 - x = ((1 - x : ℝ) : ℂ) by
      push_cast
      rfl, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  simp

theorem Gamma_vertical_ratio_bound (a d t : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ‖Complex.Gamma (a + t * Complex.I) /
      Complex.Gamma (a + t * Complex.I + d)‖ ≤
      Real.Gamma a / Real.Gamma (a + d) := by
  rw [show Complex.Gamma (↑a + ↑t * Complex.I) / Complex.Gamma (↑a + ↑t * Complex.I + d) = Complex.betaIntegral (↑a + ↑t * Complex.I) d / Complex.Gamma d by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hd)]
      have hdn : Complex.Gamma d ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hd)
      field_simp, norm_div]
  have hg := Real.Gamma_pos_of_pos hd
  have hb := norm_betaIntegral_le (a + t * Complex.I) d
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero] at hb
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hb hg.le
    _ = _ := by rw [show realBeta a d = Real.Gamma a * Real.Gamma d / Real.Gamma (a + d) by
        apply Complex.ofReal_injective
        rw [← betaIntegral_ofReal, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hd), ← Complex.ofReal_add]
        simp only [Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul]]; field_simp

theorem inverse_Gamma_shift (z) (n) :
    (Complex.Gamma z)⁻¹ =
      (∏ k ∈ Finset.range n, (z + k)) * (Complex.Gamma (z + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + n),
      Finset.prod_range_succ]
    push_cast
    ring_nf

theorem Gamma_shifted_pair_bound (a σ t : ℝ) (n : ℕ)
    (ha : 0 < a + σ) (hd : 0 < (n : ℝ) - 2 * σ) :
    ‖Complex.Gamma ((a : ℂ) + (σ + t * Complex.I)) /
      Complex.Gamma (a - (σ + t * Complex.I) + n)‖ ≤
      Real.Gamma (a + σ) / Real.Gamma (a - σ + n) := by
  have hb := Gamma_vertical_ratio_bound _ _ t ha hd
  rw [show (a + σ : ℝ) + t * Complex.I + (n - 2 * σ : ℝ) = (a - σ + n : ℝ) + t * Complex.I by
      push_cast
      ring, show (a + σ : ℝ) + t * Complex.I = a + (σ + t * Complex.I) by
      push_cast
      ring, show a + σ + (n - 2 * σ) = a - σ + n by ring] at hb
  rw [show a - (σ + t * Complex.I) + n = (a - σ + n : ℝ) - t * Complex.I by
      push_cast
      ring, Gamma_vertical_conj, norm_div, norm_star]
  simpa  using hb

theorem norm_Gamma_shift_factor (z : ℂ) (n : ℕ) :
    ‖∏ k ∈ Finset.range n, (z + k)‖ ≤ (‖z‖ + n) ^ n := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _k ∈ Finset.range n, (‖z‖ + n) := by
      apply Finset.prod_le_prod₀
      · simp
      · intro k hk
        exact (norm_add_le _ _).trans (by simpa using add_le_add_left (show (k : ℝ) ≤ n by exact_mod_cast (Finset.mem_range.mp hk).le) ‖z‖)
    _ = _ := by simp

theorem Gamma_pair_strip_bound (a : ℝ) (ha : 1 / 4 < a) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) A, ∀ t : ℝ,
      ‖Complex.Gamma (a + (σ + t * Complex.I)) /
        Complex.Gamma (a - (σ + t * Complex.I))‖ ≤
        C * (1 + |t|) ^ (2 * A + 2) := by
  let n : ℕ := 2 * A + 2
  let I : Set ℝ := Set.Icc (-(1 / 4)) A
  have hapos (σ : ℝ) (hσ : σ ∈ I) : 0 < a + σ := by
    grind
  have hdpos (σ : ℝ) (hσ : σ ∈ I) : 0 < n - 2 * σ := by
    grind
  have hdenpos (σ : ℝ) (hσ : σ ∈ I) : 0 < a - σ + n := by
    grind
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image ((Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        (continuous_const.add continuous_id).continuousOn hapos).div (Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        ((continuous_const.sub continuous_id).add continuous_const).continuousOn hdenpos) (fun σ hσ => (Real.Gamma_pos_of_pos (hdenpos σ hσ)).ne'))
  let C₁ : ℝ := |C₀| + 1
  have hreal (σ : ℝ) (hσ : σ ∈ I) :
      Real.Gamma (a + σ) / Real.Gamma (a - σ + n) ≤ C₁ := (hC₀ (Set.mem_image_of_mem _ hσ)).trans (by grind)
  let B : ℝ := |a| + A + 1 + n + 1
  refine ⟨B ^ n * C₁, mul_pos (pow_pos (by positivity) n) (by positivity), ?_⟩
  intro σ hσ t
  have hσ' := hσ
  have hσabs : |σ| ≤ A + 1 := by
    grind
  have hz : ‖a - (σ + t * Complex.I)‖ ≤ |a| + A + 1 + |t| := by
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ :=
        add_le_add le_rfl (norm_add_le _ _)
      _ = |a| + (|σ| + |t|) := by simp
      _ ≤ _ := by linarith
  have hzB : ‖a - (σ + t * Complex.I)‖ + n ≤ B * (1 + |t|) := by
    dsimp [B]
    nlinarith [abs_nonneg a, abs_nonneg t]
  rw [show Complex.Gamma (a + (σ + t * Complex.I)) / Complex.Gamma (a - (σ + t * Complex.I)) = (∏ k ∈ Finset.range n, (a - (σ + t * Complex.I) + k)) * (Complex.Gamma (a + (σ + t * Complex.I)) / Complex.Gamma (a - (σ + t * Complex.I) + n)) by
      rw [div_eq_mul_inv, inverse_Gamma_shift _ n, div_eq_mul_inv]
      ring, norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (show ‖∏ k ∈ Finset.range n, (a - (σ + t * Complex.I) + k)‖ ≤ B ^ n * (1 + |t|) ^ n by
          apply (norm_Gamma_shift_factor _ n).trans
          rw [← mul_pow]
          gcongr) ((Gamma_shifted_pair_bound a σ t n (hapos σ hσ') (hdpos σ hσ')).trans
                (hreal σ hσ')) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem gammaMultiplier_strip_bound (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) A, ∀ t : ℝ,
      ‖gammaMultiplier (σ + t * Complex.I)‖ ≤
        C * (1 + |t|) ^ (4 * A + 4) := by
  obtain ⟨C₁, hC₁, h1⟩ := Gamma_pair_strip_bound (7 / 6) (by norm_num) A
  obtain ⟨C₂, hC₂, h2⟩ := Gamma_pair_strip_bound (5 / 6) (by norm_num) A
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro σ hσ t
  rw [show gammaMultiplier (σ + t * Complex.I) = Complex.Gamma ((7 / 6 : ℝ) + (σ + t * Complex.I)) / Complex.Gamma ((7 / 6 : ℝ) - (σ + t * Complex.I)) * (Complex.Gamma ((5 / 6 : ℝ) + (σ + t * Complex.I)) / Complex.Gamma ((5 / 6 : ℝ) - (σ + t * Complex.I))) by
      simp only [gammaMultiplier, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring, norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (h1 σ hσ t) (h2 σ hσ t) (norm_nonneg _) (by positivity)
    _ = _ := by
      ring

theorem section_iteratedDeriv_smooth (F : ℝ → ℝ → ℂ)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv j (F p.1) p.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hF
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      by
          have hFp : ContDiff ℝ ∞
              (Function.uncurry (fun p : ℝ × ℝ => (fun σ => iteratedDeriv j (F σ)) p.1)) :=
            ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
          simpa  using (hFp.fderiv contDiff_snd (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiff_const (c := 1))

theorem tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (j) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

section
variable (F : ℝ → ℝ → ℂ) (hF : ContDiff ℝ ∞ (Function.uncurry F)) (K : Set ℝ) (hK : IsCompact K) (hsupp : ∀ σ, Function.support (F σ) ⊆ K)
include hF K hK hsupp

theorem compact_family_deriv_integrable (σ) (j) :
    Integrable (iteratedDeriv j (F σ)) := ((show ContDiff ℝ ∞ (F σ) by fun_prop).continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport (by
      apply HasCompactSupport.of_support_subset_isCompact hK
      exact (subset_tsupport _).trans ((tsupport_iteratedDeriv_subset _ j).trans
        (closure_minimal (hsupp σ) hK.isClosed)))

section
variable (J : Set ℝ) (hJ : IsCompact J) (j : ℕ)
include hJ

theorem compact_family_fourier_power_bound :
    ∃ C, 0 < C ∧ ∀ σ ∈ J, ∀ w,
      |w| ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∫ u : ℝ, ‖iteratedDeriv j (F σ) u‖ ≤ C by
      obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image ((section_iteratedDeriv_smooth F hF j).continuous.norm).continuousOn
      let C : ℝ := (|M| + 1) * (volume.real K + 1)
      refine ⟨C, by positivity, ?_⟩
      intro σ hσ
      have hi := norm_setIntegral_le_of_norm_le_const («μ» := volume) (f := fun u => ‖iteratedDeriv j (F σ) u‖)
        hK.measure_lt_top (C := |M| + 1) (fun u hu => by simpa using (show ∀ u ∈ K, ‖iteratedDeriv j (F σ) u‖ ≤ |M| + 1 by
            intro u hu
            exact (hM (Set.mem_image_of_mem _ (show (σ, u) ∈ J ×ˢ K from ⟨hσ, hu⟩))).trans (by grind)) u hu)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro u hu
          simp [show iteratedDeriv j (F σ) u = 0 by
              by_contra hn
              exact hu (((subset_tsupport _).trans ((tsupport_iteratedDeriv_subset _ j).trans
                    (closure_minimal (hsupp σ) hK.isClosed))) hn)]), Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))] at hi
      grind
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro σ hσ w
  have hs : ContDiff ℝ ∞ (F σ) := by fun_prop
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) =
      ‖𝓕 (iteratedDeriv j (F σ)) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
          (fun k _ => compact_family_deriv_integrable F hF K hK hsupp σ k)
          (by simp : (j : ℕ∞) ≤ ⊤)]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j (F σ)) w‖ ≤ C := by
    apply (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j (F σ)) w).trans
    grind
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem compact_family_fourier_weighted_bound :
    ∃ C, 0 < C ∧ ∀ σ ∈ J, ∀ w,
      (1 + |w|) ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro σ hσ w
  by_cases hw : |w| ≤ 1
  · calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (show ‖𝓕 (F σ) w‖ ≤ C₀ by grind) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hw' : 1 ≤ |w| := by linarith
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (F σ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ = 2 ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hj σ hσ w) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end

end

section
variable (V : ℝ → ℂ)

def mellinLogFamily (σ u)  :=
  Real.exp (-σ * u) • V (Real.exp (-u))

theorem mellinLogFamily_smooth (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (Function.uncurry (mellinLogFamily V)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2) • V _)
  fun_prop

theorem mellinLogFamily_support (a b) (ha : 0 < a)
    (hsupp : Function.support V ⊆ Set.Icc a b) (σ) :
    Function.support (mellinLogFamily V σ) ⊆ Set.Icc (-Real.log b) (-Real.log a) := by
  intro u hu
  have hm := hsupp (show V (Real.exp (-u)) ≠ 0 by
      intro hv
      exact hu (by simp [mellinLogFamily, hv]))
  have hlow := Real.log_le_log ha hm.1
  have hhigh := Real.log_le_log (Real.exp_pos (-u)) hm.2
  simp only [Real.log_exp] at hlow hhigh
  grind

theorem mellin_eq_logFamily_fourier (σ t : ℝ) :
    mellin V ((σ : ℂ) + t * Complex.I) = 𝓕 (mellinLogFamily V σ) (t / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero,  sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, Complex.I_im, mul_one, zero_add]
  rfl

theorem compact_source_mellin_strip_decay (a b) (ha : 0 < a)
    (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
    (lo hi : ℝ) (j) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc lo hi, ∀ t : ℝ,
      (1 + |t|) ^ j * ‖mellin V ((σ : ℂ) + t * Complex.I)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := compact_family_fourier_weighted_bound
    (mellinLogFamily V) (mellinLogFamily_smooth V hV)
    _ isCompact_Icc
    (mellinLogFamily_support V a b ha hsupp) _ isCompact_Icc j
  refine ⟨(1 + 2 * Real.pi) ^ j * C, by positivity, ?_⟩
  intro σ hσ t
  rw [mellin_eq_logFamily_fourier]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 1 + |t| ≤ (1 + 2 * Real.pi) * (1 + |t / (2 * Real.pi)|) by
          rw [show |t| = 2 * Real.pi * |t / (2 * Real.pi)| by
              rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              field_simp]
          nlinarith [Real.pi_pos, abs_nonneg (t / (2 * Real.pi))]) j) (norm_nonneg _)
    _ = (1 + 2 * Real.pi) ^ j * ((1 + |t / (2 * Real.pi)|) ^ j *
        ‖𝓕 (mellinLogFamily V σ) (t / (2 * Real.pi))‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb σ hσ _) (by positivity)

def mellinData (s)  := mellin V (-s) * gammaMultiplier s

def mellinEulerData (j) (s)  := (-s) ^ j * mellinData V s

end

theorem weighted_two_to_cauchy {C B } (hB : 0 ≤ B) (t : ℝ)
    (h : (1 + |t|) ^ 2 * B ≤ C) : B ≤ C / (1 + t ^ 2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have hpow : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  nlinarith

variable (V : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hsupp : Function.support V ⊆ Set.Icc a b) (hV : ContDiff ℝ ∞ V)
include a b ha hsupp hV

theorem mellinEulerData_strip_bound
    (A j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) A, ∀ t : ℝ,
      ‖mellinEulerData V j (σ + t * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ t : ℝ, (1 + |t|) ^ (j + 2) * ‖mellinData V ((σ : ℂ) + t * Complex.I)‖ ≤ C by
      let g : ℕ := 4 * A + 4
      obtain ⟨Cγ, hCγ, hγ⟩ := gammaMultiplier_strip_bound A
      obtain ⟨CV, hCV, hVb⟩ := compact_source_mellin_strip_decay V a b ha hsupp hV
        (-(A : ℝ)) (1 / 4) _
      refine ⟨Cγ * CV, mul_pos hCγ hCV, ?_⟩
      intro σ hσ t
      have hσ' : -σ ∈ Set.Icc (-(A : ℝ)) (1 / 4) := by grind
      have hmb := hVb _ hσ' (-t)
      rw [show (-σ : ℝ) + (-t : ℝ) * Complex.I = -(σ + t * Complex.I) by
          push_cast
          ring, abs_neg] at hmb
      rw [mellinData, norm_mul]
      calc
        _ = (1 + |t|) ^ (j + 2) * ‖mellin V (-(σ + t * Complex.I))‖ *
            ‖gammaMultiplier (σ + t * Complex.I)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hγ σ hσ t) (by positivity)
        _ = Cγ * ((1 + |t|) ^ (g + (j + 2)) * ‖mellin V (-(σ + t * Complex.I))‖) := by
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmb hCγ.le
  refine ⟨((A : ℝ) + 2) ^ j * C, by positivity, ?_⟩
  intro σ hσ t
  apply weighted_two_to_cauchy (norm_nonneg _) t
  have hσabs : |σ| ≤ A + 1 := by
    grind
  have hz : ‖σ + t * Complex.I‖ ≤ (A + 2) * (1 + |t|) := by
    have hnorm := norm_add_le (σ : ℂ) ((t : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hnorm
    nlinarith [abs_nonneg t]
  rw [mellinEulerData, norm_mul, norm_pow, norm_neg]
  calc
    _ ≤ (1 + |t|) ^ 2 * ((((A : ℝ) + 2) * (1 + |t|)) ^ j *
        ‖mellinData V ((σ : ℂ) + t * Complex.I)‖) := by
      gcongr
    _ = ((A : ℝ) + 2) ^ j * ((1 + |t|) ^ (j + 2) *
        ‖mellinData V ((σ : ℂ) + t * Complex.I)‖) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb σ hσ t) (by positivity)

theorem mellinEulerData_differentiableAt
    (j) (s) (hs : -(5 / 6) < s.re) :
    DifferentiableAt ℂ (mellinEulerData V j) s :=
  (differentiableAt_id.neg.pow j).mul
    (kernelMellinIntegrand_differentiableAt V a b ha hsupp hV s hs)

theorem mellinEulerData_vertical_integrable
    (A j : ℕ) (σ) (hσ : σ ∈ Set.Icc (-(1 / 4 : ℝ)) A) :
    Integrable (fun t : ℝ => mellinEulerData V j (σ + t * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := mellinEulerData_strip_bound V a b ha hsupp hV A j
  apply (integrable_inv_one_add_sq.const_mul C).mono' (show Continuous (fun t : ℝ => mellinEulerData V j ((σ : ℂ) + t * Complex.I)) by
      apply continuous_iff_continuousAt.mpr
      intro t
      apply (mellinEulerData_differentiableAt V a b ha hsupp hV j _ ?_).continuousAt.comp
      · fun_prop
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
        grind).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by grind)
