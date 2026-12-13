module

public import OAI.NumberTheory.DirichletL.Mellin.InverseContour

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology FourierTransform
open Finset
open scoped Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicReflectionKernel

section
variable (F : ℝ → ℝ → ℂ) (hF : ContDiff ℝ ∞ <| Function.uncurry F) (K : Set ℝ) (hK : IsCompact K)
  (hsupp : ∀ σ, Function.support (F σ) ⊆ K) (J : Set ℝ) (hJ : IsCompact J) (j : ℕ)
include hF hK hsupp hJ

theorem compact_family_mul_fourier_power_source_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ W : 𝒮ℂ, ∀ σ ∈ J, ∀ w : ℝ,
      |w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ ≤
        C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C, hC, hb⟩ := compact_family_mul_deriv_L1_source_bound F hF K hK hsupp J hJ j
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro W σ hσ w
  have hFW :=
    hF.mul <| W.smooth ⊤ |>.comp contDiff_snd
  have hsupport : ∀ σ, Function.support (fun u => F σ u * W u) ⊆ K := fun σ u hu => hsupp σ (mul_ne_zero_iff.mp hu).1
  have hs : ContDiff ℝ ∞ fun u => F σ u * W u :=
    hFW.comp <| contDiff_const.prodMk contDiff_id
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (fun u => F σ u * W u) w‖) =
      ‖𝓕 (iteratedDeriv j fun u => F σ u * W u) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
      (fun k _ => compact_family_deriv_integrable (fun σ u => F σ u * W u) hFW K hK hsupport σ k)
      (by simp : (j : ℕ∞) ≤ ⊤)]
    simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j fun u => F σ u * W u) w‖ ≤
      C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
    apply VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j fun u => F σ u * W u) w |>.trans
    exact hb W σ hσ
  rw [div_mul_eq_mul_div]
  apply le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ j) |>.mpr
  linarith

theorem compact_family_mul_fourier_weighted_source_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ W : 𝒮ℂ, ∀ σ ∈ J, ∀ w : ℝ,
      (1 + |w|) ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ ≤
        C * (Finset.Iic (0, j)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_mul_fourier_power_source_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_mul_fourier_power_source_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro W σ hσ w
  let S := Finset.Iic (0, j) |>.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hsubset : Finset.Iic (0, 0) ⊆ Finset.Iic (0, j) := fun p hp => Finset.mem_Iic.mpr <| Finset.mem_Iic.mp hp |>.trans <| by simp
  have hbase : ‖𝓕 (fun u => F σ u * W u) w‖ ≤ C₀ * S := by
    have hh : ‖𝓕 (fun u => F σ u * W u) w‖ ≤ C₀ * (Finset.Iic (0, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
      simpa using h0 W σ hσ w
    exact hh.trans <| mul_le_mul_of_nonneg_left (Seminorm.le_def.mp (Finset.sup_mono hsubset) W) hC₀.le
  have hpower := hj W σ hσ w
  by_cases hw : |w| ≤ 1
  · calc
      _ ≤ 2 ^ j * (C₀ * S) :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) <| norm_nonneg _) <| mul_le_mul_of_nonneg_left hbase <| by positivity
      _ ≤ 2 ^ j * ((C₀ + Cj) * S) := by gcongr; linarith
      _ = _ := by ring
  · have hw' := le_of_lt <| lt_of_not_ge hw
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (fun u => F σ u * W u) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) <| norm_nonneg _
      _ ≤ 2 ^ j * (Cj * S) :=
        le_of_eq_of_le (by rw [mul_pow, mul_assoc]) <| mul_le_mul_of_nonneg_left hpower <| by positivity
      _ ≤ 2 ^ j * ((C₀ + Cj) * S) := by gcongr; linarith
      _ = _ := by ring

end

def negativeLogPullbackCLM (a b : ℝ) : 𝒮ℂ →L[ℝ] 𝒮ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv |>.comp <| logPullbackCLM a b

theorem negativeLogPullbackCLM_eq_actual (a b : ℝ) (ha : 0 < a) (W : 𝒮ℂ)
    (hsupp : Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b) (u : ℝ) :
    negativeLogPullbackCLM a b W u = W (Real.exp <| -u) := by
  exact logPullbackCLM_eq_actual a b ha W hsupp <| -u

def logWeight (a b σ u : ℝ) : ℂ := (Real.exp (-σ * u) * logCutoff a b (-u) : ℝ)

theorem logWeight_smooth (a b : ℝ) : ContDiff ℝ ∞ <| Function.uncurry <| logWeight a b := by
  change ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Real.exp (-p.1 * p.2) * logCutoff a b (-p.2) : ℝ) : ℂ)
  exact Complex.ofRealCLM.contDiff.comp
    <| Real.contDiff_exp.comp (contDiff_fst.neg.mul contDiff_snd) |>.mul
      <| logCutoff a b |>.contDiff.comp contDiff_snd.neg

theorem logWeight_support (a b σ : ℝ) :
    Function.support (logWeight a b σ) ⊆ Metric.closedBall 0 (logRadius a b + 1) := by
  intro u hu
  have hc : logCutoff a b (-u) ≠ 0 := fun hc => hu <| by simp [logWeight, hc]
  have hm : -u ∈ Function.support (logCutoff a b) := hc
  rw [logCutoff a b |>.support_eq] at hm
  change dist (-u) 0 < logRadius a b + 1 at hm
  change dist u 0 ≤ logRadius a b + 1
  simpa only [dist_zero_right, norm_neg] using hm.le

variable (a b : ℝ) (ha : 0 < a)
include ha

theorem logWeight_mul_pullback (W : 𝒮ℂ)
    (hsupp : Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b) (σ u : ℝ) :
    logWeight a b σ u * negativeLogPullbackCLM a b W u = mellinLogFamily W σ u := by
  rw [negativeLogPullbackCLM_eq_actual a b ha W hsupp]
  by_cases hW : W (Real.exp <| -u) = 0
  · simp [logWeight, mellinLogFamily, hW]
  · simp [logWeight, mellinLogFamily, logCutoff_eq_one_of_source a b ha (-u) <| hsupp hW]

theorem mellin_strip_source_bound (lo hi : ℝ) (j : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc lo hi, ∀ t : ℝ,
        (1 + |t|) ^ j * ‖mellin W <| (σ : ℂ) + t * Complex.I‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨C, hC, hb⟩ := compact_family_mul_fourier_weighted_source_bound
    (logWeight a b) (logWeight_smooth a b) (Metric.closedBall 0 <| logRadius a b + 1)
    (isCompact_closedBall _ _) (logWeight_support a b) (Set.Icc lo hi) isCompact_Icc j
  obtain ⟨s, D, hD, hDbd⟩ := EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control
    (negativeLogPullbackCLM a b) <| Finset.Iic (0, j)
  refine ⟨s, (1 + 2 * Real.pi) ^ j * C * D, by positivity, ?_⟩
  intro W hsupp σ hσ t
  have hfour := hb (negativeLogPullbackCLM a b W) σ hσ <| t / (2 * Real.pi)
  rw [funext <| logWeight_mul_pullback a b ha W hsupp σ] at hfour
  have hbase : 1 + |t| ≤ (1 + 2 * Real.pi) * (1 + |t / (2 * Real.pi)|) := by
    rw [show |t| = 2 * Real.pi * |t / (2 * Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      field_simp]
    nlinarith [Real.pi_pos, abs_nonneg (t / (2 * Real.pi))]
  rw [mellin_eq_logFamily_fourier]
  exact le_trans
    (le_of_le_of_eq
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase j) <| norm_nonneg _)
      <| by rw [mul_pow, mul_assoc])
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hfour.trans <| mul_le_mul_of_nonneg_left (hDbd W) hC.le) <| by positivity) <| by ring

variable (A j : ℕ)

theorem mellinData_strip_source_bound :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ t : ℝ,
        (1 + |t|) ^ j * ‖mellinData W <| (σ : ℂ) + t * Complex.I‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  let g := 4 * A + 4
  obtain ⟨Cγ, hCγ, hγ⟩ := gammaMultiplier_strip_bound A
  obtain ⟨s, CV, hCV, hVb⟩ := mellin_strip_source_bound a b ha (-(A : ℝ)) (1 / 4) <| g + j
  refine ⟨s, Cγ * CV, mul_pos hCγ hCV, ?_⟩
  intro W hsupp σ hσ t
  have hmb := hVb W hsupp (-σ) (by constructor <;> linarith [hσ.1, hσ.2]) <| -t
  rw [show (-σ : ℝ) + (-t : ℝ) * Complex.I = -((σ : ℂ) + t * Complex.I) by
    push_cast
    ring, abs_neg] at hmb
  have hgb := hγ σ hσ t
  rw [mellinData, norm_mul]
  calc
    _ = (1 + |t|) ^ j * ‖mellin W <| -((σ : ℂ) + t * Complex.I)‖ *
        ‖gammaMultiplier <| (σ : ℂ) + t * Complex.I‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgb <| by positivity
    _ ≤ Cγ * (CV * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) :=
      le_of_eq_of_le (by
      rw [pow_add]
      ring) <| mul_le_mul_of_nonneg_left hmb hCγ.le
    _ = _ := by ring

theorem mellinEulerData_strip_source_bound :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ t : ℝ,
        ‖mellinEulerData W j <| (σ : ℂ) + t * Complex.I‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (1 + t ^ 2) := by
  obtain ⟨s, C, hC, hb⟩ := mellinData_strip_source_bound a b ha A <| j + 2
  refine ⟨s, ((A : ℝ) + 2) ^ j * C, by positivity, ?_⟩
  intro W hsupp σ hσ t
  apply weighted_two_to_cauchy (norm_nonneg _) t
  have hσabs : |σ| ≤ (A : ℝ) + 1 := by
    apply abs_le.mpr
    constructor <;> linarith [hσ.1, hσ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hz : ‖(σ : ℂ) + t * Complex.I‖ ≤ ((A : ℝ) + 2) * (1 + |t|) := by
    have hnorm := norm_add_le (σ : ℂ) <| (t : ℂ) * Complex.I
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hnorm
    nlinarith [abs_nonneg t, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  rw [mellinEulerData, norm_mul, norm_pow, norm_neg]
  calc
    _ ≤ (1 + |t|) ^ 2 * ((((A : ℝ) + 2) * (1 + |t|)) ^ j *
        ‖mellinData W <| (σ : ℂ) + t * Complex.I‖) := by gcongr
    _ ≤ ((A : ℝ) + 2) ^ j * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) :=
      le_of_eq_of_le (by rw [mul_pow, pow_add]; ring) <| mul_le_mul_of_nonneg_left (hb W hsupp σ hσ t) <| by positivity
    _ = _ := by ring

theorem mellinInv_euler_line_source_bound :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ), ∀ y : ℝ, 0 < y →
        ‖mellinInv σ (mellinEulerData W j) y‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * y ^ (-σ) := by
  obtain ⟨s, C, hC, hb⟩ := mellinEulerData_strip_source_bound a b ha A j
  refine ⟨s, C / 2, by positivity, ?_⟩
  intro W hsupp σ hσ y hy
  let Q := s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hint : ‖∫ t : ℝ, (y : ℂ) ^ (-((σ : ℂ) + t * Complex.I)) *
        mellinEulerData W j ((σ : ℂ) + t * Complex.I)‖ ≤
      y ^ (-σ) * (C * Q) * Real.pi := by
    calc
      _ ≤ ∫ t : ℝ, y ^ (-σ) * (C * Q) * (1 + t ^ 2)⁻¹ := by
        apply norm_integral_le_of_norm_le <| integrable_inv_one_add_sq.const_mul _
        filter_upwards [] with t
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
        simpa only [div_eq_mul_inv, mul_assoc] using
          mul_le_mul_of_nonneg_left (hb W hsupp σ hσ t) <| Real.rpow_nonneg hy.le <| -σ
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  simp only [smul_eq_mul]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hint <| by positivity) <| by dsimp [Q]; field_simp

theorem paperKernel_euler_source_power_decay :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b →
      ∀ x : ℝ, 0 < x →
        ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * x ^ᵣ (1 / 4) ∧
        ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * x ^ (-(A : ℝ)) := by
  obtain ⟨s, C, hC, hb⟩ := mellinInv_euler_line_source_bound a b ha A j
  let B := max (paperScale ^ᵣ (1 / 4)) <| paperScale ^ (-(A : ℝ))
  refine ⟨s, C * B, mul_pos hC <| lt_of_lt_of_le (Real.rpow_pos_of_pos paperScale_pos _) <| le_max_left _ _, ?_⟩
  intro W hsupp x hx
  let Q := s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hline (σ : ℝ) (hσ : σ ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ)) :
      ‖LocalLogFourier.eulerDeriv (paperKernel W) j x‖ ≤
        C * Q * (paperScale * x) ^ (-σ) := by
    rw [← paperEulerKernel_eq_euler W (logPullbackCLM a b W)
      (logPullbackCLM_eq_actual a b ha W hsupp) j x hx]
    unfold paperEulerKernel
    rw [mellinInv_euler_shift W a b ha hsupp (W.smooth ⊤) A j σ hσ _ <| mul_pos paperScale_pos hx]
    exact hb W hsupp σ hσ (paperScale * x) <| mul_pos paperScale_pos hx
  have hleft : -(1 / 4 : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ) := by
    constructor
    · rfl
    · linarith [show (0 : ℝ) ≤ A from Nat.cast_nonneg A]
  have hright : (A : ℝ) ∈ Set.Icc (-(1 / 4 : ℝ)) (A : ℝ) := by
    constructor
    · linarith [show (0 : ℝ) ≤ A from Nat.cast_nonneg A]
    · rfl
  constructor
  · have hh := hline _ hleft
    rw [neg_neg, Real.mul_rpow paperScale_pos.le hx.le] at hh
    calc
      _ ≤ C * paperScale ^ᵣ (1 / 4) * Q * x ^ᵣ (1 / 4) :=
        le_of_le_of_eq hh <| by ring
      _ ≤ _ := by
        gcongr
        exact le_max_left _ _
  · have hh := hline _ hright
    rw [Real.mul_rpow paperScale_pos.le hx.le] at hh
    calc
      _ ≤ C * paperScale ^ (-(A : ℝ)) * Q * x ^ (-(A : ℝ)) :=
        le_of_le_of_eq hh <| by ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

end CubicReflectionKernel

namespace FirstPassCubeLabels
open MixedCrossSeparation (crossSymbol quadraticCrossPhase columnPrimeCoprime)
open FiniteGaussPhase (canonicalProductGauss canonicalProductGauss_cross_factors)
open MixedGaussConversion (localGauss)

variable {ι : Type*}

section
variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯) (S : Finset ι) (e : ι → ℕ)

def gaussBlock : ℂ :=
  ∏ i ∈ S, (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) *
    localGauss (p i) (hp i) (hg i) (e i)

theorem canonicalProductGauss_eq_gaussBlock (he : ∀ i ∈ S, e i ≠ 0) :
    canonicalProductGauss (fun i : S => p i.val) (fun i => hp i.val)
      (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => e i.val) =
      gaussBlock p hp hg S e := by
  let : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  rw [canonicalProductGauss_cross_factors, ← Finset.prod_mul_distrib]
  have hin (i : S) :
      (∏ k ∈ (Finset.univ : Finset S).erase i,
        (canonicalSextic ⟮p i.val⟯ (hg i.val) ^ e i.val)
          (Ideal.Quotient.mk ⟮p i.val⟯ <| p k.val)) =
      ∏ k ∈ S.erase i.val, crossSymbol p hg i.val k ^ e i.val := by
    apply Finset.prod_bij fun k _ => k.val
    · simp
    · simp
    · intro k hk
      refine ⟨⟨k, Finset.mem_erase.mp hk |>.2⟩, ?_, rfl⟩
      grind
    · intro k hk
      exact MulChar.pow_apply' _ (he i.val i.property) _
  exact Eq.trans (by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hin i]
      rfl)
    <| Finset.prod_coe_sort S fun i =>
      (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) * localGauss (p i) (hp i) (hg i) (e i)

end

def blockCross (p : ι → O) [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯) (S T : Finset ι) (e : ι → ℕ) : ℂ :=
  ∏ i ∈ S, ∏ k ∈ T,
    crossSymbol p hg i k ^ e i * crossSymbol p hg k i ^ e k

section
variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

theorem gaussBlock_union (S T : Finset ι) (hd : Disjoint S T)
    (e : ι → ℕ) :
    gaussBlock p hp hg (S ∪ T) e =
      gaussBlock p hp hg S e * gaussBlock p hp hg T e * blockCross p hg S T e := by
  have hS (i : ι) (hi : i ∈ S) :
      (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) =
      (∏ k ∈ S.erase i, crossSymbol p hg i k ^ e i) *
        ∏ k ∈ T, crossSymbol p hg i k ^ e i := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem fun h => Finset.disjoint_left.mp hd hi h,
      Finset.prod_union <| hd.mono_left <| Finset.erase_subset _ _]
  have hT (i : ι) (hi : i ∈ T) :
      (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) =
      (∏ k ∈ T.erase i, crossSymbol p hg i k ^ e i) *
        ∏ k ∈ S, crossSymbol p hg i k ^ e i := by
    rw [Finset.union_comm S T, Finset.erase_union_distrib, Finset.erase_eq_of_notMem fun h => Finset.disjoint_left.mp hd h hi,
      Finset.prod_union <| hd.symm.mono_left <| Finset.erase_subset _ _]
  have hpS : (∏ i ∈ S, (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) *
      localGauss (p i) (hp i) (hg i) (e i)) =
      gaussBlock p hp hg S e * (∏ i ∈ S, ∏ k ∈ T, crossSymbol p hg i k ^ e i) := by
    rw [gaussBlock, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hS i hi]
    ring
  have hpT : (∏ i ∈ T, (∏ k ∈ (S ∪ T).erase i, crossSymbol p hg i k ^ e i) *
      localGauss (p i) (hp i) (hg i) (e i)) =
      gaussBlock p hp hg T e * (∏ i ∈ T, ∏ k ∈ S, crossSymbol p hg i k ^ e i) := by
    rw [gaussBlock, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hT i hi]
    ring
  rw [gaussBlock, Finset.prod_union hd, hpS, hpT,
    Finset.prod_comm (s := T) (t := S)]
  simp only [blockCross, Finset.prod_mul_distrib]
  ring

theorem gaussBlock_congr (S : Finset ι) (e f : ι → ℕ)
    (he : ∀ i ∈ S, e i = f i) : gaussBlock p hp hg S e = gaussBlock p hp hg S f := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [he i hi]

end

def cubeActiveSupport (B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) : Finset ι :=
  B.filter fun k => conductorExponent (parity <| v k) (ε₁ k) (ε₂ k) ≠ 0

theorem columnCoefficient_eq_gaussBlock [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀ i, lambda ∉ ⟮p i⟯) (S : Finset ι) :
    MixedCrossSeparation.columnCoefficient p hp hcop hg S =
      star (FiniteGaussPhase.angularFactor <| ∏ i ∈ S, p i) *
        gaussBlock p hp hg S (fun _ => 2) := by
  unfold MixedCrossSeparation.columnCoefficient FiniteGaussPhase.canonicalProductCoefficient
  rw [Finset.prod_coe_sort,
    canonicalProductGauss_eq_gaussBlock p hp hcop hg S (fun _ => 2) fun _ _ => by decide]

theorem blockCross_two_eq_row_four
    (p : ι → O) [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S T : Finset ι) :
    blockCross p hg S T (fun _ => 2) =
      finiteSquarefreeRow (spans p) hg S (∏ k ∈ T, p k) ^ 4 := by
  simp only [blockCross, finiteSquarefreeRow, map_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro k hk
  have hr : crossSymbol p hg i k ^ 2 = crossSymbol p hg k i ^ 2 :=
    canonicalSextic_sq_reciprocity_primary ⟮p i⟯ ⟮p k⟯
      (hg i) (hg k) (p i) (p k) rfl rfl (hpr i) <| hpr k
  change crossSymbol p hg i k ^ 2 * crossSymbol p hg k i ^ 2 = crossSymbol p hg i k ^ 4
  rw [← hr]
  ring

variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
include hcop

theorem columnCoefficient_union_row_four
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S T : Finset ι) (hd : Disjoint S T) :
    MixedCrossSeparation.columnCoefficient p hp hcop hg (S ∪ T) =
      MixedCrossSeparation.columnCoefficient p hp hcop hg S *
        MixedCrossSeparation.columnCoefficient p hp hcop hg T *
        finiteSquarefreeRow (spans p) hg S (∏ k ∈ T, p k) ^ 4 := by
  rw [columnCoefficient_eq_gaussBlock, columnCoefficient_eq_gaussBlock,
    columnCoefficient_eq_gaussBlock, show FiniteGaussPhase.angularFactor (∏ i ∈ S ∪ T, p i) =
      FiniteGaussPhase.angularFactor (∏ i ∈ S, p i) *
        FiniteGaussPhase.angularFactor (∏ i ∈ T, p i) by
      rw [Finset.prod_union hd]
      simp only [FiniteGaussPhase.angularFactor, map_mul, norm_mul, Complex.ofReal_mul,
        div_eq_mul_inv, mul_inv_rev]
      ring, star_mul, gaussBlock_union p hp hg S T hd,
    blockCross_two_eq_row_four p hg hpr S T]
  ring

theorem gaussBlock_norm_one (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (S : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ S, e i ≠ 0) (he6 : ∀ i ∈ S, e i < 6) :
    ‖gaussBlock p hp hg S e‖ = 1 := by
  rw [← canonicalProductGauss_eq_gaussBlock p hp hcop hg S e he]
  exact FiniteGaussPhase.norm_canonicalProductGauss
    (fun i : S => p i.val) (fun i => hp i.val) (columnPrimeCoprime p hcop S)
    (fun i => hg i.val) (fun i => hc i.val) (fun i => e i.val)
    (fun i => he i.val i.property) fun i => he6 i.val i.property

end FirstPassCubeLabels

end OAI
