module

public import PottsDiscontinuity.Analysis.Identity44
public import PottsDiscontinuity.Bethe.Prop21Tau
public import PottsDiscontinuity.Bethe.RatioProfile
public import Mathlib.Analysis.Complex.AbelLimit

/-! # The exponent of the eigenvalue ratio

For `μ > 0` the kernel `sin α / (cosh μ - cos α)` has an absolutely convergent sine series, so its integral against `τ`
is a power series in `exp (-μ)`. The singular kernel `μ = 0` follows by Abel's theorem and dominated convergence. -/

@[expose] public section

open Complex Filter MeasureTheory Real Topology Set

namespace PottsDiscontinuity

/-- The ordered partial sums of the series in (1.2). -/
noncomputable def altTanhPartial (lam : ℝ) (N : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / m * Real.tanh (m * lam)

namespace Bethe

noncomputable def ker (μ α : ℝ) : ℝ := α.sin / (μ.cosh - α.cos)

theorem hasSum_ker {μ : ℝ} (hμ : 0 < μ) (α : ℝ) : HasSum (fun n : ℕ => 2 * Real.exp (-μ) ^ (n + 1) * Real.sin ((n + 1 : ℕ) * α)) (ker μ α) := by
  let r := Real.exp (-μ)
  have hr : 0 < r := Real.exp_pos _
  let z : ℂ := r * Complex.exp (α * I)
  have hz : ‖z‖ < 1 := by simpa [z, r, Complex.norm_exp] using hμ
  have hre : z.re = r * α.cos := by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : z.im = r * α.sin := by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h := (Complex.hasSum_im ((hasSum_geometric_of_norm_lt_one hz).mul_left (2 * z)))
  have e₁ (n : ℕ) : (2 * z * z ^ n).im = 2 * r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * α) := by
    rw [show 2 * z * z ^ n = ((2 * r ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n + 1 : ℕ) * α : ℝ) : ℂ) * I) by
      push_cast
      rw [show ((n : ℂ) + 1) * α * I = ((n + 1 : ℕ) : ℂ) * (α * I) by push_cast; ring, Complex.exp_nat_mul]
      ring, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have e₂ : (2 * z * (1 - z)⁻¹).im = ker μ α := by
    have h₁ : 2 * r * μ.cosh = 1 + r ^ 2 := by
      have : Real.exp μ * r = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.cosh_eq]
      linear_combination this
    have h₂ : Complex.normSq (1 - z) = 2 * r * (μ.cosh - α.cos) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α - h₁
    have h₃ : 0 < μ.cosh - α.cos := by linarith [Real.one_lt_cosh.2 hμ.ne', Real.cos_le_one α]
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, h₂]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him, ker]
    field_simp
    ring
  simpa only [e₁, e₂] using h

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- The Fourier coefficients of `2πτ`. -/
theorem sinCoeff_TcontFn (n : ℕ) : sinCoeff (TcontFn lam) (n + 1) = 2 * π * ((-1) ^ (n + 1) / (n + 1) * Real.tanh ((n + 1 : ℕ) * lam)) := by
  have hU := sinCoeff_trigSeries_succ (summable_zero (α := ℝ) (β := ℕ)) (summable_tauCoeff hlam) 0 n
  have h₁ : Continuous fun β : ℝ => -β * Real.sin ((n + 1 : ℕ) * β) := by fun_prop
  have h₂ : Continuous fun β : ℝ => tauU lam β * Real.sin ((n + 1 : ℕ) * β) := (continuous_tauU hlam).mul (by fun_prop)
  unfold sinCoeff TcontFn at *
  simp only [add_mul]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  refine (congrArg₂ (· + ·) (sinCoeff_neg_id n) hU).trans ?_
  rw [tauCoeff, mul_comm lam]
  ring

theorem abs_TcontFn_le : ∃ L, ∀ α, |TcontFn lam α| ≤ L * |α| := by
  have hs := ((summable_geometric_of_lt_one (Real.exp_pos (-lam)).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hlam))).mul_left (2 * Real.exp (-lam))).hasSum
  refine ⟨1 + ∑' n : ℕ, 2 * Real.exp (-lam) * Real.exp (-lam) ^ n, fun α => ?_⟩
  rw [add_mul, one_mul, ← abs_neg α]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_neg, tauU, trigSeries, zero_add]
  refine (Real.norm_eq_abs _).symm.trans_le (tsum_of_norm_bounded (hs.mul_right |α|) fun n => ?_)
  have h := one_sub_tanh_eq_mul_secCoeff lam n
  have h₁ := secCoeff_le_one lam n
  have h₂ := (secCoeff_pos lam n).le
  have h₃ : |Real.sin ((n + 1 : ℕ) * α)| ≤ (n + 1) * |α| := Real.abs_sin_le_abs.trans_eq (by rw [abs_mul]; push_cast; rw [abs_of_pos (by positivity)])
  have h₄ : (n + 1) * |tauCoeff lam n| = 2 * (Real.exp (-lam) ^ (n + 1) * secCoeff lam n) := by
    rw [tauCoeff, h, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (mul_nonneg (by positivity) h₂), abs_of_pos (by positivity : (0 : ℝ) < n + 1), abs_two]
    field_simp
  rw [zero_mul, zero_add, Real.norm_eq_abs, abs_mul]
  calc _ ≤ |tauCoeff lam n| * ((n + 1) * |α|) := mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
    _ = 2 * (Real.exp (-lam) ^ (n + 1) * secCoeff lam n) * |α| := by rw [← h₄]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left h₁ (pow_pos (Real.exp_pos (-lam)) (n + 1)).le
      rw [pow_succ'] at this ⊢
      linarith

/-- The integral of the kernel against `2πτ` is a power series. -/
theorem hasSum_integral_ker {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun n : ℕ => 4 * π * ((-1) ^ (n + 1) / (n + 1) * Real.tanh ((n + 1 : ℕ) * lam)) * Real.exp (-μ) ^ (n + 1)) (∫ α in (-π)..π, ker μ α * TcontFn lam α) := by
  have hT := continuous_TcontFn hlam
  have hs := ((summable_geometric_of_lt_one (Real.exp_pos (-μ)).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hμ))).mul_left (2 * Real.exp (-μ)))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -π) (b := π) (f := fun α => ker μ α * TcontFn lam α)
    (F := fun n α => 2 * Real.exp (-μ) ^ (n + 1) * Real.sin ((n + 1 : ℕ) * α) * TcontFn lam α) (fun n α => 2 * Real.exp (-μ) * Real.exp (-μ) ^ n * |TcontFn lam α|)
    (fun n => Continuous.aestronglyMeasurable (by fun_prop)) (fun n => .of_forall fun α _ => ?_) (.of_forall fun α _ => hs.mul_right _) ?_
    (.of_forall fun α _ => (hasSum_ker hμ α).mul_right _)
  · refine h.congr_fun fun n => ?_
    rw [show (4 : ℝ) * π * ((-1) ^ (n + 1) / (n + 1) * Real.tanh ((n + 1 : ℕ) * lam)) * Real.exp (-μ) ^ (n + 1) =
      2 * Real.exp (-μ) ^ (n + 1) * sinCoeff (TcontFn lam) (n + 1) by rw [sinCoeff_TcontFn hlam]; ring, sinCoeff, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun α _ => by ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (-μ) ^ (n + 1)), pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (abs_nonneg _)
  · simp only [tsum_mul_right]
    exact (continuous_const.mul hT.abs).intervalIntegrable _ _

theorem exists_ker_bound : ∃ C, ∀ μ, ∀ α ∈ Icc (-π) π, |ker μ α * TcontFn lam α| ≤ C := by
  obtain ⟨L, hL⟩ := abs_TcontFn_le hlam
  refine ⟨L * (π ^ 2 / 2), fun μ α hα => ?_⟩
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 1)
  by_cases h0 : α = 0
  · simp [ker, h0]; positivity
  have h₁ := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 hα)
  have h₂ : 0 < 2 / π ^ 2 * α ^ 2 := by positivity
  have h₃ : 2 / π ^ 2 * α ^ 2 ≤ μ.cosh - α.cos := by linarith [Real.one_le_cosh μ]
  rw [ker, abs_mul, abs_div, abs_of_pos (h₂.trans_le h₃)]
  calc _ ≤ |α| / (2 / π ^ 2 * α ^ 2) * (L * |α|) := mul_le_mul (div_le_div₀ (abs_nonneg _) Real.abs_sin_le_abs h₂ h₃) (hL α) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [← sq_abs α]
      have := abs_pos.2 h0
      field_simp

theorem measurable_ker_mul (μ : ℝ) : Measurable fun α => ker μ α * TcontFn lam α :=
  (Real.measurable_sin.div (measurable_const.sub Real.measurable_cos)).mul (continuous_TcontFn hlam).measurable

theorem intervalIntegrable_ker (μ : ℝ) : IntervalIntegrable (fun α => ker μ α * TcontFn lam α) volume (-π) π := by
  obtain ⟨C, hC⟩ := exists_ker_bound hlam
  refine (intervalIntegrable_const (c := C)).mono_fun' (measurable_ker_mul hlam μ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα
  exact hC μ α (Ioc_subset_Icc_self (by simpa [uIoc_of_le (neg_le_self Real.pi_nonneg)] using hα))

theorem tendsto_integral_ker : Tendsto (fun μ => ∫ α in (-π)..π, ker μ α * TcontFn lam α) (𝓝[>] 0) (𝓝 (∫ α in (-π)..π, ker 0 α * TcontFn lam α)) := by
  obtain ⟨C, hC⟩ := exists_ker_bound hlam
  have hI {α : ℝ} (h : α ∈ uIoc (-π) π) : α ∈ Icc (-π) π := Ioc_subset_Icc_self (by simpa [uIoc_of_le (neg_le_self Real.pi_nonneg)] using h)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) (.of_forall fun μ => (measurable_ker_mul hlam μ).aestronglyMeasurable)
    (.of_forall fun μ => .of_forall fun α hα => hC μ α (hI hα)) intervalIntegrable_const ?_
  filter_upwards [Measure.ae_ne volume 0] with α h0 hα
  have h₁ := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 (hI hα))
  have h₂ : 0 < 2 / π ^ 2 * α ^ 2 := by positivity
  refine Tendsto.mul_const _ (Tendsto.div tendsto_const_nhds ((Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds |>.sub_const _) ?_)
  rw [Real.cosh_zero]
  linarith

omit hlam in
/-- Abel's theorem in the variable `exp (-μ)`. -/
theorem tendsto_abel {c : ℕ → ℝ} {l : ℝ} (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n) atTop (𝓝 l)) :
    Tendsto (fun μ => ∑' n, c n * Real.exp (-μ) ^ (n + 1)) (𝓝[>] 0) (𝓝 l) := by
  have hx : Tendsto (fun μ : ℝ => Real.exp (-μ)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun μ hμ => Real.exp_lt_one_iff.2 (neg_neg_of_pos hμ)⟩
    exact ((Real.continuous_exp.comp continuous_neg).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have := ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt h).comp hx).mul (hx.mono_right nhdsWithin_le_nhds)
  rw [mul_one] at this
  refine this.congr fun μ => ?_
  rw [Function.comp_apply, ← tsum_mul_right]
  exact tsum_congr fun n => by ring

theorem ratio_value : ∃ S : ℝ, Tendsto (altTanhPartial lam) atTop (𝓝 S) ∧
    Real.log lam.cosh - ((∫ α in (-π)..π, ker (2 * lam) α * TcontFn lam α) - ∫ α in (-π)..π, ker 0 α * TcontFn lam α) / (4 * π) = lam + 2 * S := by
  obtain ⟨S, -, hS, -⟩ := identity44 lam hlam
  refine ⟨S, hS, ?_⟩
  let a (n : ℕ) : ℝ := (-1) ^ (n + 1) / (n + 1)
  let c (n : ℕ) : ℝ := a n * Real.tanh ((n + 1 : ℕ) * lam)
  have hc : Tendsto (fun N => ∑ n ∈ Finset.range N, c n) atTop (𝓝 S) := hS.congr fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]; simp [c, a]
  have hu := (summable_tauCoeff hlam).hasSum
  set U := ∑' n, tauCoeff lam n
  have hac n : a n = c n - tauCoeff lam n / 2 := by
    simp only [a, c, tauCoeff, mul_comm lam]
    ring
  have hlog {x : ℝ} (hx : x ∈ Ioo 0 1) : HasSum (fun n => a n * x ^ (n + 1)) (-Real.log (1 + x)) := by
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2)
    rw [sub_neg_eq_add] at this
    exact this.congr_fun fun n => by simp only [a]; rw [neg_pow]; ring
  have hexp {μ : ℝ} (hμ : 0 < μ) : Real.exp (-μ) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_of_pos hμ)⟩
  -- the alternating harmonic series
  have h₁ : S - U / 2 = -Real.log 2 := by
    have ha : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 (S - U / 2)) := by
      simp only [hac, Finset.sum_sub_distrib, ← Finset.sum_div]
      exact hc.sub (hu.tendsto_sum_nat.div_const 2)
    refine tendsto_nhds_unique (tendsto_abel ha) ?_
    have : Tendsto (fun μ : ℝ => -Real.log (1 + Real.exp (-μ))) (𝓝[>] 0) (𝓝 (-Real.log 2)) := by
      refine ((ContinuousAt.neg (ContinuousAt.log (by fun_prop) (by positivity))).tendsto.mono_left nhdsWithin_le_nhds).trans_eq ?_
      norm_num
    exact this.congr' (eventually_mem_nhdsWithin.mono fun μ hμ => (hlog (hexp hμ)).tsum_eq.symm)
  -- the singular kernel
  have h₂ : ∫ α in (-π)..π, ker 0 α * TcontFn lam α = 4 * π * S := by
    refine tendsto_nhds_unique (tendsto_integral_ker hlam) (((tendsto_abel hc).const_mul (4 * π)).congr' (eventually_mem_nhdsWithin.mono fun μ hμ => ?_))
    refine .trans ?_ (hasSum_integral_ker hlam hμ).tsum_eq
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by simp only [c, a]; ring
  -- the regular kernel
  have h2 : 0 < 2 * lam := by linarith
  have h₃ : ∫ α in (-π)..π, ker (2 * lam) α * TcontFn lam α = 4 * π * (Real.log (1 + Real.exp (-(2 * lam))) - U / 2) := by
    refine (hasSum_integral_ker hlam h2).unique ?_
    have h := ((hlog (hexp h2)).neg.sub (hu.div_const 2)).mul_left (4 * π)
    rw [neg_neg] at h
    refine h.congr_fun fun n => ?_
    have h₄ := one_add_mul_tauCoeff (lam := lam) n
    have h₅ := hac n
    simp only [c, a] at h₅ ⊢
    linear_combination (2 * π) * h₄ - 4 * π * Real.exp (-(2 * lam)) ^ (n + 1) * h₅
  have h₄ : Real.log lam.cosh = lam + Real.log (1 + Real.exp (-(2 * lam))) - Real.log 2 := by
    rw [show lam.cosh = Real.exp lam * (1 + Real.exp (-(2 * lam))) / 2 by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; ring_nf, Real.log_div (by positivity) two_ne_zero, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [h₂, h₃, h₄, ← mul_sub, mul_div_cancel_left₀ _ (by positivity)]
  linarith

omit hlam in
theorem cos_sin_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Real.cos (kMap lam α) = (lam.cosh * α.cos - 1) / (lam.cosh - α.cos) ∧ Real.sin (kMap lam α) = lam.sinh * α.sin / (lam.cosh - α.cos) := by
  have ha := exp_sub_cos_pos hlam α
  have hd : 0 < lam.cosh - α.cos := by linarith [Real.one_lt_cosh.2 hlam.ne', Real.cos_le_one α]
  have hE := Real.exp_pos lam
  have h₁ : (lam.exp - α.cos) ^ 2 + α.sin ^ 2 = 2 * lam.exp * (lam.cosh - α.cos) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq α
  set t := α.sin / (lam.exp - α.cos) with ht
  have h₂ : 1 + t ^ 2 = 2 * lam.exp * (lam.cosh - α.cos) / (lam.exp - α.cos) ^ 2 := by
    rw [← h₁, ht]; field_simp
  have hc : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]; field_simp; ring
  have hs : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have := Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
    field_simp
    rw [this]
  have hC : 2 * lam.exp * lam.cosh = lam.exp ^ 2 + 1 := by rw [Real.cosh_eq, Real.exp_neg]; field_simp
  have hS : 2 * lam.exp * lam.sinh = lam.exp ^ 2 - 1 := by rw [Real.sinh_eq, Real.exp_neg]; field_simp
  have hx := Real.sin_sq_add_cos_sq α
  rw [kMap, ← ht, Real.cos_add, Real.sin_add, hc, hs, h₂, ht]
  generalize lam.exp = E at *
  generalize lam.cosh = C at *
  generalize lam.sinh = S at *
  generalize α.cos = x at *
  generalize α.sin = s at *
  constructor
  · field_simp
    linear_combination (-(x + 2 * (E - x))) * hx - x * hC
  · field_simp
    linear_combination s * (-hx) - s * hS

omit hlam in
theorem ratioEllPrime_kMap {c lam : ℝ} (hlam : 0 < lam) (hc : c ^ 2 = 2 + 2 * lam.cosh) (α : ℝ) :
    ratioEllPrime c (kMap lam α) * Xi lam α = (α.sin / ((2 * lam).cosh - α.cos) - α.sin / (1 - α.cos)) / 2 := by
  obtain ⟨h₁, h₂⟩ := cos_sin_kMap hlam α
  have hd : 0 < lam.cosh - α.cos := by linarith [Real.one_lt_cosh.2 hlam.ne', Real.cos_le_one α]
  by_cases h0 : 1 - α.cos = 0
  · have h : α.sin = 0 := by nlinarith [Real.sin_sq_add_cos_sq α]
    simp [ratioEllPrime, h₂, h]
  have hC : 1 < lam.cosh := Real.one_lt_cosh.2 hlam.ne'
  have hS := Real.cosh_sq lam
  have h2 : (2 * lam).cosh = 2 * lam.cosh ^ 2 - 1 := by rw [Real.cosh_two_mul]; linarith
  have hx := Real.cos_le_one α
  rw [ratioEllPrime, ratioNumerator, Xi, h₁, h₂, h2, hc]
  generalize lam.cosh = C at *
  generalize lam.sinh = S at *
  generalize α.cos = x at *
  have h3 : 0 < 2 * C ^ 2 - 1 - x := by nlinarith
  have hN : (2 + 2 * C - 2) ^ 2 + 2 * (2 + 2 * C - 1) * (1 + (C * x - 1) / (C - x)) = (2 * C + 2) * (2 * C ^ 2 - 1 - x) / (C - x) := by
    field_simp
    ring
  have hD : 1 - (C * x - 1) / (C - x) = (C + 1) * (1 - x) / (C - x) := by
    field_simp
    ring
  have h4 : C + 1 ≠ 0 := by linarith
  have h5 : 2 * C + 2 ≠ 0 := by linarith
  rw [hN, hD]
  field_simp
  rw [show S ^ 2 = C ^ 2 - 1 by linarith]
  ring

omit hlam in
theorem exists_exponent {Δ c : ℝ} (hΔ : Δ < -1) (hc : BetheAnsatz.anisotropy c = Δ) : ∃ S : ℝ, Tendsto (altTanhPartial (lamOf Δ)) atTop (𝓝 S) ∧
    Real.log |Δ| - ∫ x in (-π)..π, ratioEllPrime c x * tauCont Δ x = lamOf Δ + 2 * S := by
  have hlam := lamOf_pos hΔ
  have hcosh := cosh_lamOf hΔ
  obtain ⟨S, hS, h⟩ := ratio_value hlam
  refine ⟨S, hS, ?_⟩
  rw [← h, hcosh, abs_of_neg (by linarith)]
  congr 1
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have himg : kMap (lamOf Δ) '' Ioo (-π) π = Ioo (-π) π := by
    ext x
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hm := strictMono_kMap hlam
      exact ⟨(kMap_neg_pi _).symm.trans_lt (hm hα.1), (hm hα.2).trans_eq (kMap_pi _)⟩
    · intro hx
      refine ⟨kInv (lamOf Δ) x, abs_lt.1 (abs_kInv_lt hΔ hx), kMap_kInv hlam x⟩
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo]
  nth_rewrite 1 [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun α _ => (hasDerivAt_kMap hlam α).hasDerivWithinAt) (strictMono_kMap hlam).injective.injOn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_sub (intervalIntegrable_ker hlam _) (intervalIntegrable_ker hlam _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun α _ => ?_
  have h₁ := ratioEllPrime_kMap (c := c) hlam (by rw [hcosh, ← hc, BetheAnsatz.anisotropy]; ring) α
  simp only [abs_of_pos (Xi_pos hlam α), smul_eq_mul, tauCont, kInv_kMap hlam, ker, Real.cosh_zero]
  rw [← mul_assoc, mul_comm (Xi _ _), h₁]
  field_simp
  ring

end Bethe
end PottsDiscontinuity
