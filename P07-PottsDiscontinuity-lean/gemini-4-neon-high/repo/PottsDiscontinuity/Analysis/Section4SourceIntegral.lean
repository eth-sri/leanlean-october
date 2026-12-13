module

public import Mathlib
public import PottsDiscontinuity.Analysis.Identity44
public import PottsDiscontinuity.Bethe.Prop21Tau
public import PottsDiscontinuity.Bethe.RatioProducts

@[expose] public section

open Complex Filter MeasureTheory Real Topology Set intervalIntegral

namespace PottsDiscontinuity

/-- Ordered partial sums of `∑_{m=1}^N (-1)^m / m * tanh(m λ)`. -/
noncomputable def altTanhPartial (lam : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ m / (m : ℝ) * Real.tanh ((m : ℝ) * lam)

noncomputable def fourierP (lam α : ℝ) : ℝ :=
  if α = 0 then 0 else Real.log ((Real.cosh (2 * lam) - Real.cos α) / (1 - Real.cos α)) / 2

noncomputable def fourierPPrime (lam α : ℝ) : ℝ :=
  if α = 0 then 0 else (Real.sin α / (Real.cosh (2 * lam) - Real.cos α) - Real.sin α / (1 - Real.cos α)) / 2

noncomputable def fourierEll (lam x : ℝ) : ℝ := fourierP lam (Bethe.kInv lam x)

noncomputable def fourierEllPrime (lam x : ℝ) : ℝ :=
  if x = 0 then 0 else fourierPPrime lam (Bethe.kInv lam x) / Bethe.Xi lam (Bethe.kInv lam x)

private lemma kInv_mem_Ioo {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Ioo (-π) π) :
    Bethe.kInv lam x ∈ Ioo (-π) π := by
  have hIcc := Bethe.kInv_mem_Icc hlam (Ioo_subset_Icc_self hx)
  refine ⟨lt_of_le_of_ne hIcc.1 fun h => ?_, lt_of_le_of_ne hIcc.2 fun h => ?_⟩
  · have := Bethe.kMap_kInv hlam x; rw [← h, Bethe.kMap_neg_pi] at this; linarith [hx.1]
  · have := Bethe.kMap_kInv hlam x; rw [h, Bethe.kMap_pi] at this; linarith [hx.2]

private lemma kInv_ne_zero {lam x : ℝ} (hlam : 0 < lam) (hx : x ≠ 0) : Bethe.kInv lam x ≠ 0 :=
  fun h => hx <| by simpa [h, Bethe.kMap_zero] using (Bethe.kMap_kInv hlam x).symm

private lemma cos_lt_one {α : ℝ} (hα : α ∈ Ioo (-π) π) (hα0 : α ≠ 0) : Real.cos α < 1 := by
  have hpos : 0 < Real.sin (|α| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [abs_lt.mpr hα, Real.pi_pos])
  have hsin := Real.sin_sq_eq_half_sub (α / 2)
  rw [show 2 * (α / 2) = α by ring] at hsin
  rcases le_or_gt 0 α with h | h
  · rw [abs_of_nonneg h] at hpos; nlinarith
  · rw [abs_of_neg h, neg_div, Real.sin_neg] at hpos; nlinarith

private lemma cosh_sub_cos_pos {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    0 < Real.cosh (2 * μ) - Real.cos α := by
  linarith [Real.one_lt_cosh.mpr (by positivity : (2 * μ : ℝ) ≠ 0), Real.cos_le_one α]

private lemma measurable_fourierPPrime (lam : ℝ) : Measurable (fourierPPrime lam) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma abs_sin_mul_le (k : ℕ) (α : ℝ) :
    |Real.sin (((k + 1 : ℕ) : ℝ) * α)| ≤ ((k + 1 : ℕ) : ℝ) * |α| := by
  have h := Real.abs_sin_le_abs (x := ((k + 1 : ℕ) : ℝ) * α)
  rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))] at h

private lemma bounded_int {f : ℝ → ℝ} (M : ℝ) (hm : Measurable f)
    (hb : ∀ α ∈ Icc (-π) π, |f α| ≤ M) : IntervalIntegrable f volume (-π) π := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
  refine Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable (M := M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
  simpa [Real.norm_eq_abs] using hb α hα

private lemma summable_exp_mul {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => c * r ^ (n + 1)) :=
  ((summable_geometric_of_lt_one hr0 hr1).mul_left (c * r)).congr fun n => by ring

theorem fourierEll_hasDerivAt {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Ioo (-π) π) (hx0 : x ≠ 0) :
    HasDerivAt (fourierEll lam) (fourierEllPrime lam x) x := by
  set α := Bethe.kInv lam x
  have hα := kInv_mem_Ioo hlam hx
  have hα0 : α ≠ 0 := kInv_ne_zero hlam hx0
  have h1 : Real.cosh (2 * lam) - Real.cos α ≠ 0 := (cosh_sub_cos_pos hlam α).ne'
  have h2 : 1 - Real.cos α ≠ 0 := by linarith [cos_lt_one hα hα0]
  have hdP : HasDerivAt (fourierP lam) (fourierPPrime lam α) α := by
    have hd := ((((Real.hasDerivAt_cos α).const_sub (Real.cosh (2 * lam))).div
      ((Real.hasDerivAt_cos α).const_sub 1) h2).log (div_ne_zero h1 h2)).div_const 2
    dsimp only [Pi.div_apply] at hd
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq <| by
      filter_upwards [eventually_ne_nhds hα0] with t ht; simp [fourierP, ht]
    simp only [fourierPPrime, hα0, ite_false]; field_simp [h1, h2]
  have hki : HasDerivAt (Bethe.kInv lam) (Bethe.Xi lam α)⁻¹ x := by
    have hinv := (Bethe.analyticAt_kInv hlam x).differentiableAt.hasDerivAt
    have hc := (Bethe.hasDerivAt_kMap hlam α).comp x hinv
    have hfun : (fun y => Bethe.kMap lam (Bethe.kInv lam y)) = id := funext (Bethe.kMap_kInv hlam)
    have hmul : Bethe.Xi lam α * deriv (Bethe.kInv lam) x = 1 := by
      have hid : HasDerivAt id (Bethe.Xi lam α * deriv (Bethe.kInv lam) x) x := hfun ▸ hc
      simpa using hid.deriv.symm
    have hXi : Bethe.Xi lam α ≠ 0 := (Bethe.Xi_pos hlam _).ne'
    exact hinv.congr_deriv (by field_simp [hXi]; linarith)
  exact (hdP.comp x hki).congr_deriv (by simp [fourierEllPrime, hx0, α, div_eq_mul_inv])

theorem fourierEll_eq_log_norm {lam c x : ℝ} (hlam : 0 < lam)
    (hc : c ^ 2 = 2 + 2 * Real.cosh lam) (hx : x ∈ Ioo (-π) π) (hx0 : x ≠ 0) :
    fourierEll lam x = Real.log ‖BetheAnsatz.M c (Complex.exp (I * (x : ℂ)))‖ := by
  set α := Bethe.kInv lam x
  have hα0 := kInv_ne_zero hlam hx0
  have hcos := cos_lt_one (kInv_mem_Ioo hlam hx) hα0
  set E : ℂ := (Real.exp lam : ℂ)
  set w : ℂ := Complex.exp ((α : ℂ) * I)
  have hEc : E ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos lam).ne'
  have hwNe : w ≠ 0 := Complex.exp_ne_zero _
  have hwre : w.re = Real.cos α := by simp [w, Complex.exp_ofReal_mul_I_re]
  have hwim : w.im = Real.sin α := by simp [w, Complex.exp_ofReal_mul_I_im]
  have hEw : E - w ≠ 0 := Bethe.ofReal_sub_ne_zero (by simpa using hlam) (by simp [w])
  have h1w : 1 - w ≠ 0 := fun h => by
    have := congrArg Complex.re (sub_eq_zero.mp h).symm; rw [hwre, Complex.one_re] at this; linarith
  have hcsq : (c : ℂ) ^ 2 = (E + 1) ^ 2 / E := by
    have hr : c ^ 2 = (Real.exp lam + 1) ^ 2 / Real.exp lam := by
      rw [hc, Real.cosh_eq, Real.exp_neg]; field_simp; ring
    simpa [E] using congrArg (fun t : ℝ => (t : ℂ)) hr
  have hz : Complex.exp (I * (x : ℂ)) = (w * E - 1) / (E - w) := by
    rw [← Bethe.kMap_kInv hlam x, Bethe.exp_I_mul_kMap_aux hlam α,
      show I * (α : ℂ) = (α : ℂ) * I by ring, Complex.exp_neg]
    change w * (E - w⁻¹) / (E - w) = _; field_simp [hwNe, hEw]
  have hM : BetheAnsatz.M c (Complex.exp (I * (x : ℂ))) = (w - E ^ 2) / (E * (1 - w)) := by
    rw [BetheAnsatz.M, hz, hcsq,
      show 1 - (w * E - 1) / (E - w) = (E + 1) * (1 - w) / (E - w) by field_simp [hEw]; ring]
    field_simp [hEw, h1w, hEc]; ring
  have hnormSq : Complex.normSq (BetheAnsatz.M c (Complex.exp (I * (x : ℂ)))) =
      (Real.cosh (2 * lam) - Real.cos α) / (1 - Real.cos α) := by
    rw [hM, map_div₀, map_mul]
    have hEre : (E ^ 2).re = Real.exp lam ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hEim : (E ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hnum : Complex.normSq (w - E ^ 2) = 2 * Real.exp lam ^ 2 * (Real.cosh (2 * lam) - Real.cos α) := by
      rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, hwre, hwim, hEre, hEim, sub_zero]
      rw [Real.cosh_eq, Real.exp_neg, show Real.exp (2 * lam) = Real.exp lam ^ 2 by rw [two_mul, Real.exp_add, sq]]
      field_simp; nlinarith [Real.sin_sq_add_cos_sq α]
    have hden1 : Complex.normSq E = Real.exp lam ^ 2 := by
      change Complex.normSq (Real.exp lam : ℂ) = _; rw [Complex.normSq_ofReal, sq]
    have hden2 : Complex.normSq (1 - w) = 2 * (1 - Real.cos α) := by
      rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hwre, hwim, zero_sub]
      nlinarith [Real.sin_sq_add_cos_sq α]
    rw [hnum, hden1, hden2]; field_simp
  rw [fourierEll, fourierP, ite_eq_right_iff.mpr (fun h => absurd h hα0), ← hnormSq, Complex.normSq_eq_norm_sq, Real.log_pow]; ring

private lemma abs_alpha_sin_div_one_sub_cos {α : ℝ} (hα : α ∈ Icc (-π) π) :
    |Real.sin α / (1 - Real.cos α) * α| ≤ π ^ 2 / 2 := by
  by_cases hα0 : α = 0
  · simp [hα0]; positivity
  · have hx : |α / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith [abs_le.mpr hα]
    have hj := (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (Real.mul_abs_le_abs_sin hx)
    rw [sq_abs, mul_pow, sq_abs] at hj
    have hsin := Real.sin_sq_eq_half_sub (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hsin
    have hlow : 2 * α ^ 2 / π ^ 2 ≤ 1 - Real.cos α := by
      have : 2 * (2 / π) ^ 2 * (α / 2) ^ 2 = 2 * α ^ 2 / π ^ 2 := by field_simp
      nlinarith
    have hden : 0 < 1 - Real.cos α := lt_of_lt_of_le (by positivity) hlow
    rw [abs_mul, abs_div, abs_of_pos hden, div_mul_eq_mul_div, div_le_iff₀ hden]
    have h1 : |Real.sin α| * |α| ≤ α ^ 2 := by
      simpa [← sq, sq_abs] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs (x := α)) (abs_nonneg α)
    have h2 : (π ^ 2 / 2) * (2 * α ^ 2 / π ^ 2) = α ^ 2 := by field_simp [Real.pi_ne_zero]
    nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ π ^ 2 / 2)]

private lemma abs_fourierPPrime_mul_alpha {lam α : ℝ} (hlam : 0 < lam) (hα : α ∈ Icc (-π) π) :
    |fourierPPrime lam α * α| ≤ (π / (Real.cosh (2 * lam) - 1) + π ^ 2 / 2) / 2 := by
  have hcosh : 1 < Real.cosh (2 * lam) := Real.one_lt_cosh.mpr (by positivity)
  by_cases hα0 : α = 0
  · simp [fourierPPrime, hα0]; positivity
  · have hden := cosh_sub_cos_pos hlam α
    have h1 : |Real.sin α / (Real.cosh (2 * lam) - Real.cos α) * α| ≤ π / (Real.cosh (2 * lam) - 1) := by
      rw [abs_mul, abs_div, abs_of_pos hden, div_mul_eq_mul_div, div_le_div_iff₀ hden (by linarith)]
      have hmul : |Real.sin α| * |α| ≤ π := by
        simpa using mul_le_mul (Real.abs_sin_le_one α) (abs_le.mpr hα) (abs_nonneg α) zero_le_one
      nlinarith [Real.cos_le_one α, Real.pi_pos]
    have heq : fourierPPrime lam α * α =
        (Real.sin α / (Real.cosh (2 * lam) - Real.cos α) * α - Real.sin α / (1 - Real.cos α) * α) / 2 := by
      simp [fourierPPrime, hα0]; ring
    rw [heq, abs_div, abs_two]
    linarith [abs_sub (Real.sin α / (Real.cosh (2 * lam) - Real.cos α) * α) (Real.sin α / (1 - Real.cos α) * α),
      abs_alpha_sin_div_one_sub_cos hα]

private lemma abs_tauCoeff_mul_succ {lam : ℝ} (n : ℕ) :
    |Bethe.tauCoeff lam n| * ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (-lam) ^ (n + 1) := by
  have h1sub : 0 ≤ 1 - Real.tanh (lam * ((n + 1 : ℕ) : ℝ)) ∧
      1 - Real.tanh (lam * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-lam) ^ (n + 1) := by
    rw [Bethe.one_sub_tanh_eq_mul_secCoeff]
    exact ⟨mul_nonneg (by positivity) (Bethe.secCoeff_pos lam n).le,
      mul_le_of_le_one_right (by positivity) (Bethe.secCoeff_le_one lam n)⟩
  unfold Bethe.tauCoeff
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hn, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_two,
    abs_of_nonneg (by simpa [Nat.cast_add, Nat.cast_one] using h1sub.1), Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne']
  linarith [show 1 - Real.tanh (lam * ((n : ℝ) + 1)) ≤ Real.exp (-lam) ^ (n + 1) by simpa [Nat.cast_add, Nat.cast_one] using h1sub.2]

private lemma abs_tauU_le {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    |Bethe.tauU lam α| ≤ (∑' n : ℕ, 2 * Real.exp (-lam) ^ (n + 1)) * |α| := by
  have hM := summable_exp_mul (c := 2) (Real.exp_pos (-lam)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hle : ∀ n, ‖Bethe.trigTerm (fun _ => 0) (Bethe.tauCoeff lam) n α‖ ≤ 2 * Real.exp (-lam) ^ (n + 1) * |α| := by
    intro n; simp only [Real.norm_eq_abs, Bethe.trigTerm, zero_mul, zero_add, abs_mul]
    calc |Bethe.tauCoeff lam n| * |Real.sin (((n + 1 : ℕ) : ℝ) * α)|
        ≤ |Bethe.tauCoeff lam n| * (((n + 1 : ℕ) : ℝ) * |α|) := by gcongr; exact abs_sin_mul_le n α
      _ = |Bethe.tauCoeff lam n| * ((n + 1 : ℕ) : ℝ) * |α| := by ring
      _ ≤ 2 * Real.exp (-lam) ^ (n + 1) * |α| := mul_le_mul_of_nonneg_right (abs_tauCoeff_mul_succ n) (abs_nonneg _)
  have hns : Summable (fun n => ‖Bethe.trigTerm (fun _ => 0) (Bethe.tauCoeff lam) n α‖) :=
    (hM.mul_right |α|).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hUeq : Bethe.tauU lam α = ∑' n, Bethe.trigTerm (fun _ => 0) (Bethe.tauCoeff lam) n α := by
    simp [Bethe.tauU, Bethe.trigSeries, Bethe.trigTerm]
  rw [hUeq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hle (hM.mul_right |α|)).trans_eq tsum_mul_right)

private lemma sin_div_cosh_hasSum {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    HasSum (fun n : ℕ => 2 * Real.exp (-2 * μ) ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * α))
      (Real.sin α / (Real.cosh (2 * μ) - Real.cos α)) := by
  set r : ℝ := Real.exp (-2 * μ)
  have hr0 : 0 < r := Real.exp_pos _
  set z : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * I)
  have hzn : ‖z‖ < 1 := by simp [z, abs_of_pos hr0]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hzn).mul_left z
  convert (Complex.imCLM.hasSum hgeom).mul_left 2 using 1
  · ext n
    simp only [Complex.imCLM_apply, z, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    rw [show ((n + 1 : ℕ) : ℂ) * ((α : ℂ) * I) = ((((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]; ring
  · simp only [Complex.imCLM_apply]
    have hzre : z.re = r * Real.cos α := by simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    have hzim : z.im = r * Real.sin α := by simp [z, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    have hns : Complex.normSq (1 - z) = 2 * r * (Real.cosh (2 * μ) - Real.cos α) := by
      rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hzre, hzim, zero_sub]
      rw [Real.cosh_eq, show Real.exp (-(2 * μ)) = r by simp [r],
        show Real.exp (2 * μ) = r⁻¹ by simp [r, ← Real.exp_neg]]
      field_simp; nlinarith [Real.sin_sq_add_cos_sq α]
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, hns]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hzre, hzim, zero_sub]
    field_simp [(cosh_sub_cos_pos hμ α).ne', hr0.ne']; ring

private lemma integral_sin_div_cosh_mul_sin {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    ∫ α in (-π)..π, (Real.sin α / (Real.cosh (2 * μ) - Real.cos α)) * Real.sin (((m + 1 : ℕ) : ℝ) * α) =
      2 * π * Real.exp (-2 * μ) ^ (m + 1) := by
  have hsum := Bethe.hasSum_intervalIntegral_of_bound
    (F := fun n α => 2 * Real.exp (-2 * μ) ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * α) * Real.sin (((m + 1 : ℕ) : ℝ) * α))
    (fun n => by fun_prop) (fun n => 2 * Real.exp (-2 * μ) ^ (n + 1))
    (summable_exp_mul (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
    (fun n α => by
      have h1 : |Real.sin (((n + 1 : ℕ) : ℝ) * α)| * |Real.sin (((m + 1 : ℕ) : ℝ) * α)| ≤ 1 := by
        nlinarith [Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * α), Real.abs_sin_le_one (((m + 1 : ℕ) : ℝ) * α),
          abs_nonneg (Real.sin (((n + 1 : ℕ) : ℝ) * α)), abs_nonneg (Real.sin (((m + 1 : ℕ) : ℝ) * α))]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-2 * μ) ^ (n + 1)), mul_assoc]
      exact mul_le_of_le_one_right (by positivity) h1)
    (fun α => (sin_div_cosh_hasSum hμ α).mul_right _)
  refine hsum.unique <| by
    convert hasSum_ite_eq m (2 * π * Real.exp (-2 * μ) ^ (m + 1)) using 1; ext n
    rw [show (fun α => 2 * Real.exp (-2 * μ) ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * α) * Real.sin (((m + 1 : ℕ) : ℝ) * α)) =
        fun α => (2 * Real.exp (-2 * μ) ^ (n + 1)) * (Real.sin (((n + 1 : ℕ) : ℝ) * α) * Real.sin (((m + 1 : ℕ) : ℝ) * α)) by ext α; ring,
      intervalIntegral.integral_const_mul, Bethe.integral_sin_mul_sin_pos (Nat.succ_ne_zero n) (Nat.succ_ne_zero m)]
    split_ifs with h1 h2 <;> first | (subst h2; ring) | omega | simp

private lemma integrable_sin_div_one_sub_cos_mul_sin (k : ℕ) :
    IntervalIntegrable (fun α => (Real.sin α / (1 - Real.cos α)) * Real.sin (((k + 1 : ℕ) : ℝ) * α)) volume (-π) π :=
  bounded_int (((k + 1 : ℕ) : ℝ) * (π ^ 2 / 2)) (by fun_prop) fun α hα => by
    rw [abs_mul]
    calc |Real.sin α / (1 - Real.cos α)| * |Real.sin (((k + 1 : ℕ) : ℝ) * α)|
        ≤ |Real.sin α / (1 - Real.cos α)| * (((k + 1 : ℕ) : ℝ) * |α|) := by gcongr; exact abs_sin_mul_le k α
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin α / (1 - Real.cos α) * α| := by rw [abs_mul]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (π ^ 2 / 2) := by gcongr; exact abs_alpha_sin_div_one_sub_cos hα

private lemma integral_sin_div_one_sub_cos_mul_sin (m : ℕ) :
    ∫ α in (-π)..π, (Real.sin α / (1 - Real.cos α)) * Real.sin (((m + 1 : ℕ) : ℝ) * α) = 2 * π := by
  have hae_pts : ∀ᵐ α ∂volume.restrict (uIoc (-π) π), 1 - Real.cos α ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume 0), ae_restrict_of_ae (Measure.ae_ne volume π)] with α hα hα0 hαπ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
    linarith [cos_lt_one ⟨hα.1, lt_of_le_of_ne hα.2 hαπ⟩ hα0]
  induction m with
  | zero =>
    have hae := hae_pts.mono fun α hden => by
      show (Real.sin α / (1 - Real.cos α)) * Real.sin (((0 + 1 : ℕ) : ℝ) * α) = 1 + Real.cos α
      simp only [zero_add, Nat.cast_one, one_mul]; field_simp; nlinarith [Real.sin_sq_add_cos_sq α]
    rw [intervalIntegral.integral_congr_ae_restrict hae,
      intervalIntegral.integral_add intervalIntegrable_const (Real.continuous_cos.intervalIntegrable _ _),
      integral_cos, Real.sin_neg, Real.sin_pi, intervalIntegral.integral_const]; simp; ring
  | succ m ih =>
    have hdiff := hae_pts.mono fun α hden => by
      show (Real.sin α / (1 - Real.cos α)) * Real.sin (((m + 2 : ℕ) : ℝ) * α) -
        (Real.sin α / (1 - Real.cos α)) * Real.sin (((m + 1 : ℕ) : ℝ) * α) =
        Real.cos (((m + 1 : ℕ) : ℝ) * α) + Real.cos (((m + 2 : ℕ) : ℝ) * α)
      have harg : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
      rw [harg, Real.sin_add, Real.cos_add]; field_simp [hden]
      linear_combination Real.cos (((m + 1 : ℕ) : ℝ) * α) * Real.sin_sq_add_cos_sq α
    have hsub := intervalIntegral.integral_sub (integrable_sin_div_one_sub_cos_mul_sin (m + 1))
      (integrable_sin_div_one_sub_cos_mul_sin m)
    rw [intervalIntegral.integral_congr_ae_restrict hdiff,
      intervalIntegral.integral_add (Bethe.intervalIntegrable_cos_mul _) (Bethe.intervalIntegrable_cos_mul _),
      Bethe.integral_cos_nat_mul (Nat.succ_ne_zero m), Bethe.integral_cos_nat_mul (Nat.succ_ne_zero (m + 1)), add_zero] at hsub
    linarith

private lemma integral_fourierPPrime_mul_sin {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ α in (-π)..π, fourierPPrime lam α * Real.sin (((m + 1 : ℕ) : ℝ) * α) =
      π * (Real.exp (-2 * lam) ^ (m + 1) - 1) := by
  have hae : (fun α => fourierPPrime lam α * Real.sin (((m + 1 : ℕ) : ℝ) * α)) =ᵐ[volume.restrict (uIoc (-π) π)]
      fun α => (1 / 2 : ℝ) * ((Real.sin α / (Real.cosh (2 * lam) - Real.cos α)) * Real.sin (((m + 1 : ℕ) : ℝ) * α) -
        (Real.sin α / (1 - Real.cos α)) * Real.sin (((m + 1 : ℕ) : ℝ) * α)) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume 0)] with α hα0
    simp [fourierPPrime, hα0]; ring
  have h1 : IntervalIntegrable (fun α => (Real.sin α / (Real.cosh (2 * lam) - Real.cos α)) *
      Real.sin (((m + 1 : ℕ) : ℝ) * α)) volume (-π) π :=
    Continuous.intervalIntegrable (by have := fun α => (cosh_sub_cos_pos hlam α).ne'; fun_prop (disch := assumption)) _ _
  rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 (integrable_sin_div_one_sub_cos_mul_sin m),
    integral_sin_div_cosh_mul_sin hlam m, integral_sin_div_one_sub_cos_mul_sin m]; ring

private lemma hasSum_alt_exp_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 + r)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := -r) (by rwa [abs_neg, abs_of_nonneg hr0])
  rw [sub_neg_eq_add] at h
  exact h.congr_fun fun n => by rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma tendsto_alt_harmonic :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1))
      atTop (𝓝 (-Real.log 2)) := by
  have hlog : ∫ t in (0 : ℝ)..1, (1 + t)⁻¹ = Real.log 2 := by
    have h2 := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (1 : ℝ) (a := 0) (b := 1)
    rw [add_zero, one_add_one_eq_two, integral_inv_of_pos zero_lt_one zero_lt_two] at h2
    simpa [Real.log_one] using h2
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) =
      Real.log 2 - ∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t) := fun N => by
    have h1 : ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range N, (-t) ^ n = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
      rw [intervalIntegral.integral_finsetSum fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (fun t : ℝ => (-t) ^ n) = fun t => (-1 : ℝ) ^ n * t ^ n by ext t; rw [neg_eq_neg_one_mul, mul_pow],
        intervalIntegral.integral_const_mul, integral_pow]; ring
    have h2 : ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range N, (-t) ^ n = ∫ t in (0 : ℝ)..1, ((1 + t)⁻¹ - (-t) ^ N / (1 + t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        have hne : -t - 1 ≠ 0 := by linarith [ht.1]
        rw [geom_sum_eq (by linarith [ht.1]) N]; field_simp [h1t, hne]; ring
    have h3 : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) volume 0 1 :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact ((continuousAt_const.add continuousAt_id).inv₀ (by dsimp; linarith [ht.1])).continuousWithinAt
    have h4 : IntervalIntegrable (fun t : ℝ => (-t) ^ N / (1 + t)) volume 0 1 :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact ((continuousAt_id.neg.pow N).div (continuousAt_const.add continuousAt_id) (by dsimp; linarith [ht.1])).continuousWithinAt
    rw [← h1, h2, intervalIntegral.integral_sub h3 h4, hlog]
  have hrem : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by
      simpa [integral_pow] using intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1) zero_le_one
        (f := fun t => (-t) ^ N / (1 + t)) (g := fun t => t ^ N)
        (Filter.Eventually.of_forall fun t ht => by
          have ht0 : 0 ≤ t := ht.1.le
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht0, abs_of_pos (by linarith)]
          exact div_le_self (pow_nonneg ht0 N) (by linarith))
        ((continuous_pow N).intervalIntegrable (μ := volume) 0 1)) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine (show Tendsto (fun N : ℕ => -(Real.log 2 - ∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t))) atTop (𝓝 (-Real.log 2)) by
    simpa using (tendsto_const_nhds.sub hrem).neg).congr fun N => ?_
  rw [← hsum N, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring

private lemma integral_sin_div_cosh_mul_saw {μ : ℝ} (hμ : 0 < μ) :
    ∫ α in (-π)..π, (Real.sin α / (Real.cosh (2 * μ) - Real.cos α)) * (-α / (2 * π)) =
      -2 * Real.log (1 + Real.exp (-2 * μ)) := by
  have hr1 : Real.exp (-2 * μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : HasSum (fun n : ℕ => ∫ α in (-π)..π,
      2 * Real.exp (-2 * μ) ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * α) * (-α / (2 * π)))
      (∫ α in (-π)..π, (Real.sin α / (Real.cosh (2 * μ) - Real.cos α)) * (-α / (2 * π))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => Real.exp (-2 * μ) ^ (n + 1))
      (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun α hα => ?_)
      (Filter.Eventually.of_forall fun _ _ => (summable_exp_mul (c := 1) (Real.exp_pos _).le hr1).congr fun n => one_mul _)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun α _ => (sin_div_cosh_hasSum hμ α).mul_right _)
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
    have hdiv : |-α / (2 * π)| ≤ 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_div_iff₀ (by positivity) two_pos]
      linarith [abs_le.mpr ⟨hα.1.le, hα.2⟩]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-2 * μ) ^ (n + 1)), mul_assoc]
    have hprod : |Real.sin (((n + 1 : ℕ) : ℝ) * α)| * |-α / (2 * π)| ≤ 1 / 2 := by
      nlinarith [Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * α), abs_nonneg (Real.sin (((n + 1 : ℕ) : ℝ) * α)), abs_nonneg (-α / (2 * π))]
    nlinarith [pow_pos (Real.exp_pos (-2 * μ)) (n + 1)]
  refine hsum.unique <| by
    convert (hasSum_alt_exp_div (Real.exp_pos _).le hr1).mul_left 2 using 1
    · ext n
      rw [show (fun α => 2 * Real.exp (-2 * μ) ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * α) * (-α / (2 * π))) =
          fun α => -(Real.exp (-2 * μ) ^ (n + 1) / π) * (α * Real.sin (((n + 1 : ℕ) : ℝ) * α)) by ext α; field_simp [Real.pi_ne_zero],
        intervalIntegral.integral_const_mul, Bethe.integral_id_mul_sin (Nat.succ_ne_zero n)]
      push_cast; field_simp [Real.pi_ne_zero]
    · ring

private lemma integral_fourierPPrime_mul_saw {lam : ℝ} (hlam : 0 < lam) :
    ∫ α in (-π)..π, fourierPPrime lam α * (-α / (2 * π)) =
      Real.log 2 - Real.log (1 + Real.exp (-2 * lam)) := by
  have h0 : ∫ α in (-π)..π, (Real.sin α / (1 - Real.cos α)) * (-α / (2 * π)) = -2 * Real.log 2 := by
    let μ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hμ0 : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun k => ∫ α in (-π)..π, (Real.sin α / (Real.cosh (2 * μ k) - Real.cos α)) * (-α / (2 * π)))
        atTop (𝓝 (∫ α in (-π)..π, (Real.sin α / (1 - Real.cos α)) * (-α / (2 * π)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => π / 4)
        (Filter.Eventually.of_forall fun k => (by fun_prop : Measurable _).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun k => ?_) intervalIntegrable_const ?_
      · filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume π] with α hα0 hαπ hα
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
        have h1 : 0 < 1 - Real.cos α := by linarith [cos_lt_one ⟨hα.1, lt_of_le_of_ne hα.2 hαπ⟩ hα0]
        have h2 : 1 - Real.cos α ≤ Real.cosh (2 * μ k) - Real.cos α := by linarith [Real.one_le_cosh (2 * μ k)]
        have hdenpos : 0 < Real.cosh (2 * μ k) - Real.cos α := lt_of_lt_of_le h1 h2
        rw [Real.norm_eq_abs, show (Real.sin α / (Real.cosh (2 * μ k) - Real.cos α)) * (-α / (2 * π)) =
            -(Real.sin α * α) / (2 * π * (Real.cosh (2 * μ k) - Real.cos α)) by field_simp,
          abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * (Real.cosh (2 * μ k) - Real.cos α)),
          div_le_iff₀ (by positivity)]
        have hbd := abs_alpha_sin_div_one_sub_cos ⟨hα.1.le, hα.2⟩
        rw [abs_mul, abs_div, abs_of_pos h1, div_mul_eq_mul_div, div_le_iff₀ h1] at hbd
        rw [abs_mul]; nlinarith [Real.pi_pos]
      · filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume π] with α hα0 hαπ hα
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
        have hden : 1 - Real.cos α ≠ 0 := by linarith [cos_lt_one ⟨hα.1, lt_of_le_of_ne hα.2 hαπ⟩ hα0]
        have hc0 : Tendsto (fun k => Real.cosh (2 * μ k) - Real.cos α) atTop (𝓝 (1 - Real.cos α)) := by
          simpa [Real.cosh_zero] using ((Real.continuous_cosh.tendsto 0).comp (by simpa using hμ0.const_mul 2)).sub_const _
        exact (tendsto_const_nhds.div hc0 hden).mul_const _
    have hval : Tendsto (fun k => -2 * Real.log (1 + Real.exp (-2 * μ k))) atTop (𝓝 (-2 * Real.log 2)) := by
      have hlim : Tendsto (fun k => 1 + Real.exp (-2 * μ k)) atTop (𝓝 2) := by
        simpa [Real.exp_zero, one_add_one_eq_two] using
          (tendsto_const_nhds (x := (1 : ℝ))).add ((Real.continuous_exp.tendsto 0).comp (by simpa using hμ0.const_mul (-2 : ℝ)))
      exact ((Real.continuousAt_log two_ne_zero).tendsto.comp hlim).const_mul (-2)
    exact tendsto_nhds_unique (htend.congr fun k => integral_sin_div_cosh_mul_saw (by positivity : 0 < μ k)) hval
  have hae : (fun α => fourierPPrime lam α * (-α / (2 * π))) =ᵐ[volume.restrict (uIoc (-π) π)]
      fun α => (1 / 2 : ℝ) * ((Real.sin α / (Real.cosh (2 * lam) - Real.cos α)) * (-α / (2 * π)) -
        (Real.sin α / (1 - Real.cos α)) * (-α / (2 * π))) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume 0)] with α hα0; simp [fourierPPrime, hα0]; ring
  have h1 : IntervalIntegrable (fun α => (Real.sin α / (Real.cosh (2 * lam) - Real.cos α)) * (-α / (2 * π))) volume (-π) π :=
    Continuous.intervalIntegrable (by have := fun α => (cosh_sub_cos_pos hlam α).ne'; fun_prop (disch := assumption)) _ _
  have h2 : IntervalIntegrable (fun α => (Real.sin α / (1 - Real.cos α)) * (-α / (2 * π))) volume (-π) π :=
    bounded_int (π / 4) (by fun_prop) fun α hα => by
      rw [show Real.sin α / (1 - Real.cos α) * (-α / (2 * π)) = -(Real.sin α / (1 - Real.cos α) * α) / (2 * π) by ring,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact (div_le_div_of_nonneg_right (abs_alpha_sin_div_one_sub_cos hα) (by positivity)).trans
        (le_of_eq (by field_simp [Real.pi_ne_zero]; ring))
  rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 h2, integral_sin_div_cosh_mul_saw hlam, h0]; ring

private lemma integral_fourierPPrime_mul_tauU {lam : ℝ} (hlam : 0 < lam) :
    ∃ S : ℝ, Tendsto (altTanhPartial lam) atTop (𝓝 S) ∧
      ∫ α in (-π)..π, fourierPPrime lam α * (Bethe.tauU lam α / (2 * π)) =
        2 * Real.log (1 + Real.exp (-2 * lam)) - 2 * Real.log 2 - 2 * S := by
  obtain ⟨S, _, hS, _, _, _⟩ := identity44 lam hlam
  refine ⟨S, hS, ?_⟩
  set C : ℝ := (π / (Real.cosh (2 * lam) - 1) + π ^ 2 / 2) / 2
  have hC0 : 0 ≤ C := by have := Real.one_lt_cosh.mpr (by positivity : (2 * lam : ℝ) ≠ 0); positivity
  have hr1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : HasSum (fun n : ℕ => ∫ α in (-π)..π,
      fourierPPrime lam α * (Bethe.tauCoeff lam n / (2 * π) * Real.sin (((n + 1 : ℕ) : ℝ) * α)))
      (∫ α in (-π)..π, fourierPPrime lam α * (Bethe.tauU lam α / (2 * π))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => C / π * Real.exp (-lam) ^ (n + 1))
      (fun n => ((measurable_fourierPPrime lam).mul (by fun_prop)).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun α hα => ?_)
      (Filter.Eventually.of_forall fun _ _ => summable_exp_mul (Real.exp_pos _).le hr1)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun α _ => by
        have hU : HasSum (fun n : ℕ => Bethe.tauCoeff lam n * Real.sin (((n + 1 : ℕ) : ℝ) * α)) (Bethe.tauU lam α) := by
          simpa [Bethe.tauU, Bethe.trigSeries, Bethe.trigTerm] using
            Bethe.hasSum_trigTerm (a := fun _ => 0) (b := Bethe.tauCoeff lam) summable_zero (Bethe.summable_tauCoeff hlam) α
        convert (hU.div_const (2 * π)).mul_left (fourierPPrime lam α) using 1; ext n; ring)
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα
    have hcoeff : |Bethe.tauCoeff lam n / (2 * π)| * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-lam) ^ (n + 1) / π := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) Real.pi_pos]
      nlinarith [abs_tauCoeff_mul_succ (lam := lam) n, Real.pi_pos]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |fourierPPrime lam α| * (|Bethe.tauCoeff lam n / (2 * π)| * |Real.sin (((n + 1 : ℕ) : ℝ) * α)|)
        ≤ |fourierPPrime lam α| * (|Bethe.tauCoeff lam n / (2 * π)| * (((n + 1 : ℕ) : ℝ) * |α|)) := by
          gcongr; exact abs_sin_mul_le n α
      _ = |fourierPPrime lam α * α| * (|Bethe.tauCoeff lam n / (2 * π)| * ((n + 1 : ℕ) : ℝ)) := by rw [abs_mul]; ring
      _ ≤ C * (Real.exp (-lam) ^ (n + 1) / π) := mul_le_mul (abs_fourierPPrime_mul_alpha hlam ⟨hα.1.le, hα.2⟩) hcoeff (by positivity) hC0
      _ = C / π * Real.exp (-lam) ^ (n + 1) := by ring
  have hterm_eq : ∀ n : ℕ, ∫ α in (-π)..π,
      fourierPPrime lam α * (Bethe.tauCoeff lam n / (2 * π) * Real.sin (((n + 1 : ℕ) : ℝ) * α)) =
      2 * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1)) -
      2 * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) * Real.tanh (((n + 1 : ℕ) : ℝ) * lam)) -
      2 * ((-1 : ℝ) ^ (n + 1) * Real.exp (-2 * lam) ^ (n + 1) / ((n : ℝ) + 1)) := fun n => by
    rw [show (fun α => fourierPPrime lam α * (Bethe.tauCoeff lam n / (2 * π) * Real.sin (((n + 1 : ℕ) : ℝ) * α))) =
        fun α => (Bethe.tauCoeff lam n / (2 * π)) * (fourierPPrime lam α * Real.sin (((n + 1 : ℕ) : ℝ) * α)) by ext α; ring,
      intervalIntegral.integral_const_mul, integral_fourierPPrime_mul_sin hlam n]
    unfold Bethe.tauCoeff
    set x : ℝ := lam * ((n + 1 : ℕ) : ℝ)
    have hexp : Real.exp (-2 * lam) ^ (n + 1) = Real.exp (-2 * x) := by
      rw [← Real.exp_nat_mul]; congr 1; simp [x]; ring
    have htanh : (1 - Real.tanh x) * (Real.exp (-2 * x) - 1) = -2 * (1 - Real.tanh x) + 2 * Real.exp (-2 * x) := by
      have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        show Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
      field_simp [show Real.exp x + Real.exp (-x) ≠ 0 by positivity]
      linear_combination -2 * Real.exp (-x) * h3
    rw [hexp, show ((n + 1 : ℕ) : ℝ) * lam = x by simp [x]; ring, pow_succ,
      show 2 * (-1 : ℝ) ^ n * (1 - Real.tanh x) / ((n : ℝ) + 1) / (2 * π) * (π * (Real.exp (-2 * x) - 1)) =
        (-1 : ℝ) ^ n / ((n : ℝ) + 1) * ((1 - Real.tanh x) * (Real.exp (-2 * x) - 1)) by field_simp [Real.pi_ne_zero],
      htanh]; ring
  have hB : Tendsto (fun N : ℕ => 2 * ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) * Real.tanh (((n + 1 : ℕ) : ℝ) * lam)) atTop (𝓝 (2 * S)) :=
    (hS.const_mul 2).congr fun N => by
      congr 1; rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun n _ => by push_cast; rfl
  have hcomb := ((tendsto_alt_harmonic.const_mul 2).sub hB).sub
    ((hasSum_alt_exp_div (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith : -2 * lam < 0))).tendsto_sum_nat.const_mul 2)
  rw [show 2 * -Real.log 2 - 2 * S - 2 * -Real.log (1 + Real.exp (-2 * lam)) =
    2 * Real.log (1 + Real.exp (-2 * lam)) - 2 * Real.log 2 - 2 * S by ring] at hcomb
  exact tendsto_nhds_unique hterm.tendsto_sum_nat
    (hcomb.congr fun N => by simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => (hterm_eq n).symm)

theorem fourierRatioExponent {lam r : ℝ} (hlam : 0 < lam) :
    ∃ S : ℝ,
      Tendsto (altTanhPartial lam) atTop (𝓝 S) ∧
      -r * Real.log (abs (-Real.cosh lam)) +
          r * (∫ x in (-π)..π, fourierEllPrime lam x * Bethe.tau (-Real.cosh lam) x) =
        -r * (lam + 2 * S) := by
  obtain ⟨S, hS, hU⟩ := integral_fourierPPrime_mul_tauU hlam
  refine ⟨S, hS, ?_⟩
  let g : ℝ → ℝ := fun x => fourierEllPrime lam x * (Bethe.TcontFn lam (Bethe.kInv lam x) / (2 * π))
  set C : ℝ := (π / (Real.cosh (2 * lam) - 1) + π ^ 2 / 2) / 2
  have hC0 : 0 ≤ C := by have := Real.one_lt_cosh.mpr (by positivity : (2 * lam : ℝ) ≠ 0); positivity
  set M₀ : ℝ := ∑' n : ℕ, 2 * Real.exp (-lam) ^ (n + 1)
  have hM₀ : 0 ≤ M₀ := tsum_nonneg fun n => by positivity
  have hIntP_saw : IntervalIntegrable (fun α => fourierPPrime lam α * (-α / (2 * π))) volume (-π) π :=
    bounded_int (C / (2 * π)) ((measurable_fourierPPrime lam).mul (by fun_prop)) fun α hα => by
      rw [show fourierPPrime lam α * (-α / (2 * π)) = -(fourierPPrime lam α * α) / (2 * π) by ring,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact div_le_div_of_nonneg_right (abs_fourierPPrime_mul_alpha hlam hα) (by positivity)
  have hIntP_U : IntervalIntegrable (fun α => fourierPPrime lam α * (Bethe.tauU lam α / (2 * π))) volume (-π) π :=
    bounded_int (C * (M₀ / (2 * π)))
      ((measurable_fourierPPrime lam).mul ((Bethe.continuous_tauU hlam).measurable.div_const _)) fun α hα => by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      calc |fourierPPrime lam α| * (|Bethe.tauU lam α| / (2 * π))
          ≤ |fourierPPrime lam α| * (M₀ * |α| / (2 * π)) := by gcongr; exact abs_tauU_le hlam α
        _ = |fourierPPrime lam α * α| * (M₀ / (2 * π)) := by rw [abs_mul]; ring
        _ ≤ C * (M₀ / (2 * π)) := by gcongr; exact abs_fourierPPrime_mul_alpha hlam hα
  have hIntP_tot : IntegrableOn (fun α => fourierPPrime lam α * (Bethe.TcontFn lam α / (2 * π))) (Icc (-π) π) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp (hIntP_saw.add hIntP_U)).congr_fun
      (fun α _ => by simp only [Bethe.TcontFn, add_div, mul_add]) measurableSet_Icc
  have hq_ae : (fun α => g (Bethe.kMap lam α) * Bethe.Xi lam α) =ᵐ[volume.restrict (Icc (-π) π)]
      fun α => fourierPPrime lam α * (Bethe.TcontFn lam α / (2 * π)) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume 0)] with α hα0
    have hk0 : Bethe.kMap lam α ≠ 0 := fun h => hα0 ((Bethe.strictMono_kMap hlam).injective (by rw [h, Bethe.kMap_zero]))
    simp only [g, fourierEllPrime, hk0, ite_false, Bethe.kInv_kMap hlam]; field_simp [(Bethe.Xi_pos hlam α).ne']
  have hqInt : IntegrableOn (fun α => g (Bethe.kMap lam α) * Bethe.Xi lam α) (Icc (-π) π) volume :=
    hIntP_tot.congr_fun_ae hq_ae.symm
  have hgInt : IntegrableOn g (Icc (-π) π) volume := by
    have hXi_ge : ∀ α, Real.sinh lam / (Real.cosh lam + 1) ≤ Bethe.Xi lam α := fun α =>
      div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr hlam).le
        (by linarith [Real.one_lt_cosh.mpr hlam.ne', Real.cos_le_one α]) (by linarith [Real.neg_one_le_cos α])
    have hg_meas : Measurable g :=
      (Measurable.ite (measurableSet_singleton 0) measurable_const
        (((measurable_fourierPPrime lam).comp (Bethe.continuous_kInv hlam).measurable).div
          ((Bethe.continuous_Xi hlam).measurable.comp (Bethe.continuous_kInv hlam).measurable))).mul
        (((Bethe.continuous_TcontFn hlam).comp (Bethe.continuous_kInv hlam)).measurable.div_const _)
    have hXiMin : 0 < Real.sinh lam / (Real.cosh lam + 1) :=
      div_pos (Real.sinh_pos_iff.mpr hlam) (by linarith [Real.cosh_pos lam])
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp <|
      bounded_int (C * (1 + M₀) / (Real.sinh lam / (Real.cosh lam + 1) * (2 * π))) hg_meas fun x hx => by
        by_cases hx0 : x = 0
        · simp [g, fourierEllPrime, hx0]; positivity
        · set α := Bethe.kInv lam x
          have hT_le : |Bethe.TcontFn lam α| ≤ (1 + M₀) * |α| := by
            unfold Bethe.TcontFn
            linarith [abs_add_le (-α) (Bethe.tauU lam α), abs_neg α, abs_tauU_le hlam α]
          have hXipos := Bethe.Xi_pos hlam α
          simp only [g, fourierEllPrime, hx0, ite_false]
          rw [abs_mul, abs_div, abs_div, abs_of_pos hXipos, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
            show |fourierPPrime lam α| / Bethe.Xi lam α * (|Bethe.TcontFn lam α| / (2 * π)) =
              (|fourierPPrime lam α| * |Bethe.TcontFn lam α|) / (Bethe.Xi lam α * (2 * π)) by ring]
          have hnum : |fourierPPrime lam α| * |Bethe.TcontFn lam α| ≤ C * (1 + M₀) :=
            calc |fourierPPrime lam α| * |Bethe.TcontFn lam α|
                ≤ |fourierPPrime lam α| * ((1 + M₀) * |α|) := by gcongr
              _ = |fourierPPrime lam α * α| * (1 + M₀) := by rw [abs_mul]; ring
              _ ≤ C * (1 + M₀) := by gcongr; exact abs_fourierPPrime_mul_alpha hlam (Bethe.kInv_mem_Icc hlam hx)
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right (hXi_ge α) (by positivity)))
  have hsub : ∀ {a b : ℝ}, a ≤ b → -π ≤ a → b ≤ π → 0 ∉ Ioo a b →
      ∫ α in a..b, g (Bethe.kMap lam α) * Bethe.Xi lam α = ∫ x in Bethe.kMap lam a..Bethe.kMap lam b, g x := by
    intro a b hab ha hb h0
    have hsubI : Icc a b ⊆ Icc (-π) π := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
    refine intervalIntegral.integral_comp_mul_deriv''' (Bethe.continuous_kMap hlam).continuousOn
      (fun α _ => (Bethe.hasDerivAt_kMap hlam α).hasDerivWithinAt) ?_
      (by rw [uIcc_of_le hab]; exact hgInt.mono_set (by rintro _ ⟨α, hα, rfl⟩; exact Bethe.mapsTo_kMap hlam (hsubI hα)))
      (by rw [uIcc_of_le hab]; exact hqInt.mono_set hsubI)
    rw [min_eq_left hab, max_eq_right hab]
    rintro x ⟨α, hα, rfl⟩
    have hα0 : α ≠ 0 := fun h => h0 (h ▸ hα)
    have hx0 : Bethe.kMap lam α ≠ 0 := fun h => hα0 ((Bethe.strictMono_kMap hlam).injective (by rw [h, Bethe.kMap_zero]))
    have hPcont : ContinuousAt (fourierPPrime lam) α := by
      have hd1 := (cosh_sub_cos_pos hlam α).ne'
      have hd2 : 1 - Real.cos α ≠ 0 := by linarith [cos_lt_one ⟨ha.trans_lt hα.1, hα.2.trans_le hb⟩ hα0]
      exact (by fun_prop (disch := assumption) : ContinuousAt (fun t => (Real.sin t / (Real.cosh (2 * lam) - Real.cos t) -
        Real.sin t / (1 - Real.cos t)) / 2) α).congr (by filter_upwards [eventually_ne_nhds hα0] with t ht; simp [fourierPPrime, ht])
    have hP' : ContinuousAt (fourierPPrime lam) (Bethe.kInv lam (Bethe.kMap lam α)) := by rwa [Bethe.kInv_kMap hlam]
    have hEcont : ContinuousAt (fourierEllPrime lam) (Bethe.kMap lam α) :=
      ((hP'.comp (Bethe.continuous_kInv hlam).continuousAt).div
        ((Bethe.continuous_Xi hlam).continuousAt.comp (Bethe.continuous_kInv hlam).continuousAt)
        (Bethe.Xi_pos hlam _).ne').congr (by filter_upwards [eventually_ne_nhds hx0] with y hy; simp [fourierEllPrime, hy])
    exact (hEcont.mul (((Bethe.continuous_TcontFn hlam).comp (Bethe.continuous_kInv hlam)).continuousAt.div_const _)).continuousWithinAt
  have hsubL := hsub (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_pos]) (fun h => lt_irrefl _ h.2)
  have hsubR := hsub (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl (fun h => lt_irrefl _ h.1)
  rw [Bethe.kMap_neg_pi, Bethe.kMap_zero] at hsubL; rw [Bethe.kMap_zero, Bethe.kMap_pi] at hsubR
  have hsource_ae : (fun x => fourierEllPrime lam x * Bethe.tau (-Real.cosh lam) x) =ᵐ[volume.restrict (uIoc (-π) π)] g := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (Measure.ae_ne volume π)] with x hx hxπ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hx
    have hΔ : -Real.cosh lam < -1 := by linarith [Real.one_lt_cosh.mpr hlam.ne']
    have hlamEq : Bethe.lamOf (-Real.cosh lam) = lam := by unfold Bethe.lamOf; rw [neg_neg, Real.arcosh_cosh hlam.le]
    simp only [g, Bethe.tau_eq_tauCont hΔ ⟨hx.1, lt_of_le_of_ne hx.2 hxπ⟩, Bethe.tauCont, hlamEq]
  have hhalf : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc (-π) π) volume →
      IntervalIntegrable f volume (-π) 0 ∧ IntervalIntegrable f volume 0 π := fun hf =>
    ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
        (hf.mono_set fun x hx => ⟨hx.1, hx.2.trans Real.pi_pos.le⟩),
     (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
        (hf.mono_set fun x hx => ⟨(by linarith [Real.pi_pos] : -π ≤ 0).trans hx.1, hx.2⟩)⟩
  have hq_uIoc : (fun α => g (Bethe.kMap lam α) * Bethe.Xi lam α) =ᵐ[volume.restrict (uIoc (-π) π)]
      fun α => fourierPPrime lam α * (Bethe.TcontFn lam α / (2 * π)) := by
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    exact hq_ae.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  have hIntEq : ∫ x in (-π)..π, fourierEllPrime lam x * Bethe.tau (-Real.cosh lam) x =
      Real.log (1 + Real.exp (-2 * lam)) - Real.log 2 - 2 * S := by
    rw [intervalIntegral.integral_congr_ae_restrict hsource_ae,
      ← intervalIntegral.integral_add_adjacent_intervals (hhalf hgInt).1 (hhalf hgInt).2,
      ← hsubL, ← hsubR, intervalIntegral.integral_add_adjacent_intervals (hhalf hqInt).1 (hhalf hqInt).2,
      intervalIntegral.integral_congr_ae_restrict hq_uIoc,
      show (∫ α in (-π)..π, fourierPPrime lam α * (Bethe.TcontFn lam α / (2 * π))) =
        (∫ α in (-π)..π, fourierPPrime lam α * (-α / (2 * π))) + ∫ α in (-π)..π, fourierPPrime lam α * (Bethe.tauU lam α / (2 * π)) by
        rw [← intervalIntegral.integral_add hIntP_saw hIntP_U]
        exact intervalIntegral.integral_congr fun α _ => by simp [Bethe.TcontFn, add_div, mul_add],
      integral_fourierPPrime_mul_saw hlam, hU]; ring
  have hcosh_log : Real.log (abs (-Real.cosh lam)) = lam + Real.log (1 + Real.exp (-2 * lam)) - Real.log 2 := by
    have h1 : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [abs_neg, abs_of_pos (Real.cosh_pos lam),
      show Real.cosh lam = Real.exp lam * (1 + Real.exp (-2 * lam)) / 2 by
        rw [Real.cosh_eq, show Real.exp (-2 * lam) = Real.exp (-lam) * Real.exp (-lam) by rw [← Real.exp_add]; congr 1; ring]
        linear_combination -(Real.exp (-lam) / 2) * h1,
      Real.log_div (by positivity) two_ne_zero, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [hIntEq, hcosh_log]; ring

end PottsDiscontinuity
