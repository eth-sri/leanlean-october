module

public import Mathlib
public import PottsDiscontinuity.Bethe.FourierSaw
public import PottsDiscontinuity.Bethe.Prop21Rho

/-!
# Proposition 2.1 for `τ`: the explicit solution of (cOE_Δ) and its uniqueness

Source: arXiv:1611.09877v2, Proposition 2.1 and its proof (§2.1), with the Fourier computations of
§4 (`T̂(m) = ((-1)^m/(i m)) tanh(λ|m|)`, `Ψ̂(m) = ((-1)^m/(i m))(1 - Ξ̂_{2λ}(m))`).

**End-point convention.**  The series in (2.1),
`τ(x) = ∑_{m>0} (-1)^m/(π m) tanh(λ m) sin(m α)`, is not absolutely summable and is interpreted as
the limit of its partial sums (`tauPartial`, `tauSeries`, `tau`).  For `|α| < π` the limit exists and
equals `T(α)/(2π)`, where `T = -α + U_λ` (`tendsto_tauPartial`, `tau_eq_tauCont`).  At `α = ±π` all
terms vanish, so the *literal* series is `0` there (`tau_pi`, `tau_neg_pi`), while the continuous
solution has `τ_c(±π) = ∓1/2` (`tauCont_pi`, `tauCont_neg_pi`).  Consequently the literal `τ`
solves (cOE) on `(-π, π)` (`tau_cOE_on_Ioo`) but not at the end points (`tau_not_cOE_pi`); the
continuous representative `tauCont` solves (cOE) on all of `[-π, π]` (`tauCont_isCOESolution`),
and uniqueness holds in `L²` (`eq_tauCont_of_isCOESolution_of_integrableOn`), i.e. up to a null set.

* `TcontFn_add_xiConv`: `T + (1/2π) Ξ_{2λ} * T = Ψ`, i.e. (cOE'), for `T = -α + U_λ`;
* `tauU_add_xiConv`: `U + (1/2π) Ξ_{2λ} * U = -2 sawS(2λ)`, from the Poisson action on the sine
  series and `1 - tanh x = e^{-x}/cosh x`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral

namespace PottsDiscontinuity.Bethe

/-- Coefficients of the smooth periodic part `U` of `T`: `u_n = 2(-1)^n (1 - tanh(λ(n+1)))/(n+1)`. -/
noncomputable def tauCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  2 * (-1) ^ n * (1 - Real.tanh (lam * (n + 1 : ℕ))) / (n + 1)

/-- `U_λ(α) = ∑_{n≥0} u_n sin((n+1)α)`, absolutely convergent. -/
noncomputable def tauU (lam α : ℝ) : ℝ := trigSeries 0 (fun _ => 0) (tauCoeff lam) α

/-- `T(α) = 2π τ(k(α))` for the continuous representative: `T(α) = -α + U_λ(α)`. -/
noncomputable def TcontFn (lam α : ℝ) : ℝ := -α + tauU lam α

/-- The continuous representative of `τ`: `τ_c(x) = T(k^{-1}(x))/(2π)`; it equals the series
(2.1) for `|x| < π` and takes the values `∓1/2` at `x = ±π`. -/
noncomputable def tauCont (Δ x : ℝ) : ℝ :=
  TcontFn (lamOf Δ) (kInv (lamOf Δ) x) / (2 * π)

theorem one_sub_tanh_eq (x : ℝ) : 1 - x.tanh = Real.exp (-x) / x.cosh := by
  grind [Real.tanh_eq_sinh_div_cosh, Real.cosh_pos, Real.cosh_sub_sinh]

theorem one_sub_tanh_eq_mul_secCoeff (lam : ℝ) (n : ℕ) :
    1 - Real.tanh (lam * (n + 1 : ℕ)) = Real.exp (-lam) ^ (n + 1) * secCoeff lam n := by
  rw [one_sub_tanh_eq]
  unfold secCoeff
  have h2 : Real.exp (-lam) ^ (n + 1) = Real.exp (-(lam * (n + 1 : ℕ))) := by
    rw [← Real.exp_nat_mul]; ring
  grind

theorem secCoeff_le_one (lam : ℝ) (n : ℕ) : secCoeff lam n ≤ 1 := by
  unfold secCoeff
  rw [div_le_one (Real.cosh_pos _)]
  simp

theorem abs_tauCoeff_le (lam : ℝ) (n : ℕ) :
    |tauCoeff lam n| ≤ 2 * Real.exp (-lam) ^ (n + 1) := by
  have hq : 0 < Real.exp (-lam) ^ (n + 1) := by positivity
  have h1 := one_sub_tanh_eq_mul_secCoeff lam n
  have h2 := secCoeff_pos lam n
  have h3 := secCoeff_le_one lam n
  unfold tauCoeff
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hn, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos two_pos, abs_of_nonneg (by
      nlinarith), div_le_iff₀ hn] 
  nlinarith

theorem summable_tauCoeff {lam : ℝ} (hlam : 0 < lam) : Summable (tauCoeff lam) := by
  have hr : 0 < Real.exp (-lam) := Real.exp_pos _
  have hs : Summable fun n  => 2 * Real.exp (-lam) ^ (n + 1) := by
    have := (summable_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (2 * Real.exp (-lam))
    grind
  grind [Summable.of_norm_bounded, Real.norm_eq_abs, abs_tauCoeff_le]

theorem continuous_tauU {lam : ℝ} (hlam : 0 < lam) : Continuous (tauU lam) :=
  continuous_trigSeries summable_zero (summable_tauCoeff hlam) 0

theorem continuous_TcontFn {lam : ℝ} (hlam : 0 < lam) : Continuous (TcontFn lam) :=
  continuous_neg.add (continuous_tauU hlam)

/-- `(1 + e^{-2λ(n+1)}) u_n = -4 (-1)^{n+1} e^{-2λ(n+1)}/(n+1)`. -/
theorem one_add_mul_tauCoeff {lam : ℝ} (n : ℕ) :
    (1 + Real.exp (-(2 * lam)) ^ (n + 1)) * tauCoeff lam n =
      -(2 * (2 * (-1) ^ (n + 1) * Real.exp (-(2 * lam)) ^ (n + 1) / (n + 1))) := by
  have h1 := one_sub_tanh_eq_mul_secCoeff lam n
  have h2 := one_add_exp_two_mul_div_cosh (lam := lam) n
  have h3 : Real.exp (-(2 * lam)) ^ (n + 1) = Real.exp (-lam) ^ (n + 1) * Real.exp (-lam) ^ (n + 1) := by
    have e : Real.exp (-(2 * lam)) = Real.exp (-lam) * Real.exp (-lam) := by
      rw [← Real.exp_add]; ring
    grind [mul_pow]
  grind [tauCoeff]

/-- `U + (1/2π) Ξ_{2λ} * U = -2 sawS(2λ)`. -/
theorem tauU_add_xiConv {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    tauU lam α + xiConv (2 * lam) (tauU lam) α = -2 * sawS (2 * lam) α := by
  have hlam2 : 0 < 2 * lam := by linarith
  have hr1 : Real.exp (-(2 * lam)) < 1 := by simp_all
  have hu := summable_tauCoeff hlam
  have hz : Summable fun _ : ℕ => (0 : ℝ) := summable_zero
  have hX  :=
    xiConv_trigSeries hlam2 hz hu 0 α
  have hz2 : Summable fun n  => Real.exp (-(2 * lam)) ^ (n + 1) * 0 := by simp
  have h3 := (hasSum_trigTerm hz hu α).add (hasSum_trigTerm hz2 (summable_pow_succ_mul hu (Real.exp_pos _).le hr1.le) α)
  have e1 : tauU lam α = 0 + ∑' n, trigTerm (fun _ => 0) _ n α := rfl
  have e2 : xiConv (2 * lam) (tauU lam) α = 0 +
      ∑' n, trigTerm (fun n => Real.exp (-(2 * lam)) ^ (n + 1) * 0)
        (fun n => Real.exp (-(2 * lam)) ^ (n + 1) * tauCoeff lam n) n α := by
    assumption
  have h5 : (fun n => trigTerm (fun _ => 0) (tauCoeff lam) n α +
      trigTerm (fun n => Real.exp (-(2 * lam)) ^ (n + 1) * 0)
        (fun n => Real.exp (-(2 * lam)) ^ (n + 1) * tauCoeff lam n) n α) =
      fun n  => -2 * (2 * (-1) ^ (n + 1) * Real.exp (-(2 * lam)) ^ (n + 1) / (n + 1) *
        Real.sin ((n + 1 : ℕ) * α)) := by
    grind [trigTerm, one_add_mul_tauCoeff]
  rw [h5] at h3
  have h6 := h3.unique ((hasSum_xiConv_neg_id hlam2 α).mul_left _)
  grind [xiConv_neg_id]

/-- The key identity of the existence half for `τ`: `T + (1/2π) Ξ_{2λ} * T = Ψ`
(equation (cOE') of the source) for `T = -α + U_λ`. -/
theorem TcontFn_add_xiConv {Δ : ℝ} (hΔ : Δ < -1) (α : ℝ) :
    TcontFn (lamOf Δ) α + xiConv (2 * lamOf Δ) (TcontFn (lamOf Δ)) α = PsiFn Δ α := by
  have hlam := lamOf_pos hΔ
  have hlam2 : 0 < 2 * lamOf Δ := by linarith
  have hfun : TcontFn _ = fun β => -β + tauU (lamOf Δ) β := rfl
  rw [hfun, xiConv_add hlam2 (continuous_neg.intervalIntegrable _ _) ((continuous_tauU hlam).intervalIntegrable _ _), xiConv_neg_id hlam2, PsiFn_eq_neg_sub_sawS hΔ]
  grind [tauU_add_xiConv]

theorem Ttrans_tauCont {Δ : ℝ} (hΔ : Δ < -1) :
    Ttrans Δ (tauCont Δ) = TcontFn (lamOf Δ) := by
  grind [lamOf_pos, Real.pi_pos, Ttrans, tauCont, kInv_kMap]

/-- **Proposition 2.1, existence for `τ`**: the continuous representative `τ_c` of `τ` solves
(cOE_Δ) at every `x ∈ [-π, π]`, including the end points (where `τ_c(±π) = ∓1/2`). -/
theorem tauCont_isCOESolution {Δ : ℝ} (hΔ : Δ < -1) : IsCOESolution Δ (tauCont Δ) := by
  simp_all [isCOESolution_iff, Ttrans_tauCont, TcontFn_add_xiConv]

theorem continuous_tauCont {Δ : ℝ} (hΔ : Δ < -1) : Continuous (tauCont Δ) := by
  have hlam := lamOf_pos hΔ
  exact ((continuous_TcontFn hlam).comp (continuous_kInv hlam)).div_const _

/-- **Proposition 2.1, uniqueness for `τ`** (integrable version): every integrable solution of
(cOE_Δ) on `[-π, π]` coincides with `τ_c` at every point of `[-π, π]`. -/
theorem eq_tauCont_of_isCOESolution_of_integrableOn {Δ : ℝ} (hΔ : Δ < -1) {τ' : ℝ → ℝ}
    (hτ' : IntegrableOn τ' (Icc (-π) π) volume) (h : IsCOESolution Δ τ') :
    ∀ x ∈ Icc (-π) π, τ' x = tauCont Δ x := by
  have hlam := lamOf_pos hΔ
  have hlam2 : 0 < 2 * lamOf Δ := by linarith
  have hpi := Real.pi_pos
  have hT'eq := (isCOESolution_iff hΔ τ').1 h
  have hTeq := (isCOESolution_iff hΔ _).1 (tauCont_isCOESolution hΔ)
  have hTrho  := Ttrans_tauCont hΔ
  rw [hTrho] at hTeq
  have hT'int : IntegrableOn (Ttrans Δ τ') (Icc (-π) π) volume := (integrableOn_comp_kMap_of_Xi hlam hτ').const_mul (2 * π)
  have hT'ii := intervalIntegrable_of_integrableOn_Icc hT'int
  have hTii : IntervalIntegrable _ volume (-π) π :=
    (continuous_TcontFn hlam).intervalIntegrable _ _
  have hD0 := eq_zero_of_eq_neg_xiConv hlam2 (hT'ii.sub hTii) (by
      grind [xiConv_sub])
  intro x hx
  have h3 := h x hx
  have h4 := tauCont_isCOESolution hΔ x hx
  have h5 : cOEop Δ τ' x = cOEop Δ (tauCont Δ) x := by
    unfold cOEop
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    refine integral_congr_ae ?_
    filter_upwards [(by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact ae_eq_of_comp_kMap hlam hτ' (integrableOn_Icc_of_continuous (continuous_tauCont hΔ)) (by
              have h1 : ∀ᵐ β ∂(volume.restrict (Icc (-π) π)),
                  Ttrans Δ τ' β - TcontFn (lamOf Δ) β = 0 := by
                rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
                exact hD0
              filter_upwards [h1] with β hβ
              have : Ttrans Δ τ' β = Ttrans Δ (tauCont Δ) β := by
                rw [hTrho]; linarith
              grind [Ttrans]))] with y hy
    grind
  grind

/-! ### The literal series (2.1) for `τ` -/

theorem abs_kInv_lt {Δ : ℝ} (hΔ : Δ < -1) {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    |kInv (lamOf Δ) x| < π := by
  grind [lamOf_pos, kInv_mem_Icc, kMap_kInv, lt_of_le_of_ne, kMap_neg_pi, kMap_pi]

end PottsDiscontinuity.Bethe
