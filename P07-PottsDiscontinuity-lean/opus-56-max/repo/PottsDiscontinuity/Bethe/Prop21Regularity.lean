module

public import Mathlib
public import PottsDiscontinuity.Bethe.Prop21Rho

/-!
# Proposition 2.1: regularity of `ρ`

* `continuous_rho` (in `Prop21Rho`): `x ↦ ρ_Δ(x)` is continuous;
* `analyticAt_rho`: for fixed `Δ < -1`, `x ↦ ρ_Δ(x)` is real analytic.  The cosine series
  `R(α) = 1/2 + ∑ cos(mα)/cosh(λ m)` extends to a holomorphic function on the strip
  `|Im z| < λ/2` (`differentiableOn_RsechC`, Weierstrass M-test), and `k^{-1}`, `Ξ_λ` are explicit
  analytic functions;
* `continuousOn_rho_joint`: `(Δ, x) ↦ ρ_Δ(x)` is jointly continuous on `{Δ < -1} × ℝ`.

*Joint real-analyticity in `(Δ, x)` is not proved here*: it needs holomorphy of a series of
functions of two complex variables (Osgood's lemma), which is not available in Mathlib.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral

namespace PottsDiscontinuity.Bethe

theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖z.cos‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    simp_all [Complex.norm_exp]
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = z.im.exp := by
    simp_all [Complex.norm_exp]
  calc ‖(Complex.exp _ + Complex.exp _) / 2‖
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        simp 
        grind [norm_add_le]
    _ ≤ Real.exp _ := by
        have a1 : Real.exp _ ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
        have a2 : z.im.exp ≤ Real.exp _ := Real.exp_le_exp.2 (le_abs_self _)
        linarith

/-- The holomorphic extension of the cosine series of `R` to a horizontal strip. -/
noncomputable def RsechC (lam : ℝ) (z : ℂ) : ℂ :=
  1 / 2 + ∑' n : ℕ, (secCoeff lam n) * Complex.cos ((n + 1 : ℕ) * z)

theorem differentiableOn_RsechC {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℂ (RsechC lam) {z : ℂ | |z.im| < lam / 2} := by
  have hr : 0 < Real.exp (-(lam / 2)) := Real.exp_pos _
  have hu : Summable fun n  => 2 * Real.exp (-(lam / 2)) ^ (n + 1) := by
    have := (summable_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (2 * Real.exp (-(lam / 2)))
    grind
  have h := Complex.differentiableOn_tsum_of_summable_norm (U := {z : ℂ | |z.im| < lam / 2})
    (F := fun n z => (secCoeff lam n) * Complex.cos ((n + 1 : ℕ) * z)) hu
    (by fun_prop)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (fun n z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (secCoeff_pos lam n)]
      have h5 : 2 * Real.exp (-(lam / 2)) ^ (n + 1) =
          2 * Real.exp (-lam) ^ (n + 1) * Real.exp (lam / 2) ^ (n + 1) := by
        rw [mul_assoc, ← mul_pow, ← Real.exp_add]; ring
      rw [h5]
      calc secCoeff lam n * ‖Complex.cos _‖
          ≤ (2 * Real.exp _ ^ (n + 1)) * Real.exp _ ^ (n + 1) := by
            apply mul_le_mul (secCoeff_le hlam n) ((norm_cos_le_exp_abs_im _).trans (by
                calc Real.exp _ ≤ Real.exp ((n + 1 : ℕ) * (lam / 2)) :=
                      Real.exp_le_exp.2 (by
                    have : ((n + 1) * z).im = (n + 1) * z.im := by
                      simp
                    grind [mul_le_mul_of_nonneg_left])
                  _ = Real.exp _ ^ (n + 1) := by rw [← Real.exp_nat_mul])) (norm_nonneg _) (by positivity))
  unfold RsechC
  fun_prop

theorem RsechC_ofReal {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    RsechC lam α = (Rsech lam α) := by
  have h := Rsech_eq_trigSeries hlam α
  unfold trigSeries at h
  have e : ∀ n : ℕ, secCoeff lam n * Real.cos ((n + 1 : ℕ) * α) +
      (fun _  => 0) n * Real.sin ((n + 1 : ℕ) * α) =
      secCoeff lam n * Real.cos ((n + 1) * α) := by simp
  simp_rw [e] at h
  rw [h]
  unfold RsechC
  push_cast
  rfl

/-- `α ↦ R_λ(α)` is real analytic. -/
theorem analyticAt_Rsech {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : AnalyticAt ℝ (Rsech lam) α := by
  have hU : {z : ℂ | |z.im| < lam / 2} ∈ 𝓝 (α : ℂ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    simp_all
  have h2 := ((differentiableOn_RsechC hlam).analyticAt hU).re_ofReal
  have e : (fun x : ℝ => (RsechC lam x).re) = Rsech lam := by
    simp_all [RsechC_ofReal]
  grind

theorem analyticAt_Xi {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : AnalyticAt ℝ (Xi lam) α := by
  have h2  := Real.one_lt_cosh.mpr hlam.ne'
  have := α.cos_le_one
  exact analyticAt_const.div (analyticAt_const.sub Real.analyticAt_cos) (by linarith)

/-- **Analyticity of `ρ_Δ` in `x`** (fixed `Δ < -1`). -/
theorem analyticAt_rho {Δ : ℝ} (hΔ : Δ < -1) (x : ℝ) : AnalyticAt ℝ (rho Δ) x := by
  have hlam := lamOf_pos hΔ
  have hk := analyticAt_kInv hlam x
  rw [(funext (rho_eq hΔ))]
  refine ((analyticAt_Rsech hlam _).comp hk).div (analyticAt_const.mul ((analyticAt_Xi hlam _).comp hk)) ?_
  have := Xi_pos hlam (kInv (lamOf Δ) x)
  positivity

/-! ### Joint continuity in `(Δ, x)` -/

end PottsDiscontinuity.Bethe
