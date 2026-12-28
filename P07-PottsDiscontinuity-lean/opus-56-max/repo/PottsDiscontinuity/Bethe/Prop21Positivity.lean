module

public import Mathlib
public import PottsDiscontinuity.Bethe.Prop21Rho

/-!
# Proposition 2.1: positivity of `ρ` and the uniform lower bound `m_ρ`

* `rho_pos`: `ρ_Δ(x) > 0` for every `Δ < -1` and every `x` (all terms of the sum in (2.1) are
  positive and `k' = Ξ_λ > 0`);
* `rho_uniform_lower_bound` (the constant `m_ρ > 0` used in Section 2.2, the infimum of `ρ`
  over `x ∈ [-π, π]` and `Δ ≤ Δ₀`): for `Δ₀ < -1` there is `m_ρ > 0`
  with `ρ_Δ(x) ≥ m_ρ` for all `Δ ≤ Δ₀` and `x ∈ [-π, π]`.  The proof splits at `λ = 3`: for
  `λ ≥ 3` the cosine series `R = 1/2 + ∑ cos(mα)/cosh(λ m)` gives `R ≥ 1/4`; for `λ₀ ≤ λ ≤ 3`
  only the term `j = 0` of the periodised sech is kept; and `k' = Ξ_λ ≤ (e^λ+1)/(e^λ-1) ≤
  (e^{λ₀}+1)/(e^{λ₀}-1)`;
* `rho_uniform_upper_bound`: for `Δ₀ < -1`, `ρ_Δ(x) ≤ M_ρ` for all `Δ ≤ Δ₀` (from `R ≤ 1/2 + 2/(e^λ-1)`
  and `k' = Ξ_λ ≥ (e^λ-1)/(e^λ+1)`).
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral

namespace PottsDiscontinuity.Bethe

/-! ### Positivity of `ρ` -/

theorem Rsech_pos {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : 0 < Rsech lam α := by
  unfold Rsech
  have  :=
    (summable_sech_periodic hlam α).tsum_pos (fun j => by positivity) 0 (by positivity)
  positivity

/-- **Strict positivity of `ρ`** (Proposition 2.1): `ρ_Δ(x) > 0`. -/
theorem rho_pos {Δ : ℝ} (hΔ : Δ < -1) (x : ℝ) : 0 < rho Δ x := by
  have hlam := lamOf_pos hΔ
  rw [rho_eq hΔ]
  have := Xi_pos hlam (kInv (lamOf Δ) x)
  have := Rsech_pos hlam (kInv (lamOf Δ) x)
  positivity

/-! ### The uniform lower bound for `Δ ≤ Δ₀ < -1` -/

/-- The cosine-series form of `R` gives `R ≥ 1/2 - 2/(e^λ - 1)`. -/
theorem Rsech_ge_half_sub {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    1 / 2 - 2 * Real.exp (-lam) / (1 - Real.exp (-lam)) ≤ Rsech lam α := by
  have hr : 0 < Real.exp (-lam) := Real.exp_pos _
  rw [Rsech_eq_trigSeries hlam]
  have hgeo : HasSum (fun n  => 2 * Real.exp (-lam) ^ (n + 1))
      (2 * Real.exp (-lam) / (1 - Real.exp (-lam))) := by
    have := (hasSum_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (2 * Real.exp (-lam))
    grind
  have hsum  :=
    (hasSum_trigTerm (summable_secCoeff hlam) summable_zero α).summable
  have h1 : |∑' n, trigTerm (secCoeff lam) (fun _ => 0) n α| ≤
      2 * Real.exp (-lam) / (1 - Real.exp (-lam)) := by
    calc |∑' n, trigTerm _ _ n α|
        ≤ ∑' n, |trigTerm _ _ n α| := by
          simpa  using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, 2 * Real.exp _ ^ (n + 1) :=
          hsum.abs.tsum_le_tsum (by
        grind [abs_trigTerm_le, secCoeff_le, secCoeff_pos]) hgeo.summable
      _ = 2 * Real.exp _ / (1 - Real.exp _) := hgeo.tsum_eq
  have h2 := neg_abs_le (∑' n, trigTerm (secCoeff lam) (fun _ => 0) n α)
  show 1 / 2 - 2 * Real.exp _ / (1 - Real.exp _) ≤
    1 / 2 + ∑' n, trigTerm _ (fun _ => 0) n α
  linarith


theorem exp_neg_three_le : Real.exp (-3) ≤ 1 / 9 := by
  have h1  := Real.exp_one_gt_d9
  have h2 : Real.exp (-3) = (Real.exp 1)⁻¹ ^ 3 := by
    simp_all [Real.exp_neg]
  rw [h2]
  have h4 : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
    rw [inv_eq_one_div]
    have : (27 / 10) ≤ Real.exp 1 := by linarith
    calc 1 / Real.exp 1 ≤ 1 / (27 / 10) := by gcongr
      _ = 10 / 27 := by norm_num
  calc (Real.exp 1)⁻¹ ^ 3 ≤ (10 / 27) ^ 3 := by gcongr
    _ ≤ 1 / 9 := by norm_num

/-- For `λ ≥ 3`, `R ≥ 1/4` (the cosine series has `∑ 1/cosh(λ m) ≤ 1/4`). -/
theorem Rsech_ge_quarter {lam : ℝ} (hlam : 3 ≤ lam) (α : ℝ) : 1 / 4 ≤ Rsech lam α := by
  have h := Rsech_ge_half_sub (by linarith) α
  have hq : Real.exp (-lam) ≤ 1 / 9 := by
    refine le_trans (by gcongr) exp_neg_three_le
  have hq0 : 0 < Real.exp (-lam) := Real.exp_pos _
  have h1 : 2 * Real.exp (-lam) / (1 - Real.exp (-lam)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- For `λ₀ ≤ λ ≤ 3`, `|α| ≤ π`: `R(α) ≥ (π/6) / cosh(π²/(2λ₀))` (keep only the term `j = 0`). -/
theorem Rsech_ge_of_le_three {lam lam0 : ℝ} (h0 : 0 < lam0) (h1 : lam0 ≤ lam) (h2 : lam ≤ 3)
    {α : ℝ} (hα : |α| ≤ π) :
    (π / 6) * (1 / Real.cosh (π ^ 2 / (2 * lam0))) ≤ Rsech lam α := by
  have hpi := Real.pi_pos
  have hl : 0 < lam := by linarith
  have hterm  :=
    (summable_sech_periodic hl α).le_tsum 0 fun j _ => by positivity
  have hc : Real.cosh (π * (2 * π * 0 + α) / (2 * lam)) ≤ Real.cosh (π ^ 2 / (2 * lam0)) := by
    rw [Real.cosh_le_cosh]
    have e : |π * α / (2 * lam)| = π * |α| / (2 * lam) := by
      grind [abs_of_pos]
    have e1 : π * |α| / (2 * lam) ≤ π * π / (2 * lam) := by gcongr
    have e2 : π * π / (2 * lam) ≤ π ^ 2 / (2 * lam0) := by
      rw [sq]
      gcongr
    grind
  have h3  :=
    one_div_le_one_div_of_le (Real.cosh_pos _) hc
  have h4 : π / 6 ≤ π / (2 * lam) := by
    apply div_le_div_of_nonneg_left hpi.le (by positivity); linarith
  calc π / 6 * (1 / Real.cosh _)
      ≤ π / (2 * lam) * (1 / Real.cosh _) := by gcongr
    _ ≤ π / (2 * lam) * ∑' j : ℤ, 1 / Real.cosh _ := by
        nlinarith

/-- The uniform lower bound for `R`: for `λ ≥ λ₀ > 0` and `|α| ≤ π`. -/
theorem Rsech_lower_bound {lam0 : ℝ} (h0 : 0 < lam0) {lam : ℝ} (h1 : lam0 ≤ lam) {α : ℝ}
    (hα : |α| ≤ π) :
    min (1 / 4) ((π / 6) * (1 / Real.cosh (π ^ 2 / (2 * lam0)))) ≤ Rsech lam α := by
  grind [min_le_left, Rsech_ge_quarter, min_le_right, Rsech_ge_of_le_three]

theorem Xi_le_exp_ratio {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Xi lam α ≤ (lam.exp + 1) / (lam.exp - 1) := by
  refine (Xi_bounds hlam α).2.trans (le_of_eq ?_)
  grind [Real.exp_pos, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]

theorem exp_ratio_mono {lam0 lam : ℝ} (h0 : 0 < lam0) (h : lam0 ≤ lam) :
    (lam.exp + 1) / (lam.exp - 1) ≤ (lam0.exp + 1) / (lam0.exp - 1) := by
  have hE0 : 1 < lam0.exp := by simp_all
  have hE  := Real.exp_le_exp.2 h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem lamOf_mono {Δ Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) (h : Δ ≤ Δ₀) : lamOf Δ₀ ≤ lamOf Δ := by
  have hΔ  := h.trans_lt hΔ₀
  have h1 := lamOf_pos hΔ
  have h3 := cosh_lamOf hΔ
  have h4 := cosh_lamOf hΔ₀
  have : Real.cosh (lamOf Δ₀) ≤ Real.cosh (lamOf Δ) := by linarith
  grind [Real.cosh_le_cosh]

/-- **Uniform lower bound** (the constant `m_ρ` of Section 2.2): for every `Δ₀ < -1` there is
`m_ρ > 0` with `ρ_Δ(x) ≥ m_ρ` for all `Δ ≤ Δ₀` and all `x ∈ [-π, π]`; an explicit constant is
given. -/
theorem rho_uniform_lower_bound {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ m : ℝ, 0 < m ∧ ∀ Δ : ℝ, Δ ≤ Δ₀ → ∀ x ∈ Icc (-π) π, m ≤ rho Δ x := by
  set lam0 := lamOf Δ₀ with hlam0
  have h0  := lamOf_pos hΔ₀
  have hE0 : 1 < lam0.exp := by simp_all
  set X0 := (lam0.exp + 1) / (lam0.exp - 1) with hX0
  set mR := min (1 / 4) ((π / 6) * (1 / Real.cosh _)) with hmR
  refine ⟨mR / (2 * π * X0), by positivity, fun Δ hΔ x hx => ?_⟩
  have hΔ1  := hΔ.trans_lt hΔ₀
  have hlam := lamOf_pos hΔ1
  have hle := lamOf_mono hΔ₀ hΔ
  have hα := kInv_mem_Icc hlam hx
  have habs : |kInv (lamOf Δ) x| ≤ π := by grind
  rw [rho_eq hΔ1]
  have hR := Rsech_lower_bound h0 hle habs
  have hX := Xi_pos hlam (kInv (lamOf Δ) x)
  have hXle : Xi _ (kInv (lamOf Δ) x) ≤ X0 :=
    (Xi_le_exp_ratio hlam _).trans (exp_ratio_mono h0 hle)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc mR * (2 * π * Xi _ _) ≤ Rsech _ _ * (2 * π * X0) := by
        have := Rsech_pos hlam (kInv (lamOf Δ) x)
        gcongr
    _ = _ := by ring


/-! ### A uniform upper bound -/

/-- The cosine-series form of `R` gives `R ≤ 1/2 + 2/(e^λ - 1)`. -/
theorem Rsech_le_half_add {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Rsech lam α ≤ 1 / 2 + 2 * Real.exp (-lam) / (1 - Real.exp (-lam)) := by
  have hr : 0 < Real.exp (-lam) := Real.exp_pos _
  rw [Rsech_eq_trigSeries hlam]
  have hgeo : HasSum (fun n  => 2 * Real.exp (-lam) ^ (n + 1))
      (2 * Real.exp (-lam) / (1 - Real.exp (-lam))) := by
    have := (hasSum_geometric_of_lt_one hr.le (by grind [Real.exp_lt_one_iff])).mul_left (2 * Real.exp (-lam))
    grind
  have hsum  :=
    (hasSum_trigTerm (summable_secCoeff hlam) summable_zero α).summable
  have h1 : |∑' n, trigTerm (secCoeff lam) (fun _ => 0) n α| ≤
      2 * Real.exp (-lam) / (1 - Real.exp (-lam)) := by
    calc |∑' n, trigTerm _ _ n α|
        ≤ ∑' n, |trigTerm _ _ n α| := by
          simpa  using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, 2 * Real.exp _ ^ (n + 1) :=
          hsum.abs.tsum_le_tsum (by
        grind [abs_trigTerm_le, secCoeff_le, secCoeff_pos]) hgeo.summable
      _ = 2 * Real.exp _ / (1 - Real.exp _) := hgeo.tsum_eq
  have h2 := le_abs_self (∑' n, trigTerm (secCoeff lam) (fun _ => 0) n α)
  show 1 / 2 + ∑' n, trigTerm _ (fun _ => 0) n α ≤
    1 / 2 + 2 * Real.exp _ / (1 - Real.exp _)
  linarith

theorem Xi_ge_exp_ratio {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    (lam.exp - 1) / (lam.exp + 1) ≤ Xi lam α := by
  refine le_trans (le_of_eq ?_) (Xi_bounds hlam α).1
  grind [Real.exp_pos, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]

theorem exp_ratio_mono' {lam0 lam : ℝ} (h0 : 0 < lam0) (h : lam0 ≤ lam) :
    (lam0.exp - 1) / (lam0.exp + 1) ≤ (lam.exp - 1) / (lam.exp + 1) := by
  have hE0 : 1 < lam0.exp := by simp_all
  have hE  := Real.exp_le_exp.2 h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Uniform upper bound**: for every `Δ₀ < -1` there is `M_ρ` with `ρ_Δ(x) ≤ M_ρ` for all
`Δ ≤ Δ₀` and all `x ∈ [-π, π]` (used for `ρ` bounded above uniformly in `Δ ≤ Δ₀`). -/
theorem rho_uniform_upper_bound {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ M : ℝ, ∀ Δ : ℝ, Δ ≤ Δ₀ → ∀ x : ℝ, rho Δ x ≤ M := by
  set lam0 := lamOf Δ₀ with hlam0
  have h0  := lamOf_pos hΔ₀
  have hE0 : 1 < lam0.exp := by simp_all
  have hq1 : Real.exp (-lam0) < 1 := by simp_all
  set Y0 := (lam0.exp - 1) / (lam0.exp + 1) with hY0
  set B := 1 / 2 + 2 * Real.exp (-lam0) / (1 - Real.exp _) with hB
  have hBpos : 0 < B := by
    positivity
  refine ⟨B / (2 * π * Y0), fun Δ hΔ x => ?_⟩
  have hΔ1  := hΔ.trans_lt hΔ₀
  have hlam := lamOf_pos hΔ1
  have hle := lamOf_mono hΔ₀ hΔ
  rw [rho_eq hΔ1]
  have hX := Xi_pos hlam (kInv (lamOf Δ) x)
  have hY : Y0 ≤ Xi _ (kInv (lamOf Δ) x) :=
    (exp_ratio_mono' h0 hle).trans (Xi_ge_exp_ratio hlam _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul ((Rsech_le_half_add hlam (kInv (lamOf Δ) x)).trans (by
      rw [hB]
      gcongr)) (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 2 * π))
    (by positivity) hBpos.le]

end PottsDiscontinuity.Bethe
