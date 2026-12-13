/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.UnreflectedA
public import DOZZ.FourPoint.BPZ.StructureConstantAnalytic

@[expose] public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- On the unreflected domain all ten Gamma arguments of the coefficient ratio are positive. -/
theorem bpz_gauss_args_pos {γ t α₂ α₃ : ℝ} (hγ : 0 < γ) (hlo : γ / 2 < t)
    (hhi : t < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + γ / 2 < t + α₂ + α₃) :
    let a := gaussParameterA γ (γ / 2) t α₂ α₃
    let b := gaussParameterB γ (γ / 2) t α₂ α₃
    let c := gaussParameterC γ (γ / 2) t
    0 < c ∧ 0 < 1 - a ∧ 0 < 1 - b ∧ 0 < a - c + 1 ∧ 0 < b - c + 1 ∧ 0 < 2 - c ∧
      0 < c - a ∧ 0 < c - b ∧ 0 < a ∧ 0 < b := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
  have ht2 : γ * t < 2 := by have := mul_lt_mul_of_pos_left hhi hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; exact this
  have ht1 : γ ^ 2 / 2 < γ * t := by nlinarith [mul_lt_mul_of_pos_left hlo hγ]
  have hsum : 2 * (γ * Q γ) + γ ^ 2 / 2 < γ * (t + α₂ + α₃) := by nlinarith [mul_lt_mul_of_pos_left hs hγ]
  have hα₂' := mul_lt_mul_of_pos_left hα₂ hγ
  have hα₃' := mul_lt_mul_of_pos_left hα₃ hγ
  have hα₂'' := mul_lt_mul_of_pos_left (show γ < α₂ by rw [hQ] at hs hα₃; linarith) hγ
  have hα₃'' := mul_lt_mul_of_pos_left (show γ < α₃ by rw [hQ] at hs hα₂; linarith) hγ
  have hγsq : γ ^ 2 < 4 := by linarith only [hα₂'', hα₂', hγQ]
  dsimp only [gaussParameterA, gaussParameterB, gaussParameterC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hγQ, ht2, ht1, hsum, hα₂', hα₃', hα₂'', hα₃'', hγsq, sq_nonneg γ, hγ]

/-- **The shift relation for `γ² < 2`.** -/
theorem bpz_shift_small_gamma {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγsq : γ ^ 2 < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ t : ℝ, γ / 2 < t → t < 2 / γ → 2 * Q γ + γ / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) t α₂ α₃ z =
        structureConstant P M γ μ (t - γ / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ (γ / 2) t α₂ α₃)
              (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  have hγ2 : γ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two (by linarith only [hγsq])
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  let J : Set ℝ := {t | γ / 2 < t ∧ t < 2 / γ ∧ 2 * Q γ + γ / 2 < t + α₂ + α₃}
  have hJc : IsPreconnected J :=
    (⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1, by linarith [hx.2.2, hz.1]⟩⟩ : J.OrdConnected).isPreconnected
  have hES (t s : ℝ) (hts : s < Q γ) (hsum : 2 * Q γ < s + α₂ + α₃) :
      ExtendedSeiberg3 γ s α₂ α₃ ∧ 0 < sExp γ s α₂ α₃ := by
    have hsE : 0 < sExp γ s α₂ α₃ := div_pos (by linarith) hγ
    have hmin : 0 < min (4 / γ ^ 2) (min (2 / γ * (Q γ - s)) (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃)))) :=
      lt_min (by positivity) (lt_min (mul_pos (by positivity) (by linarith))
        (lt_min (mul_pos (by positivity) (by linarith)) (mul_pos (by positivity) (by linarith))))
    exact ⟨⟨hts, hα₂, hα₃, by linarith⟩, hsE⟩
  have hL : AnalyticOnNhd ℝ (fun t => gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
      (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
        structureConstant P M γ μ (t - γ / 2) α₂ α₃) J := fun t ⟨hlo, hhi, hst⟩ => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := bpz_gauss_args_pos hγ hlo hhi hα₂ hα₃ hst
    obtain ⟨hE, hS⟩ := hES t (t - γ / 2) (by rw [hQ]; linarith) (by linarith)
    exact (bpz_analyticAt_gaussCoefficientRatio (by unfold gaussParameterA; fun_prop)
      (by unfold gaussParameterB; fun_prop) (by unfold gaussParameterC; fun_prop)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mul
      ((bpz_analyticAt_structureConstant P X hX M γ μ hγ hγ2 hμ hM hE hS).comp (f := fun t => t - γ / 2) (by fun_prop))
  have hR : AnalyticOnNhd ℝ (fun t => -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * t)).re *
      structureConstant P M γ μ (t + γ / 2) α₂ α₃) J := fun t ⟨hlo, hhi, hst⟩ => by
    have hγt1 : γ * t / 2 < 1 := by have := mul_lt_mul_of_pos_left hhi hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; linarith
    have hγt0 : γ ^ 2 / 4 < γ * t / 2 := by nlinarith [mul_lt_mul_of_pos_left hlo hγ]
    have hnotZ (x : ℝ) (k : ℤ) (h1 : (k : ℝ) < x) (h2 : x < k + 1) : ∀ n : ℤ, x ≠ n := fun n hn => by
      rw [hn] at h1 h2; have : k < n := by exact_mod_cast h1
      have : n < k + 1 := by exact_mod_cast h2
      omega
    have hPGC := bpz_analyticAt_re_planarGaussConstant (k := fun _ => γ ^ 2 / 2) (β := fun t => γ * t) (x₀ := t)
      analyticAt_const (by fun_prop)
      (by simpa [mul_div_assoc] using hnotZ (γ * t / 2) 0 (by nlinarith [sq_nonneg γ, hγ]) (by linarith))
      (by simpa using hnotZ (-(γ ^ 2 / 2) / 2) (-1) (by push_cast; linarith) (by push_cast; nlinarith [sq_pos_of_pos hγ]))
      (by simpa [mul_div_assoc] using hnotZ (2 - γ * t / 2 + γ ^ 2 / 2 / 2) 1
        (by push_cast; nlinarith [sq_pos_of_pos hγ]) (by push_cast; linarith))
    obtain ⟨hE, hS⟩ := hES t (t + γ / 2) (by rw [hQ]; linarith) (by linarith)
    exact (analyticAt_const.mul hPGC).mul
      ((bpz_analyticAt_structureConstant P X hX M γ μ hγ hγ2 hμ hM hE hS).comp (f := fun t => t + γ / 2) (by fun_prop))
  let lo : ℝ := max (γ / 2 + 1 / γ) (2 * Q γ + γ / 2 - α₂ - α₃)
  have hlo2 : lo < 2 / γ := max_lt
    (by rw [show γ / 2 + 1 / γ = (γ ^ 2 + 2) / (2 * γ) by field_simp, show 2 / γ = 4 / (2 * γ) by field_simp; ring]
        exact div_lt_div_of_pos_right (by linarith) (by positivity))
    (by linarith)
  let t₀ : ℝ := (lo + 2 / γ) / 2
  have hKRV : ∀ t, lo < t → t < 2 / γ → t ∈ J ∧ γ / 2 + 1 / γ < t := fun t h1 h2 => by
    have hA : γ / 2 + 1 / γ ≤ lo := le_max_left _ _
    have hB : 2 * Q γ + γ / 2 - α₂ - α₃ ≤ lo := le_max_right _ _
    have : 0 < 1 / γ := by positivity
    exact ⟨⟨by linarith, h2, by linarith⟩, by linarith⟩
  have hev : (fun t => gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
      (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
        structureConstant P M γ μ (t - γ / 2) α₂ α₃) =ᶠ[𝓝 t₀]
      fun t => -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * t)).re *
        structureConstant P M γ μ (t + γ / 2) α₂ α₃ := by
    filter_upwards [Ioo_mem_nhds (show lo < t₀ by dsimp [t₀]; linarith) (show t₀ < 2 / γ by dsimp [t₀]; linarith)] with t ht
    obtain ⟨htJ, htK⟩ := hKRV t ht.1 ht.2
    exact bpz_shift_restricted hH P X M γ μ t α₂ α₃ hγ hγsq hμ htK htJ.2.1 hα₂ hα₃ htJ.2.2 hX hM
      (hdiag t htJ.1 htJ.2.1 htJ.2.2)
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hJc (hKRV t₀ (by dsimp [t₀]; linarith) (by dsimp [t₀]; linarith)).1 hev ⟨hαlo, hαhi, hs⟩

end DOZZ.Proofs
