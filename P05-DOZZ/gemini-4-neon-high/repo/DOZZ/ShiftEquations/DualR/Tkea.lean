/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.DualR.StarGSegment
public import DOZZ.ShiftEquations.DualR.ReflectedShiftFull
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Rbar.Continuation
import DOZZ.Brownian.Reflection.RtheorAnalytic

/-! # The crossed second dual seed near `(γ/2, γ/2, Q - γ/2)` -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **The crossed second dual seed (`TKEA`).** -/
theorem tkea {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hShiftGluing : ∀ η : ℝ, (0 < η ∧ Q γ - 2 * η > γ) → ∀ α₂ α₃ : ℝ,
      (Q γ - η < α₂ ∧ α₂ < Q γ) → (Q γ - η < α₃ ∧ α₃ < Q γ) →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) = (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (α₂ : ℂ) (α₃ : ℂ) *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    {θ η : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4) (hη₁ : 0 < η) (hη₂ : η < γ / 2)
    (hη₃ : η < 4 / γ - γ)
    (hRe : AnalyticAt ℂ R ((γ / 2 - θ : ℝ) : ℂ)) (hRx : AnalyticAt ℂ R ((Q γ + θ : ℝ) : ℂ))
    (hRa : AnalyticAt ℂ R ((γ / 2 + η : ℝ) : ℂ))
    (hg₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ))) :
    R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) *
        (structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ) : ℂ) =
      dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) *
        R ((γ / 2 + η : ℝ) : ℂ) *
          (structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ) : ℂ) := by
  have hγh : γ / 2 < 2 / γ := (div_lt_div_iff₀ (by norm_num) hγ).mpr (mul_self_lt_mul_self hγ.le hγ2)
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  let σ : ℝ := min (γ / 12) ((4 / γ - γ) / 16)
  have hσ₀ : 0 < σ := lt_min (by linarith) (by linarith)
  have hσ₁ : σ ≤ γ / 12 := min_le_left _ _
  have hσ₂ : σ ≤ (4 / γ - γ) / 16 := min_le_right _ _
  obtain ⟨es, hes, hRes, hgS1⟩ : ∃ e₁ : ℝ, e₁ ∈ Ioo (γ / 2 + σ / 2) (γ / 2 + σ) ∧
      AnalyticAt ℂ R (e₁ : ℂ) ∧ AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (e₁ : ℂ)) := by
    let z₀ : ℝ := γ / 2 + 3 * σ / 4
    have ev1 := eventually_analyticAt_affine (hRm _ (ofReal_mem_horizontalStrip hhR z₀)) (a := 1) one_ne_zero
    have ev2 := eventually_analyticAt_affine (Meromorphic.Gamma (dualArg₁ γ (z₀ : ℂ)))
      (a := 2 / (γ : ℂ)) (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'))
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((ev1.and ev2).and (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : -(σ / 4) < 0) (by linarith)))).exists
    exact ⟨z₀ + u, ⟨by dsimp [z₀]; linarith [hu3.1], by dsimp [z₀]; linarith [hu3.2]⟩,
      by simpa using hu1, by convert hu2 using 1; unfold dualArg₁; push_cast; ring⟩
  obtain ⟨as, has, hRas⟩ : ∃ a₁ : ℝ, a₁ ∈ Ioo (γ / 2 + 3 * σ) (γ / 2 + 4 * σ) ∧ AnalyticAt ℂ R (a₁ : ℂ) := by
    let z₀ : ℝ := γ / 2 + 7 * σ / 2
    obtain ⟨u, hu1, hu2⟩ := ((eventually_analyticAt_affine (hRm _ (ofReal_mem_horizontalStrip hhR z₀)) (a := 1) one_ne_zero).and
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : -(σ / 2) < 0) (by linarith)))).exists
    exact ⟨z₀ + u, ⟨by dsimp [z₀]; linarith [hu2.1], by dsimp [z₀]; linarith [hu2.2]⟩, by simpa using hu1⟩
  have hS : (ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ) ∧
        ExtendedSeiberg3 γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ) ∧
        ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ)) ∧
      (AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (sExp γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (as : ℂ)) ∧
        AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (es : ℂ) (as : ℂ) ((2 / γ + σ : ℝ) : ℂ)) ∧
        AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (es : ℂ) (as : ℂ) ((2 / γ + σ : ℝ) : ℂ)) ∧
        ShiftCoeffGood γ (((2 * Q γ - es - 2 / γ : ℝ) : ℂ) - γ / 2) as ((2 / γ + σ : ℝ) : ℂ)) := by
    have e₃ : -2 / γ ^ 2 - (es - as - (2 / γ + σ)) / γ = (as + σ - es) / γ := by field_simp; ring
    have e₄ : 1 + 2 / γ ^ 2 - (es - as + (2 / γ + σ)) / γ = 1 + (as - es - σ) / γ := by field_simp; ring
    have e₂ : 2 + 4 / γ ^ 2 - 2 * as / γ = 4 / γ ^ 2 + 2 * (γ - as) / γ := by field_simp; ring
    set k := 2 / γ with hk
    have hQ' : 2 * Q γ = 2 * k + γ := by rw [show Q γ = 2 / γ + γ / 2 from rfl]; ring
    have hγh' : γ < 2 * k := by linarith only [hγh]
    have hσ₁' : 12 * σ ≤ γ := by linarith only [hσ₁]
    have hσ₂' : 16 * σ ≤ 2 * k - γ := by rw [h42] at hσ₂; linarith only [hσ₂]
    have hes₁' : γ + σ < 2 * es := by linarith only [hes.1]
    have hes₂' : 2 * es < γ + 2 * σ := by linarith only [hes.2]
    have has₁' : γ + 6 * σ < 2 * as := by linarith only [has.1]
    have has₂' : 2 * as < γ + 8 * σ := by linarith only [has.2]
    clear_value k; clear hγh hσ₁ hσ₂ hes has hk
    refine ⟨⟨extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith),
      extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith),
      extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith)⟩,
      analyticAt_Gamma_ofReal_pos (div_pos (by linarith) hγ),
      analyticAt_Gamma_ofReal_neg_one_lt (by unfold sExp; rw [lt_div_iff₀ hγ]; linarith) (div_neg_of_neg_of_pos (by linarith) hγ),
      analyticAt_Gamma_ofReal_neg_one_lt (by unfold sExp; rw [lt_div_iff₀ hγ]; linarith) (div_neg_of_neg_of_pos (by linarith) hγ),
      by rw [dualArg₂_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₂]; have : 0 < 2 * (γ - as) / γ := div_pos (by linarith) hγ; positivity,
      by rw [one_sub_dualArg₃_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₃]; exact div_pos (by linarith) hγ,
      by rw [one_sub_dualArg₄_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₄]; linarith [div_pos (by linarith : 0 < as - es - σ) hγ],
      shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩
  have hP : (ExtendedSeiberg3 γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ) ∧
        ExtendedSeiberg3 γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ) ∧
        ExtendedSeiberg3 γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ)) ∧
      (AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (sExp γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ) : ℂ) ∧
        AnalyticAt ℂ Complex.Gamma (dualArg₂ γ ((γ / 2 + η : ℝ) : ℂ)) ∧
        AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ)) ∧
        AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ)) ∧
        ShiftCoeffGood γ (((2 * Q γ - (γ / 2 - θ) - 2 / γ : ℝ) : ℂ) - γ / 2) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ)) := by
    have e₃ : -2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) - (2 / γ + θ)) / γ = (2 * θ + η) / γ := by field_simp; ring
    have e₄ : 1 + 2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) + (2 / γ + θ)) / γ = 1 + η / γ := by field_simp; ring
    have e₂ : 2 + 4 / γ ^ 2 - 2 * (γ / 2 + η) / γ = 4 / γ ^ 2 + 2 * (γ / 2 - η) / γ := by field_simp; ring
    set k := 2 / γ with hk
    have hQ' : 2 * Q γ = 2 * k + γ := by rw [show Q γ = 2 / γ + γ / 2 from rfl]; ring
    have hγh' : γ < 2 * k := by linarith only [hγh]
    have hθ₂' : 4 * θ < γ := by linarith only [hθ₂]
    have hη₂' : 2 * η < γ := by linarith only [hη₂]
    have hη₃' : η < 2 * k - γ := by rw [h42] at hη₃; exact hη₃
    clear_value k; clear hγh hθ₂ hη₂ hη₃ hk
    refine ⟨⟨extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith),
      extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith),
      extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by rw [h42]; linarith) (by linarith) (by linarith) (by linarith)⟩,
      analyticAt_Gamma_ofReal_neg_one_lt (by unfold sExp; rw [lt_div_iff₀ hγ]; linarith) (div_neg_of_neg_of_pos (by linarith) hγ),
      analyticAt_Gamma_ofReal_neg_one_lt (by unfold sExp; rw [lt_div_iff₀ hγ]; linarith) (div_neg_of_neg_of_pos (by linarith) hγ),
      analyticAt_Gamma_ofReal_pos (div_pos (by linarith) hγ),
      by rw [dualArg₂_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₂]; have : 0 < 2 * (γ / 2 - η) / γ := div_pos (by linarith) hγ; positivity,
      by rw [one_sub_dualArg₃_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₃]; exact div_pos (by linarith) hγ,
      by rw [one_sub_dualArg₄_ofReal]; refine analyticAt_Gamma_ofReal_pos ?_; rw [e₄]; linarith [div_pos hη₁ hγ],
      shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩
  have hxf : 2 * Q γ - (γ / 2 - θ) - 2 / γ = Q γ + θ := by rw [show Q γ = 2 / γ + γ / 2 from rfl]; ring
  have key := starG_segment P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv
    hS.1.1 hS.1.2.1 hS.1.2.2 hRes hRas hS.2.1 hS.2.2.1 hS.2.2.2.1 hgS1 hS.2.2.2.2.1
    (by exact_mod_cast hS.2.2.2.2.2.1) (by exact_mod_cast hS.2.2.2.2.2.2.1) (by exact_mod_cast hS.2.2.2.2.2.2.2)
    hP.1.1 hP.1.2.1 hRe hRa hP.2.1 hP.2.2.1 hg₁ hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2
  have hrefl := reflectedShift_full P X M hγ hγ2 hμ hX hM hShiftGluing hhR hRm hBR hRv
    (x := 2 * Q γ - (γ / 2 - θ) - 2 / γ) hP.1.2.2 hP.1.1 (by rw [hxf]; exact hRx) hP.2.2.2.1 hP.2.1 hP.2.2.2.2.2.2.2
  rw [← hrefl, show 2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ) = Q γ - θ by rw [show Q γ = 2 / γ + γ / 2 from rfl]; ring,
    show 2 * Q γ - (γ / 2 + η) - 2 / γ = Q γ - η by rw [show Q γ = 2 / γ + γ / 2 from rfl]; ring, hxf] at key
  rw [← key]; ring

end DOZZ.Proofs
