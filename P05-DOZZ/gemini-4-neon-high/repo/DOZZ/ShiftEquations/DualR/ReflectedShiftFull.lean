/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.DualR.FirstShiftFull
import DOZZ.ShiftEquations.Gluing.BandNear
import DOZZ.Brownian.Reflection.RtheorAnalytic
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.ShiftEquations.Rbar.Continuation

@[expose] public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **The reflected shift on the two-triple extended domain**, from
`DOZZ.structureConstant_reflected_shift_and_gluing`: for a strip-meromorphic `R` with the physical
reflection values, at every real `(x, b, c)` with `(2Q - x, b, c)` and `(x - γ, b, c)` in the
extended Seiberg domain, `R` analytic at `x`, `Γ` analytic at both `s`-parameters and the shift
coefficient analytic. -/
theorem reflectedShift_full {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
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
    {x b c : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - x) b c)
    (h₂ : ExtendedSeiberg3 γ (x - γ) b c) (hRx : AnalyticAt ℂ R (x : ℂ))
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - x) b c : ℂ))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (x - γ) b c : ℂ))
    (hA : ShiftCoeffGood γ ((x : ℂ) - γ / 2) b c) :
    R x * (structureConstant P M γ μ (2 * Q γ - x) b c : ℂ) = -(1 / (Real.pi * μ)) *
      shiftCoeffA γ (γ / 2) ((x : ℂ) - γ / 2) b c * (structureConstant P M γ μ (x - γ) b c : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ (by norm_num) hγ]; nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  let η₀ : ℝ := (Q γ - γ) / 4
  have hη : 0 < η₀ ∧ Q γ - 2 * η₀ > γ := ⟨by dsimp [η₀]; linarith, by dsimp [η₀]; linarith⟩
  have hbox : ∀ y b' c' : ℝ, Q γ < y → y < Q γ + γ → Q γ - η₀ < b' → b' < Q γ →
      Q γ - η₀ < c' → c' < Q γ → AnalyticAt ℂ R (y : ℂ) →
      R y * (structureConstant P M γ μ (2 * Q γ - y) b' c' : ℂ) = -(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) ((y : ℂ) - γ / 2) b' c' * (structureConstant P M γ μ (y - γ) b' c' : ℂ) := by
    intro y b' c' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂ hRy
    obtain ⟨B, Z, -, hBd, h, hh, C, Rs, hCm, hRsm, hCv, hRsv, -, hrefl⟩ :=
      hShiftGluing η₀ hη b' c' ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩
    have hRsR : ∀ α : ℝ, γ / 2 < α → α < Q γ → Rs (α : ℂ) = R (α : ℂ) := fun α h1 h2 => by
      rw [hRsv α h1 h2, hRv α h1 h2,
        reflectionR_eq_of_isReflectionData P P γ μ α (B α) Z (BR α) ZR (hBd α h1 h2) (hBR α h1 h2)]
    exact reflectedShift_exact_of_strip P M hγ hγ2 hμ hη ⟨hb₁, hb₂⟩ ⟨hc₁, hc₂⟩ hV₃ hV₃mem hf₃
      hf₃eq (lt_min hh hhR) (hCm.mono_set fun _ hz => lt_of_lt_of_le hz (min_le_left _ _))
      (hRsm.mono_set fun _ hz => lt_of_lt_of_le hz (min_le_left _ _))
      (hRm.mono_set fun _ hz => lt_of_lt_of_le hz (min_le_right _ _)) hCv hRsR hrefl hy₁ hy₂ hRy
      (analyticAt_shiftCoeffA_comp (f₁ := id) (f₂ := fun _ => (b' : ℂ)) (f₃ := fun _ => (c' : ℂ))
        analyticAt_id analyticAt_const analyticAt_const
        (shiftCoeffGood_of_lt hγ (by linarith) (by linarith [hη.1, hη.2])
          (by linarith [hη.1, hη.2]) (by linarith [hη.1, hη.2]) (by linarith [hη.1, hη.2])))
  let x₁ : ℝ := Q γ + γ / 2
  obtain ⟨u, hu, hRu⟩ : ∃ u : ℝ, u ∈ Ioo (-(γ / 4)) (γ / 4) ∧ AnalyticAt ℂ R ((x₁ + u : ℝ) : ℂ) := by
    obtain ⟨u, hu1, hu2⟩ := ((eventually_analyticAt_affine (hRm _ (ofReal_mem_horizontalStrip hhR x₁)) (a := 1) one_ne_zero).and
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))).exists
    exact ⟨u, hu2, by simpa using hu1⟩
  let x₀ : ℝ := x₁ + u; let b₀ : ℝ := Q γ - η₀ / 2
  have hx₀ : x₀ ∈ Ioo (Q γ) (Q γ + γ) := ⟨by dsimp [x₀, x₁]; linarith [hu.1], by dsimp [x₀, x₁]; linarith [hu.2]⟩
  have hb₀ : b₀ ∈ Ioo (Q γ - η₀) (Q γ) := ⟨by dsimp [b₀]; linarith [hη.1], by dsimp [b₀]; linarith [hη.1]⟩
  have hq₀₁ : ExtendedSeiberg3 γ (2 * Q γ - x₀) b₀ b₀ :=
    extendedSeiberg3_of_lt hγ (by linarith [hx₀.1]) hb₀.2 hb₀.2 (by dsimp [b₀, η₀]; linarith [hx₀.2, hu.1, hη.2])
      (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2]) (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2])
      (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2])
  have hq₀₂ : ExtendedSeiberg3 γ (x₀ - γ) b₀ b₀ :=
    extendedSeiberg3_of_lt hγ (by linarith [hx₀.2]) hb₀.2 hb₀.2 (by dsimp [b₀, η₀]; linarith [hx₀.1, hη.2])
      (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2]) (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2])
      (by dsimp [b₀, η₀]; linarith [hx₀.1, hx₀.2, hη.2])
  let U : Set ℂ := segC x₀ x ⁻¹' horizontalStrip hR ∩
    (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b b₀ c ⁻¹' V₃ ∩ segT (x₀ - γ) (x - γ) b₀ b b₀ c ⁻¹' V₃)
  let F : ℂ → ℂ := fun t => R (segC x₀ x t) * structureConstantH f₃ γ μ (segT (2 * Q γ - x₀) (2 * Q γ - x) b₀ b b₀ c t)
  let G : ℂ → ℂ := fun t => -(1 / (Real.pi * μ)) *
    shiftCoeffA γ ((γ : ℂ) / 2) (segC x₀ x t - γ / 2) (segC b₀ b t) (segC b₀ c t) *
      structureConstantH f₃ γ μ (segT (x₀ - γ) (x - γ) b₀ b b₀ c t)
  have hRev : ∀ᶠ t : ℝ in 𝓝[>] 0, AnalyticAt ℂ R ((x₀ + t * (x - x₀) : ℝ) : ℂ) :=
    nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ => ((x₀ + t * (x - x₀) : ℝ) : ℂ)) 0).preimage_mem_nhds
      (by simpa using hRu.eventually_analyticAt))
  have key := eq_at_one_of_segment (U := U) (F := F) (G := G)
    (fun t h0 h1 => ⟨segC_mem_horizontalStrip hhR x₀ x t, segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1, segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩)
    (fun t ht => (segR_meromorphicOn hRm x₀ x t ht.1).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ (2 * Q γ - x₀) (2 * Q γ - x) b₀ b b₀ c t ht.2.1))
    (fun t ht => ((MeromorphicAt.const _ t).fun_mul (meromorphicAt_shiftCoeffA_comp
      (f₁ := fun t => segC x₀ x t - γ / 2) ((analyticAt_segC x₀ x t).sub analyticAt_const)
      (analyticAt_segC b₀ b t) (analyticAt_segC b₀ c t))).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ (x₀ - γ) (x - γ) b₀ b b₀ c t ht.2.2))
    (by
      filter_upwards [eventually_segC_mem (b := x) isOpen_Ioo hx₀, eventually_segC_mem (b := b) isOpen_Ioo hb₀,
        eventually_segC_mem (b := c) isOpen_Ioo hb₀, Ioo_mem_nhdsGT one_pos, hRev] with t hxt hbt hct ht hRt
      dsimp only [F, G]
      rw [segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le),
        segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le),
        segC_ofReal, segC_ofReal, segC_ofReal,
        show x₀ - γ + t * (x - γ - (x₀ - γ)) = x₀ + t * (x - x₀) - γ by ring,
        show 2 * Q γ - x₀ + t * (2 * Q γ - x - (2 * Q γ - x₀)) = 2 * Q γ - (x₀ + t * (x - x₀)) by ring]
      exact hbox _ _ _ hxt.1 hxt.2 hbt.1 hbt.2 hct.1 hct.2 hRt)
    ((segR_analyticAt_one hRx).mul (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![2 * Q γ - x, b, c] h₁) hs₁))
    ((analyticAt_const.mul (analyticAt_shiftCoeffA_comp (f₁ := fun t => segC x₀ x t - γ / 2)
      ((analyticAt_segC x₀ x 1).sub analyticAt_const) (analyticAt_segC b₀ b 1) (analyticAt_segC b₀ c 1)
      (by rwa [segC_one, segC_one, segC_one]))).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![x - γ, b, c] h₂) hs₂))
  dsimp only [F, G] at key
  rwa [segH_one P M hμ hf₃eq h₁, segH_one P M hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key

end DOZZ.Proofs

end
