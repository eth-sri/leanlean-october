/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.MomentLimitD
public import DOZZ.FourPoint.BPZ.DerivLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The plane without the roots `0` and `1` is open. -/
theorem bpz_isOpen_regularPlane : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  isOpen_ne.inter isOpen_ne

/-- The expectation of the second moment field at `ε = 0` is continuous on the regular plane. -/
theorem bpz_continuousOn_momField2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun z => ∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  fun _ hz₀ => (tendsto_nhds_iff_seq_tendsto.mpr fun _ hzs =>
    bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz₀.1 hz₀.2
      (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds hzs).continuousWithinAt

/-- **Two derivatives of the negative moment.** On the regular plane, `z ↦ E[I(z)^{-s}]` has
derivative the expectation of the first moment field, which in turn has derivative the
expectation of the second moment field. -/
theorem bpz_hasFDerivAt_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 < s) :
    (∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (M ω) z ^ (-s) ∂P)
        (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z) ∧
    (∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
        (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z) := by
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hεle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbd : ∀ z₀ ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1}, ∃ r > 0, ∃ C : ℝ, ∀ n : ℕ, ∀ w ∈ Metric.ball z₀ r,
      ‖∫ ω, bpzMomField1 (γ * χ / 2) s (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C ∧
      ‖∫ ω, bpzMomField2 (γ * χ / 2) s (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C := fun z₀ hz₀ => by
    obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz₀.1 hz₀.2
    have hG' := hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩
    obtain ⟨r₁, hr₁, C₁, -, hQ1⟩ := bpz_momField1_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz₀.1 hz₀.2 hYint hG'
    obtain ⟨r₂, hr₂, C₂, -, hQ2⟩ := bpz_momField2_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz₀.1 hz₀.2 hYint hG'
    have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F G : Ω → E) (c : ℝ), Integrable F P → Integrable G P →
        (∀ᵐ ω ∂P, ‖G ω‖ ≤ c * Y ω ^ (-s)) → ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω - G ω‖ ∂P + c * ∫ ω, Y ω ^ (-s) ∂P :=
      fun F G c hF hG hb =>
        (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF.norm ((hF.sub hG).norm.add (hYint.const_mul c))
          (hb.mono fun ω h => (show ‖F ω‖ ≤ ‖F ω - G ω‖ + ‖G ω‖ by simpa using norm_add_le (F ω - G ω) (G ω)).trans
            (add_le_add le_rfl h))).trans_eq (by rw [integral_add (hF.sub hG).norm (hYint.const_mul c), integral_const_mul]))
    refine ⟨min (min 1 (r₁ / 2)) (min 1 (r₂ / 2)), lt_min (lt_min one_pos (half_pos hr₁)) (lt_min one_pos (half_pos hr₂)),
      max (s * (2 * (γ * χ / 2)) * (C₁ * (2 * Real.pi * (2 * r₁) ^ (2 * (γ * χ / 2) - 1 + 2) / (2 * (γ * χ / 2) - 1 + 2))) +
          s * (4 * (γ * χ / 2) / r₁) * ∫ ω, Y ω ^ (-s) ∂P)
        ((4 * (γ * χ / 2) ^ 2 * s * (s + 1) + s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
          (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 2 + 2) / (2 * (γ * χ / 2) - 2 + 2))) +
          16 * (γ * χ / 2) ^ 2 * s * (s + 1) / r₂ *
            (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 1 + 2) / (2 * (γ * χ / 2) - 1 + 2))) +
          (s * (s + 1) * (4 * (γ * χ / 2) / r₂) ^ 2 + s * (4 * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) / r₂ ^ 2)) *
            ∫ ω, Y ω ^ (-s) ∂P), fun n w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hQ1 r₁ hr₁ le_rfl _ (hεpos n).le (hεle n) w (hw.le.trans (min_le_left _ _))
    obtain ⟨k1, k2, k3, k4⟩ := hQ2 r₂ hr₂ le_rfl _ (hεpos n).le (hεle n) w (hw.le.trans (min_le_right _ _))
    exact ⟨(key _ _ _ h1 h2 h4).trans ((add_le_add h3 le_rfl).trans (le_max_left _ _)),
      (key _ _ _ k1 k2 k4).trans ((add_le_add k3 le_rfl).trans (le_max_right _ _))⟩
  have hsoft : ∀ (n : ℕ) z₀ ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-s) ∂P)
        (∫ ω, bpzMomField1 (γ * χ / 2) s (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ ∧
      HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
        (∫ ω, bpzMomField2 (γ * χ / 2) s (1 / ((n : ℝ) + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ :=
    fun n z₀ hz₀ => by
      obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz₀.1 hz₀.2
      have hw := measurable_bpzBaseWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
      have hmeasI (z : ℂ) := ((bpz_measurable_softMassReal _ _ hw z).comp hMm).aestronglyMeasurable (μ := P)
      have hmeasD (z : ℂ) := ((bpz_stronglyMeasurable_softMassDeriv _ _ hw z).comp_measurable hMm).aestronglyMeasurable (μ := P)
      have hmeasD2 := ((bpz_stronglyMeasurable_softMassDeriv2 _ _ hw z₀).comp_measurable hMm).aestronglyMeasurable (μ := P)
      have hint := hG.mono fun _ h => (h.2.2.2.2 z₀ (by simp) _ (hεpos n).le (hεle n)).1
      have hYpos := hG.mono fun _ h => h.2.1
      have hlow := hG.mono fun _ h z hz => (h.2.2.2.2 z (by rwa [Metric.mem_ball, dist_eq_norm] at hz; exact hz.le) _ (hεpos n).le (hεle n)).2
      exact ⟨hasFDerivAt_bpzSoftMoment M (hεpos n) hs hw bpzBaseWeight_nonneg hmeasI (hmeasD z₀) hint hYpos hlow hYint,
        hasFDerivAt_bpzSoftMomentDeriv M (hεpos n) hs hw bpzBaseWeight_nonneg hmeasI (fun z _ => hmeasD z) hmeasD2 hint hYpos hlow hYint⟩
  have hcont1 : ContinuousOn (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
    fun _ hz₀ => (tendsto_nhds_iff_seq_tendsto.mpr fun _ hzs =>
      bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz₀.1 hz₀.2
        (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds hzs).continuousWithinAt
  exact ⟨bpz_hasFDerivAt_of_tendsto_deriv bpz_isOpen_regularPlane (fun n z hz => (hsoft n z hz).1)
      (fun _ hz => bpz_tendsto_mom0_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
      (fun _ hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
      (fun z hz => let ⟨r, hr, C, hC⟩ := hbd z hz; ⟨r, hr, C, fun n w hw => (hC n w hw).1⟩) hcont1,
    bpz_hasFDerivAt_of_tendsto_deriv bpz_isOpen_regularPlane (fun n z hz => (hsoft n z hz).2)
      (fun _ hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
      (fun _ hz => bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
      (fun z hz => let ⟨r, hr, C, hC⟩ := hbd z hz; ⟨r, hr, C, fun n w hw => (hC n w hw).2⟩)
      (bpz_continuousOn_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le)⟩

end DOZZ.Proofs
