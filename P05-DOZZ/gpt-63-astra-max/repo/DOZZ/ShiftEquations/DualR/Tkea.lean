/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.DualR.ReflectedShiftFull

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The second dual crossing seed on its whole two-triple extended domain

The second dual crossing seed (`DOZZ.dual_crossing_seed_two`, [KRV, Proposition 9.10])
`R(ε) C(2Q - ε - 2/γ, α, α') = L(ε, α, α') R(α) C(ε, 2Q - α - 2/γ, α')` holds for `ε, α, α' < Q`
with `α + ε + α' > 2Q + 2/γ`. The real points where both triples lie in the extended Seiberg domain
form a convex set containing that seed region, and every factor is meromorphic along its segments
(the reflection coefficient through a strip-meromorphic representative `R`, the structure constants
through `DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`, `L` through `l`).
Continuing along a segment from the seed region gives the identity at every point of that set where
all factors are analytic: the source's first continuation step in the proof of the `2/γ` shift
equation ([KRV, §10.5]).
-/

/-- **The second dual crossing seed on the two-triple extended domain.** `hSeed` is the conclusion
of `DOZZ.dual_crossing_seed_two` at the given field, chaos and coupling; `R` is any
strip-meromorphic function with the physical reflection values. -/
theorem seed_full {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hSeed : ∀ α ε α' : ℝ, α < Q γ → ε < Q γ → α' < Q γ → 2 * Q γ + 2 / γ < α + ε + α' →
      ∃ Bε Bα : Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ ε Bε Z ∧
          IsReflectionData P γ α Bα Z ∧
          reflectionR P γ μ ε Bε Z * structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
            dualCrossingL γ ε α α' * reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    {ε α α' : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - ε - 2 / γ) α α')
    (h₂ : ExtendedSeiberg3 γ ε (2 * Q γ - α - 2 / γ) α')
    (hRε : AnalyticAt ℂ R ε) (hRα : AnalyticAt ℂ R α)
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - ε - 2 / γ) α α'))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ ε (2 * Q γ - α - 2 / γ) α'))
    (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ ε))
    (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ α))
    (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ε α α'))
    (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ε α α')) :
    R ε * (structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' : ℂ) =
      dualLC γ ε α α' * R α * (structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α' : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h2γ : 0 < 2 / γ := by positivity
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  -- the seed point
  set e₀ : ℝ := Q γ - γ / 12 with he₀
  have hq₀₁ : ExtendedSeiberg3 γ (2 * Q γ - e₀ - 2 / γ) e₀ e₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hq₀₂ : ExtendedSeiberg3 γ e₀ (2 * Q γ - e₀ - 2 / γ) e₀ :=
    extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  set U : Set ℂ := (segC e₀ ε ⁻¹' horizontalStrip hR ∩ segC e₀ α ⁻¹' horizontalStrip hR) ∩
    (segT (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - ε - 2 / γ) e₀ α e₀ α' ⁻¹' V₃ ∩
      segT e₀ ε (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - α - 2 / γ) e₀ α' ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC e₀ ε t) *
    structureConstantH f₃ γ μ (segT (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - ε - 2 / γ) e₀ α e₀ α' t)
    with hF
  set G : ℂ → ℂ := fun t => dualLC γ (segC e₀ ε t) (segC e₀ α t) (segC e₀ α' t) *
    R (segC e₀ α t) *
      structureConstantH f₃ γ μ (segT e₀ ε (2 * Q γ - e₀ - 2 / γ) (2 * Q γ - α - 2 / γ) e₀ α' t)
    with hG
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t h0 h1 =>
    ⟨⟨segC_mem_horizontalStrip hhR e₀ ε t, segC_mem_horizontalStrip hhR e₀ α t⟩,
      segT_mem hγ hV₃mem hq₀₁ h₁ h0 h1, segT_mem hγ hV₃mem hq₀₂ h₂ h0 h1⟩
  have hFm : MeromorphicOn F U := fun t ht =>
    (segR_meromorphicOn hRm e₀ ε t ht.1.1).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ _ _ e₀ α e₀ α' t ht.2.1)
  have hGm : MeromorphicOn G U := fun t ht =>
    ((meromorphicAt_dualLC_comp (analyticAt_segC e₀ ε t) (analyticAt_segC e₀ α t)
      (analyticAt_segC e₀ α' t)).fun_mul (segR_meromorphicOn hRm e₀ α t ht.1.2)).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ e₀ ε _ _ e₀ α' t ht.2.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    have hsum := eventually_segC_mem (a := e₀ + e₀ + e₀) (b := ε + α + α')
      isOpen_Ioi (show 2 * Q γ + 2 / γ < e₀ + e₀ + e₀ by linarith)
    filter_upwards [eventually_segC_mem isOpen_Iio
        (show e₀ < Q γ by linarith),
      eventually_segC_mem (b := α) isOpen_Iio (show e₀ < Q γ by linarith),
      eventually_segC_mem (b := α') (N := Iio (Q γ)) isOpen_Iio (show e₀ < Q γ by linarith),
      hsum, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t hεt hαt hα't hst ht
    simp only [mem_Iio, mem_Ioi] at hεt hαt hα't hst
    set εt : ℝ := e₀ + t * (ε - e₀) with hεt'
    set αt : ℝ := e₀ + t * (α - e₀) with hαt'
    set α't : ℝ := e₀ + t * (α' - e₀) with hα't'
    obtain ⟨Bε, Bα, Z, -, hBε, hBα, hseed⟩ := hSeed αt εt α't hαt hεt hα't (by linarith)
    have hεγ : γ / 2 < εt := by linarith
    have hαγ : γ / 2 < αt := by linarith
    simp only [hF, hG]
    rw [segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₁ h₁ ht.1.le ht.2.le),
      segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hq₀₂ h₂ ht.1.le ht.2.le),
      segC_ofReal, segC_ofReal, segC_ofReal, dualLC_ofReal hγ.ne', hRv _ hεγ hεt,
      hRv _ hαγ hαt,
      reflectionR_eq_of_isReflectionData P P γ μ _ (BR _) ZR Bε Z (hBR _ hεγ hεt) hBε,
      reflectionR_eq_of_isReflectionData P P γ μ _ (BR _) ZR Bα Z (hBR _ hαγ hαt) hBα]
    conv_lhs => rhs; rhs; arg 5; equals 2 * Q γ - εt - 2 / γ => ring
    conv_rhs => rhs; rhs; arg 6; equals 2 * Q γ - αt - 2 / γ => ring
    exact_mod_cast hseed
  have hG1 : AnalyticAt ℂ G 1 := by
    refine ((analyticAt_dualLC_comp (analyticAt_segC e₀ ε 1) (analyticAt_segC e₀ α 1)
      (analyticAt_segC e₀ α' 1) ?_ ?_ ?_ ?_).mul (segR_analyticAt_one hRα)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![ε, 2 * Q γ - α - 2 / γ, α'] h₂) hs₂)
    · rw [segC_one]; exact g₁
    · rw [segC_one]; exact g₂
    · rw [segC_one, segC_one, segC_one]; exact g₃
    · rw [segC_one, segC_one, segC_one]; exact g₄
  have key := eq_at_one_of_segment hseg hFm hGm hstart ((segR_analyticAt_one hRε).mul
    (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ h₁) hs₁)) hG1
  simp only [hF, hG] at key
  rw [segH_one P M hμ hf₃eq h₁, segH_one P M hμ hf₃eq h₂, segC_one, segC_one, segC_one] at key
  exact key

/-!
# The second dual crossing seed in shifted form

Where both the continued second dual seed and the first structure shift hold, the structure
constant `C(2Q - ε - 2/γ, α, α')` in the seed can be replaced by its shifted form
`-𝒜(2Q - ε - 2/γ - γ/2) C(2Q - ε - 2/γ - γ)/(πμ)`. Unlike the original, the shifted form stays
meromorphic as `ε` crosses `γ/2` with the spectators `(α, α')` near `(γ/2, 2/γ)`: this is the
source's use of the gluing lemma in the proof of the `2/γ` shift equation. The shifted identity
holds near every point where all its ingredients are analytic.
-/

/-- **The shifted second dual seed near a good point of a continuous curve.** -/
theorem starG_eventually {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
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
    {f₁ f₂ f₃ : ℝ → ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃)
    {t₀ : ℝ} (h₁ : ExtendedSeiberg3 γ (2 * Q γ - f₁ t₀ - 2 / γ) (f₂ t₀) (f₃ t₀))
    (h₂ : ExtendedSeiberg3 γ (f₁ t₀) (2 * Q γ - f₂ t₀ - 2 / γ) (f₃ t₀))
    (h₃ : ExtendedSeiberg3 γ (2 * Q γ - f₁ t₀ - 2 / γ - γ) (f₂ t₀) (f₃ t₀))
    (hRε : AnalyticAt ℂ R (f₁ t₀ : ℂ)) (hRα : AnalyticAt ℂ R (f₂ t₀ : ℂ))
    (hs₁ : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - f₁ t₀ - 2 / γ) (f₂ t₀) (f₃ t₀) : ℂ))
    (hs₂ : AnalyticAt ℂ Complex.Gamma (sExp γ (f₁ t₀) (2 * Q γ - f₂ t₀ - 2 / γ) (f₃ t₀) : ℂ))
    (hs₃ : AnalyticAt ℂ Complex.Gamma
      (sExp γ (2 * Q γ - f₁ t₀ - 2 / γ - γ) (f₂ t₀) (f₃ t₀) : ℂ))
    (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (f₁ t₀)))
    (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (f₂ t₀)))
    (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (f₁ t₀) (f₂ t₀) (f₃ t₀)))
    (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (f₁ t₀) (f₂ t₀) (f₃ t₀)))
    (hA : ShiftCoeffGood γ (((2 * Q γ - f₁ t₀ - 2 / γ : ℝ) : ℂ) - γ / 2) (f₂ t₀) (f₃ t₀)) :
    ∀ᶠ t in 𝓝 t₀, R (f₁ t) * (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) (((2 * Q γ - f₁ t - 2 / γ : ℝ) : ℂ) - γ / 2) (f₂ t) (f₃ t) *
          (structureConstant P M γ μ (2 * Q γ - f₁ t - 2 / γ - γ) (f₂ t) (f₃ t) : ℂ)) =
      dualLC γ (f₁ t) (f₂ t) (f₃ t) * R (f₂ t) *
        (structureConstant P M γ μ (f₁ t) (2 * Q γ - f₂ t - 2 / γ) (f₃ t) : ℂ) := by
  filter_upwards [
    eventually_extendedSeiberg3 (f₁ := fun t => 2 * Q γ - f₁ t - 2 / γ)
      (by fun_prop) hc₂.continuousAt hc₃.continuousAt h₁,
    eventually_extendedSeiberg3 (f₂ := fun t => 2 * Q γ - f₂ t - 2 / γ)
      hc₁.continuousAt (by fun_prop) hc₃.continuousAt h₂,
    eventually_extendedSeiberg3 (f₁ := fun t => 2 * Q γ - f₁ t - 2 / γ - γ)
      (by fun_prop) hc₂.continuousAt hc₃.continuousAt h₃,
    eventually_analyticAt_comp (φ := fun t => (f₁ t : ℂ)) (by fun_prop) hRε,
    eventually_analyticAt_comp (φ := fun t => (f₂ t : ℂ)) (by fun_prop) hRα,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ (2 * Q γ - f₁ t - 2 / γ) (f₂ t) (f₃ t) : ℂ))
      (by unfold sExp; fun_prop) hs₁,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ (f₁ t) (2 * Q γ - f₂ t - 2 / γ) (f₃ t) : ℂ))
      (by unfold sExp; fun_prop) hs₂,
    eventually_analyticAt_comp
      (φ := fun t => (sExp γ (2 * Q γ - f₁ t - 2 / γ - γ) (f₂ t) (f₃ t) : ℂ))
      (by unfold sExp; fun_prop) hs₃,
    eventually_analyticAt_comp (φ := fun t => dualArg₁ γ (f₁ t))
      (by unfold dualArg₁; fun_prop) g₁,
    eventually_analyticAt_comp (φ := fun t => dualArg₂ γ (f₂ t))
      (by unfold dualArg₂; fun_prop) g₂,
    eventually_analyticAt_comp (φ := fun t => 1 - dualArg₃ γ (f₁ t) (f₂ t) (f₃ t))
      (by unfold dualArg₃; fun_prop) g₃,
    eventually_analyticAt_comp (φ := fun t => 1 - dualArg₄ γ (f₁ t) (f₂ t) (f₃ t))
      (by unfold dualArg₄; fun_prop) g₄,
    eventually_shiftCoeffGood (f₁ := fun t => ((2 * Q γ - f₁ t - 2 / γ : ℝ) : ℂ) - γ / 2)
      (f₂ := fun t => (f₂ t : ℂ)) (f₃ := fun t => (f₃ t : ℂ)) (by fun_prop) (by fun_prop)
      (by fun_prop) hA]
    with t a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃
  /- **The shifted second dual seed at one point.** -/
  rw [← firstShift_full P X M hγ hγ2 hμ hX hM hShiftGluing a₁ a₃ a₆ a₈ a₁₃]
  exact seed_full P X M hγ hγ2 hμ hX hM hSeed hhR hRm hBR hRv a₁ a₂ a₄ a₅ a₆ a₇ a₉ a₁₀ a₁₁ a₁₂

/-!
# Continuation of the shifted second dual seed along a segment

From a good start point where the shifted second dual seed holds nearby (`starG_eventually`),
the shifted identity
`R(ε) (-𝒜(2Q - ε - 2/γ - γ/2) C(2Q - ε - 2/γ - γ, α, α')/(πμ)) = L R(α) C(ε, 2Q - α - 2/γ, α')`
continues along the segment to any end point where both shifted triples are in the extended
Seiberg domain (a convex condition) and all factors are analytic.
-/

/-- **Segment continuation of the shifted second dual seed.** -/
theorem starG_segment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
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
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    {es as a's ef af a'f : ℝ}
    (hS1 : ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ) as a's)
    (hS2 : ExtendedSeiberg3 γ es (2 * Q γ - as - 2 / γ) a's)
    (hS3 : ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ - γ) as a's)
    (hRes : AnalyticAt ℂ R es) (hRas : AnalyticAt ℂ R as)
    (hsS1 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ) as a's))
    (hsS2 : AnalyticAt ℂ Complex.Gamma (sExp γ es (2 * Q γ - as - 2 / γ) a's))
    (hsS3 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ - γ) as a's))
    (hgS1 : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ es))
    (hgS2 : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ as))
    (hgS3 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ es as a's))
    (hgS4 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ es as a's))
    (hAS : ShiftCoeffGood γ ((2 * Q γ - es - 2 / γ : ℝ) - γ / 2) as a's)
    (hP1 : ExtendedSeiberg3 γ (2 * Q γ - ef - 2 / γ - γ) af a'f)
    (hP2 : ExtendedSeiberg3 γ ef (2 * Q γ - af - 2 / γ) a'f)
    (hRef : AnalyticAt ℂ R ef) (hRaf : AnalyticAt ℂ R af)
    (hsP1 : AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - ef - 2 / γ - γ) af a'f))
    (hsP2 : AnalyticAt ℂ Complex.Gamma (sExp γ ef (2 * Q γ - af - 2 / γ) a'f))
    (hgP1 : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ ef))
    (hgP2 : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ af))
    (hgP3 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ef af a'f))
    (hgP4 : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ef af a'f))
    (hAP : ShiftCoeffGood γ ((2 * Q γ - ef - 2 / γ : ℝ) - γ / 2) af a'f) :
    R ef * (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) (((2 * Q γ - ef - 2 / γ : ℝ) : ℂ) - γ / 2) af a'f *
          (structureConstant P M γ μ (2 * Q γ - ef - 2 / γ - γ) af a'f : ℂ)) =
      dualLC γ ef af a'f * R af * (structureConstant P M γ μ ef (2 * Q γ - af - 2 / γ) a'f : ℂ) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  -- the shifted seed near the start point
  have hnear := starG_eventually P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv
    (f₁ := (es + · * (ef - es))) (f₂ := (as + · * (af - as)))
    (f₃ := (a's + · * (a'f - a's))) (by fun_prop) (by fun_prop) (by fun_prop) (t₀ := 0)
    (by simpa using hS1) (by simpa using hS2)
    (by simpa using hS3)
    (by simpa using hRes) (by simpa using hRas)
    (by simpa using hsS1) (by simpa using hsS2)
    (by simpa using hsS3) (by simpa using hgS1)
    (by simpa using hgS2) (by simpa using hgS3)
    (by simpa using hgS4) (by simpa using hAS)
  set U : Set ℂ := (segC es ef ⁻¹' horizontalStrip hR ∩ segC as af ⁻¹' horizontalStrip hR) ∩
    (segT (2 * Q γ - es - 2 / γ - γ) (2 * Q γ - ef - 2 / γ - γ) as af a's a'f ⁻¹' V₃ ∩
      segT es ef (2 * Q γ - as - 2 / γ) (2 * Q γ - af - 2 / γ) a's a'f ⁻¹' V₃) with hU
  set F : ℂ → ℂ := fun t => R (segC es ef t) * (-(1 / (Real.pi * μ)) *
    shiftCoeffA γ (γ / 2) (segC (2 * Q γ - es - 2 / γ) (2 * Q γ - ef - 2 / γ) t - γ / 2)
      (segC as af t) (segC a's a'f t) *
      structureConstantH f₃ γ μ
        (segT (2 * Q γ - es - 2 / γ - γ) (2 * Q γ - ef - 2 / γ - γ) as af a's a'f t)) with hF
  set G : ℂ → ℂ := fun t => dualLC γ (segC es ef t) (segC as af t) (segC a's a'f t) *
    R (segC as af t) *
      structureConstantH f₃ γ μ
        (segT es ef (2 * Q γ - as - 2 / γ) (2 * Q γ - af - 2 / γ) a's a'f t) with hG
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t h0 h1 =>
    ⟨⟨segC_mem_horizontalStrip hhR es ef t, segC_mem_horizontalStrip hhR as af t⟩,
      segT_mem hγ hV₃mem hS3 hP1 h0 h1, segT_mem hγ hV₃mem hS2 hP2 h0 h1⟩
  have hFm : MeromorphicOn F U := fun t ht =>
    (segR_meromorphicOn hRm es ef t ht.1.1).fun_mul
      ((MeromorphicAt.const _ t |>.fun_mul (meromorphicAt_shiftCoeffA_comp
       
        ((analyticAt_segC _ _ t).sub analyticAt_const)
        (analyticAt_segC as af t) (analyticAt_segC a's a'f t))).fun_mul
        (segH_meromorphicOn hV₃ hf₃ hμ _ _ as af a's a'f t ht.2.1))
  have hGm : MeromorphicOn G U := fun t ht =>
    ((meromorphicAt_dualLC_comp (analyticAt_segC es ef t) (analyticAt_segC as af t)
      (analyticAt_segC a's a'f t)).fun_mul (segR_meromorphicOn hRm as af t ht.1.2)).fun_mul
      (segH_meromorphicOn hV₃ hf₃ hμ es ef _ _ a's a'f t ht.2.2)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = G t := by
    filter_upwards [nhdsWithin_le_nhds hnear, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)]
      with t ht hI
    simp only [hF, hG]
    rw [segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hS3 hP1 hI.1.le hI.2.le),
      segH_ofReal P M hμ hf₃eq (extendedSeiberg3_segment hγ hS2 hP2 hI.1.le hI.2.le),
      segC_ofReal, segC_ofReal, segC_ofReal, segC_ofReal]
    conv_lhs => rhs; lhs; rhs; arg 3; lhs; rhs; equals 2 * Q γ - (es + t * (ef - es)) - 2 / γ => ring
    conv_lhs => rhs; rhs; rhs; arg 5; equals 2 * Q γ - (es + t * (ef - es)) - 2 / γ - γ => ring
    conv_rhs => rhs; rhs; arg 6; equals 2 * Q γ - (as + t * (af - as)) - 2 / γ => ring
    exact ht
  have hF1 : AnalyticAt ℂ F 1 := by
    refine (segR_analyticAt_one hRef).mul ((analyticAt_const.mul (analyticAt_shiftCoeffA_comp
      (f₁ := fun t => segC (2 * Q γ - es - 2 / γ) (2 * Q γ - ef - 2 / γ) t - γ / 2)
      ((analyticAt_segC _ _ 1).sub analyticAt_const) (analyticAt_segC as af 1)
      (analyticAt_segC a's a'f 1) ?_)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem _ hP1) hsP1))
    rw [segC_one, segC_one, segC_one]
    exact hAP
  have hG1 : AnalyticAt ℂ G 1 := by
    refine ((analyticAt_dualLC_comp (analyticAt_segC es ef 1) (analyticAt_segC as af 1)
      (analyticAt_segC a's a'f 1) ?_ ?_ ?_ ?_).mul (segR_analyticAt_one hRaf)).mul
      (segH_analyticAt_one hV₃ hf₃ hμ (hV₃mem ![ef, 2 * Q γ - af - 2 / γ, a'f] hP2) hsP2)
    · rw [segC_one]; exact hgP1
    · rw [segC_one]; exact hgP2
    · rw [segC_one, segC_one, segC_one]; exact hgP3
    · rw [segC_one, segC_one, segC_one]; exact hgP4
  have key := eq_at_one_of_segment hseg hFm hGm hstart hF1 hG1
  simp only [hF, hG] at key
  rw [segH_one P M hμ hf₃eq hP1, segH_one P M hμ hf₃eq hP2, segC_one, segC_one, segC_one,
    segC_one] at key
  exact key

end DOZZ.Proofs

section

/-!
# The crossed second dual seed near `(γ/2, γ/2, Q - γ/2)`

Starting from a good point `p_s = (γ/2 + σ₁, γ/2 + σ₃, 2/γ + σ)` (`σ₃ > σ₁ + σ`) where the second
dual seed holds in its shifted form (`starG_eventually`), the shifted seed continues along the
segment to `P = (ε, γ/2 + η, Q - ε)` with `ε = γ/2 - θ < γ/2`: there every ingredient is
meromorphic, since the shifted structure constant `C(2Q - ε - 2/γ - γ, α, α')` stays in the extended
Seiberg domain. At `P` the reflected shift (`reflectedShift_full`) turns the shifted form back into
`R(Q + θ) C(Q - θ, γ/2 + η, Q - ε)`. This is the identity [KRV, (TKEA)]:
`R(ε) R(2Q - ε - 2/γ) C(ε + 2/γ, γ/2 + η, Q - ε) = L R(γ/2 + η) C(ε, Q - η, Q - ε)`.
-/

open MeasureTheory Filter Topology _root_.Set

namespace DOZZ.Proofs

/-- A meromorphic function is analytic at some real point of any open interval around a real point
of its strip of meromorphy. -/
theorem exists_analyticAt_near {R : ℂ → ℂ} {z₀ : ℝ} (hR : MeromorphicAt R z₀) {a b : ℝ}
    (ha : a < z₀) (hb : z₀ < b) : ∃ z : ℝ, z ∈ Ioo a b ∧ AnalyticAt ℂ R z := by
  have hev := eventually_analyticAt_affine hR one_ne_zero
  have hI : Ioo (a - z₀) (b - z₀) ∈ 𝓝 0 := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨u, hu1, hu2⟩ := (hev.and (nhdsWithin_le_nhds hI)).exists
  refine ⟨z₀ + u, ⟨by linarith, by linarith⟩, ?_⟩
  simpa using hu1

section Arith

variable {γ : ℝ}

/-- Extended Seiberg bounds at the start point `(γ/2 + σ₁, γ/2 + σ₃, 2/γ + σ)`. -/
theorem tkea_start_seiberg {σ es as : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hσ₁ : σ ≤ γ / 12) (hσ₂ : σ ≤ (4 / γ - γ) / 16) (hes₁ : γ / 2 + σ / 2 < es)
    (hes₂ : es < γ / 2 + σ) (has₁ : γ / 2 + 3 * σ < as) (has₂ : as < γ / 2 + 4 * σ) :
    ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ) ∧
      ExtendedSeiberg3 γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ) ∧
      ExtendedSeiberg3 γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh := mul_self_lt_mul_self hγ.le hγ2
  rw [← div_lt_div_iff₀ (by norm_num) hγ] at hγh
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
  -- denominators to cancel
  set k := 2 / γ with hk
  have hQ' : 2 * Q γ = 2 * k + γ := by rw [hQ]; ring
  have hγh' : γ < 2 * k := by linarith
  have hσ₁' : 12 * σ ≤ γ := by linarith
  have hσ₂' : 16 * σ ≤ 2 * k - γ := by rw [h42] at hσ₂; linarith only [hσ₂]
  have hes₁' : γ + σ < 2 * es := by linarith
  have hes₂' : 2 * es < γ + 2 * σ := by linarith
  have has₁' : γ + 6 * σ < 2 * as := by linarith
  have has₂' : 2 * as < γ + 8 * σ := by linarith
  clear_value k
  clear hQ hγh hσ₁ hσ₂ hes₁ hes₂ has₁ has₂ hk
  refine ⟨?_, ?_, ?_⟩
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)

/-- `Γ`- and shift-coefficient conditions at the start point. -/
theorem tkea_start_gamma {σ es as : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hσ₁ : σ ≤ γ / 12) (hσ₂ : σ ≤ (4 / γ - γ) / 16) (hes₁ : γ / 2 + σ / 2 < es)
    (hes₂ : es < γ / 2 + σ) (has₁ : γ / 2 + 3 * σ < as) (has₂ : as < γ / 2 + 4 * σ) :
    AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ) as (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (sExp γ es (2 * Q γ - as - 2 / γ) (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (sExp γ (2 * Q γ - es - 2 / γ - γ) as (2 / γ + σ)) ∧
      AnalyticAt ℂ Complex.Gamma (dualArg₂ γ as) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ es as (2 / γ + σ : ℝ)) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ es as (2 / γ + σ : ℝ)) ∧
      ShiftCoeffGood γ (((2 * Q γ - es - 2 / γ : ℝ) : ℂ) - γ / 2) as ((2 / γ + σ : ℝ) : ℂ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh := mul_self_lt_mul_self hγ.le hγ2
  rw [← div_lt_div_iff₀ (by norm_num) hγ] at hγh
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have e₃ : -2 / γ ^ 2 - (es - as - (2 / γ + σ)) / γ = (as + σ - es) / γ := by
    field_simp
    ring
  have e₄ : 1 + 2 / γ ^ 2 - (es - as + (2 / γ + σ)) / γ = 1 + (as - es - σ) / γ := by
    field_simp
    ring
  -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
  -- denominators to cancel
  set k := 2 / γ with hk
  have hQ' : 2 * Q γ = 2 * k + γ := by rw [hQ]; ring
  have hγh' : γ < 2 * k := by linarith
  have hσ₁' : 12 * σ ≤ γ := by linarith
  have hσ₂' : 16 * σ ≤ 2 * k - γ := by rw [h42] at hσ₂; linarith only [hσ₂]
  have hes₁' : γ + σ < 2 * es := by linarith
  have hes₂' : 2 * es < γ + 2 * σ := by linarith
  have has₁' : γ + 6 * σ < 2 * as := by linarith
  have has₂' : 2 * as < γ + 8 * σ := by linarith
  clear_value k
  clear hQ hγh hσ₁ hσ₂ hes₁ hes₂ has₁ has₂ hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine analyticAt_Gamma_ofReal_pos ?_
    unfold sExp
    bound
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ ?_
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
    · exact div_neg_of_neg_of_pos (by linarith) hγ
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ ?_
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
    · exact div_neg_of_neg_of_pos (by linarith) hγ
  · rw [dualArg₂_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [show 2 + 4 / γ ^ 2 - 2 * as / γ = 4 / γ ^ 2 + 2 * (γ - as) / γ by
      field_simp
      ring]
    have : 0 < 2 * (γ - as) / γ := div_pos (by linarith) hγ
    positivity
  · rw [one_sub_dualArg₃_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₃]
    bound
  · rw [one_sub_dualArg₄_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₄]
    have : 0 < (as - es - σ) / γ := div_pos (by linarith) hγ
    linarith
  · exact shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

/-- Extended Seiberg bounds at the end point `(γ/2 - θ, γ/2 + η, 2/γ + θ)`. -/
theorem tkea_end_seiberg {θ η : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4)
    (hη₁ : 0 < η) (hη₂ : η < γ / 2) (hη₃ : η < 4 / γ - γ) :
    ExtendedSeiberg3 γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ) ∧
      ExtendedSeiberg3 γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ) ∧
      ExtendedSeiberg3 γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh := mul_self_lt_mul_self hγ.le hγ2
  rw [← div_lt_div_iff₀ (by norm_num) hγ] at hγh
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
  -- denominators to cancel
  set k := 2 / γ with hk
  have hQ' : 2 * Q γ = 2 * k + γ := by rw [hQ]; ring
  have hγh' : γ < 2 * k := by linarith
  have hθ₂' : 4 * θ < γ := by linarith
  have hη₂' : 2 * η < γ := by linarith
  have hη₃' : η < 2 * k - γ := by rw [h42] at hη₃; exact hη₃
  clear_value k
  clear hQ hγh hθ₂ hη₂ hη₃ hk
  refine ⟨?_, ?_, ?_⟩
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)

/-- `Γ`- and shift-coefficient conditions at the end point. -/
theorem tkea_end_gamma {θ η : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4)
    (hη₁ : 0 < η) (hη₂ : η < γ / 2) (hη₃ : η < 4 / γ - γ) :
    AnalyticAt ℂ Complex.Gamma
        (sExp γ (2 * Q γ - (γ / 2 - θ) - 2 / γ - γ) (γ / 2 + η) (2 / γ + θ) : ℂ) ∧
      AnalyticAt ℂ Complex.Gamma
        (sExp γ (γ / 2 - θ) (2 * Q γ - (γ / 2 + η) - 2 / γ) (2 / γ + θ)) ∧
      AnalyticAt ℂ Complex.Gamma
        (sExp γ (2 * Q γ - (2 * Q γ - (γ / 2 - θ) - 2 / γ)) (γ / 2 + η) (2 / γ + θ) : ℂ) ∧
      AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (γ / 2 + η : ℝ)) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ)
        ((2 / γ + θ : ℝ) : ℂ)) ∧
      AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ)
        ((2 / γ + θ : ℝ) : ℂ)) ∧
      ShiftCoeffGood γ (((2 * Q γ - (γ / 2 - θ) - 2 / γ : ℝ) : ℂ) - γ / 2)
        ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh := mul_self_lt_mul_self hγ.le hγ2
  rw [← div_lt_div_iff₀ (by norm_num) hγ] at hγh
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have e₃ : -2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) - (2 / γ + θ)) / γ = (2 * θ + η) / γ := by
    field_simp
    ring
  have e₄ : 1 + 2 / γ ^ 2 - (γ / 2 - θ - (γ / 2 + η) + (2 / γ + θ)) / γ = 1 + η / γ := by
    field_simp
    ring
  -- division-free forms of the hypotheses, with `2 / γ` abstracted, so that `linarith` has no
  -- denominators to cancel
  set k := 2 / γ with hk
  have hQ' : 2 * Q γ = 2 * k + γ := by rw [hQ]; ring
  have hγh' : γ < 2 * k := by linarith
  have hθ₂' : 4 * θ < γ := by linarith
  have hη₂' : 2 * η < γ := by linarith
  clear_value k
  clear hQ hγh hθ₂ hη₂ hη₃ hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ ?_
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
    · exact div_neg_of_neg_of_pos (by linarith) hγ
  · refine analyticAt_Gamma_ofReal_neg_one_lt ?_ ?_
    · unfold sExp
      rw [lt_div_iff₀ hγ]
      linarith
    · exact div_neg_of_neg_of_pos (by linarith) hγ
  · refine analyticAt_Gamma_ofReal_pos ?_
    unfold sExp
    bound
  · rw [dualArg₂_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    conv_rhs => equals 4 / γ ^ 2 + 2 * (γ / 2 - η) / γ =>
      field_simp
      ring
    have : 0 < 2 * (γ / 2 - η) / γ := div_pos (by linarith) hγ
    positivity
  · rw [one_sub_dualArg₃_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₃]
    positivity
  · rw [one_sub_dualArg₄_ofReal]
    refine analyticAt_Gamma_ofReal_pos ?_
    rw [e₄]
    positivity
  · exact shiftCoeffGood_of_lt hγ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

end Arith

/-- **A good start point**: real `es` and `as` in the prescribed windows where `R` is analytic and
`l(2(es - Q)/γ)` is analytic. -/
theorem exists_tkea_start {γ σ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ) {hR : ℝ} (hhR : 0 < hR)
    {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR)) :
    ∃ es as : ℝ, es ∈ Ioo (γ / 2 + σ / 2) (γ / 2 + σ) ∧
      as ∈ Ioo (γ / 2 + 3 * σ) (γ / 2 + 4 * σ) ∧ AnalyticAt ℂ R es ∧
      AnalyticAt ℂ R as ∧ AnalyticAt ℂ Complex.Gamma (dualArg₁ γ es) := by
  obtain ⟨e₁, he₁, hRe₁, hge₁⟩ : ∃ e₁ : ℝ, e₁ ∈ Ioo (γ / 2 + σ / 2) (γ / 2 + σ) ∧
      AnalyticAt ℂ R e₁ ∧ AnalyticAt ℂ Complex.Gamma (dualArg₁ γ e₁) := by
    set z₀ : ℝ := γ / 2 + 3 * σ / 4 with hz₀
    have hm1 : MeromorphicAt R z₀ := hRm _ (ofReal_mem_horizontalStrip hhR z₀)
    have hm2 : MeromorphicAt Complex.Gamma (dualArg₁ γ z₀) := Meromorphic.Gamma _
    have ev1 := eventually_analyticAt_affine hm1 one_ne_zero
    have ev2 := eventually_analyticAt_affine hm2
      (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'))
    have hI : Ioo (-(σ / 4)) (σ / 4) ∈ 𝓝 0 := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((ev1.and ev2).and (nhdsWithin_le_nhds hI)).exists
    refine ⟨z₀ + u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simpa using hu1
    · convert hu2 using 1
      unfold dualArg₁
      push_cast
      ring
  obtain ⟨a₁, ha₁, hRa₁⟩ : ∃ a₁ : ℝ, a₁ ∈ Ioo (γ / 2 + 3 * σ) (γ / 2 + 4 * σ) ∧
      AnalyticAt ℂ R a₁ :=
    exists_analyticAt_near (z₀ := γ / 2 + 7 * σ / 2)
      (hRm _ (ofReal_mem_horizontalStrip hhR _)) (by linarith) (by linarith)
  grind

/-- **The crossed second dual seed (`TKEA`).** For `ε = γ/2 - θ` slightly below `γ/2` and
`α = γ/2 + η` with small `η > 0`, at points where `R` is analytic and the `l`-factor
`l(2(ε - Q)/γ)` is analytic:
`R(ε) R(Q + θ) C(Q - θ, γ/2 + η, 2/γ + θ) = L(ε, γ/2 + η, 2/γ + θ) R(γ/2 + η) C(ε, Q - η, 2/γ + θ)`.
-/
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
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    {hR : ℝ} (hhR : 0 < hR) {R : ℂ → ℂ} (hRm : MeromorphicOn R (horizontalStrip hR))
    {BR : ℝ → Ω → BrownianPath × BrownianPath} {ZR : Ω → Measure ℝ}
    (hBR : ∀ α : ℝ, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BR α) ZR)
    (hRv : ∀ α : ℝ, γ / 2 < α → α < Q γ → R (α : ℂ) = (reflectionR P γ μ α (BR α) ZR : ℂ))
    {θ η : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ < γ / 4) (hη₁ : 0 < η) (hη₂ : η < γ / 2)
    (hη₃ : η < 4 / γ - γ)
    (hRe : AnalyticAt ℂ R (γ / 2 - θ : ℝ)) (hRx : AnalyticAt ℂ R (Q γ + θ : ℝ))
    (hRa : AnalyticAt ℂ R (γ / 2 + η : ℝ))
    (hg₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (γ / 2 - θ : ℝ))) :
    R ((γ / 2 - θ : ℝ) : ℂ) * R ((Q γ + θ : ℝ) : ℂ) *
        (structureConstant P M γ μ (Q γ - θ) (γ / 2 + η) (2 / γ + θ) : ℂ) =
      dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) *
        R ((γ / 2 + η : ℝ) : ℂ) *
          (structureConstant P M γ μ (γ / 2 - θ) (Q γ - η) (2 / γ + θ) : ℂ) := by
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    exact mul_self_lt_mul_self hγ.le hγ2
  set σ : ℝ := min (γ / 12) ((4 / γ - γ) / 16) with hσ
  have hσ₀ : 0 < σ := lt_min (by linarith) (by linarith)
  obtain ⟨es, as, hes, has, hRes, hRas, hgS1⟩ := exists_tkea_start hγ hσ₀ hhR hRm
  obtain ⟨hS1, hS2, hS3⟩ := tkea_start_seiberg hγ hγ2 (min_le_left _ _) (min_le_right _ _)
    hes.1 hes.2 has.1 has.2
  obtain ⟨hsS1, hsS2, hsS3, hgS2, hgS3, hgS4, hAS⟩ := tkea_start_gamma hγ hγ2
    (min_le_left _ _) (min_le_right _ _) hes.1 hes.2 has.1 has.2
  obtain ⟨hP1, hP2, hP3⟩ := tkea_end_seiberg hγ hγ2 hθ₁ hθ₂ hη₁ hη₂ hη₃
  obtain ⟨hsP1, hsP2, hsP3, hgP2, hgP3, hgP4, hAP⟩ :=
    tkea_end_gamma hγ hγ2 hθ₁ hθ₂ hη₁ hη₂ hη₃
  have hxf : 2 * Q γ - (γ / 2 - θ) - 2 / γ = Q γ + θ := by
    rw [show Q γ = 2 / γ + γ / 2 from rfl]
    ring
  have key := starG_segment P X M hγ hγ2 hμ hX hM hSeed hShiftGluing hhR hRm hBR hRv hS1 hS2 hS3 hRes
    hRas hsS1 hsS2 hsS3 hgS1 hgS2 (by exact_mod_cast hgS3) (by exact_mod_cast hgS4)
    (by exact_mod_cast hAS) hP1 hP2 hRe hRa hsP1 hsP2 hg₁ hgP2 hgP3 hgP4 hAP
  rw [← reflectedShift_full P X M hγ hγ2 hμ hX hM hShiftGluing hhR hRm hBR hRv
    (x := 2 * Q γ - (γ / 2 - θ) - 2 / γ) hP3 hP1 (hxf ▸ hRx) hsP3 hsP1 hAP] at key
  conv at key => lhs; rhs; rhs; rhs; arg 5; equals Q γ - θ => grind
  conv at key => rhs; rhs; rhs; arg 6; equals Q γ - η => grind
  rw [hxf] at key
  rw [← key]
  ring

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The limits in the proof of the `2/γ` shift equation

As `η → 0⁺` along the crossed second dual seed ([KRV, §10.5]):

* `η C(a, b + η, c) → 2` when `a + b + c = 2Q` (the zero mode: `C = μ^{-s} Γ(s) C̄` with
  `s = η/γ` and `C̄ = 2/γ` at total charge `2Q`);
* `η R(γ/2 + η) → 2μπ R(γ)/(γ l(-γ²/4) l(γ²/4))`, from the first reflection shift
  (`DOZZ.reflectionR_first_shift_meromorphic`): the pole of `R` at `γ/2` comes from the zero of
  `l(2 - γη/2)`;
* `L(γ/2 - θ, γ/2 + η, 2/γ + θ)/η → -(1/γ) l(2(ε - Q)/γ) l(1 + 4/γ²)/l(1 - 2θ/γ)`, since
  `L` has the factor `1/l(-η/γ)`.

Also: a function meromorphic at a real point whose real restriction is continuous there is analytic
there.
-/

/-- **Meromorphic and continuous along the reals implies analytic.** -/
theorem analyticAt_of_meromorphicAt_of_tendsto_ofReal {f : ℂ → ℂ} {x₀ : ℝ}
    (hf : MeromorphicAt f x₀)
    (h : Tendsto (fun x : ℝ => f x) (𝓝[≠] x₀) (𝓝 (f x₀))) : AnalyticAt ℂ f x₀ := by
  have hreal := tendsto_ofReal_nhdsNE_slice x₀
  obtain ⟨g, hg, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp (by
    by_contra hneg
    exact not_tendsto_atTop_of_tendsto_nhds h.norm (tendsto_norm_atTop_iff_cobounded.mpr ((tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)).comp hreal)))
  have hfg' := hreal.eventually hfg
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hfg.symm (tendsto_nhds_unique (h.congr' hfg') ((hg.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds)).symm)

/-- **The zero-mode limit**: `η C(a, b + η, c) → 2` when `a + b + c = 2Q` and all charges are
below `Q`. -/
theorem tendsto_mul_structureConstant_chargeZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {a b c : ℝ} (hsum : a + b + c = 2 * Q γ)
    (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ) :
    Tendsto (fun η : ℝ => η * structureConstant P M γ μ a (b + η) c) (𝓝[>] 0) (𝓝 2) := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  have h4 : 0 < 4 / γ := by positivity
  have hES0 : ExtendedSeiberg3 γ a b c :=
    extendedSeiberg3_of_lt hγ ha hb hc (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : ∀ η : ℝ, sExp γ a (b + η) c = η / γ := fun η => by
    unfold sExp
    grind
  -- continuity of the unit-volume structure constant along the curve
  have hcurve : Continuous (complexifyNCharges ![a, b + ·, c]) := by
    unfold complexifyNCharges
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hfc :=
    ContinuousAt.comp
      (hf₃.differentiableAt (hV₃.mem_nhds (by
        rw [add_zero]
        exact hV₃mem _ hES0))).continuousAt hcurve.continuousAt
  have hCbar : Tendsto (fun η : ℝ => unitVolumeStructureConstant P M γ a (b + η) c) (𝓝 0)
      (𝓝 (2 / γ)) := by
    have h1 : Tendsto (fun η => (f₃ (complexifyNCharges ![a, b + η, c])).re) (𝓝 0)
        (𝓝 (f₃ (complexifyNCharges ![a, b + 0, c])).re) :=
      (Complex.continuous_re.continuousAt.tendsto).comp hfc
    rw [add_zero, hf₃eq ![a, b, c] hES0] at h1
    simp only [Complex.ofReal_re] at h1
    rw [← unitVolumeStructureConstant_zeroMode P M (by
      have := hs 0
      rwa [add_zero, zero_div] at this)]
    refine h1.congr' ?_
    filter_upwards [(eventually_extendedSeiberg3 (f₁ := fun _ => a) (f₂ := fun η => b + η)
      continuousAt_const (by fun_prop) continuousAt_const (by simpa using hES0))] with η hη
    rw [hf₃eq ![a, b + η, c] hη, Complex.ofReal_re]
    rfl
  -- the Gamma and power factors
  have hΓ : Tendsto (fun η => Real.Gamma (η / γ + 1)) (𝓝 0) (𝓝 1) := by
    have h := (Real.differentiableAt_Gamma (fun m => by
      linarith)).continuousAt.tendsto.comp (show Tendsto (· / γ + 1) (𝓝 0) (𝓝 1) by
      have : Continuous (· / γ + 1) := by fun_prop
      simpa using this.tendsto 0)
    rwa [Real.Gamma_one] at h
  have hpow : Tendsto (fun η => μ ^ (-(η / γ))) (𝓝 0) (𝓝 1) := by
    have : Continuous fun η => μ ^ (-(η / γ)) :=
      continuous_const.rpow (by fun_prop) fun _ => Or.inl hμ.ne'
    simpa using this.tendsto 0
  have hlim : Tendsto (fun η : ℝ => γ * Real.Gamma (η / γ + 1) * μ ^ (-(η / γ)) *
      unitVolumeStructureConstant P M γ a (b + η) c) (𝓝 0) (𝓝 (γ * 1 * 1 * (2 / γ))) :=
    ((tendsto_const_nhds.mul hΓ).mul hpow).mul hCbar
  conv at hlim => arg 3; rhs; equals 2 => field_simp
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [structureConstant_eq_mul_unitVolume, hs, Real.Gamma_add_one (div_ne_zero hη.ne' hγ.ne')]
  field_simp

/-- `Γ(2) = 1`. -/
theorem complex_Gamma_two : Complex.Gamma 2 = 1 := by
  simp

/-- **The pole of `R` at `γ/2`**, from the first reflection shift
(`DOZZ.reflectionR_first_shift_meromorphic`): `η R(γ/2 + η) → 2μπ R(γ)/(γ l(-γ²/4) l(γ²/4))`. -/
theorem tendsto_mul_reflection_pole {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {R : ℂ → ℂ}
    (hRγ : AnalyticAt ℂ R γ)
    (hshift : ∀ᶠ z in codiscrete ℂ,
      R (z - γ / 2) = -(μ * Real.pi) * R z /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * z / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * z / 2))) :
    Tendsto (fun η => η * R (γ / 2 + η : ℝ)) (𝓝[>] 0)
      (𝓝 (2 * (μ * Real.pi) * R γ /
        (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4))))) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  -- the shift at `z = γ + η`
  have hev : ∀ᶠ η : ℝ in 𝓝[≠] 0, R ((γ + η : ℝ) - γ / 2) = -(μ * Real.pi) *
      R (γ + η : ℝ) / (lFun (-((γ : ℂ) ^ 2) / 4) *
        lFun ((γ : ℂ) * ((γ + η : ℝ) : ℂ) / 2 - (γ : ℂ) ^ 2 / 4) *
          lFun (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * ((γ + η : ℝ) : ℂ) / 2)) := by
    have ht : Tendsto (fun η : ℝ => ((γ + η : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝[≠] γ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun η : ℝ => ((γ + η : ℝ) : ℂ) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun η (hη : η ≠ 0) => ?_
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        intro h
        apply hη
        linarith
    exact ht.eventually ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hshift) γ)
  -- the factor `η / l(2 - γη/2)`
  have hlim₁ : Tendsto (fun η : ℝ => η * (lFun (2 - γ * η / 2))⁻¹) (𝓝[>] 0)
      (𝓝 (-(2 / γ))) := by
    have hG1 : ContinuousAt Complex.Gamma 1 := by
      have h := (analyticAt_Gamma_ofReal_pos (by norm_num : (0 : ℝ) < 1)).continuousAt
      rwa [Complex.ofReal_one] at h
    have hG2 : ContinuousAt Complex.Gamma 2 := by
      have h := (analyticAt_Gamma_ofReal_pos (by norm_num : (0 : ℝ) < 2)).continuousAt
      rwa [Complex.ofReal_ofNat] at h
    have hA : Tendsto (fun η : ℝ => Complex.Gamma (γ * η / 2 + 1)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous fun η : ℝ => (γ : ℂ) * η / 2 + 1 := by fun_prop
      have h0 := hc.tendsto 0
      simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_add] at h0
      have h := hG1.tendsto.comp h0
      rwa [Complex.Gamma_one] at h
    have hC : Tendsto (fun η : ℝ => (γ : ℂ) * η / 2 - 1) (𝓝 0) (𝓝 (-1)) := by
      have hc : Continuous fun η : ℝ => (γ : ℂ) * η / 2 - 1 := by fun_prop
      simpa using hc.tendsto 0
    have hlim : Tendsto (fun η : ℝ => 2 / (γ : ℂ) * Complex.Gamma ((γ : ℂ) * η / 2 + 1) /
        (((γ : ℂ) * η / 2 - 1) * Complex.Gamma (2 - (γ : ℂ) * η / 2))) (𝓝 0)
        (𝓝 (2 / (γ : ℂ) * 1 / ((-1) * 1))) :=
      (tendsto_const_nhds.mul hA).div (hC.mul (by
        have hc : Continuous fun η : ℝ => (2 : ℂ) - (γ : ℂ) * η / 2 := by fun_prop
        have h0 := hc.tendsto 0
        simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero] at h0
        have h := hG2.tendsto.comp h0
        rwa [complex_Gamma_two] at h)) (by norm_num)
    conv at hlim => arg 3; rhs; equals -(2 / (γ : ℂ)) => ring
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / γ by positivity))] with η (hη : 0 < η) hη2
    set v : ℂ := γ * η / 2 with hv
    have hv0 : v ≠ 0 := by
      exact div_ne_zero (mul_ne_zero hγc (Complex.ofReal_ne_zero.mpr hη.ne')) two_ne_zero
    have hv1 : v - 1 ≠ 0 := by
      intro h
      have hre : (γ * η / 2) = 1 := by
        have : v = 1 := sub_eq_zero.mp h
        rw [hv] at this
        exact_mod_cast this
      have : γ * η / 2 < 1 := by
        have h2 := hη2.2
        rw [lt_div_iff₀ hγ] at h2
        linarith
      linarith
    -- `Γ(v + 1) = v (v - 1) Γ(v - 1)`
    conv_rhs => rhs; unfold lFun; rw [inv_div, show 1 - (2 - v) = v - 1 by ring]
    conv_rhs => rhs; lhs; equals Complex.Gamma (v + 1) / (v * (v - 1)) =>
      conv_rhs => arg 1; equals v * ((v - 1) * Complex.Gamma (v - 1)) =>
        rw [Complex.Gamma_add_one v hv0, show v = (v - 1) + 1 by ring, Complex.Gamma_add_one _ hv1]
        ring_nf
      field_simp
    rw [show η = 2 / γ * v by
      rw [hv]
      field_simp]
    field_simp
  -- the remaining factors
  have hR : Tendsto (fun η : ℝ => R (γ + η : ℝ)) (𝓝 0) (𝓝 (R γ)) := by
    have hc : Continuous fun η : ℝ => ((γ + η : ℝ) : ℂ) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [add_zero] at h0
    exact hRγ.continuousAt.tendsto.comp h0
  have hL : Tendsto (fun η : ℝ => (lFun (γ ^ 2 / 4 + γ * η / 2))⁻¹) (𝓝 0)
      (𝓝 (lFun (γ ^ 2 / 4))⁻¹) := by
    have ha : AnalyticAt ℂ (fun s => (lFun (γ ^ 2 / 4 + γ * s / 2))⁻¹) 0 := by
      refine analyticAt_inv_lFun_comp
        (by fun_prop) ?_
      have h := analyticAt_Gamma_ofReal_pos (show 0 < 1 - γ ^ 2 / 4 by nlinarith)
      convert h using 1
      push_cast
      ring
    have h0 := Complex.continuous_ofReal.tendsto 0
    rw [Complex.ofReal_zero] at h0
    have h := ha.continuousAt.tendsto.comp h0
    simp only [mul_zero, zero_div, add_zero] at h
    exact h
  have hmain : Tendsto (fun η => -(μ * Real.pi) * R (γ + η : ℝ) *
      (η * (lFun (2 - γ * η / 2))⁻¹) * (lFun (-(γ ^ 2) / 4))⁻¹ *
        (lFun (γ ^ 2 / 4 + γ * η / 2))⁻¹) (𝓝[>] 0)
      (𝓝 (-(μ * Real.pi) * R γ * (-(2 / γ)) * (lFun (-(γ ^ 2) / 4))⁻¹ *
        (lFun (γ ^ 2 / 4))⁻¹)) :=
    (((tendsto_const_nhds.mul (hR.mono_left nhdsWithin_le_nhds)).mul hlim₁).mul
      tendsto_const_nhds).mul (hL.mono_left nhdsWithin_le_nhds)
  conv at hmain => arg 3; rhs; equals 2 * (μ * Real.pi) * R γ /
    (γ * (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4))) =>
    ring
  refine hmain.congr' ?_
  filter_upwards [nhdsWithin_mono _ (fun x hx => hx.ne') hev] with η hη
  conv_rhs => arg 2; arg 1; equals ((γ + η : ℝ) : ℂ) - γ / 2 => push_cast; ring
  rw [hη]
  conv_rhs => rhs; rhs; lhs; rhs; rhs; equals γ ^ 2 / 4 + γ * η / 2 => push_cast; ring
  conv_rhs => rhs; rhs; rhs; rhs; equals 2 - γ * η / 2 => push_cast; ring
  ring

/-- **The zero of the dual crossing coefficient at `α = γ/2`**:
`L(γ/2 - θ, γ/2 + η, 2/γ + θ)/η → -(1/γ) l(2(ε - Q)/γ) l(1 + 4/γ²)/l(1 - 2θ/γ)`. -/
theorem tendsto_dualLC_div {γ θ : ℝ} (hγ : 0 < γ) (hθ₁ : 0 < θ) :
    Tendsto (fun η : ℝ =>
        dualLC γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) / η) (𝓝[>] 0)
      (𝓝 (-(1 / γ) * lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * lFun (1 + 4 / γ ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹)) := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hG1 : ContinuousAt Complex.Gamma 1 := by
    have h := (analyticAt_Gamma_ofReal_pos (by norm_num : (0 : ℝ) < 1)).continuousAt
    rwa [Complex.ofReal_one] at h
  -- the factors as functions of `η`
  have hA₂ : Tendsto (fun η : ℝ => lFun (1 + 4 / (γ : ℂ) ^ 2 - 2 * η / γ)) (𝓝 0)
      (𝓝 (lFun (1 + 4 / (γ : ℂ) ^ 2))) := by
    have ha : AnalyticAt ℂ (fun s : ℂ => lFun (1 + 4 / (γ : ℂ) ^ 2 - 2 * s / γ)) 0 := by
      refine analyticAt_lFun_comp
        (by fun_prop) ?_
      have h := analyticAt_Gamma_ofReal_pos (show 0 < 1 + 4 / γ ^ 2 by positivity)
      convert h using 1
      push_cast
      ring
    have h0 := Complex.continuous_ofReal.tendsto 0
    rw [Complex.ofReal_zero] at h0
    have h := ha.continuousAt.tendsto.comp h0
    simp only [mul_zero, zero_div, sub_zero] at h
    exact h
  have hA₃ : Tendsto (fun η : ℝ => (lFun (1 - (2 * θ + η) / γ))⁻¹) (𝓝 0)
      (𝓝 (lFun (1 - 2 * θ / γ))⁻¹) := by
    have ha : AnalyticAt ℂ (fun s : ℂ => (lFun (1 - (2 * θ + s) / γ))⁻¹) 0 := by
      refine analyticAt_inv_lFun_comp (by fun_prop) ?_
      have h := analyticAt_Gamma_ofReal_pos (show 0 < 2 * θ / γ by positivity)
      convert h using 1
      push_cast
      ring
    have h0 := Complex.continuous_ofReal.tendsto 0
    rw [Complex.ofReal_zero] at h0
    have h := ha.continuousAt.tendsto.comp h0
    simp only [add_zero] at h
    exact h
  have hB : Tendsto (fun η : ℝ => Complex.Gamma (1 + η / γ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun η : ℝ => (1 : ℂ) + η / γ := by fun_prop
    have h0 := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_div, add_zero] at h0
    have h := hG1.tendsto.comp h0
    rwa [Complex.Gamma_one] at h
  have hC : Tendsto (fun η : ℝ => (Complex.Gamma (1 - η / γ))⁻¹) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun η : ℝ => (1 : ℂ) - η / γ := by fun_prop
    have h0 := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_div, sub_zero] at h0
    have h := (hG1.tendsto.comp h0).inv₀ (by simp)
    rwa [Complex.Gamma_one, inv_one] at h
  have hlim : Tendsto (fun η : ℝ => lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) *
      lFun (1 + 4 / (γ : ℂ) ^ 2 - 2 * η / γ) * (lFun (1 - (2 * θ + η) / γ))⁻¹ *
        (-(1 / (γ : ℂ)) * Complex.Gamma (1 + η / γ) * (Complex.Gamma (1 - η / γ))⁻¹)) (𝓝 0)
      (𝓝 (lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * lFun (1 + 4 / (γ : ℂ) ^ 2) *
        (lFun (1 - 2 * θ / γ))⁻¹ * (-(1 / (γ : ℂ)) * 1 * 1))) :=
    ((tendsto_const_nhds.mul hA₂).mul hA₃).mul ((tendsto_const_nhds.mul hB).mul hC)
  rw [show lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * lFun (1 + 4 / (γ : ℂ) ^ 2) *
      (lFun (1 - 2 * θ / γ))⁻¹ * (-(1 / (γ : ℂ)) * 1 * 1) = -(1 / (γ : ℂ)) *
        lFun (dualArg₁ γ ((γ / 2 - θ : ℝ) : ℂ)) * lFun (1 + 4 / (γ : ℂ) ^ 2) *
          (lFun (1 - 2 * θ / γ))⁻¹ by ring] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  set u : ℂ := (η : ℂ) / γ with hu
  have hu0 : u ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') hγc
  have h₂ : dualArg₂ γ ((γ / 2 + η : ℝ) : ℂ) = 1 + 4 / γ ^ 2 - 2 * η / γ := by
    unfold dualArg₂
    push_cast
    field_simp
    ring
  have h₃ : dualArg₃ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) =
      1 - (2 * θ + η) / γ := by
    unfold dualArg₃
    push_cast
    field_simp
    ring
  have h₄ : dualArg₄ γ ((γ / 2 - θ : ℝ) : ℂ) ((γ / 2 + η : ℝ) : ℂ) ((2 / γ + θ : ℝ) : ℂ) = -u := by
    unfold dualArg₄
    rw [hu]
    push_cast
    field_simp
    ring
  have hl₄ : (lFun (-u))⁻¹ = Complex.Gamma (1 + u) * (Complex.Gamma (-u))⁻¹ := by
    unfold lFun
    rw [inv_div, div_eq_mul_inv]
    ring
  have hΓu : (Complex.Gamma (-u))⁻¹ = -u * (Complex.Gamma (1 - u))⁻¹ := by
    conv_rhs => rhs; rhs; rhs; equals -u + 1 => ring
    rw [Complex.Gamma_add_one _ (neg_ne_zero.mpr hu0), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (neg_ne_zero.mpr hu0), one_mul]
  unfold dualLC
  grind

end DOZZ.Proofs
