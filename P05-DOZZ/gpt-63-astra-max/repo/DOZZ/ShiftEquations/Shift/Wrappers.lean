/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.CoulombIncrementExponential
public import DOZZ.Correlations.Residue.SourceTailReduction
public import DOZZ.ShiftEquations.Quotient.RemovablePeriodic
public import DOZZ.ShiftEquations.Shift.ShiftGluing
public import Mathlib.Analysis.Meromorphic.Complex

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology

/-!
# The unit-volume reflection relation near `Q`

Let `α' = Q - η`, `α = 2/γ + η` with an admissible two-pole window. The two-pole expansion
`F = R₁/(z - 2η) + R₂/(z + 2η) + r` of `x ↦ C̄(α' - γ/2, x, α)` and the continued crossing
`C̄(α' - γ/2, x, α) = T(x) C̄(α', x + γ/2, α)` on `(2η, 1/γ)` give, after multiplying by `z - 2η`,
the identity `R₁ + (z - 2η) R₂/(z + 2η) + (z - 2η) r = T̃(z) C̄ₕ(α', z + γ/2, α)` on `(-2η, 1/γ)`,
with `T̃ = (z - 2η) T` the regularized multiplier. Multiplying by `x + 2η` and letting `x ↓ -2η`,
the residue bridge (`α₂ = 2/γ + η < α₃ = Q - η`) gives `-4η R₂ = T̃(-2η) (4η/γ) R̄(Q - η)`, i.e.
`(η + γ/2) R̄(Q - η - γ/2) = η T(Q - η, -2η, 2/γ + η) R̄(Q - η)` ([KRV, §10.2]).
-/

/-- **The identity theorem along a real interval, from frequent agreement.** -/
theorem eq_of_real_interval_of_frequently {D : Set ℂ} (hD : IsOpen D) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ D) (hg₂ : DifferentiableOn ℂ g₂ D) {a b x₀ : ℝ}
    (hJD : ∀ t : ℝ, a < t → t < b → (t : ℂ) ∈ D) (hx₀a : a < x₀) (hx₀b : x₀ < b)
    (hfreq : ∃ᶠ z in 𝓝[≠] x₀, g₁ z = g₂ z) {t : ℝ} (ht₁ : a < t) (ht₂ : t < b) :
    g₁ t = g₂ t := by
  have hx₀D : (x₀ : ℂ) ∈ D := hJD x₀ hx₀a hx₀b
  set U := connectedComponentIn D x₀ with hU
  have hUo : IsOpen U := hD.connectedComponentIn
  have hUD : U ⊆ D := connectedComponentIn_subset D _
  exact ((hg₁.mono hUD).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((hg₂.mono hUD).analyticOnNhd hUo) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hx₀D) hfreq ((isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    ⟨x₀, ⟨hx₀a, hx₀b⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2) ⟨t, ⟨ht₁, ht₂⟩, rfl⟩)

/-- Real points approach a real point from the punctured complex neighborhood. -/
theorem tendsto_ofReal_nhdsNE_slice (x₀ : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] x₀) (𝓝[≠] x₀) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s hs => by simpa using hs)

/-- On the slice, the Gauss parameter `B` is `(γ/4)(z - 2η)`. -/
theorem crossB3_slice {γ η : ℝ} (hγ : 0 < γ) (z : ℂ) :
    crossB3 γ ((Q γ - η : ℝ) : ℂ) z ((2 / γ + η : ℝ) : ℂ) = (γ / 4 : ℂ) * (z - 2 * η) := by
  unfold crossB3
  have hγ0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  push_cast
  field_simp
  ring

/-- On the slice, off `z = 2η`, the regularized multiplier is `(z - 2η) T`. -/
theorem crossingMultiplier3Reg_slice {γ η : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ≠ 2 * η) :
    crossingMultiplier3Reg γ ((Q γ - η : ℝ) : ℂ) z ((2 / γ + η : ℝ) : ℂ) =
      (z - 2 * η) * crossingMultiplier3 γ ((Q γ - η : ℝ) : ℂ) z ((2 / γ + η : ℝ) : ℂ) := by
  have hγ0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [crossingMultiplier3Reg_eq_mul (by
    rw [crossB3_slice hγ]
    exact mul_ne_zero (div_ne_zero hγ0 (by norm_num)) (sub_ne_zero.mpr hz)), crossB3_slice hγ]
  field_simp

/-- **The regularized multiplier on the slice is holomorphic on `-2η - δ < Re z < 2/γ`.** -/
theorem differentiableAt_crossingMultiplier3Reg_slice {γ η δ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hη : 0 < η) (hδ1 : 2 * η + δ < 4 / γ - γ) (hδ2 : 4 * η + δ < γ) {z : ℂ}
    (hz1 : -(2 * η) - δ < z.re) (hz2 : z.re < 2 / γ) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3Reg γ ((Q γ - η : ℝ) : ℂ) w
      ((2 / γ + η : ℝ) : ℂ)) z := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine differentiableAt_crossingMultiplier3Reg (φ₁ := fun _ => ((Q γ - η : ℝ) : ℂ))
    (φ₂ := id) (φ₃ := fun _ => ((2 / γ + η : ℝ) : ℂ)) (differentiableAt_const _)
    differentiableAt_id (differentiableAt_const _) ?_ ?_ ?_ ?_
  · rw [crossA3_add_one_re, Complex.ofReal_re, Complex.ofReal_re]
    have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ)
      hγ (by simp only [id]; linarith)
    have h2' : γ / 4 * -(2 / γ) = -(1 / 2) := by field_simp; ring
    linarith
  · have hre : (crossB3 γ ((Q γ - η : ℝ) : ℂ) (id z) ((2 / γ + η : ℝ) : ℂ) + 1).re =
        γ / 4 * (z.re - 2 * η) + 1 := by
      rw [crossB3_slice (η := η) hγ (id z)]
      simp [Complex.mul_re]
    nlinarith
  · rw [one_sub_crossC3_re, Complex.ofReal_re]
    bound
  · rw [one_sub_mul_half_re]
    have : γ * (id z).re < γ * (2 / γ) := mul_lt_mul_of_pos_left hz2 hγ
    grind

/-- **Agreement of the two regularized sides on `(-2η, 1/γ)`.** -/
theorem slice_regularized_agreement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {η δ : ℝ} (hη : 0 < η) (hη4 : η < γ / 4) (hηγ : η < 2 / γ - γ / 2)
    (hη2γ : η < 1 / (2 * γ)) (hδ : 0 < δ) (hδ1 : 2 * η + δ < 4 / γ - γ)
    (hδ2 : 4 * η + δ < γ)
    {V : Set ℂ} (hV : IsOpen V) (hVx : ∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V)
    {F r : ℂ → ℂ} (hr : DifferentiableOn ℂ r V)
    (hFx : ∀ x : ℝ, 2 * η < x ∧ x < 1 / γ →
      F (x : ℂ) = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) : ℂ))
    {R₁ R₂ : ℂ}
    (hFexp : ∀ᶠ z in codiscrete ℂ, z ∈ V → F z = R₁ / (z - 2 * η) + R₂ / (z + 2 * η) + r z)
    {x : ℝ} (hx₁ : -(2 * η) < x) (hx₂ : x < 1 / γ) :
    R₁ + (x - 2 * η) * R₂ / (x + 2 * η) + (x - 2 * η) * r x =
      crossingMultiplier3Reg γ ((Q γ - η : ℝ) : ℂ) x ((2 / γ + η : ℝ) : ℂ) *
        f₃ (tripleSecond ((Q γ - η : ℝ) : ℂ) ((γ / 2 : ℝ) : ℂ) ((2 / γ + η : ℝ) : ℂ) x) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  have h1γ : 1 / γ < 2 / γ := by gcongr; norm_num
  have h12 : 2 * η < 1 / γ := by
    have : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp
    linarith
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  set D : Set ℂ := (V ∩ {z | z + 2 * η ≠ 0}) ∩
    ({z | -(2 * η) - δ < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₂ (γ / 2 : ℝ) w ⁻¹' V₃)
    with hD
  have hDo : IsOpen D :=
    (hV.inter (isOpen_ne_fun (by fun_prop) continuous_const)).inter
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous))
  have hJD : ∀ t : ℝ, -(2 * η) < t → t < 1 / γ → (t : ℂ) ∈ D := fun t h1 h2' => by
    refine ⟨⟨hVx t ⟨by linarith, h2'⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change _ ≠ 0
      exact_mod_cast (show t + 2 * η ≠ 0 by linarith)
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_re]
      linarith
    · change _ ∈ V₃
      rw [hu₂, hw, tripleSecond_ofReal]
      exact hV₃mem _
        (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 h1 (by linarith))
  have hg₁ : DifferentiableOn ℂ (fun z => R₁ + (z - 2 * η) * R₂ / (z + 2 * η) +
      (z - 2 * η) * r z) D := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ (· - 2 * (η : ℂ)) z := by fun_prop
    have h2 : DifferentiableAt ℂ (· + 2 * (η : ℂ)) z := by fun_prop
    exact ((differentiableAt_const R₁).add ((h1.mul_const R₂).div h2 hz.1.2)).add (h1.mul (hr.differentiableAt (hV.mem_nhds hz.1.1)))
  -- frequent agreement near a point of `(2η, 1/γ)`
  set x₀ : ℝ := (2 * η + 1 / γ) / 2 with hx₀
  have hx₀1 : 2 * η < x₀ := by linarith
  have hx₀2 : x₀ < 1 / γ := by linarith
  have hE :=
    (tendsto_ofReal_nhdsNE_slice x₀).eventually
      ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hFexp) x₀)
  have hI : ∀ᶠ t : ℝ in 𝓝[≠] x₀, 2 * η < t ∧ t < 1 / γ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2)
      fun t ht => ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, R₁ + (t - 2 * η) * R₂ / (t + 2 * η) +
      (t - 2 * η) * r t = crossingMultiplier3Reg γ u₂ t w *
        f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w t) := by
    filter_upwards [hE, hI] with t hEt hIt
    have ht2 : t < 2 / γ := by linarith
    have htV : (t : ℂ) ∈ V := hVx t ⟨by linarith, hIt.2⟩
    have hne : (t : ℂ) - 2 * η ≠ 0 := by
      exact_mod_cast (show t - 2 * η ≠ 0 by linarith)
    have hne' : (t : ℂ) + 2 * η ≠ 0 := by
      grind
    have hne'' : (t : ℂ) ≠ 2 * η := fun h => hne (by rw [h]; ring)
    calc R₁ + (t - 2 * η) * R₂ / (t + 2 * η) + (t - 2 * η) * r t
        = (t - 2 * η) * (R₁ / (t - 2 * η) + R₂ / (t + 2 * η) + r t) := by
          field_simp
      _ = (t - 2 * η) * F t := by rw [hEt htV]
      _ = ((t : ℂ) - 2 * η) * (crossingMultiplier3 γ u₂ t w *
            (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ)) := by
          rw [hFx t hIt, unitVolume_crossing_slice P M hγ hγ2 hCross hV₃ hV₃mem hf₃ hf₃eq hη hη4 hηγ
            hIt.1 ht2, Complex.ofReal_mul, hu₂, hw, crossingMultiplier3_ofReal hγ]
      _ = _ := by
          conv_rhs => arg 2; equals (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ) =>
            rw [hu₂, hw, tripleSecond_ofReal]
            exact hf₃eq _
              (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith) ht2)
          rw [crossingMultiplier3Reg_slice hγ hne'']
          ring
  exact eq_of_real_interval_of_frequently hDo hg₁ (by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    obtain ⟨-, ⟨⟨hz1, hz2⟩, hz3⟩⟩ := hz
    exact (differentiableAt_crossingMultiplier3Reg_slice hγ hγ2 hη hδ1 hδ2 hz1 hz2).mul
      ((hf₃.differentiableAt (hV₃.mem_nhds hz3)).comp z
        ((differentiable_tripleSecond _ _ _) z))) hJD (by linarith) (by linarith)
    ((tendsto_ofReal_nhdsNE_slice x₀).frequently hev.frequently) hx₁ hx₂

/-- **The second residue of the two-pole expansion from the residue bridge**:
`R₂ = (4η/γ) T(Q - η, -2η, 2/γ + η) R̄(Q - η)`. -/
theorem secondResidue_eq_of_bridge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z)))
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {η δ : ℝ} (hη : 0 < η) (hη4 : η < γ / 4) (hηγ : η < 2 / γ - γ / 2)
    (hη2γ : η < 1 / (2 * γ)) (hδ : 0 < δ) (hδ1 : 2 * η + δ < 4 / γ - γ)
    (hδ2 : 4 * η + δ < γ)
    {V : Set ℂ} (hV : IsOpen V) (hVx : ∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V)
    {F r : ℂ → ℂ} (hr : DifferentiableOn ℂ r V)
    (hFx : ∀ x : ℝ, 2 * η < x ∧ x < 1 / γ →
      F (x : ℂ) = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) : ℂ))
    {R₁ R₂ : ℂ}
    (hFexp : ∀ᶠ z in codiscrete ℂ, z ∈ V → F z = R₁ / (z - 2 * η) + R₂ / (z + 2 * η) + r z)
    (B₂ : Ω → BrownianPath × BrownianPath) (Z₂ : Ω → Measure ℝ)
    (h₂ : IsReflectionData P γ (Q γ - η) B₂ Z₂) :
    R₂ = ((4 * η / γ * crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) *
      reflectionBarR P γ (Q γ - η) B₂ Z₂ : ℝ) : ℂ) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  have h1γ : 1 / γ < 2 / γ := by gcongr; norm_num
  have h12 : 2 * η < 1 / γ := by
    have : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp
    linarith
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  -- the residue bridge at `(2/γ + η, Q - η)`
  obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (2 / γ + η) (Q γ - η)
    ⟨by positivity, by linarith, by linarith, by linarith⟩
  have hp : reflectionExponent γ (Q γ - η) = 2 * η / γ := by
    unfold reflectionExponent
    ring
  set Rb := reflectionBarR P γ (Q γ - η) (B' (Q γ - η)) Z' with hRb
  have hshift : Tendsto (fun x : ℝ => x + 2 * η) (𝓝[>] (-(2 * η))) (𝓝[>] 0) := by
    have h := (by fun_prop : Continuous (· + 2 * η)).tendsto (-(2 * η))
    rw [neg_add_cancel] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => by
        grind)
  have hCb : Tendsto (fun x : ℝ => (x + 2 * η) *
      unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η))
      (𝓝[>] (-(2 * η))) (𝓝 (4 * η / γ * Rb)) := by
    have h := hLim.comp hshift
    have hval : 2 * (2 * η / γ) * Rb = 4 * η / γ * Rb := by ring
    conv at h => arg 3; rhs; lhs; lhs; equals 2 =>
      have hne : 2 / γ + η ≠ Q γ - η := by rw [hQ]; intro h; linarith
      simp only [bridgeMultiplicity, hne, ↓reduceIte]
    rw [hp, hval] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]
    conv_lhs => arg 2; arg 4; equals x + γ / 2 => rw [hQ]; ring
    rw [unitVolumeStructureConstant_swap13 P X M γ (Q γ - η) (x + γ / 2) (2 / γ + η) hγ hγ2 hX hM,
      unitVolumeStructureConstant_swap12 P X M γ (2 / γ + η) (x + γ / 2) (Q γ - η) hγ hγ2 hX hM]
  -- the multiplier side
  have hRegc : ContinuousAt (crossingMultiplier3Reg γ u₂ · w)
      (-(2 * η) : ℝ) :=
    (differentiableAt_crossingMultiplier3Reg_slice hγ hγ2 hη hδ1 hδ2
      (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)).continuousAt
  have hRside : Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (crossingMultiplier3Reg γ u₂ x w *
      f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x))) (𝓝[>] (-(2 * η)))
      (𝓝 (crossingMultiplier3Reg γ u₂ ((-(2 * η) : ℝ) : ℂ) w * ((4 * η / γ * Rb : ℝ) : ℂ))) := by
    refine (((hRegc.tendsto.comp (Complex.continuous_ofReal.tendsto _)).mono_left nhdsWithin_le_nhds).mul ((Complex.continuous_ofReal.tendsto _).comp hCb)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show -(2 * η) < 2 / γ by linarith)] with x hx
    have hR : f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x) =
        (unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η) : ℂ) := by
      rw [hu₂, hw, tripleSecond_ofReal]
      exact hf₃eq _
        (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 hx.1 hx.2)
    simp only [Function.comp_apply, hR]
    push_cast
    ring
  -- the expansion side
  have hrc : ContinuousAt r (-(2 * η) : ℝ) :=
    (hr.differentiableAt (hV.mem_nhds (hVx _ ⟨by linarith, by linarith⟩))).continuousAt
  have hLside : Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (R₁ + ((x : ℂ) - 2 * η) * R₂ /
      ((x : ℂ) + 2 * η) + ((x : ℂ) - 2 * η) * r x)) (𝓝[>] (-(2 * η))) (𝓝 (-(4 * η) * R₂)) := by
    have hG : ContinuousAt (fun x : ℝ => ((x : ℂ) + 2 * η) * R₁ + ((x : ℂ) - 2 * η) * R₂ +
        ((x : ℂ) + 2 * η) * ((x : ℂ) - 2 * η) * r x) (-(2 * η)) := by
      have hrx :=
        hrc.comp Complex.continuous_ofReal.continuousAt
      have hx : ContinuousAt (fun x : ℝ => (x : ℂ)) (-(2 * η)) :=
        Complex.continuous_ofReal.continuousAt
      exact (((hx.add continuousAt_const).mul continuousAt_const).add
        ((hx.sub continuousAt_const).mul continuousAt_const)).add
        (((hx.add continuousAt_const).mul (hx.sub continuousAt_const)).mul hrx)
    have h := hG.tendsto
    conv at h => arg 3; rhs; equals -(4 * η) * R₂ =>
      push_cast
      ring
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : -(2 * η) < x := hx
    have hne : (x : ℂ) + 2 * η ≠ 0 := by
      exact_mod_cast (show x + 2 * η ≠ 0 by linarith)
    field_simp
  -- the two sides agree near `-2η`
  have huniq := tendsto_nhds_unique (hLside.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show -(2 * η) < 1 / γ by linarith)] with x hx
    rw [slice_regularized_agreement P M hγ hγ2 hCross hV₃ hV₃mem hf₃ hf₃eq hη hη4 hηγ hη2γ hδ
      hδ1 hδ2 hV hVx hr hFx hFexp hx.1 hx.2])) hRside
  -- solve for `R₂`
  rw [crossingMultiplier3Reg_slice hγ (by
    push_cast
    intro h
    have : (4 * η : ℂ) = 0 := by linear_combination -h
    exact (show (4 * η) ≠ 0 by positivity) (by exact_mod_cast this)), crossingMultiplier3_ofReal hγ] at huniq
  have h4η : (-(4 * η) : ℂ) ≠ 0 := by
    have : (4 * η) ≠ 0 := by positivity
    exact neg_ne_zero.mpr (by exact_mod_cast this)
  rw [show R₂ = crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) *
    (4 * η / γ * Rb : ℝ) by
    apply mul_left_cancel₀ h4η
    rw [huniq]
    push_cast
    ring,
    reflectionBarR_eq_of_isReflectionData P P γ _ B₂ Z₂ _ Z' h₂ hRD', ← hRb]
  push_cast
  ring

/-!
# The unit-volume γ/2 shift near `Q`

With `p(z) = 2(Q - z)/γ`, the unit-volume shift multiplier is
`m(z) = p(z) π / (l(-γ²/4) l(γz/2 - γ²/4) l(2 + γ²/2 - γz/2))`, meromorphic on `ℂ`. On the two-pole
slice `α' = Q - η`, `η/(η + γ/2) T(Q - η, -2η, 2/γ + η) = m(Q - η)`, so the residue identity
`(η + γ/2) R̄(Q - η - γ/2) = η T R̄(Q - η)` reads `R̄(a - γ/2) = m(a) R̄(a)` for `a = Q - η` close
to `Q` ([KRV, §10.2], unit-volume form of [KRV, (shift1)]).
-/

/-- The unit-volume γ/2-shift multiplier. -/
def rbarShiftMultiplier (γ : ℝ) (z : ℂ) : ℂ :=
  2 * ((Q γ : ℂ) - z) / γ * Real.pi /
    (lFun (-((γ : ℂ) ^ 2) / 4) * lFun ((γ : ℂ) * z / 2 - (γ : ℂ) ^ 2 / 4) *
      lFun (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * z / 2))

/-- The real form of the unit-volume shift multiplier. -/
def rbarShiftMultiplierReal (γ a : ℝ) : ℝ :=
  2 * (Q γ - a) / γ * Real.pi /
    (lR (-(γ ^ 2) / 4) * lR (γ * a / 2 - γ ^ 2 / 4) * lR (2 + γ ^ 2 / 2 - γ * a / 2))

theorem rbarShiftMultiplier_ofReal (γ a : ℝ) :
    rbarShiftMultiplier γ a = rbarShiftMultiplierReal γ a := by
  unfold rbarShiftMultiplier rbarShiftMultiplierReal
  rw [show -(γ ^ 2) / 4 = ((-(γ ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring,
    show γ * a / 2 - γ ^ 2 / 4 = ((γ * a / 2 - γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring]
  conv_lhs => rhs; rhs; rhs; equals ((2 + γ ^ 2 / 2 - γ * a / 2 : ℝ) : ℂ) => push_cast; ring
  rw [lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  push_cast
  ring

/-- **The shift multiplier is meromorphic on `ℂ`.** -/
theorem meromorphicOn_rbarShiftMultiplier (γ : ℝ) :
    MeromorphicOn (rbarShiftMultiplier γ) Set.univ := by
  intro x _
  unfold rbarShiftMultiplier
  have hn : AnalyticAt ℂ (fun z : ℂ => 2 * (Q γ - z) / γ * Real.pi) x := by fun_prop
  exact hn.meromorphicAt.div (((MeromorphicAt.const _ _).mul (meromorphicAt_lFun_comp
    (by fun_prop))).mul (meromorphicAt_lFun_comp
    (by fun_prop)))

/-- The shift multiplier in Gamma-factor form. -/
theorem rbarShiftMultiplier_eq (γ : ℝ) (z : ℂ) :
    rbarShiftMultiplier γ z = 2 * (Q γ - z) / γ * Real.pi *
      (lFun (-(γ ^ 2) / 4))⁻¹ *
      (Complex.Gamma (1 - (γ * z / 2 - γ ^ 2 / 4)) *
        (Complex.Gamma (γ * z / 2 - γ ^ 2 / 4))⁻¹) *
      (Complex.Gamma (1 - (2 + γ ^ 2 / 2 - γ * z / 2)) *
        (Complex.Gamma (2 + γ ^ 2 / 2 - γ * z / 2))⁻¹) := by
  unfold rbarShiftMultiplier
  rw [← lFun_inv, ← lFun_inv, div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-- **The shift multiplier is holomorphic on `γ < Re z < Q`.** -/
theorem differentiableOn_rbarShiftMultiplier {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    DifferentiableOn ℂ (rbarShiftMultiplier γ) {z | γ < z.re ∧ z.re < Q γ} := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [funext (rbarShiftMultiplier_eq γ)]
  have hu : DifferentiableAt ℂ ((γ : ℂ) * · / 2 - (γ : ℂ) ^ 2 / 4) z := by
    fun_prop
  have hv : DifferentiableAt ℂ (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * · / 2) z := by
    fun_prop
  exact ((((differentiableAt_const _).sub differentiableAt_id).const_mul _ |>.div_const _
    |>.mul_const _).mul (differentiableAt_const _)).mul
      ((differentiableAt_Gamma_comp ((differentiableAt_const _).sub hu) (by
        simp [Complex.mul_re, pow_two]
        have : γ * z.re < γ * Q γ := mul_lt_mul_of_pos_left hz.2 hγ
        have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
        nlinarith)).mul
        (differentiableAt_inv_Gamma_comp hu)) |>.mul
      (((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_mem_neg (by
        simp [Complex.mul_re, pow_two]
        have : γ * γ < γ * z.re := mul_lt_mul_of_pos_left hz.1 hγ
        nlinarith) (by
        simp [Complex.mul_re, pow_two]
        have : γ * z.re < γ * Q γ := mul_lt_mul_of_pos_left hz.2 hγ
        have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
        nlinarith))).comp z
        ((differentiableAt_const _).sub hv)).mul (differentiableAt_inv_Gamma_comp hv))

/-- **On the two-pole slice the crossing multiplier gives the shift multiplier**:
`η/(η + γ/2) T(Q - η, -2η, 2/γ + η) = m(Q - η)`. -/
theorem slice_multiplier_eq {γ η : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hηγ : η < 2 / γ - γ / 2) (hη4 : η < γ / 4) :
    η / (η + γ / 2) * crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) =
      rbarShiftMultiplierReal γ (Q γ - η) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  have hγη : γ * η < 2 - γ ^ 2 / 2 := by
    have := mul_lt_mul_of_pos_left hηγ hγ
    have h' : γ * (2 / γ - γ / 2) = 2 - γ ^ 2 / 2 := by field_simp
    linarith
  have hγη4 : γ * η < γ ^ 2 / 4 := by
    have := mul_lt_mul_of_pos_left hη4 hγ
    nlinarith
  have hγsq : γ ^ 2 < 4 := by nlinarith
  have hγηpos := mul_pos hγ hη
  unfold crossingMultiplier3Real rbarShiftMultiplierReal
  rw [show γ ^ 2 / 4 * ((2 / γ + η + (Q γ - η) + -(2 * η) - γ / 2 - 2 * Q γ) / γ) =
    -(γ * η / 2) - γ ^ 2 / 4 by grind]
  conv_lhs => rhs; lhs; lhs; rhs; rhs; equals -(γ * η) => field_simp; ring
  rw [show 1 - γ / 2 * (Q γ - (Q γ - η)) = 1 - γ * η / 2 by ring]
  conv_lhs => rhs; rhs; rhs; rhs; rhs; ring
  conv_rhs => rhs; lhs; rhs; rhs; equals 1 - γ * η / 2 => grind
  conv_rhs => rhs; rhs; rhs; equals 1 - (-(γ * η / 2) - γ ^ 2 / 4) => grind
  rw [show 2 * (Q γ - (Q γ - η)) / γ = 2 * η / γ by ring]
  have hA0 : -(γ * η / 2) - γ ^ 2 / 4 ≠ 0 := by
    have : 0 < γ * η / 2 + γ ^ 2 / 4 := by positivity
    linarith
  have hG0 : Real.Gamma (-(γ * η / 2) - γ ^ 2 / 4) ≠ 0 :=
    Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) (by linarith)
      (by linarith))
  have hG1 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hLB : lR (-(γ * η)) ≠ 0 := lR_ne_zero_of_mem_neg (by linarith) (by linarith)
  have hLC : lR (1 - γ * η / 2) ≠ 0 := lR_ne_zero_of_mem_unit (by linarith) (by linarith)
  have hLm : lR (-(γ ^ 2) / 4) ≠ 0 := lR_ne_zero_of_mem_neg (by linarith) (by linarith)
  rw [Real.Gamma_add_one hA0]
  conv_rhs => rhs; rhs; equals Real.Gamma (1 - (-(γ * η / 2) - γ ^ 2 / 4)) /
    Real.Gamma (-(γ * η / 2) - γ ^ 2 / 4) =>
    unfold lR; ring
  generalize Real.Gamma (-(γ * η / 2) - γ ^ 2 / 4) = G0 at hG0 ⊢
  generalize Real.Gamma (1 - (-(γ * η / 2) - γ ^ 2 / 4)) = G1 at hG1 ⊢
  generalize lR (-(γ * η)) = LB at hLB ⊢
  field_simp; ring

/-- **The unit-volume γ/2 shift on the two-pole slice**: `R̄(Q - η - γ/2) = m(Q - η) R̄(Q - η)` for
every admissible window, from the γ/2 crossing (`gammaHalf_crossing`), the residue bridge, the
holomorphic extension `unitVolumeStructureConstant_holomorphic_near_extended_domain` and the tail
estimate `twoInsertion_tail_sum_uniform` (through the two-pole expansion). -/
theorem reflectionBarR_shift_of_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z)))
    (hTail : ∀ (K2 K3 : Set ℂ) (_ : IsCompact K2) (_ : IsCompact K3)
      (_ : ∀ z ∈ K2, 2 ≤ ‖z‖) (_ : ∀ z ∈ K3, 2 ≤ ‖z‖)
      (_ : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
      (A2 A3 : Set ℝ) (_ : IsCompact A2) (_ : IsCompact A3)
      (_ : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
      (_ : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
      (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
      (_ : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
      (_ : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
          ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
            ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
              ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x →
                |(P {ω | ENNReal.ofReal x <
                    localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                  (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                      Real.rpow x (-reflectionExponent γ α2) +
                    oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                      Real.rpow x (-reflectionExponent γ α3))| ≤
                  C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ)))
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    (B₁ : Ω → BrownianPath × BrownianPath) (Z₁ : Ω → Measure ℝ)
    (h₁ : IsReflectionData P γ (Q γ - η - γ / 2) B₁ Z₁)
    (B₂ : Ω → BrownianPath × BrownianPath) (Z₂ : Ω → Measure ℝ)
    (h₂ : IsReflectionData P γ (Q γ - η) B₂ Z₂) :
    reflectionBarR P γ (Q γ - η - γ / 2) B₁ Z₁ =
      rbarShiftMultiplierReal γ (Q γ - η) * reflectionBarR P γ (Q γ - η) B₂ Z₂ := by
  obtain ⟨hη, hη1, hδ, hδ1, hδ2, -⟩ := id hW
  have hηγ := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη4 := lt_of_lt_of_le hη1 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨B₄, Z₄, -, -, hRD₄, V, hV, hVx, F, r, -, hr, hFx, hFexp⟩ :=
    structureConstant_two_pole_expansion_of_tail P X M γ η δ hγ hγ2 hX hM hW hTail
  have hres := secondResidue_eq_of_bridge P X M hγ hγ2 hX hM hCross hBridge hV₃ hV₃mem hf₃
    hf₃eq hη hη4 hηγ (lt_of_lt_of_le hη1 ((min_le_right _ _).trans (min_le_right _ _))) hδ hδ1 hδ2 hV hVx hr hFx hFexp B₂ Z₂ h₂
  have hres' : twoPoleSecondResidue P γ B₄ Z₄ η = 4 * η / γ *
      crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) *
        reflectionBarR P γ (Q γ - η) B₂ Z₂ := by exact_mod_cast hres
  unfold twoPoleSecondResidue at hres'
  rw [reflectionBarR_eq_of_isReflectionData P P γ _ _ Z₄
    B₁ Z₁ hRD₄ h₁] at hres'
  conv at hres' => lhs; lhs; rhs; equals η + γ / 2 => ring
  rw [← slice_multiplier_eq hγ hγ2 hη hηγ hη4]
  grind

/-!
# From the unit-volume shift to the full shift

With `p(z) = 2(Q - z)/γ`, the full coefficient is `R(z) = μ^{p(z)} Γ(-p(z)) p(z) R̄(z)`
([KRV, (deffullR)]). Since `p(z - γ/2) = p(z) + 1` and `Γ(-p) = (-p-1) Γ(-p-1)`, the unit-volume
shift `R̄(z - γ/2) = m(z) R̄(z)` with `m = p π / D` becomes the full shift
`R(z - γ/2) = -(μ π) R(z) / D(z)` wherever `p(z) ≠ -1`; no division by `D` is needed, so the
identity also holds where `D` vanishes.
-/

/-- The complexified reflection exponent `p(z) = 2(Q - z)/γ`. -/
def reflectionExponentC (γ : ℝ) (z : ℂ) : ℂ := 2 * ((Q γ : ℂ) - z) / γ

/-- The full coefficient built from a unit-volume coefficient `G`. -/
def reflectionRFromBar (γ μ : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (μ : ℂ) ^ reflectionExponentC γ z * Complex.Gamma (-reflectionExponentC γ z) *
    reflectionExponentC γ z * G z

theorem reflectionExponentC_ofReal (γ α : ℝ) :
    reflectionExponentC γ α = reflectionExponent γ α := by
  unfold reflectionExponentC reflectionExponent
  push_cast
  ring

theorem reflectionExponentC_sub_half {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    reflectionExponentC γ (z - γ / 2) = reflectionExponentC γ z + 1 := by
  unfold reflectionExponentC
  have hγ0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  field_simp
  ring

/-- **The full coefficient at a real charge.** -/
theorem reflectionRFromBar_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {γ μ : ℝ} (hμ : 0 < μ) {G : ℂ → ℂ} (α : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (hG : G α = (reflectionBarR P γ α B Z : ℂ)) :
    reflectionRFromBar γ μ G α = (reflectionR P γ μ α B Z : ℂ) := by
  unfold reflectionRFromBar reflectionR
  rw [reflectionExponentC_ofReal, hG, ← Complex.ofReal_cpow hμ.le, ← Complex.ofReal_neg,
    Complex.Gamma_ofReal]
  push_cast
  ring

/-- **The full coefficient is meromorphic where the unit-volume one is.** -/
theorem meromorphicOn_reflectionRFromBar {γ μ : ℝ} (hμ : 0 < μ) {G : ℂ → ℂ} {U : Set ℂ}
    (hG : MeromorphicOn G U) : MeromorphicOn (reflectionRFromBar γ μ G) U := by
  intro z hz
  have hp : AnalyticAt ℂ (reflectionExponentC γ) z := by
    unfold reflectionExponentC
    fun_prop
  have hpow : AnalyticAt ℂ ((μ : ℂ) ^ reflectionExponentC γ ·) z := by
    have hd : Differentiable ℂ ((μ : ℂ) ^ reflectionExponentC γ ·) := fun w =>
      (show DifferentiableAt ℂ (reflectionExponentC γ) w by
        unfold reflectionExponentC
        fun_prop).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hμ.ne'))
    exact hd.analyticAt z
  exact ((hpow.meromorphicAt.mul ((Meromorphic.Gamma _).comp_analyticAt hp.neg)).mul hp.meromorphicAt).mul (hG z hz)

/-- **The unit-volume shift gives the full shift**, off `p(z) = -1`. -/
theorem reflectionRFromBar_shift {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) {G : ℂ → ℂ} {w : ℂ}
    (hrel : G (w - (γ / 2 : ℝ)) = rbarShiftMultiplier γ w * G w)
    (hp : reflectionExponentC γ w + 1 ≠ 0) :
    reflectionRFromBar γ μ G (w - γ / 2) =
      -(μ * Real.pi) * reflectionRFromBar γ μ G w /
        (lFun (-(γ ^ 2) / 4) * lFun (γ * w / 2 - γ ^ 2 / 4) *
          lFun (2 + γ ^ 2 / 2 - γ * w / 2)) := by
  have hw : w - γ / 2 = w - (γ / 2 : ℝ) := by push_cast; ring
  unfold reflectionRFromBar
  rw [hw, hrel, ← hw, reflectionExponentC_sub_half hγ, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hμ.ne'),
    Complex.cpow_one]
  rw [show Complex.Gamma (-reflectionExponentC γ w) =
    (-(reflectionExponentC γ w + 1)) * Complex.Gamma (-(reflectionExponentC γ w + 1)) by
    rw [← Complex.Gamma_add_one _ (neg_ne_zero.mpr hp)]
    ring_nf]
  unfold rbarShiftMultiplier
  rw [show 2 * ((Q γ : ℂ) - w) / γ = reflectionExponentC γ w from rfl]
  ring

/-!
# `DOZZ.reflectionR_first_shift_meromorphic` from its inputs

The holomorphic `R̄`-representation (`DOZZ.reflectionBarR_holomorphic_representation`) gives
`g = coefficient · C̄ₕ(z, γ, z)`, holomorphic near `(γ/2, Q)` with `g = R̄` there. The two-pole
residue identity gives `g(x - γ/2) = m(x) g(x)` for `x` close to `Q`, so `g` continues by the shift
equation to a meromorphic `G` on a horizontal strip ([KRV, §10.2]). Then `R = μ^p Γ(-p) p G` is
meromorphic, equals the probabilistic `R` on `(γ/2, Q)`, and satisfies the first shift near every
point of the strip; extending it by `0` off a thinner strip makes the shift hold along the
codiscrete filter of `ℂ`.
-/

/-- `l` is nonzero on `(1, 2)`. -/
theorem lR_ne_zero_of_mem_one_two {v : ℝ} (h1 : 1 < v) (h2 : v < 2) : lR v ≠ 0 :=
  div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) (by push_cast; linarith)
      (by push_cast; linarith)))

/-- The shift multiplier is analytic and nonzero at a real point of `(γ, Q)`. -/
theorem rbarShiftMultiplier_analyticAt_ne_zero {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ z₀ : ℂ, AnalyticAt ℂ (rbarShiftMultiplier γ) z₀ ∧ rbarShiftMultiplier γ z₀ ≠ 0 := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  set a₁ : ℝ := (γ + Q γ) / 2 with ha₁
  have ha₁1 : γ < a₁ := by linarith
  have ha₁2 : a₁ < Q γ := by linarith
  refine ⟨a₁, (differentiableOn_rbarShiftMultiplier hγ hγ2).analyticAt
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨by assumption, by assumption⟩),
    ?_⟩
  rw [rbarShiftMultiplier_ofReal, Complex.ofReal_ne_zero]
  unfold rbarShiftMultiplierReal
  have hγQ' : γ * Q γ = 2 + γ ^ 2 / 2 := by rw [hQ]; field_simp
  refine div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (by linarith))
    hγ.ne') Real.pi_ne_zero) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact lR_ne_zero_of_mem_neg (by nlinarith) (by nlinarith)
  · exact lR_ne_zero_of_mem_unit (by nlinarith) (by nlinarith)
  · exact lR_ne_zero_of_mem_one_two (by nlinarith) (by nlinarith)

/-- Off one point, eventually in every punctured neighborhood. -/
theorem eventually_ne_nhdsNE_any (x c : ℂ) : ∀ᶠ w in 𝓝[≠] x, w ≠ c := by
  by_cases hxc : x = c
  · subst hxc
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (eventually_ne_nhds hxc)

/-!
# The `R̄` representation and the first shift, with the holomorphic extension discharged

`unitVolumeStructureConstant_holomorphic_near_extended_domain` is proved, so the reductions for
`DOZZ.reflectionBarR_holomorphic_representation` and `DOZZ.reflectionR_first_shift_meromorphic` need
only the γ/2 crossing (`gammaHalf_crossing`), the residue bridge, and (for the first shift) the tail
estimate `twoInsertion_tail_sum_uniform`.
-/

/-- **The `R̄` representation from the γ/2 crossing and the residue bridge.** -/
theorem reflectionBarR_holomorphic_representation_of_crossing_bridge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z)))
    (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α ∈ I,
            IsReflectionData P γ α (B α) Z) ∧
            ∃ V : Set ℂ, IsOpen V ∧
              (∀ α ∈ I, (α : ℂ) ∈ V) ∧
              ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
                (∀ α ∈ I,
                  f (α : ℂ) =
                    (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
                DifferentiableOn ℂ
                  (fun z => rbarCoefficient γ z * f z) V ∧
                (∀ α ∈ I,
                  rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                    (reflectionBarR P γ α (B α) Z : ℂ)) :=
  reflectionBarR_holomorphic_representation_of_deps P X M γ hγ hγ2 hX hM hCross hBridge
    (unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM) I hI

/-- **The first shift of `R` from the γ/2 crossing, the residue bridge and the two-insertion tail
estimate.** -/
theorem reflectionR_first_shift_meromorphic_of_crossing_bridge_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z)))
    (hTail : ∀ (K2 K3 : Set ℂ) (_ : IsCompact K2) (_ : IsCompact K3)
      (_ : ∀ z ∈ K2, 2 ≤ ‖z‖) (_ : ∀ z ∈ K3, 2 ≤ ‖z‖)
      (_ : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
      (A2 A3 : Set ℝ) (_ : IsCompact A2) (_ : IsCompact A3)
      (_ : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
      (_ : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
      (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
      (_ : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
      (_ : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
          ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
            ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
              ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x →
                |(P {ω | ENNReal.ofReal x <
                    localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                  (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                      Real.rpow x (-reflectionExponent γ α2) +
                    oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                      Real.rpow x (-reflectionExponent γ α3))| ≤
                  C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ))) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∀ᶠ z in codiscrete ℂ,
                R (z - γ / 2) =
                  -(μ * Real.pi) * R z /
                    (lFun (-(γ ^ 2) / 4) *
                      lFun (γ * z / 2 - γ ^ 2 / 4) *
                      lFun (2 + γ ^ 2 / 2 - γ * z / 2)) :=
  by
  /- **`DOZZ.reflectionR_first_shift_meromorphic` from its inputs.** The hypotheses are, at the given
  field and chaos, the unit-volume conjunct of `gammaHalf_crossing`, the conclusions of
  `unitVolumeStructureConstant_threeToTwo_residue_bridge`, of `twoInsertion_tail_sum_uniform` (through
  the two-pole expansion) and of `unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ := id (unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM)
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  -- the holomorphic `R̄`-representation on the whole reflection interval
  obtain ⟨B, Z, hSLP, hRD, V, hV, hVI, f, -, -, hcf, hcoef⟩ :=
    reflectionBarR_holomorphic_representation_of_deps P X M γ hγ hγ2 hX hM hCross hBridge (unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM)
      (Ioo (γ / 2) (Q γ)) (fun α hα => hα)
  set g : ℂ → ℂ := fun z => rbarCoefficient γ z * f z with hg
  -- the unit-volume shift near `Q`
  obtain ⟨η₀, hη₀, hwin⟩ := exists_twoPoleWindow hγ hγ2
  set η₁ := min η₀ (2 / γ - γ / 2) with hη₁
  have hη₁pos : 0 < η₁ := lt_min hη₀ (by linarith)
  have hη₁le : η₁ ≤ 2 / γ - γ / 2 := min_le_right _ _
  have hrel : ∀ x : ℝ, Q γ - η₁ < x → x < Q γ →
      g ((x : ℂ) - ((γ / 2 : ℝ) : ℂ)) = rbarShiftMultiplier γ x * g x := by
    intro x hx1 hx2
    obtain ⟨δ, hW⟩ := hwin (Q γ - x) (by linarith)
      (by have := min_le_left η₀ (2 / γ - γ / 2); linarith)
    have hx3 : γ < x := by linarith
    have hshift := reflectionBarR_shift_of_window P X M hγ hγ2 hX hM hCross hBridge hTail hV₃
      hV₃mem hf₃ hf₃eq hW (B (x - γ / 2)) Z
      (by simpa using hRD _ ⟨by linarith, by linarith⟩) (B x) Z
      (by simpa using hRD _ ⟨by linarith, hx2⟩)
    rw [sub_sub_cancel] at hshift
    simp only [hg, ← Complex.ofReal_sub, hcoef (x - γ / 2) ⟨by linarith, by linarith⟩,
      hcoef x ⟨by linarith, hx2⟩, rbarShiftMultiplier_ofReal, hshift]
    push_cast
    ring
  -- continuation by the shift equation
  obtain ⟨h, hh, G, hGm, hGg, hGrel⟩ := exists_meromorphicOn_strip_of_shift (c := γ / 2)
    (a := γ / 2) (b := Q γ) (d₁ := Q γ - η₁) (d₂ := Q γ) (by positivity)
    (by linarith) (by linarith) (by linarith) le_rfl hV
    (fun x h1 h2 => hVI x ⟨h1, h2⟩) hcf (meromorphicOn_rbarShiftMultiplier γ)
    (rbarShiftMultiplier_analyticAt_ne_zero hγ hγ2) hrel
  -- the full coefficient, cut off outside a thinner strip
  set R : ℂ → ℂ := reflectionRFromBar γ μ G with hR
  set Rf : ℂ → ℂ := fun z => if |z.im| < h / 2 then R z else 0 with hRf
  have hRfin : ∀ z : ℂ, |z.im| < h / 2 → Rf z = R z := fun z hz => by simp [hRf, hz]
  have hRfout : ∀ z : ℂ, ¬ |z.im| < h / 2 → Rf z = 0 := fun z hz => by simp [hRf, hz]
  refine ⟨B, Z, hSLP, fun α h1 h2 => hRD α ⟨h1, h2⟩, h / 2, half_pos hh, Rf, ?_, ?_, ?_⟩
  · -- meromorphy on the thinner strip
    intro z hz
    have hz' : |z.im| < h / 2 := hz
    have hzh : z ∈ horizontalStrip h := by
      change _ < h
      linarith
    refine (meromorphicOn_reflectionRFromBar (γ := γ) hμ hGm z hzh).congr ?_
    have hopen : IsOpen {w : ℂ | |w.im| < h / 2} := isOpen_horizontalStrip (h / 2)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz')] with w hw
    exact (hRfin w hw).symm
  · -- values on the reflection interval
    intro α h1 h2
    exact hRfin α (by rw [Complex.ofReal_im, abs_zero]; positivity) ▸ reflectionRFromBar_ofReal P hμ α (B α) Z
      ((hGg α h1 h2).trans (hcoef α ⟨h1, h2⟩))
  · -- the first shift along the codiscrete filter
    rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
    intro x
    have hzero : ∀ w : ℂ, ¬ |w.im| < h / 2 →
        Rf (w - γ / 2) = -(μ * Real.pi : ℂ) * Rf w /
          (lFun (-((γ : ℂ) ^ 2) / 4) * lFun ((γ : ℂ) * w / 2 - (γ : ℂ) ^ 2 / 4) *
            lFun (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * w / 2)) := fun w hw => by
      have hw' : ¬ |(w - γ / 2).im| < h / 2 := by
        simpa using hw
      simp [hRfout w hw, hRfout _ hw']
    by_cases hx : |x.im| < h
    · filter_upwards [hGrel x hx, eventually_ne_nhdsNE_any x (Q γ + γ / 2)] with w hw1 hw2
      by_cases hw : |w.im| < h / 2
      · have hw' : |(w - γ / 2).im| < h / 2 := by simpa using hw
        rw [hRfin w hw, hRfin _ hw']
        refine reflectionRFromBar_shift hγ hμ hw1 ?_
        intro hp
        apply hw2
        unfold reflectionExponentC at hp
        have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
        grind
      · exact hzero w hw
    · have hopen : IsOpen {w : ℂ | h / 2 < |w.im|} :=
        isOpen_lt continuous_const Complex.continuous_im.abs
      have hxo : h / 2 < |x.im| := by
        have := not_lt.mp hx
        linarith
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxo)] with w hw
      grind

/-- **The `R̄` representation from the γ/2 crossing alone** (the residue bridge is the theorem
`unitVolumeStructureConstant_threeToTwo_residue_bridge`). -/
theorem reflectionBarR_holomorphic_representation_of_crossing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α ∈ I,
            IsReflectionData P γ α (B α) Z) ∧
            ∃ V : Set ℂ, IsOpen V ∧
              (∀ α ∈ I, (α : ℂ) ∈ V) ∧
              ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
                (∀ α ∈ I,
                  f (α : ℂ) =
                    (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
                DifferentiableOn ℂ
                  (fun z => rbarCoefficient γ z * f z) V ∧
                (∀ α ∈ I,
                  rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                    (reflectionBarR P γ α (B α) Z : ℂ)) :=
  reflectionBarR_holomorphic_representation_of_crossing_bridge P X M γ hγ hγ2 hX hM hCross
    (fun α2 α3 hα =>
      unitVolumeStructureConstant_threeToTwo_residue_bridge P X M γ α2 α3 hγ hγ2 hα hX hM) I hI

/-- **The first shift of `R` from the γ/2 crossing alone** (the residue bridge and the tail estimate
are the theorems `unitVolumeStructureConstant_threeToTwo_residue_bridge` and
`twoInsertion_tail_sum_uniform`). -/
theorem reflectionR_first_shift_meromorphic_of_crossing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∀ᶠ z in codiscrete ℂ,
                R (z - γ / 2) =
                  -(μ * Real.pi) * R z /
                    (lFun (-(γ ^ 2) / 4) *
                      lFun (γ * z / 2 - γ ^ 2 / 4) *
                      lFun (2 + γ ^ 2 / 2 - γ * z / 2)) :=
  reflectionR_first_shift_meromorphic_of_crossing_bridge_tail P X M γ μ hγ hγ2 hμ hX hM hCross
    (fun α2 α3 hα =>
      unitVolumeStructureConstant_threeToTwo_residue_bridge P X M γ α2 α3 hγ hγ2 hα hX hM)
    (fun K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3 F2s F3s radius supBound
        derivBound lowerBound hF2 hF3 =>
      sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail P X M γ hγ hγ2 hX hM
        K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3
        F2s F3s radius supBound derivBound lowerBound hF2 hF3
        (DOZZ.oneInsertion_tail_uniform P X M γ hγ hγ2 hX hM))

end DOZZ.Proofs
