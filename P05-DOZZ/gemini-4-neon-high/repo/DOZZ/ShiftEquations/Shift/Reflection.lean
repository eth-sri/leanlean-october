/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Shift.Continuation3
public import DOZZ.Statements.Correlations.BridgeMultiplicity
public import DOZZ.Statements.Brownian.ReflectionBarR
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Brownian.IsReflectionData
public import DOZZ.Statements.Defs.IsEquatorGFF
public import DOZZ.Statements.Defs.IsGMCOf
import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
import DOZZ.Correlations.Symmetry.InversionSwap
import DOZZ.Brownian.Reflection.WitnessIndependence
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The unit-volume reflection relation near `Q` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

/-- Real points approach a real point from the punctured complex neighborhood. -/
theorem tendsto_ofReal_nhdsNE_slice (x₀ : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hs => by simpa [Complex.ofReal_inj] using hs)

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
  have h12 : 2 * η < 1 / γ := by have : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp; linarith
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ); set w : ℂ := ((2 / γ + η : ℝ) : ℂ)
  have hBslice (z : ℂ) : crossB3 γ u₂ z w = (γ / 4 : ℂ) * (z - 2 * η) := by
    unfold crossB3; dsimp [u₂, w]; push_cast; field_simp; ring
  have hRegEq {z : ℂ} (hz : z ≠ 2 * η) :
      crossingMultiplier3Reg γ u₂ z w = (z - 2 * η) * crossingMultiplier3 γ u₂ z w := by
    rw [crossingMultiplier3Reg_eq_mul (by rw [hBslice]; exact mul_ne_zero (div_ne_zero hγ0 (by norm_num)) (sub_ne_zero.mpr hz)),
      hBslice]; field_simp
  have hDiffReg {z : ℂ} (hz1 : -(2 * η) - δ < z.re) (hz2 : z.re < 2 / γ) :
      DifferentiableAt ℂ (fun s => crossingMultiplier3Reg γ u₂ s w) z :=
    differentiableAt_crossingMultiplier3Reg (φ₁ := fun _ => u₂) (φ₂ := id) (φ₃ := fun _ => w)
      (differentiableAt_const _) differentiableAt_id (differentiableAt_const _)
      (by rw [crossA3_add_one_re]; dsimp [u₂, w]; simp only [Complex.ofReal_re, id]
          have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + z.re + (2 / γ + η) - Q γ - γ) hγ (by linarith)
          rw [show γ / 4 * -(2 / γ) = -(1 / 2) by field_simp; ring] at h1; linarith)
      (by have hre : (crossB3 γ u₂ z w + 1).re = γ / 4 * (z.re - 2 * η) + 1 := by rw [hBslice]; simp [Complex.mul_re]
          rw [show id z = z from rfl, hre]
          have h1 := quarter_mul_lt (u := -(4 / γ)) (v := z.re - 2 * η) hγ (by linarith)
          rw [show γ / 4 * -(4 / γ) = -1 by field_simp] at h1; linarith)
      (by rw [one_sub_crossC3_re]; dsimp [w]; rw [Complex.ofReal_re]; exact mul_pos (by positivity) (by linarith))
      (by rw [one_sub_mul_half_re]; have := mul_lt_mul_of_pos_left hz2 hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; linarith)
  -- Analytic agreement on `(-2η, 1/γ)`
  have hslice {x : ℝ} (hx₁ : -(2 * η) < x) (hx₂ : x < 1 / γ) :
      R₁ + ((x : ℂ) - 2 * η) * R₂ / ((x : ℂ) + 2 * η) + ((x : ℂ) - 2 * η) * r x =
        crossingMultiplier3Reg γ u₂ x w * f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x) := by
    set D : Set ℂ := (V ∩ {z | z + 2 * η ≠ 0}) ∩
      ({z | -(2 * η) - δ < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w ⁻¹' V₃)
    have hDo : IsOpen D := (hV.inter (isOpen_ne_fun (by fun_prop) continuous_const)).inter
      (((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
        (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous))
    have hJD (t : ℝ) (h1 : -(2 * η) < t) (h2' : t < 1 / γ) : (t : ℂ) ∈ D :=
      ⟨⟨hVx t ⟨by linarith, h2'⟩, by exact_mod_cast (show t + 2 * η ≠ 0 by linarith)⟩,
       ⟨⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_re]; linarith⟩, by
          change tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (t : ℂ) ∈ V₃
          rw [tripleSecond_ofReal]
          exact hV₃mem ![Q γ - η, t + γ / 2, 2 / γ + η] (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 h1 (by linarith))⟩⟩
    set x₀ := (2 * η + 1 / γ) / 2
    have hEq := ((DifferentiableOn.mono (f := fun z => R₁ + (z - 2 * η) * R₂ / (z + 2 * η) + (z - 2 * η) * r z)
        (fun z hz => DifferentiableAt.differentiableWithinAt <|
          ((differentiableAt_const R₁).add ((((differentiableAt_id.sub (differentiableAt_const _)).mul_const R₂).div
            (differentiableAt_id.add (differentiableAt_const _)) hz.1.2))).add
            ((differentiableAt_id.sub (differentiableAt_const _)).mul (hr.differentiableAt (hV.mem_nhds hz.1.1))))
        (connectedComponentIn_subset D (x₀ : ℂ))).analyticOnNhd hDo.connectedComponentIn).eqOn_of_preconnected_of_frequently_eq
      ((DifferentiableOn.mono (f := fun z => crossingMultiplier3Reg γ u₂ z w * f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w z))
        (fun z hz => ((hDiffReg hz.2.1.1 hz.2.1.2).mul
          ((hf₃.differentiableAt (hV₃.mem_nhds hz.2.2)).comp z ((differentiable_tripleSecond _ _ _) z))).differentiableWithinAt)
        (connectedComponentIn_subset D (x₀ : ℂ))).analyticOnNhd hDo.connectedComponentIn)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hJD x₀ (by linarith) (by linarith)))
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently <| Eventually.frequently <| by
        filter_upwards [(tendsto_ofReal_nhdsNE_slice x₀).eventually
            ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hFexp) (x₀ : ℂ)),
          eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun _ h => h)]
          with t hEt hIt
        have hne : (t : ℂ) - 2 * η ≠ 0 := by exact_mod_cast (show t - 2 * η ≠ 0 by linarith [hIt.1])
        have hne' : (t : ℂ) + 2 * η ≠ 0 := by exact_mod_cast (show t + 2 * η ≠ 0 by linarith [hIt.1])
        have hR : f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w t) =
            (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ) := by
          rw [tripleSecond_ofReal]
          exact hf₃eq ![Q γ - η, t + γ / 2, 2 / γ + η] (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith [hIt.1]) (by linarith [hIt.2]))
        calc R₁ + ((t : ℂ) - 2 * η) * R₂ / ((t : ℂ) + 2 * η) + ((t : ℂ) - 2 * η) * r t
            = ((t : ℂ) - 2 * η) * (R₁ / ((t : ℂ) - 2 * η) + R₂ / ((t : ℂ) + 2 * η) + r t) := by field_simp
          _ = ((t : ℂ) - 2 * η) * F t := by rw [hEt (hVx t ⟨by linarith [hIt.1], hIt.2⟩)]
          _ = ((t : ℂ) - 2 * η) * (crossingMultiplier3 γ u₂ t w *
                (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ)) := by
              rw [hFx t hIt, unitVolume_crossing_slice P M hγ hγ2 hCross hV₃ hV₃mem hf₃ hf₃eq hη hη4 hηγ hIt.1 (by linarith [hIt.2]),
                Complex.ofReal_mul, crossingMultiplier3_ofReal hγ]
          _ = _ := by rw [hR, hRegEq (fun h => hne (by rw [h]; ring))]; ring)
    exact hEq ((isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2) ⟨x, ⟨hx₁, hx₂⟩, rfl⟩)
  -- Residue bridge at `(2/γ + η, Q - η)` and limit `x ↓ -2η`
  obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (2 / γ + η) (Q γ - η)
    ⟨by positivity, by rw [hQ]; linarith, by rw [hQ]; linarith, by linarith⟩
  set Rb := reflectionBarR P γ (Q γ - η) (B' (Q γ - η)) Z'
  have hCb : Tendsto (fun x : ℝ => (x + 2 * η) *
      unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η))
      (𝓝[>] (-(2 * η))) (𝓝 (4 * η / γ * Rb)) := by
    have hshift : Tendsto (fun x : ℝ => x + 2 * η) (𝓝[>] (-(2 * η))) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using (by fun_prop : Continuous fun x : ℝ => x + 2 * η).tendsto (-(2 * η))).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x (hx : -(2 * η) < x) => by change 0 < x + 2 * η; linarith)
    have h := hLim.comp hshift
    rw [show bridgeMultiplicity (2 / γ + η) (Q γ - η) = 2 by
          simp [bridgeMultiplicity, show 2 / γ + η ≠ Q γ - η by rw [hQ]; linarith],
        show reflectionExponent γ (Q γ - η) = 2 * η / γ by unfold reflectionExponent; ring,
        show (2 : ℝ) * (2 * η / γ) * Rb = 4 * η / γ * Rb by ring] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [show Q γ - η - (2 / γ + η) + (x + 2 * η) = x + γ / 2 by rw [hQ]; ring,
      unitVolumeStructureConstant_swap13 P X M γ (Q γ - η) (x + γ / 2) (2 / γ + η) hγ hγ2 hX hM,
      unitVolumeStructureConstant_swap12 P X M γ (2 / γ + η) (x + γ / 2) (Q γ - η) hγ hγ2 hX hM]
  have hRside : Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (crossingMultiplier3Reg γ u₂ x w *
      f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x))) (𝓝[>] (-(2 * η)))
      (𝓝 (crossingMultiplier3Reg γ u₂ ((-(2 * η) : ℝ) : ℂ) w * ((4 * η / γ * Rb : ℝ) : ℂ))) := by
    refine ((((hDiffReg (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto _)).mono_left nhdsWithin_le_nhds).mul
      ((Complex.continuous_ofReal.tendsto _).comp hCb)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show -(2 * η) < 2 / γ by linarith)] with x hx
    simp only [Function.comp_apply]
    rw [tripleSecond_ofReal, hf₃eq ![Q γ - η, x + γ / 2, 2 / γ + η] (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 hx.1 hx.2)]
    push_cast; ring
  have hLside : Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (R₁ + ((x : ℂ) - 2 * η) * R₂ /
      ((x : ℂ) + 2 * η) + ((x : ℂ) - 2 * η) * r x)) (𝓝[>] (-(2 * η))) (𝓝 (-(4 * η) * R₂)) := by
    have hrc := (hr.differentiableAt (hV.mem_nhds (hVx _ ⟨by linarith, by linarith⟩))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
    have hx := Complex.continuous_ofReal.continuousAt (x := -(2 * η))
    have hG := ((((hx.add continuousAt_const).mul continuousAt_const).add
      ((hx.sub continuousAt_const).mul continuousAt_const)).add
      (((hx.add continuousAt_const).mul (hx.sub continuousAt_const)).mul hrc)).tendsto
    rw [show (((-(2 * η) : ℝ) : ℂ) + 2 * η) * R₁ + (((-(2 * η) : ℝ) : ℂ) - 2 * η) * R₂ +
        (((-(2 * η) : ℝ) : ℂ) + 2 * η) * (((-(2 * η) : ℝ) : ℂ) - 2 * η) * r ((-(2 * η) : ℝ) : ℂ) =
        -(4 * η) * R₂ by push_cast; ring] at hG
    refine (hG.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun x (hx : -(2 * η) < x) => ?_)
    have hne : (x : ℂ) + 2 * η ≠ 0 := by exact_mod_cast (show x + 2 * η ≠ 0 by linarith)
    field_simp
  have huniq := tendsto_nhds_unique (hLside.congr' <|
    (Ioo_mem_nhdsGT (show -(2 * η) < 1 / γ by linarith)).mono fun x hx => by rw [hslice hx.1 hx.2]) hRside
  rw [hRegEq (by push_cast; intro h; exact (show (4 * η : ℝ) ≠ 0 by positivity)
      (by exact_mod_cast (show (4 * η : ℂ) = 0 by linear_combination -h))), crossingMultiplier3_ofReal hγ] at huniq
  have hR2 : R₂ = (crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) : ℂ) * ((4 * η / γ * Rb : ℝ) : ℂ) :=
    mul_left_cancel₀ (neg_ne_zero.mpr (by exact_mod_cast (show (4 * η : ℝ) ≠ 0 by positivity))) (by rw [huniq]; push_cast; ring)
  rw [hR2, reflectionBarR_eq_of_isReflectionData P P γ (Q γ - η) B₂ Z₂ (B' (Q γ - η)) Z' h₂ hRD']
  push_cast; ring

end DOZZ.Proofs
