/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Rbar.Residue
public import DOZZ.ShiftEquations.Rbar.Continuation
public import DOZZ.Statements.Correlations.BridgeMultiplicity
public import DOZZ.Statements.Brownian.ReflectionBarR
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Brownian.IsReflectionData
public import DOZZ.Statements.Defs.IsEquatorGFF
public import DOZZ.Statements.Defs.IsGMCOf
import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.ShiftEquations.Reflection.Witness

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **`DOZZ.reflectionBarR_holomorphic_representation` from its inputs.** The hypotheses are, at the
given field and chaos, the unit-volume conjunct of `gammaHalf_crossing`, the conclusion of
`unitVolumeStructureConstant_threeToTwo_residue_bridge`, and the conclusion of
`unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
theorem reflectionBarR_holomorphic_representation_of_deps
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
    (hHolo : ∃ V : Set (Fin 3 → ℂ), IsOpen V ∧
      (∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) ∧
      ∃ f : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ f V ∧
        ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
          f (complexifyNCharges α) =
            (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
      (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
        (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
        DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
        (∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) = (reflectionBarR P γ α (B α) Z : ℂ)) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ := hHolo
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ (by norm_num) hγ]; nlinarith
  have hES : ∀ {a : ℝ}, γ / 2 < a → a < Q γ → ExtendedSeiberg3 γ a γ a := fun ha₁ ha₂ =>
    extendedSeiberg3_of_lt hγ ha₂ (by rw [hQ]; linarith) ha₂ (by rw [hQ]; linarith) (by linarith) (by linarith) (by linarith)
  let tr : ℂ → Fin 3 → ℂ := fun z => ![z, (γ : ℂ), z]
  have htr_diff : Differentiable ℂ tr := differentiable_pi.2 fun i => by fin_cases i <;> fun_prop
  have htr_real (t : ℝ) : tr (t : ℂ) = complexifyNCharges ![t, γ, t] := funext fun i => by fin_cases i <;> simp [tr, complexifyNCharges]
  let a₀ : ℝ := (γ / 2 + Q γ) / 2
  obtain ⟨B₀, Z, hSLP, hRD₀, -⟩ := hBridge (a₀ - γ / 2) a₀ ⟨by dsimp [a₀]; rw [hQ]; linarith, by linarith,
    by dsimp [a₀]; rw [hQ]; linarith, by dsimp [a₀]; rw [hQ]; linarith⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family_of_isReflectionData P X γ a₀ M Z (B₀ a₀) hSLP hRD₀
  have hf (α : ℝ) (h1 : γ / 2 < α) (h2 : α < Q γ) : f₃ (tr (α : ℂ)) = (unitVolumeStructureConstant P M γ α γ α : ℂ) := by
    rw [htr_real]; exact hf₃eq ![α, γ, α] (hES h1 h2)
  have hR (a : ℝ) (ha₁ : γ / 2 < a) (ha₂ : a < Q γ) :
      reflectionBarR P γ a (B a) Z = rbarCoefficientReal γ a * unitVolumeStructureConstant P M γ a γ a := by
    obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (a - γ / 2) a ⟨by linarith, by linarith, ha₁, ha₂⟩
    rw [reflectionBarR_eq_of_isReflectionData P P γ a (B a) Z (B' a) Z' (hB a ha₂) hRD']
    have hlt : γ / 2 < min (2 / γ) (2 * a - γ / 2) := lt_min hγh (by linarith)
    have hshift : Tendsto (fun ε : ℝ => ε - γ / 2) (𝓝[>] (γ / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [sub_self] using ((by fun_prop : Continuous fun ε : ℝ => ε - γ / 2).tendsto (γ / 2)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hε => sub_pos.mpr hε)
    have hLeft : Tendsto (fun ε : ℝ => (ε - γ / 2) * unitVolumeStructureConstant P M γ (a - γ / 2) ε a) (𝓝[>] (γ / 2))
        (𝓝 (bridgeMultiplicity (a - γ / 2) a * reflectionExponent γ a * reflectionBarR P γ a (B' a) Z')) :=
      (hLim.comp hshift).congr fun ε => by
        simp only [Function.comp_apply, show a - (a - γ / 2) + (ε - γ / 2) = ε by ring,
          unitVolumeStructureConstant_swap12 P X M γ ε (a - γ / 2) a hγ hγ2 hX hM]
    have hev : ∀ᶠ ε in 𝓝[>] (γ / 2), (ε - γ / 2) * unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
        (ε - γ / 2) * crossingMultiplierReal γ ε a * unitVolumeStructureConstant P M γ a (ε + γ / 2) a :=
      (Ioo_mem_nhdsGT hlt).mono fun ε hε => by
        rw [unitVolume_crossing_diag_continued P M hγ hε.1 (hε.2.trans_le (min_le_left _ _))
          (fun a' h1 h2 => hCross 1 a' ε a' one_pos hε.1 (hε.2.trans_le (min_le_left _ _)) h1 h1 h2)
          hV₃ hV₃mem hf₃ hf₃eq (by linarith [hε.2.trans_le (min_le_right _ _)]) ha₂]; ring
    have hcurve : Continuous fun ε : ℝ => complexifyNCharges ![a, ε + γ / 2, a] :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_const; (show Continuous fun ε : ℝ => ((ε + γ / 2 : ℝ) : ℂ); fun_prop); exact continuous_const]
    have hf₃c := (hf₃.differentiableAt (hV₃.mem_nhds (hV₃mem ![a, γ, a] (hES ha₁ ha₂)))).continuousAt.tendsto.comp
      (hcurve.tendsto' (γ / 2) _ (by rw [add_halves]))
    have hRight0 : Tendsto (fun ε : ℝ => unitVolumeStructureConstant P M γ a (ε + γ / 2) a) (𝓝[>] (γ / 2))
        (𝓝 (unitVolumeStructureConstant P M γ a γ a)) := by
      rw [← (congrArg Complex.re (hf₃eq ![a, γ, a] (hES ha₁ ha₂))).trans (Complex.ofReal_re _)]
      refine (((Complex.continuous_re.tendsto _).comp hf₃c).mono_left nhdsWithin_le_nhds).congr'
        ((Ioo_mem_nhdsGT hlt).mono fun ε hε => (congrArg Complex.re (hf₃eq ![a, ε + γ / 2, a]
          (extendedSeiberg3_raise (a := a) hγ hε.1 (hε.2.trans_le (min_le_left _ _))
            (by linarith [hε.2.trans_le (min_le_right _ _)]) ha₂))).trans (Complex.ofReal_re _))
    have huniq := tendsto_nhds_unique (hLeft.congr' hev) ((tendsto_sub_mul_crossingMultiplierReal hγ hγ2 ha₁ ha₂).mul hRight0)
    rw [show bridgeMultiplicity (a - γ / 2) a = 2 by simp [bridgeMultiplicity, show a - γ / 2 ≠ a by linarith]] at huniq
    have hp : 0 < reflectionExponent γ a := div_pos (by linarith) hγ
    exact mul_left_cancel₀ (show (2 : ℝ) * reflectionExponent γ a ≠ 0 by positivity) (by rw [huniq]; ring)
  refine ⟨B, Z, hSLP, fun α hα => hB α (hI α hα).2, reflectionStrip γ ∩ tr ⁻¹' V₃,
    (isOpen_reflectionStrip γ).inter (hV₃.preimage htr_diff.continuous),
    fun α hα => ⟨⟨by simpa using (hI α hα).1, by simpa using (hI α hα).2⟩, by
      change tr (α : ℂ) ∈ V₃; rw [htr_real]; exact hV₃mem ![α, γ, α] (hES (hI α hα).1 (hI α hα).2)⟩,
    fun z => f₃ (tr z), hf₃.comp htr_diff.differentiableOn fun _ hz => hz.2,
    fun α hα => hf α (hI α hα).1 (hI α hα).2,
    ((differentiableOn_rbarCoefficient hγ).mono inter_subset_left).mul (hf₃.comp htr_diff.differentiableOn fun _ hz => hz.2),
    fun α hα => by beta_reduce; rw [hf α (hI α hα).1 (hI α hα).2, hR α (hI α hα).1 (hI α hα).2, rbarCoefficient_ofReal]; push_cast; ring⟩

end DOZZ.Proofs

end
