/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.ShiftEquations.Gluing.Meromorphy
public import DOZZ.Statements.Defs.ExtendedSeiberg3
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
public import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.Complex.Basic

@[expose] public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- Two germs that agree on a punctured neighbourhood and are continuous at the point agree at
the point. -/
theorem eq_of_eventuallyEq_nhdsNE_of_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝[≠] z] g) (hf : ContinuousAt f z) (hg : ContinuousAt g z) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

private theorem slice_props {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hb : Q γ - η < b ∧ b < Q γ) (hc : Q γ - η < c ∧ c < Q γ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {h : ℝ} (hh : 0 < h) {C : ℂ → ℂ} (hCm : MeromorphicOn C (horizontalStrip h))
    (hCv : ∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α b c : ℂ))
    {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < Q γ) :
    (C =ᶠ[𝓝[≠] (x : ℂ)] fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z)) ∧
    AnalyticAt ℂ (fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z)) (x : ℂ) ∧
    structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) (x : ℂ)) = (structureConstant P M γ μ x b c : ℂ) := by
  have hES (t : ℝ) (h1 : 2 * η < t) (h2 : t < Q γ) : ExtendedSeiberg3 γ t b c :=
    extendedSeiberg3_slice hγ hγ2 hη hb hc
      (lt_of_lt_of_le' h1 (by linarith [max_lt (show b - c < η by linarith) (show c - b < η by linarith), hη.1])) h2
  have hgval (t : ℝ) (h1 : 2 * η < t) (h2 : t < Q γ) :
      structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) (t : ℂ)) = (structureConstant P M γ μ t b c : ℂ) := by
    rw [tripleFirst_ofReal]; exact structureConstantH_complexify P M hμ ![t, b, c] (hf₃eq ![t, b, c] (hES t h1 h2))
  let D : Set ℂ := horizontalStrip h ∩ tripleFirst (b : ℂ) (c : ℂ) ⁻¹' V₃
  have hxW : (x : ℂ) ∈ connectedComponentIn D (x : ℂ) := mem_connectedComponentIn
    ⟨by change |((x : ℝ) : ℂ).im| < h; simpa using hh, by change tripleFirst _ _ (x : ℂ) ∈ V₃; rw [tripleFirst_ofReal]; exact hV₃mem _ (hES x hx₁ hx₂)⟩
  have hWsub : connectedComponentIn D (x : ℂ) ⊆ D := connectedComponentIn_subset D _
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x, C t = structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) (t : ℂ)) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₁ hx₂) fun t ht => (hCv t ht.1 ht.2).trans (hgval t ht.1 ht.2).symm)
  refine ⟨ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (fun z hz => hCm z (hWsub hz).1)
      (fun z hz => meromorphicOn_structureConstantH_comp hV₃ hf₃ hμ (differentiable_tripleFirst _ _) z (hWsub hz).2)
      isPreconnected_connectedComponentIn hxW hxW ((tendsto_ofReal_nhdsNE_slice x).frequently hev.frequently),
    analyticAt_structureConstantH_comp hV₃ hf₃ hμ (differentiable_tripleFirst _ _)
      (by rw [tripleFirst_ofReal]; exact hV₃mem ![x, b, c] (hES x hx₁ hx₂))
      (fun n hn => by
        rw [tripleFirst_ofReal, sExpC_complexify] at hn
        have hs : 0 < sExp γ x b c := div_pos (by linarith [hb.1, hc.1]) hγ
        have hn' : sExp γ x b c = -(n : ℝ) := by exact_mod_cast hn
        linarith [Nat.cast_nonneg (α := ℝ) n]),
    hgval x hx₁ hx₂⟩

/-- **The first structure shift at an exact real point** near `Q`, from a strip function of
`DOZZ.structureConstant_first_shift_strip`. -/
theorem firstShift_exact_of_strip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ) (hb : Q γ - η < b ∧ b < Q γ)
    (hc : Q γ - η < c ∧ c < Q γ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {h : ℝ} (hh : 0 < h) {C : ℂ → ℂ} (hCm : MeromorphicOn C (horizontalStrip h))
    (hCv : ∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α b c : ℂ))
    (hCs : ∀ᶠ z in codiscrete ℂ, C (z + γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * C (z - γ / 2))
    {α : ℝ} (hα₁ : 2 * η + γ < α) (hα₂ : α < Q γ)
    (hA : AnalyticAt ℂ (fun z => shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ)) ((α : ℂ) - γ / 2)) :
    (structureConstant P M γ μ α b c : ℂ) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) ((α : ℂ) - γ / 2) (b : ℂ) (c : ℂ) *
        (structureConstant P M γ μ (α - γ) b c : ℂ) := by
  let g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z)
  set z₀ : ℂ := (α : ℂ) - γ / 2 with hz₀
  obtain ⟨hg₁, hga₁, hv₁⟩ := slice_props P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ hf₃eq hh hCm hCv (x := α) (by linarith) hα₂
  obtain ⟨hg₂, hga₂, hv₂⟩ := slice_props P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ hf₃eq hh hCm hCv (x := α - γ) (by linarith) (by linarith)
  have hsub : z₀ - (γ : ℂ) / 2 = ((α - γ : ℝ) : ℂ) := by rw [hz₀]; push_cast; ring
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, g (z + γ / 2) = -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * g (z - γ / 2) := by
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hCs) z₀,
      ShiftGluing.eventually_comp_add (z := z₀) ((γ : ℂ) / 2) (by rw [hz₀, sub_add_cancel]; exact hg₁),
      ShiftGluing.eventually_comp_sub (z := z₀) ((γ : ℂ) / 2) (hsub ▸ hg₂)] with z h0 h1 h2
    rw [← h1, ← h2]; exact h0
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    (ContinuousAt.comp (f := fun w : ℂ => w + (γ : ℂ) / 2) (by rw [hz₀, sub_add_cancel]; exact hga₁.continuousAt) (by fun_prop))
    ((continuousAt_const.mul hA.continuousAt).mul (ContinuousAt.comp (f := fun w : ℂ => w - (γ : ℂ) / 2) (hsub ▸ hga₂.continuousAt) (by fun_prop)))
  rwa [show z₀ + (γ : ℂ) / 2 = (α : ℂ) by rw [hz₀, sub_add_cancel], hsub, hv₁, hv₂] at hpt

/-- **The reflected γ/2 shift at an exact real point** to the right of `Q`, from strip functions of
`DOZZ.structureConstant_reflected_shift_and_gluing` and a reference reflection germ `R`. -/
theorem reflectedShift_exact_of_strip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ) (hb : Q γ - η < b ∧ b < Q γ)
    (hc : Q γ - η < c ∧ c < Q γ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {h : ℝ} (hh : 0 < h) {C Rs R : ℂ → ℂ} (hCm : MeromorphicOn C (horizontalStrip h))
    (hRsm : MeromorphicOn Rs (horizontalStrip h)) (hRm : MeromorphicOn R (horizontalStrip h))
    (hCv : ∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α b c : ℂ))
    (hRsR : ∀ α : ℝ, γ / 2 < α → α < Q γ → Rs (α : ℂ) = R (α : ℂ))
    (hrefl : ∀ᶠ z in codiscrete ℂ, Rs (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * C (z - γ / 2))
    {α : ℝ} (hα₁ : Q γ < α) (hα₂ : α < Q γ + γ)
    (hR : AnalyticAt ℂ R (α : ℂ))
    (hA : AnalyticAt ℂ (fun z => shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ)) ((α : ℂ) - γ / 2)) :
    R α * (structureConstant P M γ μ (2 * Q γ - α) b c : ℂ) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) ((α : ℂ) - γ / 2) (b : ℂ) (c : ℂ) *
        (structureConstant P M γ μ (α - γ) b c : ℂ) := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ (by norm_num) hγ]; nlinarith
  let g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z)
  set z₀ : ℂ := (α : ℂ) - γ / 2 with hz₀
  obtain ⟨hg₁, hga₁, hv₁⟩ := slice_props P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ hf₃eq hh hCm hCv (x := 2 * Q γ - α) (by linarith [hη.2]) (by linarith)
  obtain ⟨hg₂, hga₂, hv₂⟩ := slice_props P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ hf₃eq hh hCm hCv (x := α - γ) (by linarith [hη.2]) (by linarith)
  have hRR : Rs =ᶠ[𝓝[≠] (α : ℂ)] R := by
    let x₀ : ℝ := (γ / 2 + Q γ) / 2
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, Rs t = R t :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem
        (Ioo_mem_nhds (by dsimp [x₀]; rw [hQ]; linarith) (by dsimp [x₀]; rw [hQ]; linarith)) fun t ht => hRsR t ht.1 ht.2)
    exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hRsm hRm (isPreconnected_horizontalStrip h)
      (by change |((x₀ : ℝ) : ℂ).im| < h; simpa using hh) (by change |((α : ℝ) : ℂ).im| < h; simpa using hh)
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently hev.frequently)
  have href : 2 * (Q γ : ℂ) - γ / 2 - z₀ = ((2 * Q γ - α : ℝ) : ℂ) := by rw [hz₀]; push_cast; ring
  have hsub : z₀ - (γ : ℂ) / 2 = ((α - γ : ℝ) : ℂ) := by rw [hz₀]; push_cast; ring
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, R (z + γ / 2) * g (2 * Q γ - z - γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * g (z - γ / 2) := by
    have e₁ : ∀ᶠ z in 𝓝[≠] z₀, C (2 * Q γ - γ / 2 - z) = g (2 * Q γ - γ / 2 - z) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hw h' => hw (sub_right_injective h'))).eventually (href ▸ hg₁)
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hrefl) z₀,
      ShiftGluing.eventually_comp_add (z := z₀) ((γ : ℂ) / 2) (by rw [hz₀, sub_add_cancel]; exact hRR),
      e₁, ShiftGluing.eventually_comp_sub (z := z₀) ((γ : ℂ) / 2) (hsub ▸ hg₂)] with z h0 h1 h2 h3
    rw [← h1, show 2 * (Q γ : ℂ) - z - γ / 2 = 2 * Q γ - γ / 2 - z by ring, ← h2, ← h3,
      show 2 * (Q γ : ℂ) - γ / 2 - z = 2 * Q γ - z - γ / 2 by ring]; exact h0
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    ((ContinuousAt.comp (f := fun w : ℂ => w + (γ : ℂ) / 2) (by rw [hz₀, sub_add_cancel]; exact hR.continuousAt) (by fun_prop)).mul
      (ContinuousAt.comp (f := fun w : ℂ => 2 * (Q γ : ℂ) - w - γ / 2)
        (by rw [show 2 * (Q γ : ℂ) - z₀ - γ / 2 = ((2 * Q γ - α : ℝ) : ℂ) by rw [hz₀]; push_cast; ring]; exact hga₁.continuousAt) (by fun_prop)))
    ((continuousAt_const.mul hA.continuousAt).mul (ContinuousAt.comp (f := fun w : ℂ => w - (γ : ℂ) / 2) (hsub ▸ hga₂.continuousAt) (by fun_prop)))
  rwa [show z₀ + (γ : ℂ) / 2 = (α : ℂ) by rw [hz₀, sub_add_cancel],
    show 2 * (Q γ : ℂ) - z₀ - γ / 2 = ((2 * Q γ - α : ℝ) : ℂ) by rw [hz₀]; push_cast; ring, hsub, hv₁, hv₂] at hpt

end DOZZ.Proofs

end
