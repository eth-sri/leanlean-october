/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Residual.Calibration

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The full structure constant along complex charge lines

From a holomorphic extension `f` of the unit-volume structure constant
(`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`), the full structure constant
continues as `C_f(w) = μ^{-s(w)} Γ(s(w)) f(w)`. It is meromorphic along every analytic charge curve
staying in the domain of `f`, and equals `structureConstant` at real triples where `f` is the
unit-volume structure constant.
-/

/-- The `s`-parameter of a complex charge triple. -/
def sExpC (γ : ℝ) (w : Fin 3 → ℂ) : ℂ := (w 0 + w 1 + w 2 - 2 * Q γ) / γ

/-- The full structure constant built from a holomorphic extension `f` of the unit-volume one. -/
def structureConstantH (f : (Fin 3 → ℂ) → ℂ) (γ μ : ℝ) (w : Fin 3 → ℂ) : ℂ :=
  (μ : ℂ) ^ (-sExpC γ w) * Complex.Gamma (sExpC γ w) * f w

theorem sExpC_complexify (γ : ℝ) (a : Fin 3 → ℝ) :
    sExpC γ (complexifyNCharges a) = sExp γ (a 0) (a 1) (a 2) := by
  unfold sExpC sExp complexifyNCharges
  push_cast
  ring

/-- **The continued structure constant at real triples.** -/
theorem structureConstantH_complexify {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {f : (Fin 3 → ℂ) → ℂ} {γ μ : ℝ} (hμ : 0 < μ) (a : Fin 3 → ℝ)
    (hf : f (complexifyNCharges a) = (unitVolumeStructureConstant P M γ (a 0) (a 1) (a 2) : ℂ)) :
    structureConstantH f γ μ (complexifyNCharges a) =
      (structureConstant P M γ μ (a 0) (a 1) (a 2) : ℂ) := by
  unfold structureConstantH
  rw [sExpC_complexify, hf, structureConstant_eq_mul_unitVolume, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hμ.le, Complex.Gamma_ofReal]
  push_cast
  ring

/-- **The continued structure constant is meromorphic along analytic charge curves** staying in
the open domain of holomorphy of `f`. -/
theorem meromorphicOn_structureConstantH_comp {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) {γ μ : ℝ} (hμ : 0 < μ)
    {ℓ : ℂ → Fin 3 → ℂ} (hℓ : Differentiable ℂ ℓ) :
    MeromorphicOn (fun t => structureConstantH f γ μ (ℓ t)) (ℓ ⁻¹' V) := by
  intro t ht
  have hfa := (hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht)
  have hs : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := ((((((differentiable_pi.mp hℓ) 0).analyticAt t).add (((differentiable_pi.mp hℓ) 1).analyticAt t)).add (((differentiable_pi.mp hℓ) 2).analyticAt t)).sub analyticAt_const).div_const
  exact ((analyticAt_const.cpow hs.neg (Complex.ofReal_mem_slitPlane.mpr hμ)).meromorphicAt.mul ((Meromorphic.Gamma _).comp_analyticAt hs)).mul hfa.meromorphicAt

/-- **The continued structure constant is analytic** along analytic charge curves at points
where `s ∉ -ℕ`. -/
theorem analyticAt_structureConstantH_comp {f : (Fin 3 → ℂ) → ℂ} {V : Set (Fin 3 → ℂ)}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) {γ μ : ℝ} (hμ : 0 < μ)
    {ℓ : ℂ → Fin 3 → ℂ} (hℓ : Differentiable ℂ ℓ) {t : ℂ} (ht : ℓ t ∈ V)
    (hs : ∀ n : ℕ, sExpC γ (ℓ t) ≠ -n) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (ℓ t)) t := by
  have hfa := (hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht)
  have hsa : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := by
    unfold sExpC
    have h2 :=
      ((differentiable_pi.mp hℓ) 2).analyticAt t
    exact ((((((differentiable_pi.mp hℓ) 0).analyticAt t).add (((differentiable_pi.mp hℓ) 1).analyticAt t)).add h2).sub analyticAt_const).div_const
  have hμs := Complex.ofReal_mem_slitPlane.mpr hμ
  refine ((analyticAt_const.cpow hsa.neg hμs).mul (AnalyticAt.comp_of_eq ?_ hsa rfl)).mul hfa
  have h2 := (Complex.differentiable_one_div_Gamma.analyticAt _).inv (inv_ne_zero (Complex.Gamma_ne_zero hs))
  have hfun : (fun u => (Complex.Gamma u)⁻¹)⁻¹ = Complex.Gamma := by
    funext u
    simp
  rwa [hfun] at h2

/-!
# The γ/2 shifts at exact real points, for spectators near `Q`

For spectators `b, c` near `Q`, the first structure shift
(`DOZZ.structureConstant_first_shift_strip`) and the reflected shift
(`DOZZ.structureConstant_reflected_shift_and_gluing`) are identities between meromorphic germs on a
strip. Their functions agree with the physical structure constant `C(·, b, c)` on `(2η, Q)`, hence
(identity theorem) with its continuation `C_f(·, b, c)` through the holomorphic unit-volume
extension `f` (`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`). Where the shift
coefficient is analytic, continuity turns the germ identities into exact identities at real points:
`C(α) = -𝒜(α - γ/2) C(α - γ)/(πμ)` for `α < Q` and `R(α) C(2Q - α) = -𝒜(α - γ/2) C(α - γ)/(πμ)` for
`α > Q` near `Q`.
-/

/-- Punctured germs are transported by the reflection `w ↦ c - w`. -/
theorem eventually_comp_reflect {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (c - z), p w) : ∀ᶠ w in 𝓝[≠] z, p (c - w) := by
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun w hw => by
      change c - w ≠ _
      grind)).eventually h

/-- Two germs that agree on a punctured neighbourhood and are continuous at the point agree at
the point. -/
theorem eq_of_eventuallyEq_nhdsNE_of_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝[≠] z] g) (hf : ContinuousAt f z) (hg : ContinuousAt g z) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

/-- **A meromorphic function on a strip that equals the physical slice on `(2η, Q)` has the germs
of the continued slice there.** -/
theorem eventuallyEq_structureConstantH_of_physical {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ) (hb : Q γ - η < b ∧ b < Q γ)
    (hc : Q γ - η < c ∧ c < Q γ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {h : ℝ} (hh : 0 < h) {C : ℂ → ℂ} (hCm : MeromorphicOn C (horizontalStrip h))
    (hCv : ∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α b c : ℂ))
    {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < Q γ) :
    C =ᶠ[𝓝[≠] (x : ℂ)] fun z => structureConstantH f₃ γ μ (tripleFirst b c z) := by
  obtain ⟨hη0, hηγ⟩ := hη
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst b c z) with hg
  set D : Set ℂ := horizontalStrip h ∩ tripleFirst b c ⁻¹' V₃ with hD
  have hDo : IsOpen D := (isOpen_horizontalStrip h).inter
    (hV₃.preimage (differentiable_tripleFirst _ _).continuous)
  have hES : ∀ t : ℝ, 2 * η < t → t < Q γ → ExtendedSeiberg3 γ t b c := fun t h1 => extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηγ⟩ hb hc
      (lt_of_lt_of_le' h1 (by
        grind))
  have hDmem : ∀ t : ℝ, 2 * η < t → t < Q γ → (t : ℂ) ∈ D := fun t h1 h2 => by
    refine ⟨?_, ?_⟩
    · change _ < h
      simpa using hh
    · change _ ∈ V₃
      rw [tripleFirst_ofReal]
      exact hV₃mem _ (hES t h1 h2)
  have hgval : ∀ t : ℝ, 2 * η < t → t < Q γ → g t = (structureConstant P M γ μ t b c : ℂ) :=
    fun t h1 h2 => by
      unfold g
      rw [tripleFirst_ofReal]
      exact structureConstantH_complexify P M hμ _ (hf₃eq _ (hES t h1 h2))
  have hgm : MeromorphicOn g D := fun z hz =>
    meromorphicOn_structureConstantH_comp hV₃ hf₃ hμ (differentiable_tripleFirst _ _) z hz.2
  have hCm' : MeromorphicOn C D := fun z hz => hCm z hz.1
  set W := connectedComponentIn D x with hW
  have hWo : IsOpen W := hDo.connectedComponentIn
  have hWsub : W ⊆ D := connectedComponentIn_subset D _
  have hxW := mem_connectedComponentIn (hDmem x hx₁ hx₂)
  exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently
    (fun z hz => hCm' z (hWsub hz)) (fun z hz => hgm z (hWsub hz))
    isPreconnected_connectedComponentIn hxW hxW
    ((tendsto_ofReal_nhdsNE_slice x).frequently (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₁ hx₂)
      fun t ht => (hCv t ht.1 ht.2).trans (hgval t ht.1 ht.2).symm)).frequently)

/-- The continued slice is analytic at real points of `(2η, Q)` (there `s > 0`). -/
theorem analyticAt_structureConstantH_slice {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ) (hb : Q γ - η < b ∧ b < Q γ)
    (hc : Q γ - η < c ∧ c < Q γ)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < Q γ) :
    AnalyticAt ℂ (fun z => structureConstantH f₃ γ μ (tripleFirst b c z)) x := by
  have hES :=
    extendedSeiberg3_slice hγ hγ2 hη hb hc
      (lt_of_lt_of_le' hx₁ (by
        grind)) hx₂
  refine analyticAt_structureConstantH_comp hV₃ hf₃ hμ (differentiable_tripleFirst _ _) ?_ ?_
  · rw [tripleFirst_ofReal]
    exact hV₃mem _ hES
  · intro n hn
    rw [tripleFirst_ofReal, sExpC_complexify] at hn
    have hs : 0 < sExp γ x b c := div_pos (by linarith) hγ
    have hn' : sExp γ x b c = -n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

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
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z) with hg
  set z₀ : ℂ := (α : ℂ) - γ / 2 with hz₀
  have hg₁ := eventuallyEq_structureConstantH_of_physical P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    hf₃eq hh hCm hCv (x := α) (by linarith) hα₂
  have hg₂ := eventuallyEq_structureConstantH_of_physical P M hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    hf₃eq hh hCm hCv (x := α - γ) (by linarith) (by linarith)
  have hga₁ := analyticAt_structureConstantH_slice hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    (x := α) (by linarith) hα₂
  have hga₂ := analyticAt_structureConstantH_slice hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃
    (x := α - γ) (by linarith) (by linarith)
  have hval : ∀ t : ℝ, 2 * η < t → t < Q γ → g t = (structureConstant P M γ μ t b c : ℂ) :=
    fun t h1 h2 => by
      have hES : ExtendedSeiberg3 γ t b c :=
        extendedSeiberg3_slice hγ hγ2 hη hb hc
          (lt_of_lt_of_le' h1 (by
            grind)) h2
      conv_lhs => unfold g
      rw [tripleFirst_ofReal]
      exact structureConstantH_complexify P M hμ ![t, b, c] (hf₃eq ![t, b, c] hES)
  -- the relation for the continued slice near `z₀`
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, g (z + γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * g (z - γ / 2) := by
    have e₁ : ∀ᶠ z in 𝓝[≠] z₀, C (z + γ / 2) = g (z + γ / 2) :=
      ShiftGluing.eventually_comp_add (z := z₀) ((γ : ℂ) / 2)
        (by rw [hz₀, sub_add_cancel]; exact hg₁)
    have e₂ : ∀ᶠ z in 𝓝[≠] z₀, C (z - γ / 2) = g (z - γ / 2) :=
      ShiftGluing.eventually_comp_sub (z := z₀) ((γ : ℂ) / 2)
        (by rw [show z₀ - (γ : ℂ) / 2 = ((α - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring]
            exact hg₂)
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hCs) z₀, e₁, e₂]
      with z h0 h1 h2
    rw [← h1, ← h2]
    exact h0
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    (by
      have : ContinuousAt g (z₀ + γ / 2) := by
        rw [hz₀, sub_add_cancel]
        exact hga₁.continuousAt
      fun_prop)
    (by
      have hg' : ContinuousAt g (z₀ - γ / 2) := by
        conv_rhs => equals ((α - γ : ℝ) : ℂ) => rw [hz₀]; push_cast; ring
        exact hga₂.continuousAt
      fun_prop)
  rw [hz₀, sub_add_cancel] at hpt
  conv at hpt => rhs; rhs; rhs; equals ((α - γ : ℝ) : ℂ) => push_cast; ring
  rw [hval α (by linarith) hα₂, hval (α - γ) (by linarith) (by linarith)] at hpt
  exact hpt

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
  obtain ⟨hη0, hηγ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (tripleFirst (b : ℂ) (c : ℂ) z) with hg
  set z₀ : ℂ := (α : ℂ) - γ / 2 with hz₀
  have hg₁ := eventuallyEq_structureConstantH_of_physical P M hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃
    hV₃mem hf₃ hf₃eq hh hCm hCv (x := 2 * Q γ - α) (by linarith) (by linarith)
  have hg₂ := eventuallyEq_structureConstantH_of_physical P M hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃
    hV₃mem hf₃ hf₃eq hh hCm hCv (x := α - γ) (by linarith) (by linarith)
  have hga₁ := analyticAt_structureConstantH_slice hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃
    (x := 2 * Q γ - α) (by linarith) (by linarith)
  have hga₂ := analyticAt_structureConstantH_slice hγ hγ2 hμ ⟨hη0, hηγ⟩ hb hc hV₃ hV₃mem hf₃
    (x := α - γ) (by linarith) (by linarith)
  have hval : ∀ t : ℝ, 2 * η < t → t < Q γ → g t = (structureConstant P M γ μ t b c : ℂ) :=
    fun t h1 h2 => by
      have hES : ExtendedSeiberg3 γ t b c :=
        extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηγ⟩ hb hc
          (lt_of_lt_of_le' h1 (by
            grind)) h2
      conv_lhs => unfold g
      rw [tripleFirst_ofReal]
      exact structureConstantH_complexify P M hμ ![t, b, c] (hf₃eq ![t, b, c] hES)
  -- the two reflection germs agree on the strip
  have hRR : Rs =ᶠ[𝓝[≠] (α : ℂ)] R := by
    set x₀ : ℝ := (γ / 2 + Q γ) / 2 with hx₀
    have hx₀1 : γ / 2 < x₀ := by linarith
    have hx₀2 : x₀ < Q γ := by linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, Rs t = R t :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2)
        fun t ht => hRsR t ht.1 ht.2)
    exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hRsm hRm
      (isPreconnected_horizontalStrip h)
      (by change _ < h; simpa using hh)
      (by change _ < h; simpa using hh)
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently hev.frequently)
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, R (z + γ / 2) * g (2 * Q γ - z - γ / 2) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (b : ℂ) (c : ℂ) * g (z - γ / 2) := by
    have e₀ : ∀ᶠ z in 𝓝[≠] z₀, Rs (z + γ / 2) = R (z + γ / 2) :=
      ShiftGluing.eventually_comp_add (z := z₀) ((γ : ℂ) / 2)
        (by rw [hz₀, sub_add_cancel]; exact hRR)
    have e₁ : ∀ᶠ z in 𝓝[≠] z₀, C (2 * Q γ - γ / 2 - z) = g (2 * Q γ - γ / 2 - z) :=
      eventually_comp_reflect (z := z₀) (2 * (Q γ : ℂ) - γ / 2)
        (by rw [show 2 * (Q γ : ℂ) - γ / 2 - z₀ = ((2 * Q γ - α : ℝ) : ℂ) by
              simp [hz₀]]
            exact hg₁)
    have e₂ : ∀ᶠ z in 𝓝[≠] z₀, C (z - γ / 2) = g (z - γ / 2) :=
      ShiftGluing.eventually_comp_sub (z := z₀) ((γ : ℂ) / 2)
        (by rw [show z₀ - (γ : ℂ) / 2 = ((α - γ : ℝ) : ℂ) by rw [hz₀]; push_cast; ring]
            exact hg₂)
    filter_upwards [(eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hrefl) z₀, e₀, e₁, e₂]
      with z h0 h1 h2 h3
    rw [← h1]
    conv_lhs => arg 2; arg 1; equals 2 * Q γ - γ / 2 - z => ring
    rw [← h2, ← h3]
    convert h0 using 3
    ring
  have hpt := eq_of_eventuallyEq_nhdsNE_of_continuousAt hrel
    (by
      have hRc : ContinuousAt R (z₀ + γ / 2) := by
        rw [hz₀, sub_add_cancel]
        exact hR.continuousAt
      have hgc : ContinuousAt g (2 * Q γ - z₀ - γ / 2) := by
        conv_rhs => equals ((2 * Q γ - α : ℝ) : ℂ) => rw [hz₀]; push_cast; ring
        exact hga₁.continuousAt
      fun_prop)
    (by
      have hg' : ContinuousAt g (z₀ - γ / 2) := by
        conv_rhs => equals ((α - γ : ℝ) : ℂ) => rw [hz₀]; push_cast; ring
        exact hga₂.continuousAt
      fun_prop)
  rw [hz₀, sub_add_cancel] at hpt
  conv at hpt => lhs; rhs; rhs; equals ((2 * Q γ - α : ℝ) : ℂ) => push_cast; ring
  conv at hpt => rhs; rhs; rhs; equals ((α - γ : ℝ) : ℂ) => push_cast; ring
  rw [hval (2 * Q γ - α) (by linarith) (by linarith),
    hval (α - γ) (by linarith) (by linarith)] at hpt
  exact hpt

end DOZZ.Proofs
