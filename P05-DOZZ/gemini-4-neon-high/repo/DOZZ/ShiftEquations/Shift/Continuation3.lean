/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Shift.Multiplier3
public import DOZZ.ShiftEquations.Rbar.Continuation
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

open Filter Topology Set

namespace DOZZ.Proofs

/-- The charge line `z ↦ (u, z + s, w)`. -/
noncomputable def tripleSecond (u s w : ℂ) (z : ℂ) : Fin 3 → ℂ := ![u, z + s, w]

theorem differentiable_tripleSecond (u s w : ℂ) : Differentiable ℂ (tripleSecond u s w) :=
  differentiable_pi.2 fun i => by fin_cases i <;> [exact differentiable_const _; exact differentiable_id.add_const _; exact differentiable_const _]

theorem tripleSecond_ofReal (u s w t : ℝ) :
    tripleSecond u s w (t : ℂ) = complexifyNCharges ![u, t + s, w] :=
  funext fun i => by fin_cases i <;> simp [tripleSecond, complexifyNCharges]

theorem crossA3_add_one_re (γ : ℝ) (a' e a : ℂ) :
    (crossA3 γ a' e a + 1).re = γ / 4 * (a'.re + e.re + a.re - Q γ - γ) + 1 / 2 := by
  unfold crossA3; simp [Complex.mul_re]; ring

theorem one_sub_crossC3_re (γ : ℝ) (a' : ℂ) :
    (1 - crossC3 γ a').re = γ / 2 * (Q γ - a'.re) := by
  unfold crossC3; simp [Complex.mul_re]

theorem one_sub_mul_half_re (γ : ℝ) (e : ℂ) : (1 - (γ : ℂ) * e / 2).re = 1 - γ * e.re / 2 := by
  simp [Complex.mul_re]

/-- The basic window facts for the slice `(Q - η, ·, 2/γ + η)`. -/
theorem slice_facts {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    Q γ = 2 / γ + γ / 2 ∧ 2 * Q γ = 4 / γ + γ ∧ γ / 2 < 2 / γ ∧ 4 / γ = 2 * (2 / γ) ∧ 0 < 2 / γ :=
  ⟨rfl, by rw [Q]; ring, by rw [div_lt_div_iff₀ (by norm_num) hγ]; nlinarith, by ring, by positivity⟩

theorem extendedSeiberg3_sliceB_right {γ η x : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hη4 : η < γ / 4) (hx₁ : -(2 * η) < x) (hx₂ : x < 2 / γ) :
    ExtendedSeiberg3 γ (Q γ - η) (x + γ / 2) (2 / γ + η) := by
  obtain ⟨hQ, _, hγh, _, _⟩ := slice_facts hγ hγ2
  refine extendedSeiberg3_of_lt hγ (by linarith) (by rw [hQ]; linarith) (by rw [hQ]; linarith)
    ?_ ?_ ?_ ?_ <;> rw [hQ] at * <;> linarith

/-- `γ/4 · (2/γ) = 1/2`-type bound used for the multiplier conditions. -/
theorem quarter_mul_lt {γ u v : ℝ} (hγ : 0 < γ) (h : u < v) : γ / 4 * u < γ / 4 * v :=
  mul_lt_mul_of_pos_left h (by positivity)

/-- **Step B**: the crossing on the two-pole slice, `C̄(Q - η - γ/2, x, 2/γ + η) =
T(Q - η, x, 2/γ + η) C̄(Q - η, x + γ/2, 2/γ + η)` for `2η < x < 2/γ`. -/
theorem unitVolume_crossing_slice {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ) {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2)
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
    {η : ℝ} (hη : 0 < η) (hη4 : η < γ / 4) (hηγ : η < 2 / γ - γ / 2)
    {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < 2 / γ) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) =
      crossingMultiplier3Real γ (Q γ - η) x (2 / γ + η) *
        unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η) := by
  have heq_int : ∀ {D : Set ℂ}, IsOpen D → ∀ {g₁ g₂ : ℂ → ℂ}, DifferentiableOn ℂ g₁ D → DifferentiableOn ℂ g₂ D →
      ∀ {a b c d : ℝ}, (∀ t : ℝ, a < t → t < b → (t : ℂ) ∈ D) → a ≤ c → c < d → d ≤ b →
      (∀ t : ℝ, c < t → t < d → g₁ t = g₂ t) → ∀ {t : ℝ}, a < t → t < b → g₁ t = g₂ t :=
    fun {D} hD {g₁ g₂} hg₁ hg₂ {a b c d} hJD hac hcd hdb heq {t} ht₁ ht₂ => by
      let x₀ : ℝ := (c + d) / 2
      let U := connectedComponentIn D (x₀ : ℂ)
      have hUD : U ⊆ D := connectedComponentIn_subset D _
      have hev : ∀ᶠ s : ℝ in 𝓝[≠] x₀, g₁ (s : ℂ) = g₂ (s : ℂ) :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem
          (Ioo_mem_nhds (show c < x₀ by dsimp [x₀]; linarith) (show x₀ < d by dsimp [x₀]; linarith)) fun s hs => heq s hs.1 hs.2)
      have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs => by simpa [Complex.ofReal_inj] using hs)
      have hEq := ((hg₁.mono hUD).analyticOnNhd hD.connectedComponentIn).eqOn_of_preconnected_of_frequently_eq
        ((hg₂.mono hUD).analyticOnNhd hD.connectedComponentIn) isPreconnected_connectedComponentIn
        (mem_connectedComponentIn (hJD x₀ (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith))) (htend.frequently hev.frequently)
      exact hEq ((isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
        ⟨x₀, ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2)
        ⟨t, ⟨ht₁, ht₂⟩, rfl⟩)
  have hB3 (a' e a : ℂ) : (crossB3 γ a' e a).re = γ / 4 * (a'.re + e.re - a.re - Q γ) + 1 / 2 := by
    unfold crossB3; simp [Complex.mul_re]
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  set u₁ : ℂ := ((Q γ - η - γ / 2 : ℝ) : ℂ) with hu₁
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  have hsliceA : ∀ {ε : ℝ}, γ / 2 + η < ε → ε < 2 / γ →
      unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε (2 / γ + η) =
        crossingMultiplier3Real γ (Q γ - η) ε (2 / γ + η) *
          unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) (2 / γ + η) := fun {ε} hε₁ hε₂ => by
    let tr3 (u v z : ℂ) : Fin 3 → ℂ := ![u, v, z]
    have htr3 (u v : ℂ) : Differentiable ℂ (tr3 u v) :=
      differentiable_pi.2 fun i => by fin_cases i <;> [exact differentiable_const _; exact differentiable_const _; exact differentiable_id]
    have htr3R (u v t : ℝ) : tr3 u v (t : ℂ) = complexifyNCharges ![u, v, t] := funext fun i => by fin_cases i <;> simp [tr3, complexifyNCharges]
    set v₂ : ℂ := ((ε + γ / 2 : ℝ) : ℂ) with hv₂
    let D : Set ℂ := {z | 2 / γ < z.re ∧ z.re < Q γ} ∩ tr3 u₁ ε ⁻¹' V₃ ∩ tr3 u₂ v₂ ⁻¹' V₃
    have hDo : IsOpen D := (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter (hV₃.preimage (htr3 _ _).continuous)).inter
      (hV₃.preimage (htr3 _ _).continuous)
    have hES1 (s : ℝ) (h1 : 2 / γ < s) (h2 : s < Q γ) : ExtendedSeiberg3 γ (Q γ - η - γ / 2) ε s :=
      extendedSeiberg3_of_lt hγ (by linarith) (by rw [hQ]; linarith) h2 (by linarith) (by linarith) (by linarith) (by linarith)
    have hES2 (s : ℝ) (h1 : 2 / γ < s) (h2 : s < Q γ) : ExtendedSeiberg3 γ (Q γ - η) (ε + γ / 2) s :=
      extendedSeiberg3_of_lt hγ (by linarith) (by rw [hQ]; linarith) h2 (by linarith) (by linarith) (by linarith) (by linarith)
    have hL (s : ℝ) (h1 : 2 / γ < s) (h2 : s < Q γ) : f₃ (tr3 u₁ ε (s : ℂ)) = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε s : ℂ) := by
      rw [hu₁, htr3R]; exact hf₃eq ![Q γ - η - γ / 2, ε, s] (hES1 s h1 h2)
    have hR (s : ℝ) (h1 : 2 / γ < s) (h2 : s < Q γ) : f₃ (tr3 u₂ v₂ (s : ℂ)) = (unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) s : ℂ) := by
      rw [hu₂, hv₂, htr3R]; exact hf₃eq ![Q γ - η, ε + γ / 2, s] (hES2 s h1 h2)
    have hJD (s : ℝ) (h1 : 2 / γ < s) (h2 : s < Q γ) : (s : ℂ) ∈ D :=
      ⟨⟨⟨by simpa using h1, by simpa using h2⟩, by change tr3 u₁ ε (s : ℂ) ∈ V₃; rw [hu₁, htr3R]; exact hV₃mem _ (hES1 s h1 h2)⟩,
        by change tr3 u₂ v₂ (s : ℂ) ∈ V₃; rw [hu₂, hv₂, htr3R]; exact hV₃mem _ (hES2 s h1 h2)⟩
    have hT : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ ε z) D := fun z ⟨⟨⟨hz1, hz2⟩, _⟩, _⟩ =>
      (differentiableAt_crossingMultiplier3 (φ₁ := fun _ => u₂) (φ₂ := fun _ => (ε : ℂ)) (φ₃ := id)
        (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
        (by rw [crossA3_add_one_re, hu₂, Complex.ofReal_re, Complex.ofReal_re]; linarith [mul_pos (by positivity : 0 < γ / 4) (show 0 < Q γ - η + ε + (id z).re - Q γ - γ by simp only [id]; linarith)])
        (by rw [hB3, hu₂, Complex.ofReal_re, Complex.ofReal_re]; have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + ε - (id z).re - Q γ) hγ (by simp only [id]; linarith); have : γ / 4 * -(2 / γ) = -(1 / 2) := (by field_simp; ring); linarith)
        (by rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]; exact mul_pos (by positivity) (by linarith))
        (by rw [one_sub_mul_half_re, Complex.ofReal_re]; have := mul_lt_mul_of_pos_left hε₂ hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; linarith)).differentiableWithinAt
    have h := heq_int hDo (hf₃.comp (htr3 _ _).differentiableOn fun _ hz => hz.1.2)
      (hT.mul (hf₃.comp (htr3 _ _).differentiableOn fun _ hz => hz.2)) hJD (le_max_left _ _)
      (max_lt (by rw [hQ]; linarith) (by linarith) : max (2 / γ) (Q γ + η + γ / 2 - ε) < Q γ) le_rfl
      (fun s hs1 hs2 => by
        have hs3 := (le_max_left _ _).trans_lt hs1; have hs4 := (le_max_right _ _).trans_lt hs1
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [hL s hs3 hs2, hR s hs3 hs2, hu₂, ← gammaHalfUnitCrossingMultiplier_eq_three hγ one_pos (by linarith) hε₂ (div_pos (by linarith) hγ),
          ← Complex.ofReal_mul, hCross 1 (Q γ - η) ε s one_pos (by linarith) hε₂ hs2 (by linarith) (by linarith)])
      (t := 2 / γ + η) (by linarith) (by rw [hQ]; linarith)
    simp only [Function.comp_apply, Pi.mul_apply] at h
    rw [hL _ (by linarith) (by rw [hQ]; linarith), hR _ (by linarith) (by rw [hQ]; linarith), hu₂, crossingMultiplier3_ofReal hγ] at h
    exact_mod_cast h
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  let D : Set ℂ := {z | 2 * η < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₁ 0 w ⁻¹' V₃ ∩ tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w ⁻¹' V₃
  have hDo : IsOpen D := (((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous)).inter
    (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous)
  have hES1 (s : ℝ) (h1 : 2 * η < s) (h2 : s < 2 / γ) : ExtendedSeiberg3 γ (Q γ - η - γ / 2) s (2 / γ + η) := by
    refine extendedSeiberg3_of_lt hγ (by linarith) (by rw [hQ]; linarith) (by rw [hQ]; linarith) ?_ ?_ ?_ ?_ <;> rw [hQ] at * <;> linarith
  have hL (s : ℝ) (h1 : 2 * η < s) (h2 : s < 2 / γ) : f₃ (tripleSecond u₁ 0 w (s : ℂ)) = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) s (2 / γ + η) : ℂ) := by
    rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]; exact hf₃eq _ (hES1 s h1 h2)
  have hR (s : ℝ) (h1 : 2 * η < s) (h2 : s < 2 / γ) : f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (s : ℂ)) = (unitVolumeStructureConstant P M γ (Q γ - η) (s + γ / 2) (2 / γ + η) : ℂ) := by
    rw [hu₂, hw, tripleSecond_ofReal]; exact hf₃eq _ (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith) h2)
  have hJD (s : ℝ) (h1 : 2 * η < s) (h2 : s < 2 / γ) : (s : ℂ) ∈ D :=
    ⟨⟨⟨by simpa using h1, by simpa using h2⟩, by change tripleSecond u₁ 0 w (s : ℂ) ∈ V₃; rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]; exact hV₃mem _ (hES1 s h1 h2)⟩,
      by change tripleSecond u₂ _ w (s : ℂ) ∈ V₃; rw [hu₂, hw, tripleSecond_ofReal]; exact hV₃mem _ (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith) h2)⟩
  have hT : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ z w) D := fun z ⟨⟨⟨hz1, hz2⟩, _⟩, _⟩ =>
    (differentiableAt_crossingMultiplier3 (φ₁ := fun _ => u₂) (φ₂ := id) (φ₃ := fun _ => w)
      (differentiableAt_const _) differentiableAt_id (differentiableAt_const _)
      (by rw [crossA3_add_one_re, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]; have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ) hγ (by simp only [id]; linarith); have : γ / 4 * -(2 / γ) = -(1 / 2) := (by field_simp; ring); linarith)
      (by rw [hB3, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]; rw [show γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ) + 1 / 2 = γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ + 2 / γ) by field_simp; ring]; exact mul_pos (by positivity) (by simp only [id]; linarith))
      (by rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]; exact mul_pos (by positivity) (by linarith))
      (by rw [one_sub_mul_half_re]; simp only [id]; have := mul_lt_mul_of_pos_left hz2 hγ; rw [mul_div_cancel₀ _ hγ.ne'] at this; linarith)).differentiableWithinAt
  have h := heq_int hDo (hf₃.comp (differentiable_tripleSecond _ _ _).differentiableOn fun _ hz => hz.1.2)
    (hT.mul (hf₃.comp (differentiable_tripleSecond _ _ _).differentiableOn fun _ hz => hz.2)) hJD
    (by linarith) (show γ / 2 + η < 2 / γ by linarith) le_rfl
    (fun s hs1 hs2 => by simp only [Function.comp_apply, Pi.mul_apply]; rw [hL s (by linarith) hs2, hR s (by linarith) hs2, hu₂, hw, crossingMultiplier3_ofReal hγ, ← Complex.ofReal_mul, hsliceA hs1 hs2])
    hx₁ hx₂
  simp only [Function.comp_apply, Pi.mul_apply] at h
  rw [hL x hx₁ hx₂, hR x hx₁ hx₂, hu₂, hw, crossingMultiplier3_ofReal hγ] at h
  exact_mod_cast h

end DOZZ.Proofs

end
