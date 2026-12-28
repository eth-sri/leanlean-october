module

public import DOZZ.ShiftEquations.Shift.Continuation3
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.Correlations.Symmetry.ReflectionMomentSwap
import DOZZ.Correlations.Symmetry.InversionSwap
import DOZZ.Brownian.Reflection.WitnessIndependence
import Mathlib.Analysis.Complex.CauchyIntegral
import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

/-- **The identity theorem along a real interval, from frequent agreement.** -/
theorem eq_of_real_interval_of_frequently {D : Set ℂ} (hD : IsOpen D) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ D) (hg₂ : DifferentiableOn ℂ g₂ D) {a b x₀ : ℝ}
    (hJD : ∀ t , a < t → t < b → (t : ℂ) ∈ D) (hx₀a : a < x₀) (hx₀b : x₀ < b)
    (hfreq : ∃ᶠ z in 𝓝[≠] x₀, g₁ z = g₂ z) {t : ℝ} (ht₁ : a < t) (ht₂ : t < b) :
    g₁ t = g₂ t := by
  set U := connectedComponentIn D (x₀ : ℂ) with hU
  have hUD : U ⊆ D := connectedComponentIn_subset ..
  have hEq  :=
    ((hg₁.mono hUD).analyticOnNhd hD.connectedComponentIn).eqOn_of_preconnected_of_frequently_eq
      ((hg₂.mono hUD).analyticOnNhd hD.connectedComponentIn) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hJD x₀ hx₀a hx₀b)) hfreq
  have hJU  :=
    (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨x₀, ⟨hx₀a, hx₀b⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2)
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {M : Ω → Measure ℂ}
  (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ → 2 * Q γ < α + α' + ε - γ / 2 → unitVolumeStructureConstant P M γ (α' - γ / 2) ε α = gammaHalfUnitCrossingMultiplier γ μ α' ε α * unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
  (hγ2 : γ < 2) {V₃ : Set (Fin 3 → ℂ)} {η : ℝ} (hV₃ : IsOpen V₃) (hγ : 0 < γ)
  (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
  {f₃ : (Fin 3 → ℂ) → ℂ} {δ : ℝ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
  (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
  (hη : 0 < η) (hη4 : η < γ / 4) (hηγ : η < 2 / γ - γ / 2) (hη2γ : η < 1 / (2 * γ)) (hδ : 0 < δ)
  (hδ1 : 2 * η + δ < 4 / γ - γ) (hδ2 : 4 * η + δ < γ) {V : Set ℂ} (hV : IsOpen V) {z : ℂ}
  {F r : ℂ → ℂ} (hr : DifferentiableOn ℂ r V)

include hγ

/-- On the slice, the Gauss parameter `B` is `(γ/4)(z - 2η)`. -/
theorem crossB3_slice :
    crossB3 γ (Q γ - η : ℝ) z (2 / γ + η : ℝ) =  γ / 4  * (z - 2 * η) := by
  unfold crossB3
  have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
  push_cast
  grind

/-- On the slice, off `z = 2η`, the regularized multiplier is `(z - 2η) T`. -/
theorem crossingMultiplier3Reg_slice (hz : z ≠ 2 * η) :
    crossingMultiplier3Reg γ (Q γ - η : ℝ) z (2 / γ + η : ℝ) =
      (z - 2 * η) * crossingMultiplier3 γ (Q γ - η : ℝ) z (2 / γ + η : ℝ) := by
  have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
  grind [crossingMultiplier3Reg_eq_mul, crossB3_slice]

include hγ2 hη hδ1 hδ2

/-- **The regularized multiplier on the slice is holomorphic on `-2η - δ < Re z < 2/γ`.** -/
theorem differentiableAt_crossingMultiplier3Reg_slice (hz1 : -(2 * η) - δ < z.re) (hz2 : z.re < 2 / γ) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3Reg γ ((Q γ - η : ℝ) : ℂ) w
      ((2 / γ + η : ℝ) : ℂ)) z := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine differentiableAt_crossingMultiplier3Reg (φ₁ := fun _ => ((Q γ - η : ℝ) : ℂ)) (φ₂ := id) (φ₃ := fun _ => ((2 / γ + η : ℝ) : ℂ)) (differentiableAt_const _) differentiableAt_id (differentiableAt_const _) ?_ ?_ ?_ ?_
  rotate_left
  · rw [crossA3_add_one_re, Complex.ofReal_re, Complex.ofReal_re]
    have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ)
      hγ (by grind)
    grind
  swap
  · have hB := crossB3_slice (z := id z) (η := η) hγ
    have hre : (crossB3 γ ((Q γ - η : ℝ) : ℂ) (id z) ((2 / γ + η : ℝ) : ℂ) + 1).re =
        γ / 4 * (z.re - 2 * η) + 1 := by
      simp_all
    nlinarith
  · rw [one_sub_crossC3_re, Complex.ofReal_re]
    bound
  · rw [one_sub_mul_half_re]
    have  := mul_lt_mul_of_pos_left hz2 hγ
    grind

include hCross hV₃ hV₃mem hf₃ hf₃eq hη4 hηγ hη2γ hδ hV hr

/-- **Agreement of the two regularized sides on `(-2η, 1/γ)`.** -/
theorem slice_regularized_agreement (hVx : ∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) (hFx : ∀ x : ℝ, 2 * η < x ∧ x < 1 / γ →
      F (x : ℂ) = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) : ℂ)) {R₁ R₂ : ℂ} (hFexp : ∀ᶠ z in codiscrete ℂ, z ∈ V → F z = R₁ / (z - 2 * η) + R₂ / (z + 2 * η) + r z) {x : ℝ} (hx₁ : -(2 * η) < x) (hx₂ : x < 1 / γ) :
    R₁ + ((x : ℂ) - 2 * η) * R₂ / ((x : ℂ) + 2 * η) + ((x : ℂ) - 2 * η) * r x =
      crossingMultiplier3Reg γ ((Q γ - η : ℝ) : ℂ) x ((2 / γ + η : ℝ) : ℂ) *
        f₃ (tripleSecond ((Q γ - η : ℝ) : ℂ) ((γ / 2 : ℝ) : ℂ) ((2 / γ + η : ℝ) : ℂ) x) := by
  have h1γ : 1 / γ < 2 / γ := by grind
  have h12 : 2 * η < 1 / γ := by
    have : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp
    linarith
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  set D : Set ℂ :=  V ∩ {z | z + 2 * η ≠ 0}  ∩
    ({z | -(2 * η) - δ < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w ⁻¹' V₃)
    with hD
  have hJD : ∀ t : ℝ, -(2 * η) < t → t < 1 / γ → (t : ℂ) ∈ D := fun t h1 h2' => by
    refine ⟨⟨hVx t ⟨by linarith, h2'⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change (t : ℂ) + 2 * η ≠ 0
      exact_mod_cast  show t + 2 * η ≠ 0 by intro h; linarith 
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_re]
      linarith
    · change tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (t : ℂ) ∈ V₃
      rw [hu₂, hw, tripleSecond_ofReal]
      exact hV₃mem ![Q γ - η, t + γ / 2, 2 / γ + η]
        (extendedSeiberg3_sliceB_right hγ hγ2 hη (by linarith) hη4 h1)
  set x₀ : ℝ := (2 * η + 1 / γ) / 2 with hx₀
  have hx₀1 : 2 * η < x₀ := by rw [hx₀]; linarith
  have hx₀2 : x₀ < 1 / γ := by rw [hx₀]; linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, R₁ + ((t : ℂ) - 2 * η) * R₂ / ((t : ℂ) + 2 * η) +
      ((t : ℂ) - 2 * η) * r t = crossingMultiplier3Reg γ u₂ t w *
        f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w t) := by
    filter_upwards [ (tendsto_ofReal_nhdsNE x₀).eventually
                       ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hFexp) (x₀ : ℂ)) ,  eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2)
                           fun t ht => ht) ] with t hEt hIt
    have ht2 : t < 2 / γ := by linarith [hIt.2]
    have hne : (t : ℂ) - 2 * η ≠ 0 := by
      exact_mod_cast  show t - 2 * η ≠ 0 by intro h; linarith [hIt.1] 
    have hne' : (t : ℂ) + 2 * η ≠ 0 := by
      exact_mod_cast  show t + 2 * η ≠ 0 by intro h; linarith [hIt.1] 
    calc R₁ + ((t : ℂ) - 2 * η) * R₂ / ((t : ℂ) + 2 * η) + ((t : ℂ) - 2 * η) * r t
        = ((t : ℂ) - 2 * η) * (R₁ / ((t : ℂ) - 2 * η) + R₂ / ((t : ℂ) + 2 * η) + r t) := by
          field_simp
      _ = ((t : ℂ) - 2 * η) * F t := by rw [hEt (hVx t ⟨by linarith [hIt.1], hIt.2⟩)]
      _ = ((t : ℂ) - 2 * η) * (crossingMultiplier3 γ u₂ t w *
            (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ)) := by
          rw [hFx t hIt, show unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) t (2 / γ + η) = crossingMultiplier3Real γ (Q γ - η) t (2 / γ + η) * unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) by
              obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
              have hη2 : η < γ / 2 := by linarith
              set u₁ : ℂ := ((Q γ - η - γ / 2 : ℝ) : ℂ) with hu₁
              set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
              set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
              set D : Set ℂ := {z | 2 * η < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₁ 0 w ⁻¹' V₃ ∩
                tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w ⁻¹' V₃ with hD
              have hL : ∀ s : ℝ, 2 * η < s → s < 2 / γ → f₃ (tripleSecond u₁ 0 w s) =
                  (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) s (2 / γ + η)) :=
                fun s h1 h2 => by
                  rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]
                  exact hf₃eq ![Q γ - η - γ / 2, s, 2 / γ + η]
                    (extendedSeiberg3_sliceB_left hγ hγ2 hη h2 hη2 h1)
              have hR : ∀ s : ℝ, 2 * η < s → s < 2 / γ → f₃ (tripleSecond u₂ (γ / 2 : ℝ) w s) =
                  (unitVolumeStructureConstant P M γ (Q γ - η) (s + γ / 2) (2 / γ + η)) :=
                fun s h1 h2 => by
                  rw [hu₂, hw, tripleSecond_ofReal]
                  exact hf₃eq ![Q γ - η, s + γ / 2, 2 / γ + η]
                    (extendedSeiberg3_sliceB_right hγ hγ2 hη h2 hη4 (by linarith))
              have hJD : ∀ s : ℝ, 2 * η < s → s < 2 / γ → (s : ℂ) ∈ D := fun s h1 h2 => by
                refine ⟨⟨⟨by rwa [Complex.ofReal_re], by rwa [Complex.ofReal_re]⟩, ?_⟩, ?_⟩
                · change tripleSecond u₁ 0 w (s : ℂ) ∈ V₃
                  rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]
                  exact hV₃mem ![Q γ - η - γ / 2, s, 2 / γ + η]
                    (extendedSeiberg3_sliceB_left hγ hγ2 hη h2 hη2 h1)
                · change tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (s : ℂ) ∈ V₃
                  rw [hu₂, hw, tripleSecond_ofReal]
                  exact hV₃mem ![Q γ - η, s + γ / 2, 2 / γ + η]
                    (extendedSeiberg3_sliceB_right hγ hγ2 hη h2 hη4 (by linarith))
              have hT : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ z w) D := by
                intro z hz
                apply DifferentiableAt.differentiableWithinAt
                obtain ⟨⟨⟨hz1, hz2⟩, -⟩, -⟩ := hz
                refine differentiableAt_crossingMultiplier3 (φ₁ := fun _ => u₂) (φ₂ := id) (φ₃ := fun _ => w) (differentiableAt_const _) differentiableAt_id (differentiableAt_const _) ?_ ?_ ?_ ?_
                rotate_left
                · rw [crossA3_add_one_re, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]
                  have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ)
                    hγ (by simp only [id]; linarith)
                  have h2' : γ / 4 * -(2 / γ) = -(1 / 2) := by field_simp; ring
                  linarith
                swap
                · rw [crossB3_re, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]
                  have : 0 < γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ + 2 / γ) := mul_pos
                    (by positivity) (by simp only [id]; linarith)
                  rwa [show γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ) + 1 / 2 =
                      γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ + 2 / γ) by field_simp; ring]
                · rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]
                  exact mul_pos (by positivity) (by linarith)
                · rw [one_sub_mul_half_re]
                  have : γ * (id z).re < γ * (2 / γ) := mul_lt_mul_of_pos_left hz2 hγ
                  rw [mul_div_cancel₀ _ hγ.ne'] at this
                  linarith
              have hg₁ : DifferentiableOn ℂ (fun z => f₃ (tripleSecond u₁ 0 w z)) D :=
                hf₃.comp (differentiable_tripleSecond).differentiableOn fun _ hz => hz.1.2
              have hg₂ : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ z w *
                  f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w z)) D :=
                hT.mul (hf₃.comp (differentiable_tripleSecond).differentiableOn fun _ hz => hz.2)
              -- agreement from step A on `(γ/2 + η, 2/γ)`
              have heq (s : ℝ) : γ / 2 + η < s → s < 2 / γ → f₃ (tripleSecond u₁ 0 w (s : ℂ)) =
                  crossingMultiplier3 γ u₂ s w * f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (s : ℂ)) := by
                intro hs1 hs2
                have hs3 : 2 * η < s := by linarith
                rw [hL s hs3 hs2, hR s hs3 hs2, hu₂, hw, crossingMultiplier3_ofReal hγ, ← Complex.ofReal_mul,
                  unitVolume_crossing_sliceA (t := 2 / γ + η) hγ hγ2 hη hs1 hs2 (by linarith) (by rw [hQ]; linarith) P M hCross hV₃ hV₃mem hf₃ hf₃eq]
              have h := eq_of_real_interval ((((isOpen_lt continuous_const Complex.continuous_re).inter
                                               (isOpen_lt Complex.continuous_re continuous_const)).inter
                                               (hV₃.preimage (differentiable_tripleSecond).continuous)).inter
                                               (hV₃.preimage (differentiable_tripleSecond).continuous)) hg₁ hg₂ hJD (by linarith) (show γ / 2 + η < 2 / γ by linarith)
                le_rfl heq hIt.1 ht2
              rw [hL t hIt.1 ht2, hR t hIt.1 ht2, hu₂, hw, crossingMultiplier3_ofReal hγ] at h
              exact_mod_cast h, Complex.ofReal_mul, hu₂, hw, crossingMultiplier3_ofReal hγ]
      _ = _ := by
          rw [show f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w t) =
        (unitVolumeStructureConstant P M γ (Q γ - η) (t + γ / 2) (2 / γ + η) : ℂ) by
              rw [hu₂, hw, tripleSecond_ofReal]
              exact hf₃eq ![Q γ - η, t + γ / 2, 2 / γ + η]
                (extendedSeiberg3_sliceB_right hγ hγ2 hη ht2 hη4 (by linarith [hIt.1])), crossingMultiplier3Reg_slice hγ fun h => hne (by rw [h]; ring)]
          ring
  exact eq_of_real_interval_of_frequently ((hV.inter (isOpen_ne_fun (by fun_prop) continuous_const)).inter
                                             (((isOpen_lt continuous_const Complex.continuous_re).inter
                                               (isOpen_lt Complex.continuous_re continuous_const)).inter
                                               (hV₃.preimage (differentiable_tripleSecond).continuous))) (by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      have hrz  := hr.differentiableAt (hV.mem_nhds hz.1.1)
      have hz0 : z + 2 * η ≠ 0 := hz.1.2
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z - 2 * (η : ℂ)) z := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => z + 2 * (η : ℂ)) z := by fun_prop
      exact ((differentiableAt_const R₁).add ((h1.mul_const R₂).div h2 hz0)).add (h1.mul hrz)) (by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      obtain ⟨-, ⟨⟨hz1, hz2⟩, hz3⟩⟩ := hz
      exact (differentiableAt_crossingMultiplier3Reg_slice hγ2 hγ hη hδ1 hδ2 hz1 hz2).mul
        ((hf₃.differentiableAt (hV₃.mem_nhds hz3)).comp z
          ((differentiable_tripleSecond) z))) hJD (by linarith) (by linarith)
    ((tendsto_ofReal_nhdsNE x₀).frequently hev.frequently) hx₁ hx₂

/-- **The second residue of the two-pole expansion from the residue bridge**:
`R₂ = (4η/γ) T(Q - η, -2η, 2/γ + η) R̄(Q - η)`. -/
theorem secondResidue_eq_of_bridge {X : Ω → Distr} (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hBridge : ∀ α2 α3 , 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε  => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z))) (hVx : ∀ x , -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) (hFx : ∀ x , 2 * η < x ∧ x < 1 / γ →
      F x = (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η))) {R₁ R₂ : ℂ} (hFexp : ∀ᶠ z in codiscrete ℂ, z ∈ V → F z = R₁ / (z - 2 * η) + R₂ / (z + 2 * η) + r z) {B₂ : Ω → BrownianPath × BrownianPath} {Z₂ : Ω → Measure ℝ} (h₂ : IsReflectionData P γ (Q γ - η) B₂ Z₂) :
    R₂ = (4 * η / γ * crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) *
      reflectionBarR P γ (Q γ - η) B₂ Z₂ : ℝ) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  have h1γ : 1 / γ < 2 / γ := by grind
  have h12 : 2 * η < 1 / γ := by
    have : 1 / γ = 2 * (1 / (2 * γ)) := by field_simp
    linarith
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  -- the residue bridge at `(2/γ + η, Q - η)`
  obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (2 / γ + η) (Q γ - η)
    ⟨by positivity, by linarith, by linarith, by linarith⟩
  set Rb := reflectionBarR P γ (Q γ - η) (B' (Q γ - η)) Z' with hRb
  have hshift : Tendsto (fun x : ℝ => x + 2 * η) (𝓝[>] (-(2 * η))) (𝓝[>] 0) := by
    have h := (by fun_prop : Continuous fun x : ℝ => x + 2 * η).tendsto (-(2 * η))
    rw [neg_add_cancel] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => by
        grind)
  have hCb : Tendsto (fun x : ℝ => (x + 2 * η) *
      unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η))
      (𝓝[>] (-(2 * η))) (𝓝 (4 * η / γ * Rb)) := by
    have h := hLim.comp hshift
    rw [show bridgeMultiplicity (2 / γ + η) (Q γ - η) = 2 by simp [bridgeMultiplicity, show 2 / γ + η ≠ Q γ - η by grind], show reflectionExponent γ (Q γ - η) = 2 * η / γ by
        unfold reflectionExponent
        ring, show (2 : ℝ) * (2 * η / γ) * Rb = 4 * η / γ * Rb by ring] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]
    grind [unitVolumeStructureConstant_swap13, unitVolumeStructureConstant_swap12]
  -- the multiplier side
  have hRegc : ContinuousAt (fun z => crossingMultiplier3Reg γ u₂ z w)
      ((-(2 * η) : ℝ) : ℂ) :=
    (differentiableAt_crossingMultiplier3Reg_slice hγ2 hγ hη hδ1 hδ2 (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)).continuousAt
  have hRside : Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (crossingMultiplier3Reg γ u₂ x w *
      f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x))) (𝓝[>] (-(2 * η)))
      (𝓝 (crossingMultiplier3Reg γ u₂ ((-(2 * η) : ℝ) : ℂ) w * ((4 * η / γ * Rb : ℝ) : ℂ))) := by
    have hReg : Tendsto (fun x : ℝ => crossingMultiplier3Reg γ u₂ (x : ℂ) w) (𝓝[>] (-(2 * η)))
        (𝓝 (crossingMultiplier3Reg γ u₂ ((-(2 * η) : ℝ) : ℂ) w)) :=
      (hRegc.tendsto.comp (Complex.continuous_ofReal.tendsto _)).mono_left nhdsWithin_le_nhds
    refine (hReg.mul ((Complex.continuous_ofReal.tendsto _).comp hCb)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show -(2 * η) < 2 / γ by linarith)] with x hx
    simp only [Function.comp_apply]
    rw [show f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w x) =
        (unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η) : ℂ) by
        rw [hu₂, hw, tripleSecond_ofReal]
        exact hf₃eq ![Q γ - η, x + γ / 2, 2 / γ + η]
          (extendedSeiberg3_sliceB_right hγ hγ2 hη hx.2 hη4 hx.1)]
    push_cast
    ring
  -- the expansion side
  have hrc : ContinuousAt r ((-(2 * η) : ℝ) : ℂ) :=
    (hr.differentiableAt (hV.mem_nhds (hVx _ ⟨by linarith, by linarith⟩))).continuousAt
  have huniq := tendsto_nhds_unique ((show Tendsto (fun x : ℝ => ((x : ℂ) + 2 * η) * (R₁ + ((x : ℂ) - 2 * η) * R₂ /
      ((x : ℂ) + 2 * η) + ((x : ℂ) - 2 * η) * r x)) (𝓝[>] (-(2 * η))) (𝓝 (-(4 * η) * R₂)) by
      have h := (show ContinuousAt (fun x : ℝ => ((x : ℂ) + 2 * η) * R₁ + ((x : ℂ) - 2 * η) * R₂ +
          ((x : ℂ) + 2 * η) * ((x : ℂ) - 2 * η) * r x) (-(2 * η)) by fun_prop).tendsto
      rw [show ((((-(2 * η) : ℝ) : ℂ) + 2 * η) * R₁ + (((-(2 * η) : ℝ) : ℂ) - 2 * η) * R₂ +
          (((-(2 * η) : ℝ) : ℂ) + 2 * η) * (((-(2 * η) : ℝ) : ℂ) - 2 * η) *
            r ((-(2 * η) : ℝ) : ℂ)) = -(4 * η) * R₂ by
          push_cast
          ring] at h
      refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : -(2 * η) < x := hx
      have hne : (x : ℂ) + 2 * η ≠ 0 := by
        exact_mod_cast (show x + 2 * η ≠ 0 by intro h; linarith)
      field_simp).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (show -(2 * η) < 1 / γ by linarith)] with x hx
      rw [slice_regularized_agreement hCross hγ2 hV₃ hγ hV₃mem hf₃ hf₃eq hη hη4 hηγ hη2γ hδ hδ1 hδ2 hV hr hVx hFx hFexp hx.1 hx.2])) hRside
  -- solve for `R₂`
  rw [crossingMultiplier3Reg_slice hγ (by
      push_cast
      intro h
      have : (4 * η : ℂ) = 0 := by linear_combination -h
      exact (show (4 * η : ℝ) ≠ 0 by positivity) (by exact_mod_cast this)), crossingMultiplier3_ofReal hγ] at huniq
  rw [show R₂ = (crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) : ℂ) *
      ((4 * η / γ * Rb : ℝ) : ℂ) by
      apply mul_left_cancel₀ (neg_ne_zero.mpr (by exact_mod_cast (by positivity)) : (-(4 * η) : ℂ) ≠ 0)
      rw [huniq]
      push_cast
      ring, reflectionBarR_eq_of_isReflectionData hRD' h₂,
    ← hRb]
  push_cast
  ring

end DOZZ.Proofs
