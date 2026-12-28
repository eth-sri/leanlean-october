module

public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.Strip.Representative
import Mathlib.Analysis.Complex.CauchyIntegral
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment

@[expose] public noncomputable section

open Filter Topology Set

namespace DOZZ.Proofs

variable {γ u η x ε : ℝ} (hγ : 0 < γ) {v : ℝ} (hγ2 : γ < 2) {e : ℂ} (hη : 0 < η) {t : ℝ}
  (hε₁ : γ / 2 + η < ε) (hε₂ : ε < 2 / γ) (ht₁ : 2 / γ < t) (hx₂ : x < 2 / γ) (ht₂ : t < Q γ)

/-- **The identity theorem along a real interval.** -/
theorem eq_of_real_interval {D : Set ℂ} (hD : IsOpen D) {g₁ g₂ : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ D) (hg₂ : DifferentiableOn ℂ g₂ D) {a b c d : ℝ} (hJD : ∀ t , a < t → t < b → (t : ℂ) ∈ D) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (heq : ∀ t , c < t → t < d → g₁ t = g₂ t) (ht₁ : a < t) (ht₂ : t < b) :
    g₁ t = g₂ t := by
  set x₀ : ℝ := (c + d) / 2 with hx₀
  set U := connectedComponentIn D (x₀ : ℂ) with hU
  have hUD : U ⊆ D := connectedComponentIn_subset ..
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] x₀, _ :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Ioo_mem_nhds (by linarith)
        (by linarith)) fun s hs => heq s hs.1 hs.2)
  have htend : Tendsto (fun s : ℝ => _) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs => by
        simpa using hs)
  have hEq  :=
    ((hg₁.mono hUD).analyticOnNhd hD.connectedComponentIn).eqOn_of_preconnected_of_frequently_eq
      ((hg₂.mono hUD).analyticOnNhd hD.connectedComponentIn) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hJD x₀ (by linarith) (by linarith))) (htend.frequently hev.frequently)
  have hJU  :=
    (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
      (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2)
  grind

/-- The charge line `z ↦ (u, v, z)`. -/
def tripleThird (u v : ℂ) (z : ℂ) : Fin 3 → ℂ := ![u, v, z]

/-- The charge line `z ↦ (u, z + s, w)`. -/
def tripleSecond (u s w : ℂ) (z : ℂ) : Fin 3 → ℂ := ![u, z + s, w]

theorem differentiable_tripleThird {u v : ℂ} : Differentiable ℂ (tripleThird u v) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_id

theorem differentiable_tripleSecond {u s w : ℂ} : Differentiable ℂ (tripleSecond u s w) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_id.add_const _
  · exact differentiable_const _

theorem tripleThird_ofReal :
    tripleThird u v t = complexifyNCharges ![u, v, t] := by
  funext i
  fin_cases i <;> simp [tripleThird, complexifyNCharges]

theorem tripleSecond_ofReal (s w : ℝ) :
    tripleSecond u s w t = complexifyNCharges ![u, t + s, w] := by
  funext i
  fin_cases i <;> simp [tripleSecond, complexifyNCharges]

theorem crossA3_add_one_re (a' a : ℂ) :
    (crossA3 γ a' e a + 1).re = γ / 4 * (a'.re + e.re + a.re - Q γ - γ) + 1 / 2 := by
  unfold crossA3
  simp
  ring

theorem crossB3_re (a' a : ℂ) :
    (crossB3 γ a' e a).re = γ / 4 * (a'.re + e.re - a.re - Q γ) + 1 / 2 := by
  unfold crossB3
  simp

theorem one_sub_crossC3_re (a' : ℂ) :
    (1 - crossC3 γ a').re = γ / 2 * (Q γ - a'.re) := by
  unfold crossC3
  simp

theorem one_sub_mul_half_re : (1 - γ * e / 2).re = 1 - γ * e.re / 2 := by
  simp

include hγ hγ2

/-- The basic window facts for the slice `(Q - η, ·, 2/γ + η)`. -/
theorem slice_facts :
    Q γ = 2 / γ + γ / 2 ∧ 2 * Q γ = 4 / γ + γ ∧ γ / 2 < 2 / γ ∧ 4 / γ = 2 * (2 / γ) ∧
      0 < 2 / γ := by
  refine ⟨rfl, by rw [Q]; ring, by gcongr, by ring, by positivity⟩

include hη hε₁ hε₂ ht₁ ht₂

theorem extendedSeiberg3_sliceA_left :
    ExtendedSeiberg3 γ (Q γ - η - γ / 2) ε t := by
  grind [slice_facts, extendedSeiberg3_of_lt]

theorem extendedSeiberg3_sliceA_right :
    ExtendedSeiberg3 γ (Q γ - η) (ε + γ / 2) t := by
  grind [slice_facts, extendedSeiberg3_of_lt]

omit hε₁ hε₂ ht₁ ht₂

include hx₂

theorem extendedSeiberg3_sliceB_left (hη2 : η < γ / 2) (hx₁ : 2 * η < x) :
    ExtendedSeiberg3 γ (Q γ - η - γ / 2) x (2 / γ + η) := by
  grind [slice_facts, extendedSeiberg3_of_lt]

theorem extendedSeiberg3_sliceB_right (hη4 : η < γ / 4) (hx₁ : -(2 * η) < x) :
    ExtendedSeiberg3 γ (Q γ - η) (x + γ / 2) (2 / γ + η) := by
  grind [slice_facts, extendedSeiberg3_of_lt]

omit hγ2 hη hx₂

/-- `γ/4 · (2/γ) = 1/2`-type bound used for the multiplier conditions. -/
theorem quarter_mul_lt (h : u < v) : γ / 4 * u < γ / 4 * v :=
  mul_lt_mul_of_pos_left h (by positivity)

include hγ2 hη hε₁ hε₂ ht₁ ht₂

/-- **Step A**: the crossing at `(Q - η, ε, t)` for `γ/2 + η < ε < 2/γ` and `2/γ < t < Q`,
continued from the crossing region in the third charge. -/
theorem unitVolume_crossing_sliceA {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ) (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃) (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃) {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃) (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ)) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε t =
      crossingMultiplier3Real γ (Q γ - η) ε t *
        unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) t := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  set u₁ : ℂ := ((Q γ - η - γ / 2 : ℝ) : ℂ) with hu₁
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set v₂ : ℂ := ((ε + γ / 2 : ℝ) : ℂ) with hv₂
  set D : Set ℂ := {z | 2 / γ < z.re ∧ z.re < Q γ} ∩ tripleThird u₁ ε ⁻¹' V₃ ∩
    tripleThird u₂ v₂ ⁻¹' V₃ with hD
  have hL : ∀ s : ℝ, 2 / γ < s → s < Q γ → f₃ (tripleThird u₁ ε s) =
      (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε s) := fun s h1 h2 => by
    rw [hu₁, tripleThird_ofReal]
    exact hf₃eq _
      (extendedSeiberg3_sliceA_left hγ hγ2 hη hε₁ hε₂ h1 h2)
  have hR : ∀ s : ℝ, 2 / γ < s → s < Q γ → f₃ (tripleThird u₂ v₂ s) =
      (unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) s) := fun s h1 h2 => by
    rw [hu₂, hv₂, tripleThird_ofReal]
    exact hf₃eq _
      (extendedSeiberg3_sliceA_right hγ hγ2 hη hε₁ hε₂ h1 h2)
  have hg₁ : DifferentiableOn ℂ (fun z => f₃ _) D :=
    hf₃.comp (differentiable_tripleThird).differentiableOn fun _ hz => hz.1.2
  have hg₂ : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ ε z *
      f₃ _) D :=
    (show DifferentiableOn ℂ _ D by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      obtain ⟨⟨⟨hz1, hz2⟩, -⟩, -⟩ := hz
      refine differentiableAt_crossingMultiplier3 (φ₂ := fun _ => (ε : ℂ)) (φ₃ := id) (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id ?_ ?_ ?_ ?_
      rotate_left
      · rw [crossA3_add_one_re, hu₂, Complex.ofReal_re, Complex.ofReal_re]
        have : 0 < γ / 4 * (Q γ - η + ε + (id z).re - Q γ - γ) :=
          mul_pos (by positivity) (by simp only [id]; linarith)
        linarith
      swap
      · rw [crossB3_re, hu₂, Complex.ofReal_re, Complex.ofReal_re]
        have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + ε - (id z).re - Q γ) hγ
          (by simp only [id]; linarith)
        have h2' : γ / 4 * -(2 / γ) = -(1 / 2) := by field_simp; ring
        linarith
      · rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]
        exact mul_pos (by positivity) (by linarith)
      · rw [one_sub_mul_half_re, Complex.ofReal_re]
        have  := mul_lt_mul_of_pos_left hε₂ hγ
        rw [mul_div_cancel₀ _ hγ.ne'] at this
        linarith).mul (hf₃.comp (differentiable_tripleThird).differentiableOn fun _ hz => hz.2)
  -- agreement on the crossing region
  set c₀ : ℝ := max (2 / γ) (Q γ + η + γ / 2 - ε) with hc₀
  have hc₀Q : c₀ < Q γ := max_lt (by rw [hQ]; linarith) (by linarith)
  have h := eq_of_real_interval ((((isOpen_lt continuous_const Complex.continuous_re).inter
                                   (isOpen_lt Complex.continuous_re continuous_const)).inter
                                   (hV₃.preimage (differentiable_tripleThird).continuous)).inter
                                   (hV₃.preimage (differentiable_tripleThird).continuous)) hg₁ hg₂ (fun s h1 h2 => by
                                                 refine ⟨⟨⟨by assumption, by assumption⟩, ?_⟩, ?_⟩
                                                 · change tripleThird u₁ ε _ ∈ V₃
                                                   rw [hu₁, tripleThird_ofReal]
                                                   exact hV₃mem _
                                                     (extendedSeiberg3_sliceA_left hγ hγ2 hη hε₁ hε₂ h1 h2)
                                                 · change tripleThird u₂ v₂ _ ∈ V₃
                                                   rw [hu₂, hv₂, tripleThird_ofReal]
                                                   exact hV₃mem _
                                                     (extendedSeiberg3_sliceA_right hγ hγ2 hη hε₁ hε₂ h1 h2) : ∀ s : ℝ, 2 / γ < s → s < Q γ → (s : ℂ) ∈ D) (le_max_left _ _) hc₀Q le_rfl (by
      intro s hs1 hs2
      have hs3  := lt_of_le_of_lt (le_max_left _ _) hs1
      have hs4  := lt_of_le_of_lt (le_max_right _ _) hs1
      rw [hL s hs3 hs2, hR s hs3 hs2, hu₂,
        ← gammaHalfUnitCrossingMultiplier_eq_three hγ one_pos (by linarith) hε₂ (div_pos (by linarith) hγ),
        ← Complex.ofReal_mul,
        hCross 1 _ ε s one_pos (by linarith) hε₂ hs2 (by linarith) (by linarith)]) ht₁ ht₂
  rw [hL t ht₁ ht₂, hR t ht₁ ht₂, hu₂, crossingMultiplier3_ofReal hγ] at h
  exact_mod_cast h

end DOZZ.Proofs
