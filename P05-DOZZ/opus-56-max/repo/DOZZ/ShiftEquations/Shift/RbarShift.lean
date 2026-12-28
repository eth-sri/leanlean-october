module

public import DOZZ.ShiftEquations.Shift.Reflection
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.ShiftEquations.TwoPole.Expansion
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import Mathlib.Analysis.Meromorphic.Complex
import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.Shift.Continuation3
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace DOZZ.Proofs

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
    rbarShiftMultiplier γ a =  rbarShiftMultiplierReal γ a  := by
  unfold rbarShiftMultiplier rbarShiftMultiplierReal
  rw [show - (γ : ℂ) ^ 2  / 4 = ((- γ ^ 2  / 4 : ℝ) : ℂ) by simp,
    show γ * a / 2 - γ ^ 2 / 4 = ((γ * a / 2 - γ ^ 2 / 4 : ℝ) : ℂ) by simp,
    show 2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * a / 2 = ((2 + γ ^ 2 / 2 - γ * a / 2 : ℝ) : ℂ) by
      simp,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  simp

/-- **The unit-volume γ/2 shift on the two-pole slice**: `R̄(Q - η - γ/2) = m(Q - η) R̄(Q - η)` for
every admissible window, from the γ/2 crossing (`gammaHalf_crossing`), the residue bridge, the
holomorphic extension `unitVolumeStructureConstant_holomorphic_near_extended_domain` and the tail
estimate `twoInsertion_tail_sum_uniform` (through the two-pole expansion). -/
theorem reflectionBarR_shift_of_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α) (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z))) (hTail : ∀ (K2 K3 : Set ℂ) (_ : IsCompact K2) (_ : IsCompact K3)
      (_ : ∀ z ∈ K2, 2 ≤ ‖z‖) (_ : ∀ z ∈ K3, 2 ≤ ‖z‖)
      (_ : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
      (A2 A3 : Set ℝ) (_ : IsCompact A2) (_ : IsCompact A3)
      (_ : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
      (_ : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
      (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
      (_ : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
      (_ : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
          ∀ θ , 0 < θ → ∃ C , 0 ≤ C ∧
            ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
              ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x , 1 ≤ x →
                |(P {ω | ENNReal.ofReal x <
                    localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                  (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                      Real.rpow x (-reflectionExponent γ α2) +
                    oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                      Real.rpow x (-reflectionExponent γ α3))| ≤
                  C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ))) {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃) (hV₃mem : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃) {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃) (hf₃eq : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2))) {η δ : ℝ} (hW : TwoPoleWindow γ η δ) (B₁ : Ω → BrownianPath × BrownianPath) (Z₁ : Ω → Measure ℝ) (h₁ : IsReflectionData P γ (Q γ - η - γ / 2) B₁ Z₁) (B₂ : Ω → BrownianPath × BrownianPath) (Z₂ : Ω → Measure ℝ) (h₂ : IsReflectionData P γ (Q γ - η) B₂ Z₂) :
    reflectionBarR P γ (Q γ - η - γ / 2) B₁ Z₁ =
      rbarShiftMultiplierReal γ (Q γ - η) * reflectionBarR P γ (Q γ - η) B₂ Z₂ := by
  obtain ⟨hη, hη1, hδ, hδ1, hδ2, -⟩ := id hW
  have hηγ  := lt_of_lt_of_le hη1 (min_le_left ..)
  obtain ⟨B₄, Z₄, -, -, hRD₄, V, hV, hVx, F, r, -, hr, hFx, hFexp⟩ :=
    structureConstant_two_pole_expansion_of_tail hX hγ hγ2 hM hW hTail
  have hres' : twoPoleSecondResidue P γ B₄ Z₄ η = 4 * η / γ *
      crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) *
        reflectionBarR P γ (Q γ - η) B₂ Z₂ := by exact_mod_cast  secondResidue_eq_of_bridge hCross hγ2 hV₃ hγ hV₃mem hf₃ hf₃eq hη (lt_of_lt_of_le hη1 ((min_le_right ..).trans (min_le_left ..))) hηγ (lt_of_lt_of_le hη1 (by simp)) hδ hδ1 hδ2 hV hr hX hM hBridge hVx hFx hFexp h₂ 
  unfold twoPoleSecondResidue at hres'
  rw [reflectionBarR_eq_of_isReflectionData h₁ hRD₄, show Q γ - (Q γ - η) + γ / 2 = η + γ / 2 by ring] at hres'
  rw [← show η / (η + γ / 2) * crossingMultiplier3Real γ (Q γ - η) (-(2 * η)) (2 / γ + η) = rbarShiftMultiplierReal γ (Q γ - η) by
      obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
      have hγη : γ * η < 2 - γ ^ 2 / 2 := by
        have := mul_lt_mul_of_pos_left hηγ hγ
        grind
      have hγη4 : γ * η < γ ^ 2 / 4 := by
        nlinarith
      have hγηpos : 0 < γ * η := mul_pos hγ hη
      unfold crossingMultiplier3Real rbarShiftMultiplierReal
      rw [show γ ^ 2 / 4 * ((2 / γ + η + (Q γ - η) + -(2 * η) - γ / 2 - 2 * Q γ) / γ) =
          -(γ * η / 2) - γ ^ 2 / 4 by grind,
        show γ / 4 * (Q γ - η + -(2 * η) - (2 / γ + η) - Q γ) + 1 / 2 = -(γ * η) by
          grind,
        show 1 - γ / 2 * (Q γ - (Q γ - η)) = 1 - γ * η / 2 by ring,
        show γ * -(2 * η) / 2 = -(γ * η) by ring,
        show γ * (Q γ - η) / 2 - γ ^ 2 / 4 = 1 - γ * η / 2 by grind,
        show 2 + γ ^ 2 / 2 - γ * (Q γ - η) / 2 = 1 - (-(γ * η / 2) - γ ^ 2 / 4) by
          grind,
        show 2 * (Q γ - (Q γ - η)) / γ = 2 * η / γ by ring]
      have hG0 : Real.Gamma (-(γ * η / 2) - γ ^ 2 / 4) ≠ 0 :=
        Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) (by linarith)
          (by linarith))
      have hG1  :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hLB : lR (-(γ * η)) ≠ 0 := lR_ne_zero_of_mem_neg (by linarith) (by linarith)
      have hLC : lR (1 - γ * η / 2) ≠ 0 := lR_ne_zero_of_mem_unit (by linarith) (by linarith)
      have hLm : lR (- γ ^ 2  / 4) ≠ 0 := lR_ne_zero_of_mem_neg (by linarith) (by linarith)
      rw [Real.Gamma_add_one (by grind),
        show lR (1 - (-(γ * η / 2) - γ ^ 2 / 4)) = Real.Gamma (1 - (-(γ * η / 2) - γ ^ 2 / 4)) /
          Real.Gamma (-(γ * η / 2) - γ ^ 2 / 4) by unfold lR; simp]
      generalize Real.Gamma _ = G0 at hG0 ⊢
      generalize Real.Gamma (1 - (-(γ * η / 2) - γ ^ 2 / 4)) = G1 at hG1 ⊢
      generalize lR _ = LB at hLB ⊢
      generalize lR _ = LC at hLC ⊢
      generalize lR _ = Lm at hLm ⊢
      field_simp
      ring]
  grind

end DOZZ.Proofs
