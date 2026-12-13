module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlock
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourier
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.Occupation
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.EvolutionConclusionConsumers
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimate
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateSource

/-! # Conditional proof of the time--velocity Theorem A

The explicit inputs are Hörmander, the case-W slab Fourier family bound, and the
whole-space supplied-evolution conclusion, retaining its shared witnesses and source clauses.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory SectionTwo Green Parabolic TheoremA
open scoped ENNReal NNReal MatrixOrder

/-! # Theorem A assembly from the shared terminal evolution conclusion

The occupation, unit-frequency block, decay and slab bounds are discharged by their
proved results. This intermediate export retains the evolution conclusion explicitly.
-/

/-- The time--velocity conclusion assembled from the terminal evolution and the two analytic
hypotheses. -/
theorem kinetic_aleksandrov_timeVelocity_of_terminalEvolution
    (d : ℕ) (hd : 1 ≤ d) lam Lam p
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hEv : SectionTwo.TerminalEvolutionConclusion) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R, 0 < R →
      ∀ A,
        IsBorelCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ (f u : KineticPoint d → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - (4 * d + 2) / p) *
              (eLpNorm (fun P => max (f P) 0) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal := by
  have hIter := SectionTwo.iterationEvolutionStatement_of_conclusion hEv
  obtain ⟨C, hC, hsmooth⟩ := smooth_estimate_of_slabFourierBounds hd lam Lam p
    hlam hLam hp
      (Green.slabFourierBounds_of_occupation_decay hd lam Lam (Occupation.parabolicOccupationFamily_holds (SectionTwo.occupationEvolutionStatement_of_conclusion hEv) hd lam Lam hlam hLam) (Decay.fourierDecayFamily_of_unitBlock d hd lam Lam hlam hLam hIter (Decay.unit_frequency_block_W hIter d hd lam Lam hlam hLam))) (by
      intro B hB
      obtain ⟨S, K, hreal, hcov, hmono, hpar⟩ := (SectionTwo.taAssemblyEvolution_of_conclusion hEv d hd lam Lam hlam hLam) B hB
      have _ := hcov
      have _ := hmono
      grind)
  refine ⟨C, hC, ?_⟩
  intro P₀ R hR A hBorel hsym hlo hhi f u hf hc hr hsub hLp P hP
  have hQ := (isOpen_backwardCylinder P₀ R hR).measurableSet
  let f₀ := (backwardCylinder P₀ R).indicator f
  have hae := source_indicator_ae_eq hQ f
  have hLp₀ := hLp.ae_eq (by
    filter_upwards [hae] with P hP
    change max (f P) 0 = max ((backwardCylinder P₀ R).indicator f P) 0
    rw [hP])
  have hbound := kinetic_abp_smooth_to_borel lam Lam hlam hLam p (by linarith)
    (2 - (4 * (d : ℝ) + 2) / p) C false (by
      intro A hAs hsym hlo hhi P₀ R hR u f hc hr hf hLp hsub P hP
      apply (hsmooth A hAs hsym (Filter.Eventually.of_forall (fun z => hlo z.1 z.2)) (Filter.Eventually.of_forall (fun z => hhi z.1 z.2)) P₀ R hR u f hc hr hf hLp hsub P hP).trans
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left
      · exact localized_positive_source_norm_le volume (isOpen_backwardCylinder P₀ R hR)
          u f hr.continuousOn (ENNReal.ofReal p) hLp
      · positivity) A hBorel hsym hlo hhi
    P₀ R hR u f₀ hc hr (measurable_source_indicator hQ f hf) hLp₀ (by
      filter_upwards [hsub, hae] with P hsub hEq
      change _ ≤
        (backwardCylinder P₀ R).indicator f P
      rw [hEq]
      exact hsub) P hP
  simpa [f₀, borelSource, Bool.false_eq_true, ite_false, eLpNorm_positive_source_indicator hQ f] using hbound

/-! # Localized time--velocity estimate from slab Fourier bounds

The explicit inputs are Hörmander, the case-W slab Fourier family bound, and the
whole-space supplied-evolution conclusion, retaining its shared witnesses and source clauses.
-/

/-! # Localized Theorem A assembly from the shared terminal evolution conclusion

The occupation, unit-frequency block, decay and slab bounds are discharged by their
proved results. This intermediate export retains the evolution conclusion explicitly.
-/

/-- The localized conclusion assembled from evolution and the two analytic hypotheses. -/
theorem kinetic_aleksandrov_timeVelocity_localised_of_terminalEvolution
    (d : ℕ) (hd : 1 ≤ d) lam Lam p
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hEv : SectionTwo.TerminalEvolutionConclusion) :
    ∃ C, 0 ≤ C ∧
      ∀ P₀ R, 0 < R →
      ∀ A,
        IsBorelCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ (f u : KineticPoint d → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - (4 * d + 2) / p) *
              (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
                (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal := by
  have hIter := SectionTwo.iterationEvolutionStatement_of_conclusion hEv
  obtain ⟨C, hC, hsmooth⟩ := smooth_estimate_of_slabFourierBounds hd lam Lam p
    hlam hLam hp
      (Green.slabFourierBounds_of_occupation_decay hd lam Lam (Occupation.parabolicOccupationFamily_holds (SectionTwo.occupationEvolutionStatement_of_conclusion hEv) hd lam Lam hlam hLam) (Decay.fourierDecayFamily_of_unitBlock d hd lam Lam hlam hLam hIter (Decay.unit_frequency_block_W hIter d hd lam Lam hlam hLam))) (by
      intro B hB
      obtain ⟨S, K, hreal, hcov, hmono, hpar⟩ := (SectionTwo.taAssemblyEvolution_of_conclusion hEv d hd lam Lam hlam hLam) B hB
      have _ := hcov
      have _ := hmono
      grind)
  refine ⟨C, hC, ?_⟩
  intro P₀ R hR A hBorel hsym hlo hhi f u hf hc hr hsub hLp P hP
  have hQ := (isOpen_backwardCylinder P₀ R hR).measurableSet
  let f₀ := (backwardCylinder P₀ R).indicator f
  have hae := source_indicator_ae_eq hQ f
  have hLp₀ := hLp.ae_eq (by
    filter_upwards [hae] with P hP
    change max (f P) 0 = max ((backwardCylinder P₀ R).indicator f P) 0
    rw [hP])
  have hbound := kinetic_abp_smooth_to_borel lam Lam hlam hLam p (by linarith)
    (2 - (4 * (d : ℝ) + 2) / p) C true (by
      intro A hAs hsym hlo hhi P₀ R hR u f hc hr hf hLp hsub P hP
      exact hsmooth A hAs hsym (Filter.Eventually.of_forall (fun z => hlo z.1 z.2)) (Filter.Eventually.of_forall (fun z => hhi z.1 z.2)) P₀ R hR u f hc hr hf hLp hsub P hP) A hBorel hsym hlo hhi
    P₀ R hR u f₀ hc hr (measurable_source_indicator hQ f hf) hLp₀ (by
      filter_upwards [hsub, hae] with P hsub hEq
      change _ ≤
        (backwardCylinder P₀ R).indicator f P
      rw [hEq]
      exact hsub) P hP
  simpa only [f₀, borelSource, ite_true,
    eLpNorm_localized_source_indicator hQ f u] using hbound

end HypoellipticAleksandrov.KineticAleksandrov
