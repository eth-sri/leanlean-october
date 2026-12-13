module

public import HypoellipticAleksandrov.KineticAleksandrov.SourceProblem.WholeSpaceLocalization
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.LocalizedKrylov
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DualityFromBound
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceAbsorption
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingTime
public import HypoellipticAleksandrov.KineticAleksandrov.SourceProblem.LocalizedBound
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingAssembly

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE Real
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic SectionTwo Set

section
open scoped Matrix.Norms.Elementwise
variable {d : ℕ}

/-- The uniform whole-space source estimate and its ball comparison. -/
theorem occupation_whole_space_bound
    (hH : HormanderHypoellipticityStatement)
    (hd : 0 < d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (F : TimeVelocity d → ℝ) (_hF0 : ∀ q, 0 ≤ F q)
        (_hFs : ContDiff ℝ (⊤ : ℕ∞) F) (_hFc : HasCompactSupport F)
        (_hFsupp : tsupport F ⊆ Ioo (0 : ℝ) 1 ×ˢ univ),
        let W := parabolicDuhamelPotential K MeasurableSet.univ 1 F
        let H := sSup (W '' (Icc (0 : ℝ) 1 ×ˢ univ))
        (∀ (α : ℝ), 0 ≤ α → α < 1 → ∀ (vStar : Vec d) (R : ℝ),
          0 < R → R ^ 2 = max 1 (4 * d * Lam) →
          ∃ V : TimeVelocity d → ℝ,
            IsClassicalBackwardDirichletSolution α 1 (euclideanBall vStar R) B
              (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v))
              (fun _ => 0) (fun _ => 0) V ∧
            (∀ q ∈ scalarParabolicClosedCylinder α 1 (euclideanBall vStar R),
              W q ≤ V q + H *
                ((∑ i, (q.2 i - vStar i) ^ 2) + 2 * d * Lam * (1 - q.1)) / R ^ 2) ∧
            (2 * d * Lam * (1 - α)) / R ^ 2 ≤ 1 / 2) ∧
        H ≤ C * parabolicLpNorm d F := by
  obtain ⟨C, hC0, hbound⟩ := localizedBound_direct hd hlam hLam
  let R := sqrt (max 1 (4 * (d : ℝ) * Lam))
  have hm : 0 < max 1 (4 * (d : ℝ) * Lam) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR : 0 < R := sqrt_pos.mpr hm
  have hRsq : R ^ 2 = max 1 (4 * (d : ℝ) * Lam) := sq_sqrt hm.le
  let M := C * R ^ ((d : ℝ) / ((d : ℝ) + 1))
  have hM : 0 ≤ M := mul_nonneg hC0 (rpow_nonneg hR.le _)
  refine ⟨2 * M, by positivity, ?_⟩
  intro B hB S K _hreal hP F hF0 hFs hFc hFsupp
  dsimp only
  let W := parabolicDuhamelPotential K MeasurableSet.univ 1 F
  let H := sSup (W '' (Icc (0 : ℝ) 1 ×ˢ univ))
  have hloc := wholeSpace_localization_direct hH hd hB K hP F hF0 hFs hFc hFsupp
  refine ⟨?_, ?_⟩
  · intro α hα0 hα1 vStar R' hR' hRsq'
    simpa only [occupationQuadratic] using hloc α hα0 hα1 vStar R' hR' hRsq'
  · have hnorm : 0 ≤ parabolicLpNorm d F := ENNReal.toReal_nonneg
    have hpoint : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ,
        W q ≤ M * parabolicLpNorm d F + H / 2 := by
      intro q hq
      by_cases ht : q.1 = 1
      · have hzero : W q = 0 := by
          exact parabolicDuhamelPotential_eq_zero_of_terminal_le K MeasurableSet.univ
            1 F q ht.ge
        have hpot := occupation_potential hH hB K hP F hF0 hFs hFc hFsupp
        have hH0 := (hpot.1 (0, 0)).trans
          (le_csSup hpot.2.1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩)
        rw [hzero]
        positivity
      · have htlt : q.1 < 1 := lt_of_le_of_ne hq.1.2 ht
        obtain ⟨V, hV, hcmp, hhalf⟩ := hloc q.1 hq.1.1 htlt q.2 R hR hRsq
        have hqball : q.2 ∈ closure (euclideanBall q.2 R) := by
          apply subset_closure
          change euclideanSqDist q.2 q.2 < R ^ 2
          simpa [euclideanSqDist, vecNormSq_eq_sum_sq] using sq_pos_of_pos hR
        have hqc : q ∈ scalarParabolicClosedCylinder q.1 1
            (euclideanBall q.2 R) := ⟨⟨le_rfl, hq.1.2⟩, hqball⟩
        have hc := hcmp q hqc
        have hv := (hbound B hB.2.2.2.1 (sectionTwoCoefficient_smooth hB)
          hB.2.2.2.2.1 hB.2.2.2.2.2 F hF0 hFs hFc hFsupp q.1 hq.1.1 htlt
          q.2 R hR hRsq V hV q hqc).2
        have hpot := occupation_potential hH hB K hP F hF0 hFs hFc hFsupp
        have hH0 := (hpot.1 (0, 0)).trans
          (le_csSup hpot.2.1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩)
        have hh := mul_le_mul_of_nonneg_left hhalf hH0
        simp only [occupationQuadratic, sub_self, zero_pow (by norm_num : 2 ≠ 0),
          Finset.sum_const_zero, zero_add] at hc
        rw [mul_div_assoc] at hc
        dsimp [M] at hv ⊢
        linarith
    have hsup := wholeSpace_absorb
      (show (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Vec d))).Nonempty from
        ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩⟩) hpoint
    change H ≤ (2 * M) * parabolicLpNorm d F
    nlinarith [hsup]
end

section
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- Unit-time occupation density with uniform constants and the full exponent range. -/
theorem occupation_duality
    (hH : HormanderHypoellipticityStatement)
    (hd : 0 < d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ],
        ∃ g : TimeVelocity d → ℝ, IsOccupationDensity K 0 1 ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)) ∧
            occupationLpNorm 1 γ g ≤ C γ * (ρ univ).toReal := by
  exact occupation_duality_of_whole_space_bound hH hd lam Lam hlam hLam
    (occupation_whole_space_bound hH hd lam Lam hlam hLam)
end

section
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- Forget the scaled representative after scaling the unit-time duality theorem. -/
theorem occupation_of_duality (lam Lam : ℝ) (hDuality :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ],
        ∃ g : TimeVelocity d → ℝ, IsOccupationDensity K 0 1 ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)) ∧
            occupationLpNorm 1 γ g ≤ C γ * (ρ univ).toReal) :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
        (σ₀ T : ℝ) (_hT : 0 < T),
        ∃ g : TimeVelocity d → ℝ, IsOccupationDensity K σ₀ T ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) ∧
            occupationLpNorm T γ g ≤
              C γ * (ρ univ).toReal * T ^ occupationBeta d γ := by
  obtain ⟨C, hC0, hscale⟩ := occupation_scaling_of_duality lam Lam hDuality
  refine ⟨C, hC0, ?_⟩
  intro B hB S K hreal hP ρ _ σ₀ T hT
  obtain ⟨g, gt, hg, -, -, hb⟩ := hscale B hB S K hreal hP ρ σ₀ T hT
  refine ⟨g, hg, ?_⟩
  intro γ hγ0 hγ1
  exact ⟨(hb γ hγ0 hγ1).1, (hb γ hγ0 hγ1).2.2.2⟩

/-- The whole-space occupation theorem with all its original premises. -/
theorem occupation
    (hH : HormanderHypoellipticityStatement)
    (hd : 0 < d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
        (σ₀ T : ℝ) (_hT : 0 < T),
        ∃ g : TimeVelocity d → ℝ, IsOccupationDensity K σ₀ T ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) ∧
            occupationLpNorm T γ g ≤
              C γ * (ρ univ).toReal * T ^ occupationBeta d γ := by
  exact occupation_of_duality lam Lam (occupation_duality hH hd lam Lam hlam hLam)

/-- The occupation family, relative to the terminal evolution statement and Hörmander's theorem. -/
theorem parabolicOccupationFamily_holds (hEvol : TerminalEvolutionStatement)
    (hH : HormanderHypoellipticityStatement)
    (hd : 0 < d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    Green.ParabolicOccupationFamily d lam Lam := by
  obtain ⟨C, hC0, hocc⟩ := occupation hH hd lam Lam hlam hLam
  refine ⟨C, ?_⟩
  intro B hB S K hreal
  refine ⟨hC0, ?_⟩
  intro ρ _ σ₀ T hT
  have hP := wholeSpace_marginalBundle_of_evolution hEvol hd hB S K hreal
  obtain ⟨g, hg, hb⟩ := hocc B hB S K hreal hP ρ σ₀ T hT
  refine ⟨g, (isOccupationDensity_iff_slabOccupationDensity K σ₀ T ρ g).mp hg, ?_⟩
  intro γ hγ0 hγ1
  exact hb γ hγ0 hγ1
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
