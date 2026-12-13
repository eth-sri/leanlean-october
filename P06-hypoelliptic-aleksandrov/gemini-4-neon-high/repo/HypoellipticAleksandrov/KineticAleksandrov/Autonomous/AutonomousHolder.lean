module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomousReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomousAdmissibilitySource
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Assembly
import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set

section
open HypoellipticAleksandrov Autonomous TheoremA Parabolic
open scoped ENNReal
/-- The scalar Borel passage applies with the coefficient-uniform smooth constant. -/
theorem autonomous_localised_borel_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (p : ℝ)
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry a) → (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) (R : ℝ), 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
              (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hsm⟩ := autonomous_smooth_localised_of_below_four_density hdensity
    hH hLE lam Lam hlam hLam p hp
  have hcritical := (criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam)⟩).1
  have hp1 : 1 ≤ p := by linarith only [hcritical, hp]
  have hsmooth : ∀ a : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
      (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (P₀ : Point) (R : ℝ), 0 < R → ∀ u f : Point → ℝ,
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm (borelSource true u f) (ENNReal.ofReal p)
              (volume.restrict (backwardCylinder P₀ R))).toReal := by
    intro a ha hb P₀ R hR u f hcont hreg _hf hLp hsub P hP
    have hbound := hsm ⟨a, ha, hb⟩ P₀ R hR u f hcont hreg hLp hsub P hP
    simpa only [borelSource, ite_true] using hbound
  refine ⟨C, hC, ?_⟩
  intro a ha hb P₀ R hR u f hcont hreg hf hLp hsub
  exact autonomous_abp_smooth_to_borel lam Lam hlam hLam p hp1 (2 - 6 / p) C true
    hsmooth a ha hb P₀ R hR u f hcont hreg hf hLp hsub


/-- Localized autonomous estimate relative to the density assertion and the
Hörmander and Lieberman theorems. -/
theorem kinetic_aleksandrov_autonomous_localised_relative_of_below_four_density
    (hdensity : Autonomous.BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam p : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp : 1 + bellmanAdjointExponent (Lam / lam)
      ((le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : KineticPoint 1) (R : ℝ), 0 < R →
      ∀ (a : ℝ → ℝ → ℝ),
        Measurable (Function.uncurry a) →
        (∀ x v : ℝ, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (f u : KineticPoint 1 → ℝ),
        Measurable (fun P : backwardCylinder P₀ R => f P) →
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        Parabolic.IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder P₀ R)) →
        ∀ P ∈ closure (backwardCylinder P₀ R),
          u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
            C * R ^ (2 - 6 / p) *
              (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hborel⟩ := autonomous_localised_borel_of_below_four_density hdensity
    hH hLE lam Lam hlam hLam p hp
  refine ⟨C, hC.le, ?_⟩
  intro P₀ R hR a ha hb f u hf hcont hreg hsub hLp P hP
  have hQ := (isOpen_backwardCylinder P₀ R hR).measurableSet
  let f₀ := (backwardCylinder P₀ R).indicator f
  have hf₀ : Measurable f₀ := measurable_source_indicator hQ f hf
  have hae := source_indicator_ae_eq hQ f
  have hmax : (fun P => max (f P) 0) =ᵐ[volume.restrict (backwardCylinder P₀ R)]
      (fun P => max (f₀ P) 0) := by
    filter_upwards [hae] with P hP
    change max (f P) 0 = max ((backwardCylinder P₀ R).indicator f P) 0
    rw [hP]
  have hLp₀ := hLp.ae_eq hmax
  have hsub₀ : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      autonomousScalarOperator a u P ≤ f₀ P := by
    filter_upwards [hsub, hae] with P hsub hEq
    change autonomousScalarOperator a u P ≤ (backwardCylinder P₀ R).indicator f P
    rw [hEq]
    exact hsub
  have hbound := hborel a ha hb P₀ R hR u f₀ hcont hreg hf₀ hLp₀ hsub₀ P hP
  simpa only [f₀, eLpNorm_localized_source_indicator hQ f u] using hbound
end

section
open HypoellipticAleksandrov Parabolic Autonomous Holder
open scoped ENNReal
/-- The localized autonomous estimate gives a uniform admissibility constant before all
coefficient, domain and solution data, conditional on the exact density assertion. -/
theorem autonomous_admissibility_of_below_four_density
    (hdensity : Autonomous.BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_A : ℝ,
      ∀ a : ℝ → ℝ → ℝ,
        Measurable (Function.uncurry a) →
        (∀ x v : ℝ, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ Omega : Set (KineticPoint 1), IsOpen Omega →
      ∀ u : KineticPoint 1 → ℝ,
        (∃ M : ℝ, ∀ P ∈ Omega, |u P| ≤ M) →
        Parabolic.IsKineticC112On u Omega →
        (∀ᵐ P ∂(volume.restrict Omega), autonomousScalarOperator a u P = 0) →
        IsAdmissibleSolution
          (fun _ x v => fun _ _ => a (x 0) (v 0)) Omega 6 C_A u := by
  have hp : 1 + bellmanAdjointExponent (Lam / lam)
      ((le_div_iff₀ hlam).2 (by simpa only [one_mul] using hLam)) < 6 := by
    have hc := (criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩).2
    change 1 + bellmanAdjointExponent _ _ < 4 at hc
    linarith only [hc]
  obtain ⟨C_A, _hC, hestimate⟩ :=
    kinetic_aleksandrov_autonomous_localised_relative_of_below_four_density
      hdensity hH hLE lam Lam 6 hlam hLam hp
  refine ⟨C_A, ?_⟩
  intro a ha hb Omega _hOmega u _hbounded hu heq
  have hsup (w : Point → ℝ) (hw : IsKineticC112On w Omega)
      (heqw : ∀ᵐ P ∂volume.restrict Omega, autonomousScalarOperator a w P = 0) :
      IsAdmissibleSupersolution (autonomousCoefficient a) Omega 6 C_A w := by
    refine ⟨hw.continuousOn, ?_⟩
    intro P₀ R hR hQ psi hpsi
    obtain ⟨U, _hU, hUQ, hps⟩ := smoothNear_regular hpsi
    have hQQ := subset_closure.trans hQ
    have hpr := comparison_regular_mono hps (subset_closure.trans hUQ)
    have hwr := comparison_regular_mono hw hQQ
    have hneg := comparison_regular_const_mul hwr (-1)
    have hdiff : IsKineticC112On (fun P => psi P - w P) (backwardCylinder P₀ R) := by
      simpa only [neg_one_mul, sub_eq_add_neg] using comparison_regular_add hpr hneg
    have hop : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator a (fun Q => psi Q - w Q) P ≤
          autonomousScalarOperator a psi P := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQQ heqw,
        ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet] with P he hP
      have hadd := autonomous_operator_add hpr hneg a hP
      have hmul := autonomous_operator_const_mul hwr (-1) a hP
      simp only [neg_one_mul, ← sub_eq_add_neg] at hadd hmul
      rw [hadd, hmul, he]
      simp only [neg_zero, add_zero, le_refl]
    obtain ⟨hmeas, hLp⟩ := autonomous_test_source hlam ha hb P₀ R hR hpsi
    have hn : {P | 0 < psi P - w P} = {P | w P < psi P} := by
      ext P
      exact sub_pos
    have hbnd := hestimate P₀ R hR a ha hb (autonomousScalarOperator a psi)
      (fun P => psi P - w P) hmeas
      (hpsi.continuousOn.sub (hw.continuousOn.mono hQ)) hdiff hop hLp
    have hbnd' : ∀ P ∈ closure (backwardCylinder P₀ R), psi P - w P ≤
        sSup ((fun P => max (psi P - w P) 0) '' kineticBoundary P₀ R) +
          C_A * R ^ (2 - (4 * (1 : ℝ) + 2) / 6) *
            (eLpNorm (localizedSource (autonomousCoefficient a) psi w) (ENNReal.ofReal 6)
              (volume.restrict (backwardCylinder P₀ R))).toReal := by
      simpa only [hn, localizedSource, backwardOperator_autonomous,
        show 4 * (1 : ℝ) + 2 = 6 by norm_num] using hbnd
    apply csSup_le
    · exact (backwardCylinder_nonempty P₀ hR).closure.image _
    · rintro y ⟨P, hP, rfl⟩
      simpa only [Nat.cast_one] using hbnd' P hP
  refine ⟨hsup u hu heq, ?_⟩
  have hneg : IsKineticC112On (fun P => -u P) Omega := by
    simpa only [neg_one_mul] using comparison_regular_const_mul hu (-1)
  apply hsup (fun P => -u P) hneg
  filter_upwards [heq, ae_restrict_mem _hOmega.measurableSet] with P he hP
  have hm := autonomous_operator_const_mul hu (-1) a hP
  simpa only [neg_one_mul, he, neg_zero] using hm
end

section
open Holder
open scoped MatrixOrder
/-- Source c:holder-a under the classical inputs used by t:a and its p=6 comparison. -/
theorem kinetic_holder_autonomous_relative_of_below_four_density
    (hdensity : Autonomous.BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ a : ℝ → ℝ → ℝ,
        Measurable (Function.uncurry a) →
        (∀ x v : ℝ, lam ≤ a x v ∧ a x v ≤ Lam) →
      ∀ (Omega : Set (KineticPoint 1)), IsOpen Omega →
      ∀ (u : KineticPoint 1 → ℝ),
        (∃ M : ℝ, ∀ P ∈ Omega, |u P| ≤ M) →
        Parabolic.IsKineticC112On u Omega →
        (∀ᵐ P ∂(volume.restrict Omega), autonomousScalarOperator a u P = 0) →
      ∀ (K : Set (KineticPoint 1)), K ⊆ Omega → IsCompact K →
      ∀ (R₀ : ℝ), 0 < R₀ →
        (∀ P ∈ K, closure (backwardCylinder P (2 * R₀)) ⊆ Omega) →
      ∀ P ∈ K, ∀ P' ∈ K,
        |u P - u P'| ≤ C * oscillationOn u (holderNeighbourhood R₀ K) *
          (quasiDistance P P' / R₀) ^ alpha := by
  obtain ⟨C_A, hadm⟩ := autonomous_admissibility_of_below_four_density
    hdensity hH hLE lam Lam hlam hLam
  obtain ⟨alpha, C, ha, ha1, hholder⟩ := kinetic_holder_of_aleksandrov_aux
    1 (by norm_num) lam Lam 6 C_A hlam hLam (by norm_num)
  refine ⟨alpha, C, ha, ha1, ?_⟩
  intro a hmeas hb Omega hOmega u hbounded hu heq
  have hlo : ∀ᵐ P ∂(volume : Measure (KineticPoint 1)),
      lam • (1 : PDE.Mat 1) ≤
        fullKineticCoefficientAt (Autonomous.autonomousCoefficient a) P :=
    Filter.Eventually.of_forall (fun P => (Autonomous.autonomous_lift_elliptic hb P).1)
  have hhi : ∀ᵐ P ∂(volume : Measure (KineticPoint 1)),
      fullKineticCoefficientAt (Autonomous.autonomousCoefficient a) P ≤
        Lam • (1 : PDE.Mat 1) :=
    Filter.Eventually.of_forall (fun P => (Autonomous.autonomous_lift_elliptic hb P).2)
  exact hholder (Autonomous.autonomousCoefficient a)
    (Autonomous.autonomous_lift_measurable hmeas) (Autonomous.autonomous_lift_symm a)
    hlo hhi Omega hOmega u hbounded (hadm a hmeas hb Omega hOmega u hbounded hu heq)
end

end HypoellipticAleksandrov.KineticAleksandrov
