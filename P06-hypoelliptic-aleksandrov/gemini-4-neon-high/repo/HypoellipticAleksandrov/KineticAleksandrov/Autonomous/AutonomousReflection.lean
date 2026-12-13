module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Matrix
open HypoellipticAleksandrov MeasureTheory Parabolic Set

section
open Filter Topology SectionTwo TheoremA Evolution
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (Z₀ : Point) (R : ℝ) (hR : 0 < R)

/-- The actual strip Green measure restricted to the observation cylinder.
The zero value outside the cylinder is immaterial to all interior assertions. -/
def autonomousCylinderGreen
    (P : Point) : Measure Point := by
  classical
  exact
  if hP : P ∈ forwardCylinder Z₀ R hR then
    (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
      (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
        (forwardCylinder Z₀ R hR)
  else 0

/-- Compact cylinder sources have the exact ABP potential regularity and equation. -/
theorem autonomous_cylinder_green_potentials
    (g : Point → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd 1).symm z)))
    (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (hg0 : ∀ P, 0 ≤ g P) :
    IsKineticC112On (fun P => ∫ z, g z ∂autonomousCylinderGreen hH hLE hlam hLam A
        Z₀ R hR P) (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (autonomousCoefficient A.a)
          (fun P => ∫ z, g z ∂autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR P)
          P = -g P) := by
  classical
  let Q := forwardCylinder Z₀ R hR
  let H := capacityCylinderInterval Z₀ R hR
  let T := Z₀.time + R ^ 2
  let E := stripEvolution hH hLE hlam hLam A H
  have hE := stripEvolution_spec hH hLE hlam hLam A H
  have hpacked : ContDiff ℝ (⊤ : ℕ∞) (g ∘ reconstructionPhysicalHomeomorph) := by
    convert hgs.comp ((evolutionProdCLE 1).contDiff.comp nestedSwapPacked_contDiff) using 1
    funext x
    change g (reconstructionPhysicalHomeomorph x) =
      g ((KineticPoint.equivProd 1).symm (evolutionProdCLE 1 (nestedSwapPacked x)))
    apply congrArg g
    exact (nestedSwapPacked_physical x).symm
  let f : exitProbeSubmodule :=
    ⟨g ∘ reconstructionPhysicalHomeomorph, hpacked,
      hgc.comp_homeomorph reconstructionPhysicalHomeomorph⟩
  have hf : exitProbePhysical f = g := by
    funext P
    change g (reconstructionPhysicalHomeomorph
      (reconstructionPhysicalHomeomorph.symm P)) = g P
    rw [Homeomorph.apply_symm_apply]
  have hs : tsupport (exitProbePhysical f) ⊆ {P | P.time < T ∧ P.velocity 0 ∈ H.carrier} := by
    rw [hf]
    intro P hP
    exact ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.1,
      (capacityCylinderPole Z₀ P R hR (hgQ hP)).2.2⟩
  let V := nestedSourcePotential H E T f
  let F := fun P => ∫ z, g z ∂autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR P
  have heq : ∀ P ∈ Q, F P = V P := by
    intro P hP
    have hi : Q.indicator g = g := by
      funext z
      by_cases hz : z ∈ Q
      · exact indicator_of_mem hz g
      · rw [indicator_of_notMem hz]
        symm
        by_contra hgz
        exact hz (hgQ (subset_closure hgz))
    dsimp only [F, autonomousCylinderGreen]
    rw [dite_eq_left hP,
      ← integral_indicator (isOpen_forwardCylinder Z₀ R hR).measurableSet, hi]
    have hr := nestedSourcePotential_eq_green A H E T f
      (capacityCylinderPole Z₀ P R hR hP)
    rw [hf] at hr
    exact hr.symm
  have hgc' := (exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1)
  obtain ⟨-, -, hsm, -, -, -, -, -, -⟩ :=
    kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun P => by rw [hf]; exact hg0 _)
      (nested_native_probe_raw_smooth f) hgc' (nested_native_probe_source_support H T f hs)
  have hV := nested_physical_contDiffOn hsm
  have hmap : MapsTo (evolutionHomeomorph 1) (evolutionHomeomorph 1 ⁻¹' Q)
      (sectionTwoPoint ⁻¹' evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) := by
    intro x hx
    exact (nested_mem_native_past H T _).mpr
      ⟨WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ _ R hR hx).2.1,
        (capacityCylinderPole Z₀ _ R hR hx).2.2⟩
  have hVF := hV.mono (fun _ hx => hmap hx)
  have hF := hVF.congr (fun x hx => heq _ hx)
  obtain ⟨-, -, hop⟩ := nestedSourcePotential_regular_source hH hlam hLam A H E hE T f
    (fun P => by rw [hf]; exact hg0 _) hs
  refine ⟨isKineticC112On_of_contDiffOn (isOpen_forwardCylinder Z₀ R hR) hF,
    fun P _ => integral_nonneg hg0, ?_⟩
  intro P hP
  have hn : F =ᶠ[𝓝 P] V := by
    filter_upwards [(isOpen_forwardCylinder Z₀ R hR).mem_nhds hP] with z hz
    exact heq z hz
  rw [forwardKineticOperator_eq_of_eventuallyEq _ hn, forwardOperator_autonomous]
  rw [hop P (WithTop.coe_lt_coe.mp (capacityCylinderPole Z₀ P R hR hP).2.1)
    (capacityCylinderPole Z₀ P R hR hP).2.2, hf]
end

end

section
open scoped MatrixOrder Matrix.Norms.Elementwise
/-- The source conjugate exponent is involutive and has the required scaling power. -/
theorem autonomous_conjugate_identities (p : ℝ) (hp : 1 < p) :
    (p / (p - 1)) / (p / (p - 1) - 1) = p ∧
      6 / (p / (p - 1)) - 4 = 2 - 6 / p := by
  have hp0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hpm := sub_ne_zero.mpr hp.ne'
  have hq : p / (p - 1) - 1 ≠ 0 := by grind
  constructor <;> field_simp [hp0, hpm, hq] <;> ring

/-- The uniform smooth forward estimate uses no additional analytic hypothesis beyond
the exact improved density statement. -/
theorem forward_autonomous_abp_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (p : ℝ)
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (u g : Point → ℝ),
      ContinuousOn u (closure (forwardCylinder Z₀ R hR)) →
      IsKineticC112On u (forwardCylinder Z₀ R hR) →
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 ≤ g P) →
      MemLp g (ENNReal.ofReal p) (volume.restrict (forwardCylinder Z₀ R hR)) →
      (∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
        -g P ≤ forwardScalarOperator A.a u P) →
      ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤
        sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator g) (ENNReal.ofReal p)
              (volume.restrict (forwardCylinder Z₀ R hR))).toReal := by
  obtain ⟨alpha, ha, ha1, -, hq, hqa⟩ := exists_autonomous_exponents lam Lam hlam hLam p hp
  obtain ⟨C, hC, hden⟩ := hdensity hH hLE lam Lam hlam hLam alpha (p / (p - 1))
    ⟨ha, ha1⟩ ⟨hq, hqa⟩
  have hcritical := (criticalP_bounds ⟨Lam / lam, (le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam)⟩).1
  have hp1 : 1 < p := by linarith only [hcritical, hp]
  have hid := autonomous_conjugate_identities p hp1
  refine ⟨C, hC, ?_⟩
  intro A Z₀ R hR u g hcont hreg hg0 hLp hsub
  have hAc : ContinuousOn (fun P : Point =>
      autonomousCoefficient A.a P.time P.position P.velocity) (forwardCylinder Z₀ R hR) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (A.smooth.continuous.comp
      (((continuous_apply 0).comp continuous_position).prodMk
        ((continuous_apply 0).comp continuous_velocity))).continuousOn
  have hpos : ∀ P ∈ forwardCylinder Z₀ R hR,
      (autonomousCoefficient A.a P.time P.position P.velocity).PosSemidef := by
    intro P _
    have heq : autonomousCoefficient A.a P.time P.position P.velocity =
        A.a (P.position 0) (P.velocity 0) • (1 : PDE.Mat 1) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [autonomousCoefficient]
    rw [heq]
    exact PosSemidef.smul PosSemidef.one
      (hlam.le.trans (A.bounds _ _).1)
  have hden' : ∀ P ∈ forwardCylinder Z₀ R hR, ∃ G : Point → ℝ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR P =
        (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
          (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (2 - 6 / p) ∧
      MemLp G (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR)) := by
    intro P hP
    obtain ⟨G, hG, hG0, heq, hGLp, hGN⟩ := hden A Z₀ R hR P hP
    rw [hid.2] at hGN
    refine ⟨G, hG, hG0, ?_, hGN, hGLp⟩
    simp only [autonomousCylinderGreen, dite_eq_left hP]
    exact heq
  have hs : ∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
      -g P ≤ forwardKineticOperator (autonomousCoefficient A.a) u P := by
    simpa only [forwardOperator_autonomous] using hsub
  have hl : MemLp g (ENNReal.ofReal ((p / (p - 1)) / (p / (p - 1) - 1)))
      (volume.restrict (forwardCylinder Z₀ R hR)) := by rwa [hid.1]
  have hb := kinetic_abp_abstract_of_continuous Z₀ R hR (autonomousCoefficient A.a)
    hAc hpos (p / (p - 1)) hq (C * R ^ (2 - 6 / p))
    (mul_pos hC (Real.rpow_pos_of_pos hR _))
    (autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR)
    (autonomous_cylinder_green_potentials hH hLE hlam hLam A Z₀ R hR)
    hden' u g hcont hreg hg0 hl hs
  simpa only [hid.1] using hb
end

section
open TheoremA
/-- The backward smooth estimate retains the positive-set source and the same constant. -/
theorem autonomous_smooth_localised_of_below_four_density
    (hdensity : BelowFourDensityStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (p : ℝ)
    (hp : criticalP ⟨Lam / lam, (le_div_iff₀ hlam).2
      (by simpa only [one_mul] using hLam)⟩ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (P₀ : Point) (R : ℝ), 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator A.a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / p) *
            (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
              (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hforward⟩ := forward_autonomous_abp_of_below_four_density hdensity
    hH hLE lam Lam hlam hLam p hp
  refine ⟨C, hC, ?_⟩
  intro A P₀ R hR u f hcont hreg hLp hsub P hP
  let B : SmoothAutonomous lam Lam :=
    ⟨reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩
  let Z₀ := kineticReflection P₀
  let Q := forwardCylinder Z₀ R hR
  let U := u ∘ kineticReflection
  let g := (fun P => max (f P) 0) ∘ kineticReflection
  have hmp := measurePreserving_reflection_forward P₀ R hR
  have hUc : ContinuousOn U (closure Q) := by
    have hc := hcont.comp (continuous_kineticReflection 1).continuousOn
      (fun x hx => hx : MapsTo kineticReflection
        (kineticReflection ⁻¹' closure (backwardCylinder P₀ R)) _)
    simpa only [preimage_closure_backwardCylinder_reflection P₀ R hR] using hc
  have hUr : IsKineticC112On U Q := by
    simpa only [preimage_backwardCylinder_reflection P₀ R hR] using
      isKineticC112On_kineticReflection u (backwardCylinder P₀ R) hreg
  have hgLp :=
    hLp.comp_measurePreserving hmp
  have hUs : ∀ᵐ P ∂volume.restrict Q, -g P ≤ forwardScalarOperator B.a U P := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with P hP
    rw [autonomousScalarOperator_reflection]
    exact neg_le_neg (hP.trans (le_max_left _ _))
  have hbound := hforward B Z₀ R hR U g hUc hUr (fun _ _ => le_max_right _ _) hgLp hUs
  have hPr : kineticReflection P ∈ closure Q := by
    rw [← preimage_closure_backwardCylinder_reflection P₀ R hR]
    change kineticReflection (kineticReflection P) ∈ closure (backwardCylinder P₀ R)
    rw [kineticReflection_involutive P]
    exact hP
  have hresult := hbound (kineticReflection P) hPr
  have hnorm : eLpNorm ({P | 0 < U P}.indicator g) (ENNReal.ofReal p)
      (volume.restrict Q) =
      eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) := by
    have hL := borelSource_memLp (isOpen_backwardCylinder P₀ R hR) true u f
      hreg.continuousOn hLp
    change MemLp ({P | 0 < u P}.indicator (fun P => max (f P) 0)) _ _ at hL
    have hfun : {P | 0 < U P}.indicator g =
        ({P | 0 < u P}.indicator (fun P => max (f P) 0)) ∘ kineticReflection := rfl
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hmp
  rw [hnorm, boundarySup_reflection P₀ R hR u] at hresult
  simpa only [U, Function.comp_apply, kineticReflection_involutive P] using hresult
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
