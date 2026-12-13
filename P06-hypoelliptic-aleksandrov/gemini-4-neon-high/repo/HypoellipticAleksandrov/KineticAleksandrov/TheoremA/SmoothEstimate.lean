module

public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelWeak
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateDensity
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateEllipticity
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.TheoremA
open PDE
open MeasureTheory SectionTwo Set

section
open scoped ENNReal
variable {d : ℕ}

section
variable (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)

/-- Whole-space Green measure ending at the cylinder's terminal time, in absolute coordinates. -/
def cylinderGreenMeasure (P : KineticPoint d) :
    Measure (KineticPoint d) :=
  if h : P.time < Z₀.time + R ^ 2 then
    ((greenMeasure K P.time (ENNReal.ofReal (Z₀.time + R ^ 2 - P.time))
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))
      (Measure.dirac (kineticStartState d P))).map (greenKineticPoint d P.time)).restrict
      (forwardCylinder Z₀ R hR)
  else 0

/-- Interior source integrals are exactly the Section 2 Duhamel potentials. -/
theorem integral_cylinderGreenMeasure
    (g : KineticPoint d → ℝ) (hg0 : ∀ P, 0 ≤ g P)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (P : KineticPoint d) (hP : P.time < Z₀.time + R ^ 2) :
    (∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) =
      duhamelPotential K (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (sectionTwoPoint P) := by
  classical
  rw [cylinderGreenMeasure, dite_eq_left hP]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hgQ h)))]
  rw [(measurableEmbedding_greenKineticPoint d P.time _).integral_map]
  symm
  have hgg := hg.comp (continuous_sectionTwoPoint d)
  have hcc := hasCompactSupport_sectionTwoPoint hgc
  exact duhamelPotential_eq_green K MeasurableSet.univ continuous_const
    (Z₀.time + R ^ 2) (g ∘ sectionTwoPoint) (fun q => hg0 _) hgg hcc P.time hP
    (kineticStartState d P) _
    (greenMeasure_spec K P.time _ _ (Measure.dirac (kineticStartState d P)))
end

end

section
open Evolution Parabolic
open scoped Topology
variable {d : ℕ}

/-- The Green source integral has the regularity, sign and equation required by abstract ABP. -/
theorem green_potentials (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSmoothCoefficient B)
    (hBs : IsSymmetricCoefficient B) (hlo : HasLowerEllipticity lam B)
    (hhi : HasUpperEllipticity Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
    (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (g : KineticPoint d → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd d).symm z)))
    (hgc : HasCompactSupport g) (hgQ : tsupport g ⊆ forwardCylinder Z₀ R hR)
    (hg0 : ∀ P, 0 ≤ g P) :
    IsKineticC112On (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P)
        (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        0 ≤ ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (ofTimeVelocityCoefficient B)
          (fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P) P = -g P) := by
  let T := Z₀.time + R ^ 2
  let g₂ := g ∘ sectionTwoPoint
  let W := duhamelPotential K T g₂
  let V := W ∘ sectionTwoPoint
  let F := fun P => ∫ z, g z ∂cylinderGreenMeasure K Z₀ R hR P
  have hg : Continuous g := by
    have heq : (fun P => g ((KineticPoint.equivProd d).symm
        ((KineticPoint.homeomorphProd d) P))) = g := by
      funext P
      rfl
    rw [← heq]
    exact hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hg₂ : Continuous g₂ := hg.comp (continuous_sectionTwoPoint d)
  have hgc₂ : HasCompactSupport g₂ := hasCompactSupport_sectionTwoPoint hgc
  have hgs₂ := contDiff_sectionTwoPoint_source hgs
  have hg₂0 : ∀ P, 0 ≤ g₂ P := fun P => hg0 _
  have hgU : tsupport g₂ ⊆ evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T := by
    intro P hP
    have hp := hgQ ((tsupport_comp_subset_preimage g (continuous_sectionTwoPoint d)) hP)
    have ht := ((mem_forwardCylinder_iff _ _ _ hR).1 hp).2.1
    exact ⟨ht, by simp [movingDomain_wholeSpace]⟩
  have hcoeff : IsSectionTwoCoefficient lam Lam B :=
    ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent hB, hBs, hlo, hhi⟩
  obtain ⟨hfull, hsym, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hcoeff
  have hW := duhamelPotential_contDiffOn hH (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num : (0 : ℝ) < 1) hell (identityDrift_bounds d).2
  have hEQ := duhamelPotential_source_equation hH (wholeSpace_admissible d)
    MeasurableSet.univ continuous_const (zIndependentCoefficient B) (identityDrift d)
    S K hreal hfull hsym (identityDrift_smooth d) g₂ hg₂0 hg₂ hgc₂ hgs₂ T hgU
    hlam (by norm_num : (0 : ℝ) < 1) hell (identityDrift_bounds d).2
  have heq : ∀ P, P.time < T → F P = V P :=
    fun P hP => integral_cylinderGreenMeasure K Z₀ R hR g hg0 hg hgc hgQ P hP
  have hQ := isOpen_forwardCylinder Z₀ R hR
  have hQt : ∀ P ∈ forwardCylinder Z₀ R hR, P.time < T :=
    fun P hP => ((mem_forwardCylinder_iff _ _ _ hR).1 hP).2.1
  let swap : EvolutionVec d → EvolutionVec d := fun x =>
    packPoint (timeCoord d x) (transportedCoord d x) (diffusedCoord d x)
  have hswap : ContDiff ℝ (⊤ : ℕ∞) swap := by
    exact (evolutionProdCLE d).symm.contDiff.comp
      ((Evolution.timeCoord d).contDiff.prodMk
        ((transportedCoord d).contDiff.prodMk (diffusedCoord d).contDiff))
  have hmap : MapsTo swap (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder (wholeSpace d) (fun _ => 0) T) := by
    intro x hx
    refine ⟨?_, by simp [movingDomain_wholeSpace]⟩
    simpa [swap] using hQt _ hx
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' forwardCylinder Z₀ R hR) := by
    have hv := hW.comp hswap.contDiffOn hmap
    convert hv using 1
    funext x
    simp only [V, W, swap, Function.comp_apply, evolutionHomeomorph_apply,
      timeCoord_packPoint, diffusedCoord_packPoint, transportedCoord_packPoint]
    rfl
  have hF := hV.congr (fun x hx => heq _ (hQt _ hx))
  refine ⟨isKineticC112On_of_contDiffOn hQ hF, ?_, ?_⟩
  · intro P hP
    exact integral_nonneg hg0
  · intro P hP
    have hn : F =ᶠ[𝓝 P] V := by
      filter_upwards [((isOpen_lt continuous_time continuous_const).mem_nhds (hQt P hP))]
        with z hz
      exact heq z hz
    rw [forwardKineticOperator_eq_of_eventuallyEq _ hn,
      forwardKineticOperator_eq_lop_identity]
    have hw : V ∘ sectionTwoPoint = W := by
      funext q
      rfl
    rw [hw]
    exact hEQ _ ⟨hQt P hP, by simp [movingDomain_wholeSpace]⟩
end

section
open Green Parabolic
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ}

/-- The localized smooth estimate, with its constant fixed before all coefficient and PDE data. -/
theorem smooth_estimate_of_slabFourierBounds (hd : 1 ≤ d) (lam Lam p : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 2 * (d : ℝ) + 1 < p)
    (hH : HormanderHypoellipticityStatement)
    (hbounds : ∃ (C : ℝ → ℝ≥0) (c : ℝ), ∀ (B : CoefficientField d),
      IsSectionTwoCoefficient lam Lam B →
      ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ (σ₀ : ℝ) (μ : Measure (EvolutionState (wholeSpace d) (fun _ => (0 : Vec d)) σ₀))
        [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)), IsGreenMeasure K σ₀ ⊤ μ Γ →
      ∀ T : ℝ, 0 < T → SlabFourierBounds d C c (μ univ) T Γ)
    (hevolution : ∀ B : CoefficientField d, IsSectionTwoCoefficient lam Lam B →
      ∃ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))),
        RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d)) MeasurableSet.univ
          (zIndependentCoefficient B) (identityDrift d) S K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : CoefficientField d),
      IsSmoothCoefficient A → IsSymmetricCoefficient A →
      HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
      ∀ (u f : KineticPoint d → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) → Measurable f →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R),
      u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
        C * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
          (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hgreen⟩ := green_density_bound_of_slabFourierBounds hd lam Lam p
    hlam hLam hp hbounds
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 < p := by linarith
  let q := p / (p - 1)
  have hq : 1 < q := by
    dsimp only [q]
    rw [lt_div_iff₀ (by linarith : 0 < p - 1)]
    linarith
  have hqp : q / (q - 1) = p := by
    apply (div_eq_iff (by linarith : q - 1 ≠ 0)).mpr
    dsimp only [q]
    field_simp [sub_ne_zero.mpr hp1.ne']
    ring
  refine ⟨C + 1, by positivity, ?_⟩
  intro A hAs hsym hloAE hhiAE P₀ R hR u f hcont hreg hf hLp hsub P hP
  obtain ⟨hlo, hhi⟩ := ellipticity_of_smooth_ae hAs hloAE hhiAE
  let B := kineticReflectedCoefficient A
  have hBs := isSmoothCoefficient_kineticReflectedCoefficient A hAs
  have hBsym := isSymmetricCoefficient_kineticReflectedCoefficient A hsym
  have hBlo : HasLowerEllipticity lam B := fun t v => hlo (-t) v
  have hBhi : HasUpperEllipticity Lam B := fun t v => hhi (-t) v
  obtain ⟨S, K, hreal⟩ := hevolution B
    ⟨hlam, hLam, isSmoothFullKineticCoefficient_zIndependent hBs, hBsym, hBlo, hBhi⟩
  let Z₀ := kineticReflection P₀
  let Q := forwardCylinder Z₀ R hR
  let Γ := cylinderGreenMeasure K Z₀ R hR
  let U := u ∘ kineticReflection
  let g₀ := (fun P => max (f P) 0) ∘ kineticReflection
  let α := 2 - (4 * (d : ℝ) + 2) / p
  have hRp : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hKpos : 0 < (C + 1) * R ^ α := mul_pos (by positivity) hRp
  have hAc : ContinuousOn (fun P : KineticPoint d =>
      (ofTimeVelocityCoefficient B) P.time P.position P.velocity) Q :=
    (hBs.continuous.comp (continuous_time.prodMk continuous_velocity)).continuousOn
  have hApos : ∀ P ∈ Q,
      ((ofTimeVelocityCoefficient B) P.time P.position P.velocity).PosSemidef :=
    fun P _ => (posDef_of_loewner_lower hlam (hBlo P.time P.velocity)).posSemidef
  have hpotential := green_potentials hH hlam hLam B hBs hBsym hBlo hBhi S K hreal Z₀ R hR
  have hdensity : ∀ P ∈ Q, ∃ G : KineticPoint d → ℝ, Measurable G ∧
      (∀ z, 0 ≤ G z) ∧ Γ P = (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal q) (volume.restrict Q)).toReal ≤ (C + 1) * R ^ α ∧
      MemLp G (ENNReal.ofReal q) (volume.restrict Q) := by
    intro P hP
    have ht := ((mem_forwardCylinder_iff Z₀ P R hR).1 hP).2.1
    let GP := greenMeasure K P.time (ENNReal.ofReal (remainingTime Z₀ P R))
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P))
    have hGP := greenMeasure_spec K P.time _
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)) (Measure.dirac (kineticStartState d P))
    obtain ⟨G, hG, hden, hnorm, hscale⟩ := hgreen P₀ R hR A hAs hsym hlo hhi S K hreal P hP
      GP hGP
    have hnorm' := hnorm.trans (ENNReal.ofReal_le_ofReal hscale)
    have hden' : Γ P = (volume.restrict Q).withDensity G := by
      dsimp only [Γ, cylinderGreenMeasure]
      rw [dite_eq_left ht]
      convert hden using 1
      rfl
    obtain ⟨F, hFm, hFn, hFd, hFN, hFLp⟩ := real_density_of_eLpNorm_bound
      (volume.restrict Q) (Γ P) G hG hden' q (C * R ^ α) (lt_trans zero_lt_one hq)
      (mul_nonneg hC hRp.le) hnorm'
    refine ⟨F, hFm, hFn, hFd, hFN.trans ?_, hFLp⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hRp.le
  have hmp := measurePreserving_reflection_forward P₀ R hR
  have hUc : ContinuousOn U (closure Q) := by
    have hc := hcont.comp (continuous_kineticReflection d).continuousOn
      (fun x hx => hx : MapsTo kineticReflection
        (kineticReflection ⁻¹' closure (backwardCylinder P₀ R)) _)
    simpa only [preimage_closure_backwardCylinder_reflection P₀ R hR] using hc
  have hUr : IsKineticC112On U Q := by
    simpa only [preimage_backwardCylinder_reflection P₀ R hR] using
      isKineticC112On_kineticReflection u (backwardCylinder P₀ R) hreg
  have hgLp : MemLp g₀ (ENNReal.ofReal (q / (q - 1))) (volume.restrict Q) := by
    rw [hqp]
    exact hLp.comp_measurePreserving hmp
  have hUs : ∀ᵐ P ∂volume.restrict Q,
      -g₀ P ≤ forwardKineticOperator (ofTimeVelocityCoefficient B) U P := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with P hP
    rw [reflectedKineticOperator_reflection]
    exact neg_le_neg (hP.trans (le_max_left _ _))
  have hbound := kinetic_abp_abstract_of_continuous Z₀ R hR (ofTimeVelocityCoefficient B)
    hAc hApos q hq ((C + 1) * R ^ α) hKpos Γ hpotential hdensity U g₀ hUc hUr
    (fun P _ => le_max_right _ _) hgLp hUs
  have hPr : kineticReflection P ∈ closure Q := by
    rw [← preimage_closure_backwardCylinder_reflection P₀ R hR]
    change kineticReflection (kineticReflection P) ∈ closure (backwardCylinder P₀ R)
    rw [kineticReflection_involutive P]
    exact hP
  have hresult := hbound (kineticReflection P) hPr
  have hnorm : eLpNorm ({P | 0 < U P}.indicator g₀) (ENNReal.ofReal p)
      (volume.restrict Q) =
      eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R)) := by
    have hset : MeasurableSet (backwardCylinder P₀ R ∩ {P | 0 < u P}) :=
      (hreg.continuousOn.isOpen_inter_preimage (isOpen_backwardCylinder P₀ R hR)
        isOpen_Ioi).measurableSet
    have hEq : (backwardCylinder P₀ R ∩ {P | 0 < u P}).indicator
        (fun P => max (f P) 0) =ᵐ[volume.restrict (backwardCylinder P₀ R)]
        {P | 0 < u P}.indicator (fun P => max (f P) 0) := by
      filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet]
        with P hP
      simp only [indicator, mem_inter_iff, hP, true_and]
    have hL := (hLp.indicator hset).ae_eq hEq
    have hfun : {P | 0 < U P}.indicator g₀ =
        ({P | 0 < u P}.indicator (fun P => max (f P) 0)) ∘ kineticReflection := rfl
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hmp
  rw [hqp, hnorm, boundarySup_reflection P₀ R hR u] at hresult
  simpa only [U, Function.comp_apply, kineticReflection_involutive P] using hresult
end

end HypoellipticAleksandrov.KineticAleksandrov.TheoremA
