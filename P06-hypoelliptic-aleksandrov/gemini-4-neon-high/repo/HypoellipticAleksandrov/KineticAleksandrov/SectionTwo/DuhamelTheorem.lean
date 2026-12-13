module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelWeak
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DualityPotential
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE
open Evolution MeasureTheory Set

section
open Filter Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The full kinetic Duhamel potential solves the source equation in the existing weak carrier. -/
theorem duhamel_isKineticWeakTransportedSolution (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) :
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) := by
  have hU₀ := isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
  have hU := hU₀.preimage (evolutionHomeomorph d).continuous
  have hWc : ContinuousOn (duhamelPotential K T g) (evolutionPastOpenCylinder Ω γ T) :=
    (continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal g hgn hg hgc hgs T hgU
      ).mono (fun p hp => ⟨hp.1.le, subset_closure hp.2⟩)
  have hWQ := hWc.comp (evolutionHomeomorph d).continuous.continuousOn (fun x hx => hx)
  apply (isWeakTransportedSolution_comp_iff B b _ _ _).1
  refine ⟨hWQ.locallyIntegrableOn hU.measurableSet, fun ψ hψ hc hs => ?_⟩
  have hfull := duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb
    g hgn hg hgc hgs T hgU hψ hc hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [Function.comp_apply, neg_mul, integral_neg]
    exact hfull
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]

/-- Hörmander gives pointwise interior smoothness of the continuous kinetic source potential. -/
theorem duhamelPotential_contDiffOn (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {lam Lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) := by
  have hU₀ := isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
  have hU := hU₀.preimage (evolutionHomeomorph d).continuous
  have hWc : ContinuousOn (duhamelPotential K T g) (evolutionPastOpenCylinder Ω γ T) :=
    (continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal g hgn hg hgc hgs T hgU
      ).mono (fun p hp => ⟨hp.1.le, subset_closure hp.2⟩)
  have hWQ := hWc.comp (evolutionHomeomorph d).continuous.continuousOn (fun x hx => hx)
  have hweak := (isWeakTransportedSolution_comp_iff B b _ _ _).2
    (duhamel_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU)
  have hg' : ContDiffOn ℝ (⊤ : ℕ∞) ((fun p => -g p) ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :=
    ((hgs.comp (evolutionProdCLE d).contDiff).neg).contDiffOn
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hH hlam hB hell hb
    hm hcoerc hU hweak hg'
  have heq := Measure.eqOn_open_of_ae_eq hae hU hWQ hf.continuousOn
  exact hf.congr (fun x hx => heq hx)
end

section
open Filter Occupation
open scoped Topology
variable {d : ℕ}

/-- The full kinetic operator preserves smoothness on an open set with smooth coefficients. -/
theorem contDiffOn_duhamel_operator {U : Set (EvolutionVec d)} (hU : IsOpen U)
    {B : FullKineticCoefficient d} (hB : IsSmoothFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {u : EvolutionVec d → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transportedOperator B b u) U := by
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x : EvolutionVec d =>
      B (timeCoord d x) (diffusedCoord d x) (transportedCoord d x) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE d).contDiff
  have hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x : EvolutionVec d => b (diffusedCoord d x) i) :=
    fun i => (contDiff_pi.mp hb i).comp (diffusedCoord d).contDiff
  unfold transportedOperator
  refine ((contDiffOn_duhamel_direction hU hu basisT).add ?_).add ?_
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hA i j).contDiffOn.mul
      (contDiffOn_duhamel_direction hU (contDiffOn_duhamel_direction hU hu (basisV j))
        (basisV i))
  · exact ContDiffOn.sum fun i _ => (hβ i).contDiffOn.mul
      (contDiffOn_duhamel_direction hU hu (basisZ i))

/-- A smooth kinetic weak solution satisfies its source equation at every interior point. -/
theorem duhamel_operator_eq_of_smooth_weak {U : Set (EvolutionVec d)} (hU : IsOpen U)
    {B : FullKineticCoefficient d} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {u f : EvolutionVec d → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hf : ContinuousOn f U) (hweak : IsWeakTransportedSolution B b U u f) :
    ∀ x ∈ U, transportedOperator B b u x = f x := by
  have hop := (contDiffOn_duhamel_operator hU hB hb hu).continuousOn
  have hcont := hop.sub hf
  have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcont.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
      have h1 := integral_transportedAdjoint_contDiffOn hU hB hBs hb hu ψ hψ hc hs
      have h2 := hweak.2 ψ hψ hc hs
      have iA := integrable_evolution_mul_test hop hψ.continuous hc hs
      have iF := integrable_evolution_mul_test hf hψ.continuous hc hs
      have hAe : (∫ x in U, transportedOperator B b u x * ψ x) =
          ∫ x, transportedOperator B b u x * ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
      have hFe : (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
      have hEq := h1.symm.trans h2
      rw [hAe, hFe] at hEq
      have hfun : (fun x => ψ x • (transportedOperator B b u x - f x)) =
          fun x => transportedOperator B b u x * ψ x - f x * ψ x := by
        funext x
        simp only [smul_eq_mul]
        ring
      simp only [Pi.sub_apply]
      rw [hfun, integral_sub iA iF, hEq, sub_self])
  have hae1 :=
    (ae_restrict_iff' hU.measurableSet).2 hae0
  have heq := Measure.eqOn_open_of_ae_eq hae1 hU hcont continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (heq hx)

variable {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The full kinetic Duhamel potential satisfies `Lop W = -g` pointwise in the past cylinder. -/
theorem duhamelPotential_source_equation (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (T : ℝ)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {lam Lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    ∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p := by
  have hU := (isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
    ).preimage (evolutionHomeomorph d).continuous
  have hsm := duhamelPotential_contDiffOn hH hΩa hΩ hγ B b S K hreal hB hBs hb
    g hgn hg hgc hgs T hgU hlam hm hell hcoerc
  have hweak := (isWeakTransportedSolution_comp_iff B b _ _ _).2
    (duhamel_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU)
  have hf : ContinuousOn ((fun p => -g p) ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :=
    (hg.neg.comp (evolutionHomeomorph d).continuous).continuousOn
  have heq := duhamel_operator_eq_of_smooth_weak hU hB hBs hb hsm hf hweak
  intro p hp
  have hx : (evolutionHomeomorph d).symm p ∈
      evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T := by simpa using hp
  have key := heq _ hx
  rw [transportedOperator_comp ((hsm.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at key
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using key
end

section
open scoped ENNReal
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Absolute-time source integration against the canonical, uniquely characterized Green measure. -/
theorem duhamelPotential_eq_greenMeasure (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) (T : ℝ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g) (hc : HasCompactSupport g)
    (s : ℝ) (hs : s < T) (p : EvolutionState Ω γ s) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure K s (ENNReal.ofReal (T - s))
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)) (Measure.dirac p) :=
  duhamelPotential_eq_green K hΩ hγ T g hgn hg hc s hs p _
    (greenMeasure_spec K s _ _ (Measure.dirac p))

/-- The full kinetic Duhamel lemma (Lemma 2.3), relative to the named Hörmander hypothesis
and the supplied terminal evolution, with source normalization and zero traces. -/
theorem kinetic_duhamel (hH : HormanderHypoellipticityStatement) (_hd : 1 ≤ d)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    {lam Lam m Lb : ℝ} (hlam : 0 < lam) (_hLam : lam ≤ Lam) (hm : 0 < m)
    (B : FullKineticCoefficient d) (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (b : Vec d → Vec d) (hb : IsSmoothDrift b)
    (hbounds : HasTransportBounds m Lb b)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    (T : ℝ) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) :
    (Measurable (duhamelPotential K T g) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |duhamelPotential K T g p| ≤ C) ∧
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      0 ≤ duhamelPotential K T g p ∧
      duhamelPotential K T g p ≤ (T - p.time) * ⨆ q, g q) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p) ∧
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) ∧
    (∀ p : KineticPoint d, p.time = T → duhamelPotential K T g p = 0) ∧
    (∀ p : KineticPoint d, p.position ∈ frontier (movingDomain Ω γ p.time) →
      duhamelPotential K T g p = 0) ∧
    (∀ s : ℝ, ∀ hs : s < T, ∀ p : EvolutionState Ω γ s,
      duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
        ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure K s (ENNReal.ofReal (T - s))
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)) (Measure.dirac p)) := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hg : Continuous g := by
    convert hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous using 1
    funext p
    rfl
  have hbdd : BddAbove (range g) := by
    obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
    exact ⟨C, hC⟩
  have hgb : ∀ p, g p ≤ ⨆ q, g q := fun p => le_ciSup hbdd p
  have hC0 := (hgn ⟨0, 0, 0⟩).trans (hgb _)
  refine ⟨duhamelPotential_boundedBorel K hΩm hγ.1 T g hg hgc hgn,
    duhamel_isKineticWeakTransportedSolution hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU,
    duhamelPotential_contDiffOn hH hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU hlam hm hell hbounds.2,
    fun p hp => duhamelPotential_nonneg_le K T g hgn _ hC0 hgb p hp.1.le,
    duhamelPotential_source_equation hH hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU hlam hm hell hbounds.2,
    continuousOn_duhamelPotential hΩ hΩm hγ.1 B b S K hreal g hgn hg hgc hgs T hgU,
    fun p hp => duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge,
    fun p hp => duhamelPotential_eq_zero_of_not_mem K T g p ?_,
    fun s hs p => duhamelPotential_eq_greenMeasure K hΩm hγ.1 T g hgn hg hgc s hs p⟩
  rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.time).frontier_eq] at hp
  exact hp.2
end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
