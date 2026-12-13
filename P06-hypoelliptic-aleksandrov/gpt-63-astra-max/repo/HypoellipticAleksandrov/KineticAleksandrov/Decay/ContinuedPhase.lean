module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.PhaseLocalization
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic.FunProp

/-!
# Continued measures by kernel integration

For a measure `R` on the fixed-time moving fiber `EvolutionState Ω γ s` and a moving-fiber
kernel `K`, the *continued measure* `E` is the ambient measure
`E A = ∫⁻ p, K.master (query s T p) A ∂R` (the killed continuation of `R` from time `s` to
time `T`).  It is characterised by these set integrals on measurable sets alone: this module
proves existence and uniqueness of such an `E` (`exists_unique_continuedMeasure`) without any
integrability, measurability or composition premise beyond the bundled Borel kernel, and
records the elementary mass, support, additivity and domination facts consumed by the
domination and trimming steps.

The integrand query is `evolutionQueryOfState Ω γ s T hsT p`, which unfolds to the source
`movingQuery s T hsT p.1.1 p.1.2 p.2.1` (`evolutionQueryOfState_eq`).
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The canonical valid query of a fiber state is the explicit source query
`(s, T, v, z)` with `v` in the moving domain. -/
theorem evolutionQueryOfState_eq s T hsT p :
    evolutionQueryOfState Ω γ s T hsT p =
      ⟨(s, T, p.1.1, p.1.2), hsT, p.2.1, Set.mem_univ _⟩ := rfl

/-- The kernel from fiber states at time `s` to ambient states: run the master kernel from
`s` to `T`. -/
def continuationKernel (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ s) (EvolutionAmbientState d) :=
  ProbabilityTheory.Kernel.comap K.master (evolutionQueryOfState Ω γ s T hsT)
    (measurable_evolutionQueryOfState Ω γ s T hsT)

/-- The continuation kernel evaluated at a fiber state is the master measure of its query. -/
theorem continuationKernel_apply K {s T} hsT
    p :
    continuationKernel K hsT p = K.master (evolutionQueryOfState Ω γ s T hsT p) := rfl

/-- The continued measure of `R`: the integral of the continuation kernel against `R`. -/
def continuedMeasure (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T)
    (R : Measure (EvolutionState Ω γ s)) : Measure (EvolutionAmbientState d) :=
  R.bind (continuationKernel K hsT)

section
variable (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T)

/-- Set-integral formula for the continued measure on measurable sets. -/
theorem continuedMeasure_apply
    R {A}
    (hA : MeasurableSet A) :
    continuedMeasure K hsT R A =
      ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) A ∂R :=
  Measure.bind_apply hA (continuationKernel K hsT).measurable.aemeasurable

/-- Any measure with the displayed set integrals is the continued measure. -/
theorem eq_continuedMeasure_of_apply
    R {E}
    (hE : ∀ A, MeasurableSet A →
      E A = ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) A ∂R) :
    E = continuedMeasure K hsT R :=
  Measure.ext fun A hA => (hE A hA).trans (continuedMeasure_apply K hsT R hA).symm

/-- The continued measure has at most the mass of the initial measure. -/
theorem continuedMeasure_univ_le
    R :
    continuedMeasure K hsT R Set.univ ≤ R Set.univ := by
  rw [continuedMeasure_apply K hsT R MeasurableSet.univ]
  calc ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) Set.univ ∂R
      ≤ ∫⁻ _p, 1 ∂R := lintegral_mono fun p => K.mass_le_one _
    _ = R Set.univ := by simp

end

/-- The continued measure of a finite measure is finite. -/
instance isFiniteMeasure_continuedMeasure (K : MovingFiberKernel Ω γ) {s T : ℝ}
    (hsT : s ≤ T) (R : Measure (EvolutionState Ω γ s)) [IsFiniteMeasure R] :
    IsFiniteMeasure (continuedMeasure K hsT R) :=
  ⟨(continuedMeasure_univ_le K hsT R).trans_lt (measure_lt_top R _)⟩

/-- Continuation is additive in the initial measure. -/
theorem continuedMeasure_add (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T)
    R₁ R₂ :
    continuedMeasure K hsT (R₁ + R₂) =
      continuedMeasure K hsT R₁ + continuedMeasure K hsT R₂ := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.add_apply, continuedMeasure_apply K hsT _ hA,
    continuedMeasure_apply K hsT _ hA, continuedMeasure_apply K hsT _ hA,
    lintegral_add_measure]

end HypoellipticAleksandrov.KineticAleksandrov.Decay

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Domination of continued retained measures -/

private theorem le_of_map_subtype_le {d : ℕ} {D : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d} {s} (hD : MeasurableSet D)
    (μ ν : Measure (EvolutionState D γ s))
    (h : μ.map Subtype.val ≤ ν.map Subtype.val) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro A hA
  simpa [(MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet hD s)).map_apply,
    Subtype.coe_injective.preimage_image] using h (Subtype.val '' A)

/-- Continuation in a smaller domain preserves joint domination by the full evolution. -/
theorem continued_measures_dominated {d}
    D D0 hD hD0
    (B : CoefficientField d) b
    SD KD
    S0 K0
    (hreal : RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b SD KD)
    (hreal0 : RealizesTerminalEvolution D0 stationary hD0 (zIndependentCoefficient B) b S0 K0)
    (hmono : IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b KD)
    (hD0adm : IsAdmissibleEvolutionDomain D0) (hsub : D0 ⊆ D)
    σ s T (hσs : σ ≤ s) hsT
    (qearly qterminal : EvolutionQuery D stationary)
    (hqe : qearly.1.1 = σ ∧ qearly.1.2.1 = s)
    (hqt : qterminal.1 = (σ, T, qearly.1.2.2))
    (R1 R2 : Measure (EvolutionState D0 stationary s))
    [IsFiniteMeasure R1] [IsFiniteMeasure R2]
    (hR : Measure.map Subtype.val R1 + Measure.map Subtype.val R2 ≤ KD.master qearly)
    E1 E2
    (hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1)
    (hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2) :
    E1 + E2 ≤ KD.master qterminal := by
  let incl : EvolutionState D0 stationary s → EvolutionState D stationary s :=
    fun p => ⟨p.1, by
      simpa using
        hsub (by simpa using p.2.1), p.2.2⟩
  have hincl : Measurable incl := measurable_subtype_coe.subtype_mk
  let R := (R1 + R2).map incl
  let p : EvolutionState D stationary σ :=
    ⟨qearly.1.2.2, qearly.2.2⟩
  have hqearly : evolutionQueryOfState D stationary σ s hσs p = qearly := by
    apply Subtype.ext
    exact Prod.ext hqe.1.symm (Prod.ext hqe.2.symm rfl)
  have hqterminal : evolutionQueryOfState D stationary σ T (hσs.trans hsT) p =
      qterminal := Subtype.ext hqt.symm
  have hle : continuedMeasure K0 hsT (R1 + R2) ≤ continuedMeasure KD hsT R := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [continuedMeasure_apply K0 hsT _ hA, continuedMeasure_apply KD hsT R hA]
    change _ ≤ ∫⁻ q, continuationKernel KD hsT q A ∂(R1 + R2).map incl
    rw [lintegral_map ((continuationKernel KD hsT).measurable_coe hA) hincl]
    apply lintegral_mono
    intro q
    exact (domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
      D0 stationary hD0adm (zeroCurve_piecewiseC1 d) (by
        intro r v hv
        simpa using
          hsub (by simpa using hv)) S0 K0 hreal0) (evolutionQueryOfState D0 stationary s T hsT q) A
  rw [eq_continuedMeasure_of_apply K0 hsT R1 hE1,
    eq_continuedMeasure_of_apply K0 hsT R2 hE2,
    ← continuedMeasure_add]
  calc
    _ ≤ continuedMeasure KD hsT R := hle
    _ ≤ continuedMeasure KD hsT (KD.fiberKernel hD σ s hσs p) :=
      by
        refine Measure.le_iff.mpr fun A hA => ?_
        rw [continuedMeasure_apply KD hsT _ hA, continuedMeasure_apply KD hsT _ hA]
        refine lintegral_mono' ?_ le_rfl
        apply le_of_map_subtype_le hD
        rw [KD.map_fiberKernel_eq_master, hqearly]
        rw [Measure.map_map measurable_subtype_coe hincl]
        change (R1 + R2).map Subtype.val ≤ KD.master qearly
        rw [Measure.map_add _ _ measurable_subtype_coe]
        exact hR
    _ = KD.master qterminal := by
      rw [show continuedMeasure KD hsT (KD.fiberKernel hD σ s hσs p) = KD.master (evolutionQueryOfState D stationary σ T (hσs.trans hsT) p) from by
          apply Measure.ext
          intro A hA
          rw [continuedMeasure_apply KD hsT _ hA,
            ← KD.map_fiberKernel_eq_master hD σ T (hσs.trans hsT) p,
            Measure.map_apply measurable_subtype_coe hA, hreal.2.2.2 σ s T hσs hsT,
            ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurable_subtype_coe hA)]
          apply lintegral_congr
          intro q
          rw [← KD.map_fiberKernel_eq_master,
            Measure.map_apply measurable_subtype_coe hA], hqterminal]

/-! # Speed-free continuous-curve phase localization for block continuation -/

section
variable (d : ℕ) (lam Lam : ℝ) (m Lb : ℝ) (D : Set (PDE.Vec d)) (B : CoefficientField d)
  (b : PDE.Vec d → PDE.Vec d) (hsetting : SourceSetting lam Lam m Lb D B b) (σ τ ρ : ℝ)
  (γ : ℝ → PDE.Vec d) (hρ : 0 < ρ) (hγ : Continuous γ)
  (S : TerminalOperatorFamily (PDE.euclideanBall 0 ρ) γ)
  (K : MovingFiberKernel (PDE.euclideanBall 0 ρ) γ)
  (hreal : RealizesTerminalEvolution (PDE.euclideanBall 0 ρ) γ
      (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K)
  (ξ z0 v : PDE.Vec d) (hξ : PDE.vecNormSq ξ = 1)
include hsetting hρ hγ hreal hξ

/-- Smooth forbidden-phase tests have zero integral against the supplied moving kernel. -/
theorem phase_test_zero_of_continuous_curve
    hστ
    hv
    sgn (hsgn : sgn = 1 ∨ sgn = -1)
    φ
    (hφ : IsSmoothCompactTerminalDatum (PDE.euclideanBall 0 ρ)
      γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) -
        Lb * ρ * (τ - σ)}) :
    ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) = 0 := by
  let γc := γ
  let p : EvolutionState (PDE.euclideanBall 0 ρ) γc σ := ⟨(v, z0), hv, mem_univ _⟩
  have hi : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
      ∫ x, φ x.1 ∂K.fiberKernel (PDE.isOpen_euclideanBall 0 ρ).measurableSet σ τ hστ p :=
    integral_master_eq_fiber K (PDE.isOpen_euclideanBall 0 ρ).measurableSet
      σ τ hστ p φ φ.measurable
  by_cases ht : σ = τ
  · subst τ
    rw [hi, hreal.2.2.1]
    simp [ProbabilityTheory.Kernel.id_apply, integral_dirac]
    by_contra hn
    have hs' := hs (subset_tsupport φ
      (show (v, z0) ∈ Function.support φ from hn))
    simp only [Set.mem_ofPred_eq, phaseCoordinate, phaseCenter, sub_self,
      PDE.vecDot, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, intervalIntegral.integral_same, sub_zero, lt_self_iff_false]
      at hs'
  · obtain ⟨u, hu, hup, -⟩ := hreal.1 τ φ hφ
    have hnonpos := classical_phase_test_nonpos B b γc σ τ Lb ρ (lt_of_le_of_ne hστ ht) hρ ξ z0 hξ
      hsetting.2.2.2.2.1.1 hγ (fun t v => posSemidef_of_hasEverywhereLoewnerBounds hsetting.1.1.le
          (sectionTwoCoefficient_fullBounds lam Lam B hsetting.1).2.2 t v 0) sgn hsgn
      φ hφ hbound hs u hu v hv
    have huintegral : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
        u ⟨σ, v, z0⟩ := by
      rw [hi]
      exact (hreal.2.1 σ τ hστ p (terminalStateDatum φ)).symm.trans (hup σ hστ p).symm
    apply le_antisymm
    · exact huintegral.trans_le hnonpos
    · exact integral_nonneg (fun x => (hbound x).1)

end

/-! # Phase localization in a stationary ball with arbitrary center -/

/-- Smooth forbidden-phase tests have zero integral against the supplied moving kernel. -/
theorem stationary_phase_test_zero d
    lam Lam
    m Lb D B
    b (hsetting : SourceSetting lam Lam m Lb D B b)
    σ τ ρ c (hρ : 0 < ρ)
    S
    K
    (hreal : RealizesTerminalEvolution (PDE.euclideanBall c ρ) stationary
      (PDE.isOpen_euclideanBall c ρ).measurableSet (zIndependentCoefficient B) b S K)
    ξ z0 v (hξ : PDE.vecNormSq ξ = 1)
    hστ
    hv
    sgn (hsgn : sgn = 1 ∨ sgn = -1)
    φ
    (hφ : IsSmoothCompactTerminalDatum (PDE.euclideanBall c ρ)
      stationary τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b (fun _ => c) σ τ) -
        Lb * ρ * (τ - σ)}) :
    ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) = 0 := by
  let p : EvolutionState (PDE.euclideanBall c ρ) stationary σ := ⟨(v, z0), hv, mem_univ _⟩
  have hi : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
      ∫ x, φ x.1 ∂K.fiberKernel (PDE.isOpen_euclideanBall c ρ).measurableSet σ τ hστ p :=
    integral_master_eq_fiber K (PDE.isOpen_euclideanBall c ρ).measurableSet
      σ τ hστ p φ φ.measurable
  by_cases ht : σ = τ
  · subst τ
    rw [hi, hreal.2.2.1]
    simp [ProbabilityTheory.Kernel.id_apply, integral_dirac]
    by_contra hn
    have hs' := hs (subset_tsupport φ
      (show (v, z0) ∈ Function.support φ from hn))
    simp only [Set.mem_ofPred_eq, phaseCoordinate, phaseCenter, sub_self,
      PDE.vecDot, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, intervalIntegral.integral_same, sub_zero, lt_self_iff_false]
      at hs'
  · obtain ⟨u, hu, hup, -⟩ := hreal.1 τ φ hφ
    have hmove : ∀ t, movingDomain (PDE.euclideanBall 0 ρ) (fun _ => c) t =
        movingDomain (PDE.euclideanBall c ρ) stationary t := by
      intro t
      rw [movingDomain_stationary]
      ext w
      rw [mem_movingDomain_euclideanBall_iff]
      simp [add_zero, PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq]
    have hnonpos := classical_phase_test_nonpos B b (fun _ => c) σ τ Lb ρ (lt_of_le_of_ne hστ ht) hρ ξ z0 hξ
      hsetting.2.2.2.2.1.1 continuous_const (fun t v => posSemidef_of_hasEverywhereLoewnerBounds hsetting.1.1.le
          (sectionTwoCoefficient_fullBounds lam Lam B hsetting.1).2.2 t v 0) sgn hsgn
      φ (by
        simpa [IsSmoothCompactTerminalDatum, evolutionStateSet, hmove] using hφ) hbound hs u (by
        simpa only [IsClassicalTerminalSolution, evolutionPastClosedCylinder,
          evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
          evolutionLateralFrontier, hmove] using hu) v (by
        rw [hmove]
        exact hv)
    have huintegral : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
        u ⟨σ, v, z0⟩ := by
      rw [hi]
      exact (hreal.2.1 σ τ hστ p (terminalStateDatum φ)).symm.trans (hup σ hστ p).symm
    apply le_antisymm
    · exact huintegral.trans_le hnonpos
    · exact integral_nonneg (fun x => (hbound x).1)

/-! # Addition of source and continuation phase errors -/

/-- Source and conditional continuation phase errors add under kernel integration. -/
theorem continuation_phase_support {d} {α} [MeasurableSpace α]
    sourceState (hsource : Measurable sourceState)
    ξ z0 a c e1 e2
    (R : Measure α) [IsFiniteMeasure R]
    (κ : ProbabilityTheory.Kernel α (EvolutionAmbientState d))
    (hR : ∀ᵐ p ∂R, |phaseCoordinate ξ z0 (sourceState p) - a| ≤ e1)
    (hκ : ∀ᵐ p ∂R, ∀ᵐ x ∂κ p, |phaseCoordinate ξ (sourceState p).2 x - c| ≤ e2)
    (E : Measure (EvolutionAmbientState d))
    (hE : ∀ A, MeasurableSet A → E A = ∫⁻ p, κ p A ∂R) :
    ∀ᵐ x ∂E, |phaseCoordinate ξ z0 x - (a + c)| ≤ e1 + e2 := by
  have hmeas : MeasurableSet {x : EvolutionAmbientState d |
      ¬ |phaseCoordinate ξ z0 x - (a + c)| ≤ e1 + e2} := by
    have hq : Continuous (|phaseCoordinate ξ z0 · - (a + c)|) := by
      unfold phaseCoordinate PDE.vecDot
      fun_prop
    exact (isClosed_le hq continuous_const).measurableSet.compl
  apply ae_iff.mpr
  rw [hE _ hmeas]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hR, hκ] with p hp hk
  apply ae_iff.mp
  filter_upwards [hk] with x hx
  have he : phaseCoordinate ξ z0 x - (a + c) =
      phaseCoordinate ξ z0 (sourceState p) - a +
      (phaseCoordinate ξ (sourceState p).2 x - c) := by
    rw [show phaseCoordinate ξ z0 x = phaseCoordinate ξ z0 (sourceState p) + phaseCoordinate ξ (sourceState p).2 x from by
        unfold phaseCoordinate PDE.vecDot
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Pi.sub_apply]
        ring]
    ring
  rw [he]
  grind

/-! # Source block phase errors after continuation and trimming -/

/-- The two actual corridor phases remain in quarter-width strips after continuation. -/
theorem block_continued_phase_error {d} (hd : 1 ≤ d)
    lam Lam m Lb Cstar σ D
    B b
    (hsetting : SourceSetting lam Lam m Lb D B b) (hC : 0 < Cstar)
    ξ v0 z0 (hξ : PDE.vecNormSq ξ = 1)
    (hfit : PDE.euclideanBall v0 (blockOuter Lb) ⊆ D)
    γ1 γ2
    (hγ1 : IsContinuousPiecewiseC1 γ1) (hγ2 : IsContinuousPiecewiseC1 γ2)
    (hstart1 : γ1 σ = v0) (hstart2 : γ2 σ = v0)
    (hend1 : γ1 (σ + blockL0 m) = v0) (hend2 : γ2 (σ + blockL0 m) = v0)
    (htube1 : ∀ r, PDE.euclideanBall (γ1 r) (blockEta m Lb) ⊆ D)
    (htube2 : ∀ r, PDE.euclideanBall (γ2 r) (blockEta m Lb) ⊆ D)
    (hphase : phaseCenter ξ b γ2 σ (σ + blockL0 m) -
      phaseCenter ξ b γ1 σ (σ + blockL0 m) = Real.pi)
    S1
    K1
    S2
    K2
    S0
    K0
    (hreal1 : RealizesTerminalEvolution (PDE.euclideanBall 0 (blockEta m Lb)) γ1
      (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S1 K1)
    (hreal2 : RealizesTerminalEvolution (PDE.euclideanBall 0 (blockEta m Lb)) γ2
      (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S2 K2)
    (hreal0 : RealizesTerminalEvolution (PDE.euclideanBall v0 (4 * blockRho Lb)) stationary
      (PDE.isOpen_euclideanBall v0 (4 * blockRho Lb)).measurableSet
      (zIndependentCoefficient B) b S0 K0)
    (hpar1 : HasParabolicMarginalBundle (PDE.euclideanBall 0 (blockEta m Lb)) γ1
      (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) K1)
    (hpar2 : HasParabolicMarginalBundle (PDE.euclideanBall 0 (blockEta m Lb)) γ2
      (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) K2)
    (hpar0 : HasParabolicMarginalBundle (PDE.euclideanBall v0 (4 * blockRho Lb)) stationary
      (PDE.isOpen_euclideanBall v0 (4 * blockRho Lb)).measurableSet
      (zIndependentCoefficient B) K0)
    (q1 : EvolutionQuery (PDE.euclideanBall 0 (blockEta m Lb)) γ1)
    (q2 : EvolutionQuery (PDE.euclideanBall 0 (blockEta m Lb)) γ2)
    (hq1 : q1.1 = (σ, σ + blockL0 m, v0, z0))
    (hq2 : q2.1 = (σ, σ + blockL0 m, v0, z0))
    (R1 R2 : Measure (EvolutionState
      (PDE.euclideanBall v0 (4 * blockRho Lb)) stationary (σ + blockL0 m)))
    [IsFiniteMeasure R1] [IsFiniteMeasure R2]
    (hR1 : Measure.map Subtype.val R1 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K1.master q1).real univ)) • K1.master q1)
    (hR2 : Measure.map Subtype.val R2 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K2.master q2).real univ)) • K2.master q2)
    hsT
    (E1 E2 F1 F2 : Measure (EvolutionAmbientState d))
    (hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂R1)
    (hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂R2)
    (hF1 : F1 ≤ E1) (hF2 : F2 ≤ E2) :
    let Φ1 := phaseCenter ξ b γ1 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * PDE.vecDot ξ (b v0)
    let Φ2 := phaseCenter ξ b γ2 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * PDE.vecDot ξ (b v0)
    Φ2 - Φ1 = Real.pi ∧
    (∀ᵐ x ∂E1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂E2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) := by
  have hm := hsetting.2.2.1
  have hLb := hm.trans_le hsetting.2.2.2.1
  have hρ := blockRho_pos hLb
  have hστ : σ ≤ σ + blockL0 m := le_add_of_nonneg_right (blockL0_pos hm).le
  have hbound (γ : ℝ → PDE.Vec d) (hγ : IsContinuousPiecewiseC1 γ)
      (S : TerminalOperatorFamily (PDE.euclideanBall 0 (blockEta m Lb)) γ)
      (K : MovingFiberKernel (PDE.euclideanBall 0 (blockEta m Lb)) γ)
      (hreal : RealizesTerminalEvolution (PDE.euclideanBall 0 (blockEta m Lb)) γ
        (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
        (zIndependentCoefficient B) b S K)
      (q : EvolutionQuery (PDE.euclideanBall 0 (blockEta m Lb)) γ)
      (hq : q.1 = (σ, σ + blockL0 m, v0, z0))
      (R : Measure (EvolutionState (PDE.euclideanBall v0 (4 * blockRho Lb))
        stationary (σ + blockL0 m))) [IsFiniteMeasure R]
      (hR : R.map Subtype.val =
        ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)) • K.master q)
      (E : Measure (EvolutionAmbientState d))
      (hE : ∀ A, MeasurableSet A → E A =
        ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
          hsT p.1.1 p.1.2 p.2.1) A ∂R) :
      ∀ᵐ x ∂E, |phaseCoordinate ξ z0 x -
        (phaseCenter ξ b γ σ (σ + blockL0 m) +
          4 * blockRho Lb ^ 2 * PDE.vecDot ξ (b v0))| ≤ 1 / 4 := by
    have hv := by
      simpa [hq] using q.2.2.1
    have hq' : q = movingQuery σ (σ + blockL0 m) hστ v0 z0 hv := Subtype.ext hq
    have hphase :
      ∀ᵐ x ∂K.master (movingQuery σ (σ + blockL0 m) hστ v0 z0 hv),
      |phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ (σ + blockL0 m)| ≤ Lb * blockEta m Lb * (σ + blockL0 m - σ) := by
      let τ := σ + blockL0 m
      let ρ := blockEta m Lb
      let μ := K.master (movingQuery σ τ hστ v0 z0 hv)
      let U := evolutionStateSet (PDE.euclideanBall 0 ρ) γ τ
      have hU : IsOpen U := (isOpen_movingDomain (PDE.isOpen_euclideanBall 0 ρ) τ).prod
        isOpen_univ
      apply ae_phase_strip_of_forbidden_tests hU (by
        have hr : μ.restrict U = μ := K.terminal_support _
        calc
          μ Uᶜ = (μ.restrict U) Uᶜ := by rw [hr]
          _ = μ (Uᶜ ∩ U) := Measure.restrict_apply hU.measurableSet.compl
          _ = 0 := by simp) (by
        unfold phaseCoordinate PDE.vecDot
        simp [Pi.sub_apply]
        fun_prop) (Lb * ρ * (τ - σ))
      intro sgn hsgn φ hφ hc hs hbound
      exact phase_test_zero_of_continuous_curve d lam Lam
        m Lb D B b hsetting σ τ ρ γ (blockEta_pos hm hLb) hγ.1 S K hreal
        ξ z0 v0 hξ hστ hv sgn hsgn (smoothTestDatum φ hφ hbound) ⟨hφ, hc, fun x hx => (hs hx).2⟩ hbound (fun x hx => (hs hx).1)
    rw [← hq'] at hphase
    have h := continuation_phase_support Subtype.val measurable_subtype_coe ξ z0
      (phaseCenter ξ b γ σ (σ + blockL0 m))
      (4 * blockRho Lb ^ 2 * PDE.vecDot ξ (b v0))
      (Lb * blockEta m Lb * blockL0 m) (16 * Lb * blockRho Lb ^ 3)
      R (continuationKernel K0 hsT) (by
        have h := Measure.ae_smul_measure hphase
          (ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)))
        rw [← hR] at h
        simpa using ae_of_ae_map measurable_subtype_coe.aemeasurable h) (by
        apply Filter.Eventually.of_forall
        intro p
        have hp :
          ∀ᵐ x ∂K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb) hsT p.1.1 p.1.2 p.2.1),
          |phaseCoordinate ξ p.1.2 x - phaseCenter ξ b (fun _ => v0) (σ + blockL0 m) (σ + blockTime m Lb)| ≤ Lb * (4 * blockRho Lb) * (σ + blockTime m Lb - (σ + blockL0 m)) := by
          let σ₀ := σ + blockL0 m
          let τ := σ + blockTime m Lb
          let ρ := 4 * blockRho Lb
          let μ := K0.master (movingQuery σ₀ τ hsT p.1.1 p.1.2 p.2.1)
          let U := evolutionStateSet (PDE.euclideanBall v0 ρ) stationary τ
          have hU : IsOpen U := (isOpen_movingDomain (PDE.isOpen_euclideanBall v0 ρ) τ).prod
            isOpen_univ
          apply ae_phase_strip_of_forbidden_tests hU (by
            have hr : μ.restrict U = μ := K0.terminal_support _
            calc
              μ Uᶜ = (μ.restrict U) Uᶜ := by rw [hr]
              _ = μ (Uᶜ ∩ U) := Measure.restrict_apply hU.measurableSet.compl
              _ = 0 := by simp) (by
            unfold phaseCoordinate PDE.vecDot
            simp [Pi.sub_apply]
            fun_prop) (Lb * ρ * (τ - σ₀))
          intro sgn hsgn φ hφ hc hs hbound
          exact stationary_phase_test_zero d lam Lam
            m Lb D B b hsetting σ₀ τ ρ v0 (mul_pos (by norm_num) hρ) S0 K0 hreal0
            ξ p.1.2 p.1.1 hξ hsT p.2.1 sgn hsgn (smoothTestDatum φ hφ hbound) ⟨hφ, hc, fun x hx => (hs hx).2⟩ hbound (fun x hx => (hs hx).1)
        have hc : phaseCenter ξ b (fun _ => v0) (σ + blockL0 m)
            (σ + blockTime m Lb) = 4 * blockRho Lb ^ 2 * PDE.vecDot ξ (b v0) := by
          unfold phaseCenter blockTime
          rw [intervalIntegral.integral_const]
          ring
        rw [hc] at hp
        have he : Lb * (4 * blockRho Lb) *
            (σ + blockTime m Lb - (σ + blockL0 m)) = 16 * Lb * blockRho Lb ^ 3 := by
          unfold blockTime
          ring
        simpa only [he, continuationKernel_apply, evolutionQueryOfState_eq, movingQuery] using hp) E hE
    exact h.mono (fun x hx => hx.trans (by linarith only [(add_le_add (Lb_mul_blockEta_mul_blockL0_le hm hLb)
      (sixteen_Lb_mul_blockRho_pow_three_le hLb))]))
  have he1 := hbound γ1 hγ1 S1 K1 hreal1 q1 hq1 R1 hR1 E1 hE1
  have he2 := hbound γ2 hγ2 S2 K2 hreal2 q2 hq2 R2 hR2 E2 hE2
  refine ⟨?_, he1, he2, ?_, ?_⟩
  · linarith only [hphase]
  · exact he1.filter_mono (ae_mono hF1)
  · exact he2.filter_mono (ae_mono hF2)

end HypoellipticAleksandrov.KineticAleksandrov.Decay
