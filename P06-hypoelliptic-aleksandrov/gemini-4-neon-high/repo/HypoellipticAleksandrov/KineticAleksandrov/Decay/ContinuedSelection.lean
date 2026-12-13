module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.ContinuedPhaseLocalization
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlockFiber
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantScaling
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.Parabolic MeasureTheory Set

section
variable (d : ℕ) (lam Lam : ℝ) (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d) (b : Vec d → Vec d) (hsetting : SourceSetting lam Lam m Lb D B b)
include hsetting

/-- Smooth forbidden-phase tests have zero integral against the supplied moving kernel. -/
theorem stationary_phase_test_zero
    (σ τ ρ : ℝ) (c : Vec d) (hρ : 0 < ρ)
    (S : TerminalOperatorFamily (euclideanBall c ρ) stationary)
    (K : MovingFiberKernel (euclideanBall c ρ) stationary)
    (hreal : RealizesTerminalEvolution (euclideanBall c ρ) stationary
      (isOpen_euclideanBall c ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall c ρ) stationary σ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (φ : BoundedBorel (EvolutionAmbientState d))
    (hφ : IsSmoothCompactTerminalDatum (euclideanBall c ρ)
      stationary τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b (fun _ => c) σ τ) -
        Lb * ρ * (τ - σ)}) :
    ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) = 0 := by
  let Ω := euclideanBall c ρ
  let γc : ℝ → Vec d := stationary
  let p : EvolutionState Ω γc σ := ⟨(v, z0), hv, mem_univ _⟩
  have hi : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
      ∫ x, φ x.1 ∂K.fiberKernel (isOpen_euclideanBall c ρ).measurableSet σ τ hστ p :=
    integral_master_eq_fiber K (isOpen_euclideanBall c ρ).measurableSet
      σ τ hστ p φ φ.measurable
  by_cases ht : σ = τ
  · subst τ
    rw [hi, hreal.2.2.1 σ]
    simp only [ProbabilityTheory.Kernel.id_apply, integral_dirac]
    change φ (v, z0) = 0
    by_contra hn
    have hs' := hs (subset_tsupport (φ : EvolutionAmbientState d → ℝ)
      (hn))
    simp only [mem_ofPred_eq, phaseCoordinate, phaseCenter, sub_self,
      vecDot, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, intervalIntegral.integral_same, sub_zero, lt_self_iff_false]
      at hs'
  · have ht' : σ < τ := lt_of_le_of_ne hστ ht
    obtain ⟨u, hu, hup, -⟩ := hreal.1 τ φ hφ
    have hB : ∀ t v, (B t v).PosSemidef := by
      intro t v
      have hbounds := (sectionTwoCoefficient_fullBounds lam Lam B hsetting.1).2.2
      exact posSemidef_of_hasEverywhereLoewnerBounds hsetting.1.1.le hbounds t v 0
    have hmove : ∀ t, movingDomain (euclideanBall 0 ρ) (fun _ => c) t =
        movingDomain (euclideanBall c ρ) stationary t := by
      intro t
      rw [movingDomain_stationary]
      ext w
      rw [mem_movingDomain_euclideanBall_iff]
      simp only [add_zero, euclideanBall, euclideanSqDist, mem_ofPred_eq]
    have hφ' : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ)
        (fun _ => c) τ φ := by
      simpa only [IsSmoothCompactTerminalDatum, evolutionStateSet, hmove] using hφ
    have hu' : IsClassicalTerminalSolution (euclideanBall 0 ρ) (fun _ => c)
        (zIndependentCoefficient B) b τ φ u := by
      simpa only [IsClassicalTerminalSolution, evolutionPastClosedCylinder,
        evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
        evolutionLateralFrontier, hmove] using hu
    have hv' : v ∈ movingDomain (euclideanBall 0 ρ) (fun _ => c) σ := by
      rw [hmove]
      exact hv
    have hnonpos := classical_phase_test_nonpos B b (fun _ => c) σ τ Lb ρ ht' hρ ξ z0 hξ
      hsetting.2.2.2.2.1.1 continuous_const hB sgn hsgn
      φ hφ' hbound hs u hu' v hv' 
    have huintegral : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
        u ⟨σ, v, z0⟩ := by
      rw [hi]
      exact (hreal.2.1 σ τ hστ p (terminalStateDatum φ)).symm.trans (hup σ hστ p).symm
    apply le_antisymm
    · exact huintegral.trans_le hnonpos
    · exact integral_nonneg (fun x => (hbound x).1)


/-- The supplied moving kernel is concentrated in the source closed phase strip. -/
theorem stationary_phase_localization
    (σ τ ρ : ℝ) (c : Vec d) (hρ : 0 < ρ)
    (S : TerminalOperatorFamily (euclideanBall c ρ) stationary)
    (K : MovingFiberKernel (euclideanBall c ρ) stationary)
    (hreal : RealizesTerminalEvolution (euclideanBall c ρ) stationary
      (isOpen_euclideanBall c ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall c ρ) stationary σ)
    : ∀ᵐ x ∂K.master (movingQuery σ τ hστ v z0 hv),
      |phaseCoordinate ξ z0 x - phaseCenter ξ b (fun _ => c) σ τ| ≤ Lb * ρ * (τ - σ) := by
  let μ := K.master (movingQuery σ τ hστ v z0 hv)
  have hfinite : IsFiniteMeasure μ := ⟨(K.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  let U := evolutionStateSet (euclideanBall c ρ) stationary τ
  have hU : IsOpen U := (isOpen_movingDomain (isOpen_euclideanBall c ρ) τ).prod
    isOpen_univ
  have hμ : μ Uᶜ = 0 := by
    have hr : μ.restrict U = μ := K.terminal_support _
    calc
      μ Uᶜ = (μ.restrict U) Uᶜ := by rw [hr]
      _ = μ (Uᶜ ∩ U) := Measure.restrict_apply hU.measurableSet.compl
      _ = 0 := by simp only [compl_inter_self, measure_empty]
  have hq : Continuous (fun x : EvolutionAmbientState d =>
      phaseCoordinate ξ z0 x - phaseCenter ξ b (fun _ => c) σ τ) := by
    unfold phaseCoordinate vecDot
    simp
    fun_prop
  apply ae_phase_strip_of_forbidden_tests hU hμ hq (Lb * ρ * (τ - σ))
  intro sgn hsgn φ hφ hc hs hbound
  let φB := smoothTestDatum φ hφ hbound
  have hdatum : IsSmoothCompactTerminalDatum (euclideanBall c ρ)
      stationary τ φB := ⟨hφ, hc, fun x hx => (hs hx).2⟩
  exact stationary_phase_test_zero d lam Lam
    m Lb D B b hsetting σ τ ρ c hρ S K hreal
    ξ z0 v hξ hστ hv sgn hsgn φB hdatum hbound (fun x hx => (hs hx).1)

end

section
variable {d : ℕ}

/-- The two actual corridor phases remain in quarter-width strips after continuation. -/
theorem block_continued_phase_error (hd : 1 ≤ d)
    (lam Lam m Lb Cstar σ : ℝ) (D : Set (Vec d))
    (B : CoefficientField d) (b : Vec d → Vec d)
    (hsetting : SourceSetting lam Lam m Lb D B b) (hC : 0 < Cstar)
    (ξ v0 z0 : Vec d) (hξ : vecNormSq ξ = 1)
    (hfit : euclideanBall v0 (blockOuter Lb) ⊆ D)
    (γ1 γ2 : ℝ → Vec d)
    (hγ1 : IsContinuousPiecewiseC1 γ1) (hγ2 : IsContinuousPiecewiseC1 γ2)
    (hstart1 : γ1 σ = v0) (hstart2 : γ2 σ = v0)
    (hend1 : γ1 (σ + blockL0 m) = v0) (hend2 : γ2 (σ + blockL0 m) = v0)
    (htube1 : ∀ r, euclideanBall (γ1 r) (blockEta m Lb) ⊆ D)
    (htube2 : ∀ r, euclideanBall (γ2 r) (blockEta m Lb) ⊆ D)
    (hphase : phaseCenter ξ b γ2 σ (σ + blockL0 m) -
      phaseCenter ξ b γ1 σ (σ + blockL0 m) = Real.pi)
    (S1 : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ1)
    (K1 : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ1)
    (S2 : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ2)
    (K2 : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ2)
    (S0 : TerminalOperatorFamily (euclideanBall v0 (4 * blockRho Lb)) stationary)
    (K0 : MovingFiberKernel (euclideanBall v0 (4 * blockRho Lb)) stationary)
    (hreal1 : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ1
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S1 K1)
    (hreal2 : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ2
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S2 K2)
    (hreal0 : RealizesTerminalEvolution (euclideanBall v0 (4 * blockRho Lb)) stationary
      (isOpen_euclideanBall v0 (4 * blockRho Lb)).measurableSet
      (zIndependentCoefficient B) b S0 K0)
    (hpar1 : HasParabolicMarginalBundle (euclideanBall 0 (blockEta m Lb)) γ1
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) K1)
    (hpar2 : HasParabolicMarginalBundle (euclideanBall 0 (blockEta m Lb)) γ2
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) K2)
    (hpar0 : HasParabolicMarginalBundle (euclideanBall v0 (4 * blockRho Lb)) stationary
      (isOpen_euclideanBall v0 (4 * blockRho Lb)).measurableSet
      (zIndependentCoefficient B) K0)
    (q1 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ1)
    (q2 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ2)
    (hq1 : q1.1 = (σ, σ + blockL0 m, v0, z0))
    (hq2 : q2.1 = (σ, σ + blockL0 m, v0, z0))
    (R1 R2 : Measure (EvolutionState
      (euclideanBall v0 (4 * blockRho Lb)) stationary (σ + blockL0 m)))
    [IsFiniteMeasure R1] [IsFiniteMeasure R2]
    (hR1 : Measure.map Subtype.val R1 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K1.master q1).real univ)) • K1.master q1)
    (hR2 : Measure.map Subtype.val R2 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K2.master q2).real univ)) • K2.master q2)
    (hsT : σ + blockL0 m ≤ σ + blockTime m Lb)
    (E1 E2 F1 F2 : Measure (EvolutionAmbientState d))
    (hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂R1)
    (hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂R2)
    (hF1 : F1 ≤ E1) (hF2 : F2 ≤ E2) :
    let Φ1 := phaseCenter ξ b γ1 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * vecDot ξ (b v0)
    let Φ2 := phaseCenter ξ b γ2 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * vecDot ξ (b v0)
    Φ2 - Φ1 = Real.pi ∧
    (∀ᵐ x ∂E1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂E2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) := by
  have hm := hsetting.2.2.1
  have hLb := hm.trans_le hsetting.2.2.2.1
  have hρ := blockRho_pos hLb
  have hη := blockEta_pos hm hLb
  have hστ : σ ≤ σ + blockL0 m := le_add_of_nonneg_right (blockL0_pos hm).le
  have hsmall := add_le_add (Lb_mul_blockEta_mul_blockL0_le hm hLb)
    (sixteen_Lb_mul_blockRho_pow_three_le hLb)
  have hbound (γ : ℝ → Vec d) (hγ : IsContinuousPiecewiseC1 γ)
      (S : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ)
      (K : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ)
      (hreal : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ
        (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
        (zIndependentCoefficient B) b S K)
      (q : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ)
      (hq : q.1 = (σ, σ + blockL0 m, v0, z0))
      (R : Measure (EvolutionState (euclideanBall v0 (4 * blockRho Lb))
        stationary (σ + blockL0 m))) [IsFiniteMeasure R]
      (hR : R.map Subtype.val =
        ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)) • K.master q)
      (E : Measure (EvolutionAmbientState d))
      (hE : ∀ A, MeasurableSet A → E A =
        ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
          hsT p.1.1 p.1.2 p.2.1) A ∂R) :
      ∀ᵐ x ∂E, |phaseCoordinate ξ z0 x -
        (phaseCenter ξ b γ σ (σ + blockL0 m) +
          4 * blockRho Lb ^ 2 * vecDot ξ (b v0))| ≤ 1 / 4 := by
    have hv : v0 ∈ movingDomain (euclideanBall 0 (blockEta m Lb)) γ σ := by
      have h := q.2.2.1
      simpa only [hq] using h
    have hq' : q = movingQuery σ (σ + blockL0 m) hστ v0 z0 hv := Subtype.ext hq
    have hphase := phase_localization_of_continuous_curve d lam Lam m Lb D B b
      hsetting σ (σ + blockL0 m) (blockEta m Lb) γ hη hγ.1 S K hreal ξ z0 v0 hξ hστ hv
    rw [← hq'] at hphase
    have hRphase : ∀ᵐ p ∂R, |phaseCoordinate ξ z0 p.1 -
        phaseCenter ξ b γ σ (σ + blockL0 m)| ≤ Lb * blockEta m Lb * blockL0 m := by
      have h := Measure.ae_smul_measure hphase
        (ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)))
      rw [← hR] at h
      have h' := ae_of_ae_map measurable_subtype_coe.aemeasurable h
      simpa only [add_sub_cancel_left] using h'
    have hKphase : ∀ᵐ p ∂R, ∀ᵐ x ∂continuationKernel K0 hsT p,
        |phaseCoordinate ξ p.1.2 x -
          (4 * blockRho Lb ^ 2 * vecDot ξ (b v0))| ≤
            16 * Lb * blockRho Lb ^ 3 := by
      apply Filter.Eventually.of_forall
      intro p
      have hp := stationary_phase_localization d lam Lam m Lb D B b hsetting
        (σ + blockL0 m) (σ + blockTime m Lb) (4 * blockRho Lb) v0
        (mul_pos (by norm_num) hρ) S0 K0 hreal0 ξ p.1.2 p.1.1 hξ hsT p.2.1
      have hc : phaseCenter ξ b (fun _ => v0) (σ + blockL0 m)
          (σ + blockTime m Lb) = 4 * blockRho Lb ^ 2 * vecDot ξ (b v0) := by
        unfold phaseCenter blockTime
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      rw [hc] at hp
      have he : Lb * (4 * blockRho Lb) *
          (σ + blockTime m Lb - (σ + blockL0 m)) = 16 * Lb * blockRho Lb ^ 3 := by
        unfold blockTime
        ring
      rw [he] at hp; exact hp
    have h := continuation_phase_support Subtype.val measurable_subtype_coe ξ z0
      (phaseCenter ξ b γ σ (σ + blockL0 m))
      (4 * blockRho Lb ^ 2 * vecDot ξ (b v0))
      (Lb * blockEta m Lb * blockL0 m) (16 * Lb * blockRho Lb ^ 3)
      R (continuationKernel K0 hsT) hRphase hKphase E hE
    exact h.mono (fun x hx => hx.trans (by linarith only [hsmall]))
  have he1 := hbound γ1 hγ1 S1 K1 hreal1 q1 hq1 R1 hR1 E1 hE1
  have he2 := hbound γ2 hγ2 S2 K2 hreal2 q2 hq2 R2 hR2 E2 hE2
  refine ⟨?_, he1, he2, ?_, ?_⟩
  · linarith only [hphase]
  · exact he1.filter_mono (ae_mono hF1)
  · exact he2.filter_mono (ae_mono hF2)

private theorem le_of_map_subtype_le {D : Set (Vec d)}
    {γ : ℝ → Vec d} {s : ℝ} (hD : MeasurableSet D)
    (μ ν : Measure (EvolutionState D γ s))
    (h : μ.map Subtype.val ≤ ν.map Subtype.val) : μ ≤ ν := by
  let he := MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet (γ := γ) hD s)
  apply Measure.le_iff.mpr
  intro A hA
  have hh := h (Subtype.val '' A)
  simpa only [he.map_apply, Subtype.coe_injective.preimage_image] using hh

private theorem continued_full_composition {D : Set (Vec d)}
    {γ : ℝ → Vec d} (hD : MeasurableSet D) (K : MovingFiberKernel D γ)
    (hcomp : K.HasComposition hD) (σ s T : ℝ) (hσs : σ ≤ s) (hsT : s ≤ T)
    (p : EvolutionState D γ σ) :
    continuedMeasure K hsT (K.fiberKernel hD σ s hσs p) =
      K.master (evolutionQueryOfState D γ σ T (hσs.trans hsT) p) := by
  apply Measure.ext
  intro A hA
  rw [continuedMeasure_apply K hsT _ hA,
    ← K.map_fiberKernel_eq_master hD σ T (hσs.trans hsT) p,
    Measure.map_apply measurable_subtype_coe hA, hcomp σ s T hσs hsT,
    ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurable_subtype_coe hA)]
  apply lintegral_congr
  intro q
  rw [← K.map_fiberKernel_eq_master hD s T hsT q,
    Measure.map_apply measurable_subtype_coe hA]

/-- Continuation in a smaller domain preserves joint domination by the full evolution. -/
theorem continued_measures_dominated
    (D D0 : Set (Vec d)) (hD : MeasurableSet D) (hD0 : MeasurableSet D0)
    (B : CoefficientField d) (b : Vec d → Vec d)
    (SD : TerminalOperatorFamily D stationary) (KD : MovingFiberKernel D stationary)
    (S0 : TerminalOperatorFamily D0 stationary) (K0 : MovingFiberKernel D0 stationary)
    (hreal : RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b SD KD)
    (hreal0 : RealizesTerminalEvolution D0 stationary hD0 (zIndependentCoefficient B) b S0 K0)
    (hmono : IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b KD)
    (hD0adm : IsAdmissibleEvolutionDomain D0) (hsub : D0 ⊆ D)
    (σ s T : ℝ) (hσs : σ ≤ s) (hsT : s ≤ T)
    (qearly qterminal : EvolutionQuery D stationary)
    (hqe : qearly.1.1 = σ ∧ qearly.1.2.1 = s)
    (hqt : qterminal.1 = (σ, T, qearly.1.2.2))
    (R1 R2 : Measure (EvolutionState D0 stationary s))
    [IsFiniteMeasure R1] [IsFiniteMeasure R2]
    (hR : Measure.map Subtype.val R1 + Measure.map Subtype.val R2 ≤ KD.master qearly)
    (E1 E2 : Measure (EvolutionAmbientState d))
    (hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1)
    (hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2) :
    E1 + E2 ≤ KD.master qterminal := by
  let incl : EvolutionState D0 stationary s → EvolutionState D stationary s :=
    fun p => ⟨p.1, by
      simpa only [movingDomain_stationary] using
        hsub (by simpa only [movingDomain_stationary] using p.2.1), p.2.2⟩
  have hincl : Measurable incl := measurable_subtype_coe.subtype_mk
  let R := (R1 + R2).map incl
  let p : EvolutionState D stationary σ :=
    ⟨qearly.1.2.2, by simpa only [← hqe.1] using qearly.2.2⟩
  have hqearly : evolutionQueryOfState D stationary σ s hσs p = qearly := by
    apply Subtype.ext
    exact Prod.ext hqe.1.symm (Prod.ext hqe.2.symm rfl)
  have hqterminal : evolutionQueryOfState D stationary σ T (hσs.trans hsT) p =
      qterminal := Subtype.ext hqt.symm
  have hRfull : R ≤ KD.fiberKernel hD σ s hσs p := by
    apply le_of_map_subtype_le hD
    rw [KD.map_fiberKernel_eq_master hD σ s hσs p, hqearly]
    dsimp only [R]
    rw [Measure.map_map measurable_subtype_coe hincl]
    change (R1 + R2).map Subtype.val ≤ KD.master qearly
    rw [Measure.map_add _ _ measurable_subtype_coe]
    exact hR
  have hsubs : ∀ r, movingDomain D0 stationary r ⊆ movingDomain D stationary r := by
    intro r v hv
    simpa only [movingDomain_stationary] using
      hsub (by simpa only [movingDomain_stationary] using hv)
  have hdom := domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
    D0 stationary hD0adm (zeroCurve_piecewiseC1 d) hsubs S0 K0 hreal0
  have hle : continuedMeasure K0 hsT (R1 + R2) ≤ continuedMeasure KD hsT R := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [continuedMeasure_apply K0 hsT _ hA, continuedMeasure_apply KD hsT R hA]
    dsimp only [R]
    change _ ≤ ∫⁻ q, continuationKernel KD hsT q A ∂(R1 + R2).map incl
    rw [lintegral_map ((continuationKernel KD hsT).measurable_coe hA) hincl]
    apply lintegral_mono
    intro q
    exact hdom (evolutionQueryOfState D0 stationary s T hsT q) A
  rw [eq_continuedMeasure_of_apply K0 hsT R1 hE1,
    eq_continuedMeasure_of_apply K0 hsT R2 hE2,
    ← continuedMeasure_add]
  calc
    _ ≤ continuedMeasure KD hsT R := hle
    _ ≤ continuedMeasure KD hsT (KD.fiberKernel hD σ s hσs p) :=
      continuedMeasure_mono KD hsT hRfull
    _ = KD.master qterminal := by
      rw [continued_full_composition hD KD hreal.2.2.2, hqterminal]

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
