module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyGenerator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyTimeShift
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open SectionTwo
open scoped ENNReal
open HypoellipticAleksandrov MeasureTheory Set

variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- Elapsed-time kernel action, with physical state order `(X,v)`. -/
def fullSpaceAction (E : FullSpaceEvolution) (F : BoundedBorel (EvolutionAmbientState 1))
    (p : Point) : ℝ :=
  if hp : 0 ≤ p.time then
    ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  else F (p.position, p.velocity)

/-- The definition agrees exactly with the source kernel formula at times `0,t`. -/
theorem fullSpaceAction_eq_zeroTime
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (F : BoundedBorel (EvolutionAmbientState 1)) (p : Point) (hp : 0 ≤ p.time) :
    fullSpaceAction E F p = ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery 0 p.time hp p.velocity p.position) := by
  rw [fullSpaceAction, dite_eq_left hp]
  have hk := fullspace_kernel_timeShift A E hE p.time
    (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  have hq : autonomousQueryShift p.time
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position) =
      wholeSpaceQuery 0 p.time hp p.velocity p.position := by
    apply Subtype.ext
    dsimp only [autonomousQueryShift, wholeSpaceQuery]
    congr 1 <;> ring
  rw [hq] at hk
  exact congrArg (fun μ => ∫ x, F (x.2, x.1) ∂μ) hk.symm

/-- The coordinate exchange is an actual linear equivalence of bounded Borel carriers. -/
def physicalBorelEquiv : BoundedBorel (EvolutionAmbientState 1) ≃ₗ[ℝ]
    BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) where
  toFun F := terminalStateDatum (physicalTerminalDatum F)
  invFun G := G.pullback (fun x => fullspaceState 0 x.swap)
    ((measurable_fullspaceState 0).comp measurable_swap)
  left_inv F := by apply BoundedBorel.ext; intro x; rfl
  right_inv G := by apply BoundedBorel.ext; intro x; rfl
  map_add' F G := by apply BoundedBorel.ext; intro x; rfl
  map_smul' c F := by apply BoundedBorel.ext; intro x; rfl

/-- The same supplied semigroup, conjugated to physical state order `(X,v)`. -/
def fullSpacePhysicalSemigroup (E : FullSpaceEvolution) (t : NNReal) :
    BoundedBorel (EvolutionAmbientState 1) →ₗ[ℝ] BoundedBorel (EvolutionAmbientState 1) :=
  physicalBorelEquiv.symm.toLinearMap.comp
    ((fullSpaceSemigroup E t).comp physicalBorelEquiv.toLinearMap)

/-- The physical semigroup and the literal kernel action are the same function. -/
theorem fullSpacePhysicalSemigroup_eq_action
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (t : NNReal) (F : BoundedBorel (EvolutionAmbientState 1)) (x : EvolutionAmbientState 1) :
    fullSpacePhysicalSemigroup E t F x = fullSpaceAction E F ⟨t, x.1, x.2⟩ := by
  rw [fullSpaceAction_eq_zeroTime A E hE F _ t.coe_nonneg]
  let p := fullspaceState 0 x.swap
  exact (hE.2.1 0 t t.coe_nonneg p (terminalStateDatum (physicalTerminalDatum F))).trans
    (integral_master_eq_fiber E.2 autonomousWholeDomain_measurable 0 t t.coe_nonneg p
      (physicalTerminalDatum F) (physicalTerminalDatum F).measurable).symm

/-- Every stationary velocity interval is contained in the full velocity domain. -/
theorem strip_subset_fullspace (H : Interval) (t : ℝ) :
    movingDomain (intervalDomain H) (fun _ => 0) t ⊆
      movingDomain autonomousWholeDomain (fun _ => 0) t := by
  change _ ⊆ movingDomain (wholeSpace 1) (fun _ => 0) t
  rw [movingDomain_wholeSpace]
  exact subset_univ _

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
include hH hLE hlam hLam hE

/-- Every realizing full-space kernel inherits domain domination from the evolution theorem. -/
theorem fullspace_domainMonotone :
    IsDomainMonotoneEvolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) E.2 := by
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, hmono, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH 1 (by omega) lam Lam 1 1
      hlam hLam one_pos le_rfl autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) autonomousWholeDomain_admissible
      (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
  have hpair := fullSpaceEvolution_unique A E (S, K) hE ⟨hc, hi, he, hcomp⟩
  simpa only [hpair] using hmono

/-- Every supplied strip realization is measure dominated by the supplied full-space one. -/
theorem strip_kernel_le_fullspace
    (H : Interval) (G : StripEvolution H) (hG : IsStripEvolution A H G) :
    MovingFiberKernel.IsZeroExtensionDominatedBy G.2 E.2 (strip_subset_fullspace H) :=
  domainMonotone_of_realizes (evolutionCoefficient A.a) (identityDrift 1) E.2
    (fullspace_domainMonotone hH hLE hlam hLam A E hE)
    (intervalDomain H) (fun _ => 0) (intervalDomain_admissible H)
    (zeroCurve_piecewiseC1 1) (strip_subset_fullspace H) G.1 G.2 hG

end

/-- Green occupation over a finite interval dominates its length times the final mass. -/
theorem stripSurvivingMass_mul_time_le_green (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    ENNReal.ofReal (T - e.1.time) *
      ENNReal.ofReal (stripSurvivingMass H E e.1.time T
        (WithTop.coe_lt_coe.mp e.2.1).le (stripPoleState H T e)) ≤
      stripGreenOfKernel H E.2 T e univ := by
  let dt := T - e.1.time
  have hdt := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  let z := stripPoleState H T e
  let m := stripSurvivingMass H E e.1.time T (WithTop.coe_lt_coe.mp e.2.1).le z
  have hact := stripGreenOfKernel_spec H E.2 T e (fun _ => 1) measurable_const
  simp only [lintegral_one] at hact
  change stripGreenOfKernel H E.2 T e univ =
    ∫⁻ tau, E.2.master (elapsedQuery e.1.time z tau) univ
      ∂elapsedVolume (ENNReal.ofReal dt) at hact
  rw [hact]
  have hc : ENNReal.ofReal dt * ENNReal.ofReal m =
      ∫⁻ _tau : ElapsedTime (ENNReal.ofReal dt), ENNReal.ofReal m
        ∂elapsedVolume (ENNReal.ofReal dt) := by
    rw [lintegral_const, elapsedVolume_univ dt hdt, mul_comm]
  change ENNReal.ofReal dt * ENNReal.ofReal m ≤ _
  rw [hc]
  apply lintegral_mono
  intro tau
  have htau : tau.1 < dt := (ENNReal.ofReal_lt_ofReal_iff hdt).mp tau.2.2
  have hst : e.1.time ≤ e.1.time + tau.1 := le_add_of_nonneg_right tau.2.1.le
  have htu : e.1.time + tau.1 ≤ T := by dsimp [dt] at htau; linarith
  have hm := stripSurvivingMass_antitone A H E hE e.1.time
    (e.1.time + tau.1) T hst htu z
  have hmap := E.2.map_fiberKernel_eq_master (intervalDomain_measurable H)
    e.1.time (e.1.time + tau.1) hst z
  have hun := congrArg (fun mu => mu univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hun
  have hmass := stripSurvivingMass_eq_kernel_mass A H E hE e.1.time
    (e.1.time + tau.1) hst z
  apply (ENNReal.ofReal_le_ofReal hm).trans
  rw [hmass, ENNReal.ofReal_toReal
    ((E.2.fiberKernel_mass_le_one (intervalDomain_measurable H)
      e.1.time (e.1.time + tau.1) hst z).trans_lt ENNReal.one_lt_top).ne]
  exact hun.le

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
