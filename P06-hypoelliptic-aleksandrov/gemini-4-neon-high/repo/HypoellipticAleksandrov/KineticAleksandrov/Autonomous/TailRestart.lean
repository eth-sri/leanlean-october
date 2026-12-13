module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartFullSpace
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitSumHorizon
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitMasses
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionOverlapSupport
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.MixtureDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomousReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomousAdmissibilitySource
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Matrix Real
open MeasureTheory Set

section
open HypoellipticAleksandrov ProbabilityTheory
/-- The exact source `hStart` estimate, relative only to the existing terminal domination input. -/
theorem positionStartSlabBound_holds
    (hTerminal : ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
      (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hH hLE hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hH hLE hlam hLam A P b) :
    ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ A0 Cs : ℝ, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (a b : ℝ) (k : ℤ),
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hH hLE hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal) := by
  intro hH hLE lam Lam hlam hLam
  obtain ⟨C, hC, hbound⟩ := positionStartQuadratic_slab_mass_bound hlam hLam
  refine ⟨4, 9 / 5 + 16 * C / 5, by norm_num, by positivity, ?_⟩
  intro A c J T P hc hJ hT hv a b k ha hab _hlen hb
  let mu := visitsFromZero hH hLE hlam hLam A c J T P
  have : IsFiniteMeasure mu :=
    visitsFromZero_isFiniteMeasure hH hLE hlam hLam A c J T P hc hJ hT hv
  let Y := ((k : ℝ) + 1 / 2) * c.r ^ 3
  let S := {q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b}
  let W := positionStartBox c Y
  let B := positionStartTerminalKernel hH hLE hlam hLam A c J (P.time + b) ∘ₘ mu
  let G := coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let F := (kernelXV E (toNNReal b) (P.position 0, P.velocity 0) (box 4 c.r Y)).toReal
  let I := ∫ t in Ioc a b,
    (kernelXV E (toNNReal t) (P.position 0, P.velocity 0) (box 4 c.r Y)).toReal
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun _ _ => ENNReal.toReal_nonneg
  have hs := enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
    P le_rfl (by linarith only [hT])
  have hmu := hs.mono fun _ hp => hp.2.2
  have hB : B ≤ enlargedFullSpaceTerminal hH hLE hlam hLam A P (P.time + b) := by
    change (Measure.sum
      (enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P)).bind
        (positionStartTerminalKernel hH hLE hlam hLam A c J (P.time + b)) ≤ _
    rw [Measure.bind_sum _ _ (Kernel.aemeasurable _)]
    apply positionStart_sum_le_of_partial_le
    intro N
    exact hTerminal hH hLE lam Lam hlam hLam A c J T P hc hT hJ hv N (P.time + b)
      (by linarith only [ha, hab]) (by linarith only [hb])
  have hBF : (B W).toReal ≤ F := by
    have hm := (hB W).trans_eq
      (positionStartFullSpaceTerminal_box hH hLE hlam hLam A c P Y b)
    exact ENNReal.toReal_mono
      ((measure_mono (subset_univ _)).trans_lt
        ((kernelXV_mass_le_one E (toNNReal b) (P.position 0, P.velocity 0)).trans_lt
          ENNReal.one_lt_top)).ne hm
  have hW := measurableSet_positionStartBox c Y
  have he := positionStartGreenMixture_slab_eq_finite hH hLE hlam hLam A c J
    (P.time + a) (P.time + b) (P.time + T) hJ mu
      (hs.mono fun _ hp => ⟨enlarged_closedEntrance_subset_active c hp.2.2, hp.2.1⟩)
        (by linarith only [hb])
  have hGE : G (S ∩ W) ≤ ENNReal.ofReal I := by
    have hh := congrArg (fun rho : Measure Point => rho W) he
    rw [Measure.restrict_apply hW, Measure.restrict_apply hW, inter_comm W] at hh
    change G (S ∩ W) = _ at hh
    rw [hh]
    apply (positionStart_all_occupation_le_fullspace hH hLE hlam hLam A c J T P hT
      (hJ (subset_closure (enlarged_closedEntrance_subset_active c hv))) (S ∩ W)).trans_eq
    exact (positionStartFullSpaceOccupation_box_slab
      hH hLE hlam hLam A c P Y a b T ha hb).trans
        (positionStartBox_slab_ofReal_integral E (P.position 0, P.velocity 0) c.r Y a b).symm
  have hGI := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGE
  rw [ENNReal.toReal_ofReal hI] at hGI
  have hn := hbound hH hLE A c J P.time 0 a b k mu hc hJ hab.le hmu
  simp only [zero_add] at hn
  have hfinal := hn.trans (add_le_add
    (mul_le_mul_of_nonneg_left hBF (by positivity))
    (mul_le_mul_of_nonneg_left hGI hC.le))
  exact positionStart_slab_arithmetic c.r C _ F I c.positive hC.le
    ENNReal.toReal_nonneg hI hfinal
end

section
open HypoellipticAleksandrov
/-- The position-visits statement, given the smooth autonomous estimates and a start time. -/
theorem positionVisitsStatement_holds_of_start_time
    (hp6 : ∀ (lam Lam : ℝ), 0 < lam → lam ≤ Lam → SmoothAutonomousP6Statement lam Lam)
    (hTime : ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ Ct : ℝ, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j ≤
          Ct * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ))
    (hStart : ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ A0 Cs : ℝ, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (a b : ℝ) (k : ℤ),
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hH hLE hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal)) :
    PositionVisitsStatement := by
  intro hH hLE lam Lam hlam hLam alpha ha
  have ht := hTime hH hLE lam Lam hlam hLam
  have hstart := hStart hH hLE lam Lam hlam hLam
  obtain ⟨Cp, hCp, hcell⟩ := position_cell_count_of_start_time
    hH hLE hlam hLam alpha ha (hp6 lam Lam hlam hLam) ht hstart
  obtain ⟨Ct, hCt, htime⟩ := ht
  have hg := enlargedAdmissibleAlpha_gamma_range hlam hLam alpha ha
  constructor
  · refine ⟨Ct + Cp, add_pos hCt hCp, ?_⟩
    intro A c J T P hbar hJ hT hvel j
    constructor
    · apply (htime A c J T P hbar hJ hT hvel j).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp.le)
        (rpow_nonneg (by positivity) _)
    · intro k
      apply (hcell A c J T P hbar hJ hT hvel j k).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt.le)
        (rpow_nonneg (by positivity) _)
  · intro q hq
    let g := 2 - alpha
    let F := (1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
      (3 : ℝ) ^ (1 - (1 + g * (q - 1)) / 2)
    have hprod : g * (q - 1) < 1 := by
      have hh := mul_lt_mul_of_pos_right hg.2 (by linarith [hq.1] : 0 < q - 1)
      linarith [hq.2]
    have hb : 0 < 1 - (1 + g * (q - 1)) / 2 := by linarith
    have hF : 0 < F := by dsimp only [F]; positivity
    refine ⟨Cp ^ (q - 1) * Ct * F, by positivity, ?_⟩
    intro A c J R T P hR hT hTR hbar hJ hvel
    have : IsFiniteMeasure (visitsFromZero hH hLE hlam hLam A c J T P) :=
      visitsFromZero_isFiniteMeasure hH hLE hlam hLam A c J T P hbar hJ hT hvel
    apply enlargedPositionVisitMass_power_sum_horizon_le
      (visitsFromZero hH hLE hlam hLam A c J T P) c P.time 0 R T hR hT hTR
    · exact (enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
        P le_rfl (by linarith)).mono fun _ hp => hp.2.1
    · exact hCt.le
    · exact hCp.le
    · exact hg
    · exact hq
    · exact htime A c J T P hbar hJ hT hvel
    · exact hcell A c J T P hbar hJ hT hvel

/-- Source l:timed-entrance#time-bin-count: the exact AU-14 hTime binder. -/
def TimeBinCountStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ Ct : ℝ, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j ≤
          Ct * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ)

/-- Source e:position-start-identity: the exact AU-14 hStart binder. -/
def PositionStartStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
      ∃ A0 Cs : ℝ, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (a b : ℝ) (k : ℤ),
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hH hLE hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal)

/-- Source e:position-visit-masses (AU-14a): the exact hTerminal binder. -/
def TerminalDominationStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
      (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
      (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → 0 < T → closure c.active ⊆ J.carrier →
      P.velocity 0 ∈ closure c.entrance →
      ∀ (N : ℕ) (b : ℝ), P.time ≤ b → b ≤ P.time + T →
        enlargedActiveTerminal hH hLE hlam hLam A c J P.time (P.time + T) P N b ≤
          enlargedFullSpaceTerminal hH hLE hlam hLam A P b

/-- Exactly the four still-open inputs of the autonomous conditional chain. -/
def AutonomousRemainingFrontier : Prop :=
  TimeBinCountStatement ∧ PositionStartStatement ∧
    TerminalDominationStatement ∧ CoreDominationStatement
end

/-- Entrance counting, capacity and the one-sign proposition give the preliminary density. -/
theorem preliminary_cylinder_density_of_entrance (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      enlargedDensityBound
        ((stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR)) (forwardCylinder Z₀ R hR) (6 / 5) (C * R) := by
  obtain ⟨C₁, hC₁, hn⟩ := preliminary_near_density_of_entrance hentrance
    hH hLE lam Lam hlam hLam
  obtain ⟨C₂, hC₂, hf⟩ := cylinder_density_far (pushforwardStatement_holds)
    hH hLE lam Lam hlam hLam (6 / 5) (by norm_num)
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro A Z₀ R hR P hP
  by_cases hnear : |Z₀.velocity 0| ≤ 8 * R
  · obtain ⟨g, hg, hgp, hgn⟩ := hn A Z₀ R hR P hP hnear
    exact ⟨g, hg, hgp, hgn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)⟩
  · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hf A Z₀ R hR P hP (lt_of_not_ge hnear)
    norm_num only [show (6 / (6 / 5) - 4 : ℝ) = 1 by norm_num, rpow_one] at hgn
    exact ⟨g, ⟨hgm, hg0, hgd⟩, hgp,
      hgn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)⟩

section
open HypoellipticAleksandrov Parabolic
open scoped MatrixOrder Matrix.Norms.Elementwise
/-- The preliminary forward estimate depends only on entrance counting and classical inputs. -/
theorem preliminary_forward_abp_of_entrance
    (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (u g : Point → ℝ),
      ContinuousOn u (closure (forwardCylinder Z₀ R hR)) →
      IsKineticC112On u (forwardCylinder Z₀ R hR) →
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 ≤ g P) →
      MemLp g (ENNReal.ofReal 6) (volume.restrict (forwardCylinder Z₀ R hR)) →
      (∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
        -g P ≤ forwardScalarOperator A.a u P) →
      ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤
        sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) +
          C * R ^ (2 - 6 / (6 : ℝ)) *
            (eLpNorm ({P | 0 < u P}.indicator g) (ENNReal.ofReal 6)
              (volume.restrict (forwardCylinder Z₀ R hR))).toReal := by
  obtain ⟨C, hC, hden⟩ := preliminary_cylinder_density_of_entrance hentrance
    hH hLE lam Lam hlam hLam
  have hq : (1 : ℝ) < 6 / (6 - 1) := by norm_num
  have hid : (6 / (6 - 1)) / (6 / (6 - 1) - 1) = (6 : ℝ) ∧
      6 / (6 / (6 - 1)) - 4 = 2 - 6 / (6 : ℝ) := by norm_num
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
      (eLpNorm G (ENNReal.ofReal (6 / (6 - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (2 - 6 / (6 : ℝ)) ∧
      MemLp G (ENNReal.ofReal (6 / (6 - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR)) := by
    intro P hP
    obtain ⟨G, ⟨hG, hG0, heq⟩, hGLp, hGN⟩ := hden A Z₀ R hR P hP
    have hpower : R ^ (2 - 6 / (6 : ℝ)) = R := by norm_num
    have hGN' : (eLpNorm G (ENNReal.ofReal (6 / (6 - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤
          C * R ^ (2 - 6 / (6 : ℝ)) := by
      simpa only [hpower, show (6 / (6 - 1) : ℝ) = 6 / 5 by norm_num] using hGN
    refine ⟨G, hG, hG0, ?_, hGN', ?_⟩
    · simp only [autonomousCylinderGreen, dite_eq_left hP]
      exact heq
    · simpa only [show (6 / (6 - 1) : ℝ) = 6 / 5 by norm_num] using hGLp
  have hs : ∀ᵐ P ∂volume.restrict (forwardCylinder Z₀ R hR),
      -g P ≤ forwardKineticOperator (autonomousCoefficient A.a) u P := by
    simpa only [forwardOperator_autonomous] using hsub
  have hl : MemLp g (ENNReal.ofReal ((6 / (6 - 1)) / (6 / (6 - 1) - 1)))
      (volume.restrict (forwardCylinder Z₀ R hR)) := by rwa [hid.1]
  have hb := kinetic_abp_abstract_of_continuous Z₀ R hR (autonomousCoefficient A.a)
    hAc hpos (6 / (6 - 1)) hq (C * R ^ (2 - 6 / (6 : ℝ)))
    (mul_pos hC (rpow_pos_of_pos hR _))
    (autonomousCylinderGreen hH hLE hlam hLam A Z₀ R hR)
    (autonomous_cylinder_green_potentials hH hLE hlam hLam A Z₀ R hR)
    hden' u g hcont hreg hg0 hl hs
  simpa only [hid.1] using hb
end

section
open HypoellipticAleksandrov Parabolic TheoremA
/-- The backward smooth estimate retains the positive-set source and the same constant. -/
theorem preliminary_backward_abp_of_entrance
    (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (P₀ : Point) (R : ℝ), 0 < R → ∀ (u f : Point → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal 6)
        (volume.restrict (backwardCylinder P₀ R)) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        autonomousScalarOperator A.a u P ≤ f P) →
      ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
        sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C * R ^ (2 - 6 / (6 : ℝ)) *
            (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0))
              (ENNReal.ofReal 6) (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C, hC, hforward⟩ := preliminary_forward_abp_of_entrance hentrance
    hH hLE lam Lam hlam hLam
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
  have hnorm : eLpNorm ({P | 0 < U P}.indicator g) (ENNReal.ofReal 6)
      (volume.restrict Q) =
      eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal 6)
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

section
open HypoellipticAleksandrov Parabolic Holder
open scoped ENNReal
/-- Smooth autonomous homogeneous solutions satisfy the preliminary exponent-six comparison. -/
theorem smoothAutonomousP6_of_entrance (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    SmoothAutonomousP6Statement lam Lam := by
  obtain ⟨C_A, hC, hestimate⟩ := preliminary_backward_abp_of_entrance hentrance
    hH hLE lam Lam hlam hLam
  refine ⟨C_A, hC, ?_⟩
  intro A O hO u hu heq
  have hsup (w : Point → ℝ) (hw : IsKineticC112On w O)
      (heqw : ∀ᵐ P ∂volume.restrict O, autonomousScalarOperator A.a w P = 0) :
      IsAdmissibleSupersolution (autonomousCoefficient A.a) O 6 C_A w := by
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
        autonomousScalarOperator A.a (fun Q => psi Q - w Q) P ≤
          autonomousScalarOperator A.a psi P := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQQ heqw,
        ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet] with P he hP
      have hadd := autonomous_operator_add hpr hneg A.a hP
      have hmul := autonomous_operator_const_mul hwr (-1) A.a hP
      simp only [neg_one_mul, ← sub_eq_add_neg] at hadd hmul
      rw [hadd, hmul, he]
      simp only [neg_zero, add_zero, le_refl]
    obtain ⟨_hmeas, hLp⟩ := autonomous_test_source hlam
      A.smooth.continuous.measurable A.bounds P₀ R hR hpsi
    have hn : {P | 0 < psi P - w P} = {P | w P < psi P} := by
      ext P
      exact sub_pos
    have hbnd := hestimate A P₀ R hR (fun P => psi P - w P)
      (autonomousScalarOperator A.a psi)
      (hpsi.continuousOn.sub (hw.continuousOn.mono hQ)) hdiff hLp hop
    have hbnd' : ∀ P ∈ closure (backwardCylinder P₀ R), psi P - w P ≤
        sSup ((fun P => max (psi P - w P) 0) '' kineticBoundary P₀ R) +
          C_A * R ^ (2 - (4 * (1 : ℝ) + 2) / 6) *
            (eLpNorm (localizedSource (autonomousCoefficient A.a) psi w) (ENNReal.ofReal 6)
              (volume.restrict (backwardCylinder P₀ R))).toReal := by
      simpa only [hn, localizedSource, backwardOperator_autonomous,
        show 4 * (1 : ℝ) + 2 = 6 by norm_num] using hbnd
    apply csSup_le
    · exact (backwardCylinder_nonempty P₀ hR).closure.image _
    · rintro y ⟨P, hP, rfl⟩
      simpa only [Nat.cast_one] using hbnd' P hP
  refine ⟨hsup u hu heq, ?_⟩
  have hneg : IsKineticC112On (fun P => -u P) O := by
    simpa only [neg_one_mul] using comparison_regular_const_mul hu (-1)
  apply hsup (fun P => -u P) hneg
  filter_upwards [heq, ae_restrict_mem hO.measurableSet] with P he hP
  have hm := autonomous_operator_const_mul hu (-1) A.a hP
  simpa only [neg_one_mul, he, neg_zero] using hm
end

section
open HypoellipticAleksandrov SectionTwo ProbabilityTheory
open scoped ENNReal
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active)

/-- The strict one-pole tail is exactly the enlarged Green mixture of surviving terminal mass. -/
theorem active_tail_restart_identity_strict (t : ℝ) (ht : 0 ≤ t) :
    (stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)).restrict
      {p | e.time + t < p.time} =
        enlargedActiveGreen hH hLE hlam hLam A c
          (activeRestartMeasure hH hLE hlam hLam A c e he t ht) := by
  classical
  let H := c.activeInterval
  let E := stripEvolution hH hLE hlam hLam A H
  let ep := densityClockPole c e he
  let nu := E.2.fiberKernel (intervalDomain_measurable H) e.time (e.time + t)
    (le_add_of_nonneg_right ht) (stripPoleState H ⊤ ep)
  let K := enlargedActiveGreenKernel hH hLE hlam hLam A c
  have hh := tailRestart_green_identity A H E
    (stripEvolution_spec hH hLE hlam hLam A H) ep t ht
  change (stripGreenOfKernel H E.2 ⊤ ep).restrict {p | e.time + t < p.time} =
    nu.bind (fun a => stripGreenOfKernel H E.2 ⊤
      (tailRestartPole H (e.time + t) a)) at hh
  change (stripGreenOfKernel H E.2 ⊤ ep).restrict {p | e.time + t < p.time} =
    (nu.map (activeRestartPoint H (e.time + t))).bind K
  rw [nested_bind_map nu _ (measurable_activeRestartPoint H (e.time + t)) K K.measurable]
  refine hh.trans ?_
  congr 1
  funext a
  have ha :=
    (tailRestartPole H (e.time + t) a).2.2
  change _ = (if hv : (activeRestartPoint H (e.time + t) a).velocity 0 ∈ c.active then
    stripGreen hH hLE hlam hLam A H ⊤
      (densityClockPole c (activeRestartPoint H (e.time + t) a) hv) else 0)
  split
  · rfl
  · rename_i hn
    exact (hn ha).elim

/-- A one-pole Green measure assigns zero mass to each exact physical time slice. -/
theorem active_green_time_slice_null (s : ℝ) :
    stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      {p | p.time = s} = 0 := by
  have hh := stripGreen_timeMarginal hH hLE hlam hLam A c.activeInterval ⊤
    (densityClockPole c e he) {s} (measurableSet_singleton s)
  simpa using hh

/-- Including the restart-time endpoint does not change the Green restart identity. -/
theorem active_tail_restart_identity (t : ℝ) (ht : 0 ≤ t) :
    (stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)).restrict
      {p | e.time + t ≤ p.time} =
        enlargedActiveGreen hH hLE hlam hLam A c
          (activeRestartMeasure hH hLE hlam hLam A c e he t ht) := by
  rw [← active_tail_restart_identity_strict hH hLE hlam hLam A c e he t ht]
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he), p.time ≠ e.time + t := by
    rw [ae_iff]
    simpa only [not_not] using
      active_green_time_slice_null hH hLE hlam hLam A c e he (e.time + t)
  filter_upwards [hn] with p hp
  exact propext (le_iff_lt_or_eq.trans (or_iff_left hp.symm))
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
