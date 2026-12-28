module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import HypoellipticAleksandrov.Green.GreenPotentials
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Autonomous.ExitProbeValueLinearBound
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Autonomous.ReconstructionIntervalAbsLe
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped CompactlySupported ENNReal Topology ProbabilityTheory MatrixOrder ContDiff

namespace KineticAleksandrovChallenge

/-- Canonical probability normalization and exact terminal/lateral exit support. -/
theorem strip_exit_probability {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (sMinus T : ℝ) (e : StripPole H T) (he : sMinus ≤ e.1.time):
    stripExit A H T e univ = 1 ∧
      stripExit A H T e (reconstructionExit H sMinus T)ᶜ = 0 ∧
      stripExit A H T e {p | p.time < e.1.time} = 0 :=
  by
    refine ⟨stripExitOfRealization_mass_one A H (stripEvolution A H) (stripEvolution_spec A H) T e, ?_,
      stripExitOfRealization_before_pole A H (stripEvolution A H) (stripEvolution_spec A H) T e⟩
    have hf : ∀ᵐ p ∂stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e,
        ¬ (p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time) := by
      rw [ae_iff]
      -- No velocity-face exit occurs at or before the pole time.
      simpa using (by
          let Ω := stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e
          let d := min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)
          let c := d ^ 2 / (4 * Lam)
          have hd := lt_min (sub_pos.mpr e.2.2.1) (sub_pos.mpr e.2.2.2)
          have hc : 0 < c := div_pos (sq_pos_of_pos hd)
            (mul_pos (by norm_num) (A.hlam.trans_le A.hLam))
          have hb (n : ℕ) : Ω {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} ≤
              ENNReal.ofReal (2 * Real.exp (-(n + 1) * c)) := by
            have h := strip_exit_early_face_of_realization A H (stripEvolution A H) (stripEvolution_spec A H) e.1.time T e
              le_rfl (1 / (n + 1)) (by positivity)
            have hsub : {p : Point | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} ⊆
                {p | p.velocity 0 ∈ frontier H.carrier ∧
                  p.time ≤ e.1.time + 1 / (n + 1)} := fun p hp => ⟨hp.1, hp.2.trans (le_add_of_nonneg_right (by positivity))⟩
            exact (measure_mono hsub).trans (by grind)
          have htop :=
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hc
          have hz : Tendsto (fun n : ℕ => ENNReal.ofReal
              (2 * Real.exp (-(n + 1) * c))) atTop (𝓝 0) := by
            have hexp : Tendsto (fun n : ℕ => Real.exp (-(n + 1) * c)) atTop (𝓝 0) := by
              simpa only [Function.comp_def, neg_mul] using
                Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hexp.const_mul 2)
          exact le_antisymm (ge_of_tendsto hz (Eventually.of_forall hb)) (zero_le))
    have hb : ∀ᵐ p ∂stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e,
        p ∈ stripClosedExit H T := by
      rw [ae_iff]
      exact stripExitOfRealization_compl_closedExit A H (stripEvolution A H) (stripEvolution_spec A H) T e
    have hs : ∀ᵐ p ∂stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e,
        p ∈ reconstructionExit H sMinus T := by
      filter_upwards [hb, hf] with p hp hpf
      rcases hp with hp | hp
      · tauto
      · by_cases ht : p.time = T
        · refine Or.inl ⟨ht, ?_⟩
          rcases hp.2 with hv | hv <;> rw [hv]
          · exact ⟨le_rfl, H.ordered.le⟩
          · exact ⟨H.ordered.le, le_rfl⟩
        · have hv : p.velocity 0 ∈ frontier H.carrier := by
            change p.velocity 0 ∈ frontier (Ioo H.lo H.hi)
            rw [frontier_Ioo H.ordered]
            simpa using hp.2
          exact Or.inr ⟨he.trans_lt (lt_of_not_ge (fun h => hpf ⟨hv, h⟩)), lt_of_le_of_ne hp.1 ht, hp.2⟩
    rwa [ae_iff] at hs

/-- A bounded C112 test has an actual smooth homogeneous reconstruction, with the prescribed
exit values and the literal Green integral at every strictly interior pole. -/
theorem strip_bounded_source_reconstruction {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T)) (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    ∃ u : Point → ℝ,
      (∀ e , sMinus < e.1.time →
        u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p
          ∂stripGreenOfKernel H E.2 T e) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
        (KineticPoint.equivProd 1 '' reconstructionStrip H sMinus T) ∧
      (∀ p ∈ reconstructionStrip H sMinus T, forwardScalarOperator A.a u p = 0) ∧
      ContinuousOn u (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) ∧
      EqOn u phi (reconstructionExit H sMinus T) := by
  obtain ⟨g, f, hg, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hU := (isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint
  have hus :=
    hf.congr (fun x hx => heq hx)
  have huop : ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = 0 := by
    intro x hx
    rw [reconstruction_transportedOperator_congr _ _ (Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => heq hy))]
    grind
  -- The actual candidate equals its prescribed terminal/lateral exit value.
  refine ⟨u, ?_, ?_, ?_,
    reconstruction_candidate_continuousOn_exit A H E hE sMinus T phi hphi hc g hg,
    (by
        intro p hp
        have hz : stripSourcePotential H E.2 T g p = 0 := by
          rcases hp with ht | hv
          · exact duhamelPotential_eq_zero_of_terminal_le E.2 T (nativeStripSource g)
              (sectionTwoPoint p) (by change T ≤ p.time; exact ht.1.ge)
          · apply duhamelPotential_eq_zero_of_not_mem E.2 T (nativeStripSource g)
              (sectionTwoPoint p)
            change p.velocity ∉ movingDomain (intervalDomain H) (fun _ => 0) p.time
            rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero]
            rw [intervalDomain, mem_oneDimensionalAxisBox_iff]
            change p.velocity 0 ∉ Set.Ioo H.lo H.hi
            rcases hv.2.2 with hl | hh
            · rw [hl]
              exact fun h => (lt_irrefl H.lo) h.1
            · rw [hh]
              exact fun h => (lt_irrefl H.hi) h.2
        change phi p - stripSourcePotential H E.2 T g p = phi p
        rw [hz, sub_zero])⟩
  · intro e he
    have hgAE : g =ᵐ[stripGreenOfKernel H E.2 T e] fun p => -forwardScalarOperator A.a phi p := by
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
        reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
      exact hg p ⟨he.trans ht, hp⟩
    change phi e.1 - stripSourcePotential H E.2 T g e.1 = _
    rw [stripSourcePotential_eq_green H E.2 T g e]
    exact congrArg (fun z => phi e.1 - z) (integral_congr_ae hgAE)
  · let c : (ℝ × Vec 1 × Vec 1) → EvolutionVec 1 :=
      fun q => (evolutionProdCLE 1).symm (q.1, q.2.2, q.2.1)
    have hcs : ContDiff ℝ (⊤ : ℕ∞) c :=
      (evolutionProdCLE 1).symm.contDiff.comp
        (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
    have hec : (fun q => reconstructionPhysicalPoint (c q)) =
        (KineticPoint.equivProd 1).symm := by
      funext q
      simp [c, reconstructionPhysicalPoint, KineticPoint.equivProd]
    have hmaps : MapsTo c (KineticPoint.equivProd 1 '' reconstructionStrip H sMinus T) U := by
      rintro q ⟨p, hp, rfl⟩
      assumption
    have hh := hus.comp hcs.contDiffOn hmaps
    have heqf : (u ∘ reconstructionPhysicalPoint) ∘ c = u ∘ (KineticPoint.equivProd 1).symm := by
      grind
    rwa [heqf] at hh
  · intro p hp
    let x := (evolutionHomeomorph 1).symm (sectionTwoPoint p)
    have hx : x ∈ U := by
      assumption
    have hsm : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hus.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hsm
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x =
        transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
          (u ∘ sectionTwoPoint) (evolutionHomeomorph 1 x) at hh
    rw [huop x hx] at hh
    rw [Homeomorph.apply_symm_apply, reconstruction_scalar_operator_swap] at hh
    exact hh.symm

/-- The full physical closed slab at finite times. -/
def reconstructionClosedSlab (H : Interval) (a T : ℝ) : Set Point :=
  {p | a ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi}

/-- Scalar physical coordinates retain the source's time-position-velocity order. -/
def reconstructionScalarHomeomorph : (ℝ × ℝ × ℝ) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr
    (scalarToVecOneContinuousLinearEquiv.toHomeomorph.prodCongr
      scalarToVecOneContinuousLinearEquiv.toHomeomorph)).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The closure of a nonempty physical open strip is its literal closed slab. -/
theorem closure_reconstructionStrip (H : Interval) (a T : ℝ) (ha : a < T) :
    closure (reconstructionStrip H a T) = reconstructionClosedSlab H a T := by
  let S : Set (ℝ × ℝ × ℝ) := Ioo a T ×ˢ (univ ×ˢ Ioo H.lo H.hi)
  have heq : reconstructionStrip H a T = reconstructionScalarHomeomorph '' S := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
      refine KineticPoint.ext rfl ?_ ?_
      · funext i
        fin_cases i
        rfl
      · funext i
        fin_cases i
        rfl
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  rw [heq, ← Homeomorph.image_closure]
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo ha.ne, closure_univ,
    closure_Ioo H.ordered.ne]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  · intro hp
    refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
    refine KineticPoint.ext rfl ?_ ?_
    · funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i
      rfl

/-- Every closed future slab lies in the regular strip together with its prescribed exit. -/
theorem reconstructionClosedSlab_subset_strip_union_exit (H : Interval)
    {lower a T : ℝ} (ha : lower < a) :
    reconstructionClosedSlab H a T ⊆ reconstructionStrip H lower T ∪ reconstructionExit H
      lower T := by
  intro p hp
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hp.2.2⟩)
  · have hpt := lt_of_le_of_ne hp.2.1 ht
    by_cases hv : p.velocity 0 ∈ H.carrier
    · exact Or.inl ⟨ha.trans_le hp.1, hpt, hv⟩
    · have hf : p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi := by
        rcases not_and_or.mp hv with hv | hv
        · exact Or.inl (le_antisymm (not_lt.mp hv) hp.2.2.1)
        · exact Or.inr (le_antisymm hp.2.2.2 (not_lt.mp hv))
      exact Or.inr (Or.inr ⟨ha.trans_le hp.1, hpt, hf⟩)

/-- The original interior bound extends to every closed future slab by the prescribed continuity. -/
theorem reconstruction_closed_slab_test_bound
    (H : Interval) {lower a T : ℝ} (ha : lower < a) (hT : a < T)
    (phi : Point → ℝ)
    (hc : ContinuousOn phi (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (M : ℝ) (hM : ∀ p ∈ reconstructionStrip H lower T, |phi p| ≤ M) :
    ∀ p ∈ reconstructionClosedSlab H a T, |phi p| ≤ M := by
  have hcl := closure_reconstructionStrip H a T hT
  intro p hp
  rw [← hcl] at hp
  apply le_on_closure
    (s := reconstructionStrip H a T)
    (fun p hp => hM p ⟨ha.trans hp.1, hp.2⟩)
  · rw [hcl]
    exact (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H ha)).abs
  · exact continuousOn_const
  · exact hp

/-- An actual reconstruction satisfying its proved formula and trace continuity remains
uniformly bounded up to every closed future slab. -/
theorem reconstruction_uniform_bound
    (H : Interval) (E : StripEvolution H) {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time)
    (phi u : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H lower T))
    (hb : ∃ M , ∀ p ∈ reconstructionStrip H lower T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (hformula : ∀ e , lower < e.1.time →
      u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) :
    ∃ B , 0 ≤ B ∧ ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ B := by
  obtain ⟨g, hg, _⟩ := exists_bounded_reconstruction_source A H lower T phi hphi hb
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  obtain ⟨M, hM⟩ := hb
  have heD : e.1 ∈ reconstructionStrip H lower T :=
    ⟨he, WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hM0 := (abs_nonneg _).trans (hM e.1 heD).1
  have hLT := he.trans (WithTop.coe_lt_coe.mp e.2.1)
  let B := M + C * (T - lower)
  have hB := add_nonneg hM0 (mul_nonneg hC (sub_nonneg.mpr hLT.le))
  refine ⟨B, hB, reconstruction_closed_slab_test_bound H he
    (WithTop.coe_lt_coe.mp e.2.1) u hc B ?_⟩
  intro p hp
  let ep : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2⟩
  have hAE : g =ᵐ[stripGreenOfKernel H E.2 T ep] fun q => -forwardScalarOperator A.a phi q := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T ep,
      reconstruction_green_ae_time_gt H E.2 T ep] with q hq ht
    exact hg q ⟨hp.1.trans ht, hq⟩
  have hpot := reconstruction_potential_abs_le_time H E.2 T g C hC hgb p
  have htime :=
    max_le (sub_le_sub_left hp.1.le T) (sub_nonneg.mpr hLT.le)
  have hh := mul_le_mul_of_nonneg_left htime hC
  have heq : u p = phi p - stripSourcePotential H E.2 T g p := by
    rw [hformula ep hp.1, stripSourcePotential_eq_green H E.2 T g ep, stripPotentialOfKernel]
    rw [integral_congr_ae hAE]
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (hM p hp).1 (hpot.trans hh)))

/-- Actual physical joint smoothness gives native slice regularity at every interior point. -/
theorem reconstruction_physical_slice_regular
    (H : Interval) (lower T : ℝ) (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (p : Point) (hp : sectionTwoPoint p ∈ reconstructionStrip H lower T) :
    IsSliceRegularAt (u ∘ sectionTwoPoint) p := by
  let D := sectionTwoPoint ⁻¹' reconstructionStrip H lower T
  have hD : IsOpen D := (isOpen_reconstructionStrip H lower T).preimage
    (continuous_sectionTwoPoint 1)
  -- Smoothness in raw physical coordinates transfers to the fixed packed kinetic coordinates.
  exact reconstruction_slice_regular_of_contDiffOn hD
    (by
        let c : EvolutionVec 1 → ℝ × Vec 1 × Vec 1 := fun x =>
          ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)
        have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
          (evolutionProdCLE 1).contDiff.fst.prodMk
            ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst)
        have hmaps : MapsTo c (reconstructionPhysicalHomeomorph ⁻¹' reconstructionStrip H lower T)
            (KineticPoint.equivProd 1 '' reconstructionStrip H lower T) := by
          intro x hx
          exact ⟨reconstructionPhysicalHomeomorph x, hx, rfl⟩
        have hh := hu.comp hc.contDiffOn hmaps
        exact hh) p hp

/-- Growth comparison controls a homogeneous solution gap by its actual exit discrepancy. -/
theorem reconstruction_homogeneous_gap_le_barrier {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time) (u v : Point → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T)) (hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T)) (huop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0) (hvop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a v p = 0) (huc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) (hvc : ContinuousOn v (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) (Mu Mv : ℝ) (hub : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ Mu) (hvb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |v p| ≤ Mv) (eps : ℝ) (q : Point → ℝ) (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p) (hqn : ∀ p, 0 ≤ q p) (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ 0) (hbd : ∀ p ∈ stripClosedExit H T, e.1.time ≤ p.time →
      u p - v p ≤ eps + q (sectionTwoPoint p)):
    u e.1 - v e.1 ≤ eps + q (sectionTwoPoint e.1) := by
  let a := e.1.time
  have hact : ∀ p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionStrip H lower T := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa [mem_movingDomain_iff, intervalDomain, vecOneCoordinate, Interval.carrier,
      sectionTwoPoint] using hp.2.2
  have hslab : ∀ p ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionClosedSlab H a T := by
    intro p hp
    change a ≤ p.time ∧ p.time ≤ T ∧ p.position 0 ∈ Icc H.lo H.hi
    exact ⟨hp.1, hp.2.1, intervalDomain_closure_bounds H (by
      simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)⟩
  have hur (p : Point) (hp : p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T) :=
    reconstruction_physical_slice_regular H lower T u hu p (hact p hp)
  have hvr (p : Point) (hp : p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T) :=
    reconstruction_physical_slice_regular H lower T v hv p (hact p hp)
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    A.hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one
    (u := fun p => (u (sectionTwoPoint p) - v (sectionTwoPoint p) - eps) - q p)
    ⟨Mu + Mv + |eps|, fun p hp => by
      grind⟩
    ((((huc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he)).sub (hvc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he))).sub continuousOn_const).sub hqc.continuousOn)
    (fun p hp => ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)).sub (hqr p))
    (fun p hp => by
      change 0 ≤ viscousTransportedOperator (evolutionCoefficient A.a) (identityDrift 1) 0
        (fun y => ((u ∘ sectionTwoPoint) y - (v ∘ sectionTwoPoint) y -
          (fun _ => eps) y) - q y) p
      rw [viscousTransportedOperator_sub
        ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)) (hqr p),
        viscousTransportedOperator_sub ((hur p hp).sub (hvr p hp)) (IsSliceRegularAt.const eps p),
        viscousTransportedOperator_sub (hur p hp) (hvr p hp),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        reconstruction_scalar_operator_swap, reconstruction_scalar_operator_swap,
        huop _ (hact p hp), hvop _ (hact p hp), viscousTransportedOperator_const,
        viscousTransportedOperator_zero]
      have hh := hqo p ⟨hp.2.1, hp.2.2⟩
      linarith)
    (fun p hp hpt => by
      have hvel := intervalDomain_closure_bounds H (by
        simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
      have hh := hbd (sectionTwoPoint p) (Or.inl ⟨hpt, hvel⟩) hp.1
      rw [sectionTwoPoint_involutive] at hh
      linarith)
    (fun p hp hpf => by
      have hvel := reconstruction_interval_frontier_eq H (by
        simpa [movingDomain] using hpf)
      have hh := hbd (sectionTwoPoint p) (Or.inr ⟨hp.2.1, hvel⟩) hp.1
      rw [sectionTwoPoint_involutive] at hh
      linarith)
  have hp : sectionTwoPoint e.1 ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T :=
    ⟨le_rfl, (WithTop.coe_lt_coe.mp e.2.1).le, subset_closure (stripPoleState H T e).2.1⟩
  have hh := hmax _ hp
  rw [sectionTwoPoint_involutive] at hh
  linarith

/-- A scaled proper supersolution dominates its constant amplitude outside a position box. -/
theorem reconstructionSpatialBarrier_tail (H : Interval) (T R C : ℝ) (hC : 0 ≤ C)
    (p : Point) (ht : p.time ≤ T) (hx : R ≤ |p.velocity 0|) :
    C ≤ C * Real.exp (-R) * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p := by
  have hV : 0 ≤ max |H.lo| |H.hi| + 1 := by positivity
  have ht' :=
    Real.one_le_exp_iff.mpr (mul_nonneg hV (sub_nonneg.mpr ht))
  have hq : Real.exp R ≤ reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p := by
    unfold reconstructionSpatialBarrier
    exact (by -- The proper spatial weight dominates the exponential of absolute position.
              simpa using
      mul_le_mul ht' ((Real.exp_le_exp.mpr hx).trans
    (by
        by_cases hx : 0 ≤ (p.velocity 0)
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos (not_le.mp hx).le]
          exact le_add_of_nonneg_left (Real.exp_pos _).le)) (Real.exp_pos R).le (le_trans zero_le_one ht'))
  have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg hC (Real.exp_pos (-R)).le)
  have he : Real.exp (-R) * Real.exp R = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Every nonnegative scalar multiple remains an actual classical supersolution. -/
theorem reconstructionSpatialBarrier_scaled_operator {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (T C : ℝ) (hC : 0 ≤ C)
    (p : Point) (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (fun q => C * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T q) p ≤ 0 := by
  rw [← viscousTransportedOperator_zero,
    viscousTransportedOperator_const_mul C (reconstructionSpatialBarrier_regular _ _ p),
    viscousTransportedOperator_zero]
  have hh := reconstructionSpatialBarrier_operator_le A.a H T p hp
  have hw : 0 ≤ reconstructionSpatialWeight (p.velocity 0) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith

/-- A bounded homogeneous solution is approximated at its pole by actual compact exit
integrals, with a proved exponentially vanishing spatial-tail error. -/
theorem reconstruction_homogeneous_probe_error {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time) (u : Point → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T)) (hop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0) (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ M) (R eps : ℝ) (heps : 0 < eps):
    ∃ F : exitProbeSubmodule,
      (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
      (∀ p ∈ reconstructionClosedSlab H e.1.time T, |p.position 0| ≤ R →
        |exitProbePhysical F p - u p| ≤ eps) ∧
      |u e.1 - ∫ p, exitProbePhysical F p ∂stripExitOfRealization A H E hE T e| ≤
        eps + (2 * M + eps) * Real.exp (-R) *
          reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1) := by
  -- A bounded continuous future slab trace admits uniformly bounded smooth compact probes,
  -- with arbitrary accuracy on every specified finite position box.
  obtain ⟨F, hFb, hclose⟩ : ∃ F ,
        (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
        ∀ p ∈ reconstructionClosedSlab H e.1.time T, |p.position 0| ≤ R →
          |exitProbePhysical F p - u p| ≤ eps := by
    let D := reconstructionClosedSlab H e.1.time T
    have hD : IsClosed D := by
      change IsClosed (reconstructionClosedSlab H e.1.time T)
      rw [← closure_reconstructionStrip H e.1.time T (WithTop.coe_lt_coe.mp e.2.1)]
      exact isClosed_closure
    let f : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => u p.1) (continuousOn_iff_continuous_domRestrict.mp (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H he))) M
      (fun p => by simp_all)
    obtain ⟨G, hGb, hG⟩ :=
      BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding f
        (fun p => abs_le.mp (hb p.1 p.2)) (by linarith) (reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
      hD.isClosedEmbedding_subtypeVal)
    let pack (q : ℝ × ℝ × ℝ) : EvolutionVec 1 :=
      packPoint q.1 (fun _ => q.2.2) (fun _ => q.2.1)
    let K := pack '' (Icc e.1.time T ×ˢ (Icc (-R) R ×ˢ Icc H.lo H.hi))
    have hp : Continuous pack := by
      exact (evolutionProdCLE 1).symm.continuous.comp
        (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.snd).prodMk
          (continuous_pi fun _ => continuous_snd.fst)))
    have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hp
    obtain ⟨chi, hchi, hcc, _, hcb, hone⟩ :=
      exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
    let g : C_c(EvolutionVec 1, ℝ) :=
      ⟨⟨fun x => chi x * G x, hchi.continuous.mul G.continuous⟩, hcc.mul_right⟩
    obtain ⟨s, hs, hclose⟩ := exists_smooth_compact_probe_close g eps heps
    let F : exitProbeSubmodule := ⟨s, hs, s.hasCompactSupport⟩
    have hg (x : EvolutionVec 1) : |g x| ≤ M := by
      change |chi x * G x| ≤ M
      rw [abs_mul, abs_of_nonneg (hcb x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hcb x).2).trans (abs_le.mpr (hGb x))
    refine ⟨F, ?_, ?_⟩
    · intro p
      have hh := (abs_add_le (s (reconstructionPhysicalHomeomorph.symm p) -
        g (reconstructionPhysicalHomeomorph.symm p)) (g (reconstructionPhysicalHomeomorph.symm
          p))).trans
          (add_le_add (hclose _) (hg _))
      rw [sub_add_cancel] at hh
      exact hh.trans_eq (add_comm eps M)
    · intro p hpd hpr
      have hpk : reconstructionPhysicalHomeomorph.symm p ∈ K := by
        refine ⟨(p.time, p.position 0, p.velocity 0),
          ⟨⟨hpd.1, hpd.2.1⟩, abs_le.mp hpr, hpd.2.2⟩, ?_⟩
        ext i
        fin_cases i <;> rfl
      have hGp : G (reconstructionPhysicalHomeomorph.symm p) = u p :=
        congrFun hG ⟨p, hpd⟩
      have hgp : g (reconstructionPhysicalHomeomorph.symm p) = u p := by
        change chi _ * G _ = _
        simp_all
      rw [← hgp]
      exact hclose _
  have hFr := exitProbePhysical_isKineticC112On F (reconstructionStrip H lower T)
    (isOpen_reconstructionStrip H lower T)
  obtain ⟨C, hC⟩ := exitProbePhysical_bounded_source A F
  have hFs : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H lower T,
      |exitProbePhysical F p| ≤ M ∧ |forwardScalarOperator A.a (exitProbePhysical F) p| ≤ M :=
    ⟨C, fun p _ => hC p⟩
  obtain ⟨v, hvform, hvs, hvop, hvc, hvexit⟩ := strip_bounded_source_reconstruction A H E hE lower T (exitProbePhysical F) hFr (exitProbePhysical_continuous_compact F).1.continuousOn hFs
  obtain ⟨Mv, _, hvb⟩ := reconstruction_uniform_bound H E A lower T e he
    (exitProbePhysical F) v hFr hFs hvform hvc
  let k := (2 * M + eps) * Real.exp (-R)
  let q := fun p => k * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p
  have hk : 0 ≤ k := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hqn (p : Point) : 0 ≤ q p := mul_nonneg hk
    (mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hqc : Continuous q := continuous_const.mul (reconstructionSpatialBarrier_continuous _ _)
  have hqr (p : Point) : IsSliceRegularAt q p :=
    (reconstructionSpatialBarrier_regular _ _ p).const_mul k
  have hqo (p : Point) (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :=
    reconstructionSpatialBarrier_scaled_operator A H T k hk p hp
  have hbd (p : Point) (hp : p ∈ stripClosedExit H T) (ht : e.1.time ≤ p.time) :
      |u p - v p| ≤ eps + q (sectionTwoPoint p) := by
    have hslab : p ∈ reconstructionClosedSlab H e.1.time T := by
      rcases hp with hp | hp
      · exact ⟨ht, hp.1.le, hp.2⟩
      · refine ⟨ht, hp.1, ?_⟩
        rcases hp.2 with hv | hv <;> rw [hv]
        · exact ⟨le_rfl, H.ordered.le⟩
        · exact ⟨H.ordered.le, le_rfl⟩
    have hexit : p ∈ reconstructionExit H lower T := by
      rcases hp with hp | hp
      · tauto
      · by_cases hpt : p.time = T
        · exact Or.inl ⟨hpt, hslab.2.2⟩
        · exact Or.inr ⟨he.trans_le ht, lt_of_le_of_ne hp.1 hpt, hp.2⟩
    rw [hvexit hexit]
    by_cases hx : |p.position 0| ≤ R
    · have hh := hclose p hslab hx
      rw [abs_sub_comm] at hh
      exact hh.trans (le_add_of_nonneg_right (hqn _))
    · have hh := (abs_sub _ _).trans (add_le_add (hb p hslab) (hFb p))
      have htail := reconstructionSpatialBarrier_tail H T R (2 * M + eps)
        (by linarith) (sectionTwoPoint p) hslab.2.1 (not_le.mp hx).le
      linarith
  have hupper := reconstruction_homogeneous_gap_le_barrier A H lower T e he
    u v hu hvs hop hvop hc hvc M Mv hb hvb eps q hqc hqr hqn hqo
    (fun p hp ht => (le_abs_self _).trans (hbd p hp ht))
  have hlower := reconstruction_homogeneous_gap_le_barrier A H lower T e he
    v u hvs hu hvop hop hvc hc Mv M hvb hb eps q hqc hqr hqn hqo
    (fun p hp ht => by
      have hh := hbd p hp ht
      rw [abs_sub_comm] at hh
      exact (le_abs_self _).trans hh)
  have hval : v e.1 = ∫ p, exitProbePhysical F p
      ∂stripExitOfRealization A H E hE T e := by
    have hh := hvform e he
    rw [integral_neg] at hh
    have hi := stripExitOfRealization_probe_integral A H E hE T e F
    unfold exitProbeValue at hi
    linarith
  grind

/-- The uniquely characterized actual exit measure represents every bounded homogeneous
solution with the prescribed continuous future traces. -/
theorem reconstruction_homogeneous_exit_representation {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (lower T : ℝ) (e : StripPole H T) (he : lower < e.1.time) (u : Point → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T)) (hop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0) (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) (hb : ∃ M , 0 ≤ M ∧ ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ M):
    u e.1 = ∫ p, u p ∂stripExitOfRealization A H E hE T e := by
  obtain ⟨M, hM, hb⟩ := hb
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by positivity
  have hr1 (n : ℕ) : r n ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp only [one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose F hFb hclose herr using fun n : ℕ => reconstruction_homogeneous_probe_error A H E hE lower T e he u hu hop hc M hM hb (n + 1) (r n) (hr n)
  let Ω := stripExitOfRealization A H E hE T e
  have hΩ := stripExitOfRealization_ae_closed_future A H E hE T e
  have hlim : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop (𝓝 (∫ p, u p ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + 1)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs]
        exact (hFb n p).trans (add_le_add (le_refl M) (hr1 n)))
    · filter_upwards [hΩ] with p hp
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      have hnr := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds heps)
      have hnx := tendsto_natCast_atTop_atTop.eventually_ge_atTop (|p.position 0|)
      filter_upwards [hnr, hnx] with n hn hx
      rw [Real.dist_eq]
      exact (hclose n p hp (hx.trans (by linarith))).trans_lt hn
  let Q := reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1)
  let b (n : ℕ) := r n + (2 * M + r n) * Real.exp (-(n + 1)) * Q
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop))
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, zero_mul, add_zero] using
      hr0.add (((tendsto_const_nhds.add hr0).mul hexp).mul_const Q)
  have hpole : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop (𝓝 (u e.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [hb0.eventually (gt_mem_nhds heps)] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (herr n).trans_lt hn
  exact tendsto_nhds_unique hpole hlim

/-- The canonical autonomous families satisfy the full C112 identity at an interior pole. -/
theorem strip_identity_C112 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (sMinus T : ℝ) (e : StripPole H T) (he : sMinus < e.1.time) (phi : Point → ℝ) (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T)) (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T)) (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    phi e.1 = (∫ p, phi p ∂stripExit A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen A H T e := by
  show phi e.1 = (∫ p, phi p ∂stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H (stripEvolution A H).2 T e
  obtain ⟨u, hform, hu, hop, huc, hexit⟩ := strip_bounded_source_reconstruction A H (stripEvolution A H) (stripEvolution_spec A H) sMinus T phi hphi hc hb
  have hrep := reconstruction_homogeneous_exit_representation A H (stripEvolution A H) (stripEvolution_spec A H)
    sMinus T e he u hu hop huc (reconstruction_uniform_bound H (stripEvolution A H) A sMinus T e he phi u hphi hb hform huc)
  have hclosed : ∀ᵐ p ∂stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e,
      p ∈ stripClosedExit H T := by
    rw [ae_iff]
    exact stripExitOfRealization_compl_closedExit A H (stripEvolution A H) (stripEvolution_spec A H) T e
  have hAE : u =ᵐ[stripExitOfRealization A H (stripEvolution A H) (stripEvolution_spec A H) T e] phi := by
    filter_upwards [hclosed,
      stripExitOfRealization_ae_closed_future A H (stripEvolution A H) (stripEvolution_spec A H) T e] with p hp ht
    apply hexit
    rcases hp with hp | hp
    · tauto
    · by_cases hpt : p.time = T
      · tauto
      · exact Or.inr ⟨he.trans_le ht.1, lt_of_le_of_ne hp.1 hpt, hp.2⟩
  rw [integral_congr_ae hAE] at hrep
  have hh := hform e he
  rw [integral_neg] at hh
  linarith

/-- The native source has genuine global C-infinity regularity in product coordinates. -/
theorem nested_native_probe_raw_smooth (f : exitProbeSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (exitProbePhysical f ∘ sectionTwoPoint)) := by
  have hs := f.2.1.comp (evolutionProdCLE 1).symm.contDiff
  have heq : rawLift (exitProbePhysical f ∘ sectionTwoPoint) =
      f.1 ∘ (evolutionProdCLE 1).symm := by
    rfl
  grind

/-- Native past membership is exactly physical time and physical velocity membership. -/
theorem nested_mem_native_past (H : Interval) (T : ℝ) (p : Point) :
    sectionTwoPoint p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T ↔
      p.time < T ∧ p.velocity 0 ∈ H.carrier := by
  simp [evolutionPastOpenCylinder, mem_ofPred_eq, mem_movingDomain_iff,
    sub_zero, intervalDomain,
    mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier, sectionTwoPoint]

/-- Compact interior physical sources satisfy the hypotheses of the actual native Duhamel
  theorem. -/
theorem nested_native_probe_source_support (H : Interval) (T : ℝ) (f : exitProbeSubmodule)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    tsupport (exitProbePhysical f ∘ sectionTwoPoint) ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
  intro p hp
  have hh := hs ((tsupport_comp_subset_preimage _ (continuous_sectionTwoPoint 1)) hp)
  have heq := nested_mem_native_past H T (sectionTwoPoint p)
  aesop

/-- The coordinate exchange is a smooth linear map on the existing Euclidean packing. -/
def nestedSwapPacked : EvolutionVec 1 → EvolutionVec 1 := fun x =>
  (evolutionProdCLE 1).symm
    ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)

/-- The packed exchange is globally C-infinity. -/
theorem nestedSwapPacked_contDiff : ContDiff ℝ (⊤ : ℕ∞) nestedSwapPacked :=
  (evolutionProdCLE 1).symm.contDiff.comp
    ((evolutionProdCLE 1).contDiff.fst.prodMk
      ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst))

/-- The packed linear exchange is exactly the established physical coordinate exchange. -/
theorem nestedSwapPacked_physical (x : EvolutionVec 1) :
    evolutionHomeomorph 1 (nestedSwapPacked x) = sectionTwoPoint (evolutionHomeomorph 1 x) := by
  simp [nestedSwapPacked, evolutionHomeomorph]
  rfl

/-- Native smoothness transfers to physical smoothness on the exchanged open set. -/
theorem nested_physical_contDiffOn {u : Point → ℝ} {D : Set Point}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' (sectionTwoPoint ⁻¹' D)) := by
  have hm : MapsTo nestedSwapPacked
      (evolutionHomeomorph 1 ⁻¹' (sectionTwoPoint ⁻¹' D))
      (evolutionHomeomorph 1 ⁻¹' D) := by
    intro x hx
    change evolutionHomeomorph 1 (nestedSwapPacked x) ∈ D
    rw [nestedSwapPacked_physical]
    exact hx
  have hs := hu.comp nestedSwapPacked_contDiff.contDiffOn hm
  have heq : (u ∘ evolutionHomeomorph 1) ∘ nestedSwapPacked =
      (u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 := by
    funext x
    change u (evolutionHomeomorph 1 (nestedSwapPacked x)) = _
    rw [nestedSwapPacked_physical]
    rfl
  grind

/-- The compact-source potential has boundedness, physical C112 regularity and its true source
operator; none of those analytic conclusions is an input premise. -/
theorem nestedSourcePotential_regular_source {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}):
    (∃ C , ∀ p, |nestedSourcePotential H E T f p| ≤ C) ∧
      IsKineticC112On (nestedSourcePotential H E T f)
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} ∧
      (∀ p, p.time < T → p.velocity 0 ∈ H.carrier →
        forwardScalarOperator A.a (nestedSourcePotential H E T f) p = -exitProbePhysical f p) := by
  obtain ⟨⟨C, hC, hb⟩, hsm, hop, -⟩ :=
    kinetic_duhamel (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      A.hlam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _) (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1)) (nested_native_probe_source_support H T f hs)
  refine ⟨⟨C, fun p => hb _⟩, ?_, ?_⟩
  · -- The same physical smoothness supplies the literal anisotropic C112 interface.
    have hh := isKineticC112On_of_contDiffOn ((isOpen_duhamelCylinder
        (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
        (continuous_const) T).preimage (continuous_sectionTwoPoint 1))
      (nested_physical_contDiffOn hsm)
    have hset : sectionTwoPoint ⁻¹'
        evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T =
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} := by
      ext p
      exact nested_mem_native_past H T p
    rwa [hset] at hh
  · intro p ht hv
    have hswap := reconstruction_scalar_operator_swap A.a (nestedSourcePotential H E T f)
      (sectionTwoPoint p)
    rw [sectionTwoPoint_involutive] at hswap
    have heq : nestedSourcePotential H E T f ∘ sectionTwoPoint =
        duhamelPotential E.2 T (exitProbePhysical f ∘ sectionTwoPoint) := by
      rfl
    rw [heq] at hswap
    rw [← hswap, hop (sectionTwoPoint p) ((nested_mem_native_past H T p).mpr ⟨ht, hv⟩)]
    rfl

/-- Membership of a point in the frontier of the moving domain. -/
theorem mem_frontier_movingDomain_iff {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {σ : ℝ}
    {y : Vec n} : y ∈ frontier (movingDomain Ω γ σ) ↔ y - γ σ ∈ frontier Ω := by
  have h : movingDomain Ω γ σ = (Homeomorph.subRight (γ σ)) ⁻¹' Ω := by
    rw [movingDomain, ← preimage_subRight_eq_translateSet]
    rfl
  rw [h, ← Homeomorph.preimage_frontier]
  rfl

/-- The native one-dimensional interval closure is exactly the physical scalar closed interval. -/
theorem nested_intervalDomain_closure_iff (H : Interval) (v : Vec 1) :
    v ∈ closure (intervalDomain H) ↔ H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  let e := (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
  have hset : intervalDomain H = e ⁻¹' Ioo H.lo H.hi := by
    ext w
    rw [intervalDomain, mem_oneDimensionalAxisBox_iff]
    rfl
  rw [hset, ← e.preimage_closure, closure_Ioo H.ordered.ne]
  rfl

/-- Either scalar endpoint is a genuine native velocity frontier point. -/
theorem nested_intervalDomain_frontier_of_endpoint (H : Interval) (v : Vec 1)
    (hv : v 0 = H.lo ∨ v 0 = H.hi) : v ∈ frontier (intervalDomain H) := by
  rw [frontier,
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq]
  refine ⟨(nested_intervalDomain_closure_iff H v).mpr ?_, ?_⟩
  · rcases hv with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩
  · intro hm
    have hb := mem_oneDimensionalAxisBox_iff.mp hm
    change H.lo < v 0 ∧ v 0 < H.hi at hb
    grind

end KineticAleksandrovChallenge
