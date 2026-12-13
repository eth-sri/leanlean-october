module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripUnionPoint
import Mathlib.Topology.TietzeExtension

/-! # The exact infinite-horizon Green supremum and inherited quadratic bound -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

/-- Every infinite pole determines the same physical pole at any later finite terminal time. -/
def stripPoleFinite (H : Interval) (e : StripPole H ⊤) (T : ℝ) (hT : e.1.time < T) :
    StripPole H (T : WithTop ℝ) := ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩

/-- Every finite terminal Green measure is the physical-time restriction of the infinite one. -/
theorem stripGreen_finite_restrict_infinite
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    (T : ℝ) hT :
    stripGreen hlam hLam A H T (stripPoleFinite H e T hT) =
      (stripGreen hlam hLam A H ⊤ e).restrict {p | p.time < T} :=
  stripGreenOfKernel_horizonRestriction H _ T (stripPoleFinite H e T hT)

/-- The actual infinite Green measure is the supremum over all later finite terminal times. -/
theorem stripGreen_infinite_eq_iSup
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e :
    stripGreen hlam hLam A H ⊤ e =
      ⨆ (T : ℝ) (hT : e.1.time < T),
        stripGreen hlam hLam A H T (stripPoleFinite H e T hT) := by
  apply le_antisymm
  · apply Measure.le_iff.mpr
    intro B hB
    let t (n : ℕ) := e.1.time + n + 1
    let U n : Set Point := {p | p.time < t n}
    have ht n : e.1.time < t n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : Monotone (B ∩ U ·) := by
      intro n m hnm p hp
      refine ⟨hp.1, ?_⟩
      have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      have hp' : p.time < e.1.time + (n : ℝ) + 1 := hp.2
      change p.time < e.1.time + (m : ℝ) + 1
      linarith
    have hun : (⋃ n, B ∩ U n) = B := by
      ext p
      constructor
      · intro hp
        simp_all
      · intro hp
        obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
        apply mem_iUnion.mpr
        refine ⟨n, hp, ?_⟩
        change p.time < _
        linarith
    conv_lhs => rw [← hun, hm.measure_iUnion]
    apply iSup_le
    intro n
    have heq := congrArg (· B)
      (stripGreen_finite_restrict_infinite hlam hLam A H e (t n) (ht n))
    rw [Measure.restrict_apply hB] at heq
    rw [← heq]
    have hle : stripGreen hlam hLam A H (t n)
        (stripPoleFinite H e (t n) (ht n)) ≤
          ⨆ (T : ℝ) (hT : e.1.time < T),
            stripGreen hlam hLam A H T (stripPoleFinite H e T hT) :=
      le_iSup_of_le (t n) (le_iSup_of_le (ht n) le_rfl)
    exact Measure.le_iff.mp hle B hB
  · apply iSup_le
    intro T
    apply iSup_le
    intro hT
    rw [stripGreen_finite_restrict_infinite]
    exact Measure.restrict_le_self

open SectionTwo TheoremA Evolution

/-! # Exact consistency of finite exit measures before their terminal horizons -/

section
variable {lam Lam : ℝ}

variable (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The source integral of an early supported probe is independent of any later horizon. -/
theorem infinite_probe_source_integral H e
    T hT R (hRT : R ≤ T)
    f (hs : tsupport f.1 ⊆ {x | timeCoord 1 x < R}) :
    (∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreen hlam hLam A H T (stripPoleFinite H e T hT)) =
    ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreen hlam hLam A H ⊤ e := by
  rw [stripGreen_finite_restrict_infinite]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
    by
      rw [exitProbePhysical_operator]
      apply reconstruction_operator_zero_off_tsupport
      intro hx
      exact (not_lt_of_ge (hRT.trans (not_lt.mp hp))) (hs hx))

/-- Equality of early probe integrals gives exact equality of the restricted physical exits. -/
theorem stripExit_horizon_consistency H e
    T1 T2 hT1 hT2
    R (hR1 : R ≤ T1) (hR2 : R ≤ T2) :
    (stripExit hlam hLam A H T1 (stripPoleFinite H e T1 hT1)).restrict
      {p | p.time < R} =
    (stripExit hlam hLam A H T2 (stripPoleFinite H e T2 hT2)).restrict
      {p | p.time < R} := by
  let Ω (T : ℝ) (ht : e.1.time < T) :=
    stripExit hlam hLam A H T (stripPoleFinite H e T ht)
  let U := {x | timeCoord 1 x < R}
  have hU : IsOpen U := isOpen_lt (timeCoord 1).continuous continuous_const
  let ν (T : ℝ) (ht : e.1.time < T) :=
    ((Ω T ht).map reconstructionPhysicalHomeomorph.symm).restrict U
  have hν (T : ℝ) (ht : e.1.time < T) : IsFiniteMeasure (ν T ht) := by infer_instance
  let (T : ℝ) (ht : e.1.time < T) : IsFiniteMeasure (ν T ht) := hν T ht
  have hin (T : ℝ) ht (f : exitProbeSubmodule)
      (hs : tsupport f.1 ⊆ U) :
      (∫ x, f.1 x ∂ν T ht) = ∫ p, exitProbePhysical f p ∂Ω T ht := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))),
      integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        f.2.1.continuous.measurable.aestronglyMeasurable]
    rfl
  have htest (f : EvolutionVec 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
      (∫ x, f x ∂ν T1 hT1) = ∫ x, f x ∂ν T2 hT2 := by
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    rw [hin T1 hT1 F hs, hin T2 hT2 F hs]
    have hi (T : ℝ) (ht : e.1.time < T) :
        (∫ p, exitProbePhysical F p
          ∂stripExit hlam hLam A H T (stripPoleFinite H e T ht)) =
        exitProbePhysical F e.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical F) p
          ∂stripGreen hlam hLam A H T (stripPoleFinite H e T ht) :=
      stripExitOfRealization_probe_integral hlam hLam A H _
        (stripEvolution_spec hlam hLam A H) T (stripPoleFinite H e T ht) F
    rw [hi T1 hT1, hi T2 hT2,
      infinite_probe_source_integral hlam hLam A H e T1 hT1 R hR1 F hs,
      infinite_probe_source_integral hlam hLam A H e T2 hT2 R hR2 F hs]
  have heq : ν T1 hT1 = ν T2 hT2 := by
    apply le_antisymm
    · apply measure_le_of_smooth_integral_le hU
        (by simp [ν, Measure.restrict_restrict hU.measurableSet, inter_self])
      intro f hf hc hs _
      exact (htest f hf hc hs).le
    · apply measure_le_of_smooth_integral_le hU
        (by simp [ν, Measure.restrict_restrict hU.measurableSet, inter_self])
      intro f hf hc hs _
      grind
  have hmap (T : ℝ) (ht : e.1.time < T) :
      (ν T ht).map reconstructionPhysicalHomeomorph = (Ω T ht).restrict {p | p.time < R} := by
    dsimp [ν]
    rw [Measure.restrict_map reconstructionPhysicalHomeomorph.symm.continuous.measurable
      hU.measurableSet, Measure.map_map reconstructionPhysicalHomeomorph.continuous.measurable
        reconstructionPhysicalHomeomorph.symm.continuous.measurable]
    have hid : reconstructionPhysicalHomeomorph ∘ reconstructionPhysicalHomeomorph.symm =
        (id : Point → Point) := funext reconstructionPhysicalHomeomorph.apply_symm_apply
    rw [hid, Measure.map_id]
    rfl
  have hh := congrArg (fun μ : Measure (EvolutionVec 1) =>
    μ.map reconstructionPhysicalHomeomorph) heq
  grind

end

/-! # Actual domain monotonicity at finite and infinite horizons -/

/-! # Joint domain and horizon monotonicity for the actual Green family -/

/-- Enlarge the velocity carrier and terminal horizon without changing the physical pole. -/
def stripEnlargePole (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier)
    (T1 T2 : WithTop ℝ) (hT : T1 ≤ T2) (e : StripPole H1 T1) : StripPole H2 T2 :=
  ⟨e.1, e.2.1.trans_le hT, hsub e.2.2⟩

/-- The actual Green measure increases jointly with its domain and terminal horizon. -/
theorem stripGreen_mono
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    hsub T1 T2 hT
    e :
    stripGreen hlam hLam A H1 T1 e ≤
      stripGreen hlam hLam A H2 T2 (stripEnlargePole H1 H2 hsub T1 T2 hT e) := by
  let ei : StripPole H1 ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩
  have hd :
    stripGreen hlam hLam A H1 ⊤ ei ≤
    stripGreen hlam hLam A H2 ⊤ (nestedPoleInclusion H1 H2 hsub ⊤ ei) := by
    rw [stripGreen_infinite_eq_iSup]
    apply iSup_le
    intro T
    apply iSup_le
    intro ht
    exact (show stripGreen hlam hLam A H1 T (stripPoleFinite H1 ei T ht) ≤ stripGreen hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T (stripPoleFinite H1 ei T ht)) from by
        apply Measure.le_iff.mpr
        intro B _
        exact (congrArg (· B) (nestedIntervalGreen_identity hlam hLam A H1 H2 hsub
          ((stripPoleFinite H1 ei T ht).1.time - 1) T (stripPoleFinite H1 ei T ht) (by linarith))).symm ▸ le_add_right le_rfl).trans (congrArg (stripGreen hlam hLam A H2 T)
            rfl ▸ (stripGreen_finite_restrict_infinite hlam hLam A H2
      (nestedPoleInclusion H1 H2 hsub ⊤ ei) T ht).symm ▸ Measure.restrict_le_self)
  cases T1 with
  | top =>
    have he := top_le_iff.mp hT
    subst T2
    exact hd
  | coe t1 =>
    have ht1 := WithTop.coe_lt_coe.mp e.2.1
    apply (congrArg (stripGreen hlam hLam A H1 t1) (Subtype.ext rfl)).symm.trans
      (stripGreen_finite_restrict_infinite hlam hLam A H1 ei t1 ht1) ▸ le_trans (Measure.restrict_mono_measure hd _)
    cases T2 with
    | top => exact Measure.restrict_le_self
    | coe t2 =>
      have ht12 := WithTop.coe_le_coe.mp hT
      exact ((congrArg (stripGreen hlam hLam A H2 t2) (Subtype.ext rfl)).symm.trans
        (stripGreen_finite_restrict_infinite hlam hLam A H2
          (nestedPoleInclusion H1 H2 hsub ⊤ ei) t2 (ht1.trans_le ht12))).symm ▸ Measure.restrict_mono_set _ (fun p hp => hp.trans_le ht12)

open Topology
open scoped CompactlySupported Topology

/-! # Compact tests on the closed infinite-horizon velocity-face carrier -/

open Parabolic

/-! # Actual infinite Green probe values and their positive contraction bounds -/

/-! # Unique positive boundary functional determined by the actual infinite Green measure -/

/-! # Unique infinite-horizon Riesz exit measure with its full compact-test characterization -/

/-! # Exact finite-time restrictions of the unique infinite-horizon exit measure -/

/-! # Exact first moment of the actual finite-horizon exit time -/

/-! # Uniform finite-exit tail control from the exact exit-time moment -/

open Filter
open scoped ENNReal

/-! # No escape of exit mass to infinite physical time -/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
