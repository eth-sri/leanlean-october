module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionTerminalFamily

/-! # Bounded homogeneous potentials stopped at an observation time -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov Filter Parabolic
open SectionTwo TheoremA Evolution
open scoped Classical

/-- Keep a homogeneous potential up to the observation time and set it to zero afterwards. -/
def enlargedStoppedPotential (b : ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  if p.time ≤ b then u p else 0

/-- A bounded past potential has integrable stopped action against every finite measure. -/
theorem enlargedStoppedPotential_integrable b u
    (hc : ContinuousOn u {p | p.time ≤ b}) M (hM : 0 ≤ M)
    (hb : ∀ p, p.time ≤ b → |u p| ≤ M) (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (enlargedStoppedPotential b u) mu := by
  apply Integrable.mono' (integrable_const M)
    (show Measurable (enlargedStoppedPotential b u) from hc.measurable_piecewise continuousOn_const
        (isClosed_le continuous_time continuous_const).measurableSet).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs]
  unfold enlargedStoppedPotential
  split
  · exact hb p ‹p.time ≤ b›
  · simpa using hM

/-- The stopped exit action is bounded by the original homogeneous potential value.
Its C112 premises are discharged by the supplied full-space classical potential. -/
theorem enlarged_stripExit_stopped_potential_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    (b T : ℝ) (hb : e.1.time < b) (hBT : b ≤ T) (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) M (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p) :
    (∫ p, enlargedStoppedPotential b u p
      ∂stripExit hlam hLam A H T (stripPoleFinite H e T (hb.trans_le hBT))) ≤
      u e.1 := by
  let S : Set Point := {p | p.time ≤ b}
  let E := stripExit hlam hLam A H b (stripPoleFinite H e b hb)
  have hs :=
    (stripExitOfRealization_ae_closed_future hlam hLam A H
      (stripEvolution hlam hLam A H)
      (stripEvolution_spec hlam hLam A H) b (stripPoleFinite H e b hb)).mono
        fun _ hp => hp.2.1
  have hdom : (stripExit hlam hLam A H T
      (stripPoleFinite H e T (hb.trans_le hBT))).restrict S ≤ E := by
    rcases eq_or_lt_of_le hBT with rfl | hlt
    · exact Measure.restrict_le_self
    · let t := fun n => b + 1 / ((n : ℝ) + 1)
      have hbt (n : ℕ) : b < t n := lt_add_of_pos_right b (by positivity)
      have ht (n : ℕ) := hb.trans (hbt n)
      have hlim := by
        simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b
      let S : Set Point := {p | p.time ≤ b}
      have hS : MeasurableSet S := (isClosed_le continuous_time continuous_const).measurableSet
      apply enlarged_physical_measure_le
      intro f hn
      apply ge_of_tendsto (enlarged_exit_probe_right_limit hlam hLam A H e b hb f)
      filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hnT
      let R := (b + t n) / 2
      have hR : b < R := by dsimp [R]; linarith [hbt n]
      have hRt : R ≤ t n := by dsimp [R]; linarith [hbt n]
      have he' := congrArg (·.restrict S)
        (stripExit_horizon_consistency hlam hLam A H e T (t n)
          (hb.trans hlt) (ht n) R (hRt.trans hnT.le) hRt)
      have hs : S ⊆ {p : Point | p.time < R} := fun p hp => hp.trans_lt hR
      simp only [Measure.restrict_restrict hS, inter_eq_left.mpr hs] at he'
      rw [he']
      exact integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hn)
        (nestedProbe_integrable A f _)
  have hm := integral_mono_measure hdom (hs.mono hn)
    ((enlargedStoppedPotential_integrable b u hc M hM hbound E).congr (hs.mono fun p hp => ite_eq_left hp))
  have hsub : reconstructionStrip H (e.1.time - 1) b ⊆ {p | p.time < b} :=
    fun _ hp => hp.2.1
  have hi := strip_identity_C112 hlam hLam A H (e.1.time - 1) b
    (by linarith) (stripPoleFinite H e b hb) (by change _ < e.1.time; linarith)
    u (by
      rcases hphi with ⟨hc0, ht, hx, hv, htc, hxc, hvc, hvvc⟩
      exact ⟨hc0.mono hsub, fun p hp => ht p (hsub hp), fun p hp => hx p (hsub hp),
        fun p hp => hv p (hsub hp), htc.mono hsub, hxc.mono hsub, hvc.mono hsub,
        hvvc.mono hsub⟩)
      (hc.mono fun p hp => by
        rcases hp with hp | hp
        · exact hp.2.1.le
        · rcases hp with hp | hp
          · exact hp.1.le
          · exact hp.2.1.le)
      ⟨M, fun p hp => ⟨hbound p hp.2.1.le, by grind⟩⟩
  have hz : (∫ p, forwardScalarOperator A.a u p
      ∂stripGreen hlam hLam A H b (stripPoleFinite H e b hb)) = 0 := by
    apply integral_eq_zero_of_ae
    exact (stripGreenOfKernel_ae_mem_stripPast H _ b (stripPoleFinite H e b hb)).mono
      fun p hp => hop p hp.1
  rw [hz, sub_zero] at hi
  rw [← hi] at hm
  change (∫ p, S.indicator u p ∂_) ≤ u e.1
  rw [integral_indicator (isClosed_le continuous_time continuous_const).measurableSet]
  exact hm

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov Filter Parabolic
open SectionTwo TheoremA Evolution

/-! # Exact stopped exit action of a supplied bounded homogeneous potential -/

/-- The actual exit action equals the value of a bounded homogeneous classical potential. -/
theorem enlarged_stripExit_potential_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    b hb (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) M (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0) :
    (∫ p, u p ∂stripExit hlam hLam A H b (stripPoleFinite H e b hb)) = u e.1 := by
  have hsub : reconstructionStrip H (e.1.time - 1) b ⊆ {p | p.time < b} :=
    fun _ hp => hp.2.1
  have hi := strip_identity_C112 hlam hLam A H (e.1.time - 1) b
    (by linarith) (stripPoleFinite H e b hb) (by change _ < e.1.time; linarith)
    u (by
      rcases hphi with ⟨hc0, ht, hx, hv, htc, hxc, hvc, hvvc⟩
      exact ⟨hc0.mono hsub, fun p hp => ht p (hsub hp), fun p hp => hx p (hsub hp),
        fun p hp => hv p (hsub hp), htc.mono hsub, hxc.mono hsub, hvc.mono hsub,
        hvvc.mono hsub⟩)
      (hc.mono fun p hp => by
        rcases hp with hp | hp
        · exact hp.2.1.le
        · rcases hp with hp | hp
          · exact hp.1.le
          · exact hp.2.1.le)
      ⟨M, fun p hp => ⟨hbound p hp.2.1.le, by grind⟩⟩
  have hz : (∫ p, forwardScalarOperator A.a u p
      ∂stripGreen hlam hLam A H b (stripPoleFinite H e b hb)) = 0 := by
    apply integral_eq_zero_of_ae
    exact (stripGreenOfKernel_ae_mem_stripPast H _ b (stripPoleFinite H e b hb)).mono
      fun p hp => hop p hp.1
  rw [hz, sub_zero] at hi
  exact hi.symm

/-! # Full-space classical potentials in physical coordinates -/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # The measurable kernel of the canonical enlarged terminal family -/

section
variable {lam Lam : ℝ}

/-- The actual terminal family is measurable even on its zero-duration face. -/
theorem enlarged_terminal_family_measurable hlam hLam
    (A : SmoothAutonomous lam Lam) c J b :
    Measurable (enlargedActiveTerminalFamily hlam hLam A c J b) := by
  have hS : MeasurableSet {q : Point | q.time = b} :=
    (isClosed_eq continuous_time continuous_const).measurableSet
  exact Measure.measurable_dirac.ite
    (hS.inter ((visitActiveUnion c J).isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable))
        (Measure.measurable_of_measurable_coe _ fun B hB => by
          simp_rw [Measure.restrict_apply hB]
          exact (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b).measurable_coe (hB.inter hS))

/-- Kernel packaging of the already defined actual terminal family. -/
def enlargedTerminalFamilyKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) : Kernel Point Point :=
  ⟨enlargedActiveTerminalFamily hlam hLam A c J b,
    enlarged_terminal_family_measurable hlam hLam A c J b⟩

end

/-- The actual terminal kernel is uniformly finite with bound one. -/
instance enlargedTerminalFamilyKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (enlargedTerminalFamilyKernel hlam hLam A c J b) :=
  ⟨1, ENNReal.one_lt_top,
    enlarged_terminal_family_mass_le_one hlam hLam A c J b⟩

open Parabolic
open SectionTwo TheoremA Evolution

/-! # Stopped homogeneous actions of the actual finite-union exit kernels -/

/-! # One actual active piece spends its stopped potential only once -/

/-! # Stopped potential inequalities including observation-time entrance atoms -/

/-- An active piece spends its potential on its terminal value and strictly earlier exits. -/
theorem enlarged_active_stopped_step
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J b T (hBT : b ≤ T)
    (hJ : closure c.active ⊆ J.carrier) (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) M (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p)
    p (hv : p.velocity 0 ∈ c.active)
    B (hB : MeasurableSet B) (hsub : B ⊆ {q | q.time < b}) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedActiveTerminalFamily hlam hLam A c J b p) +
    (∫ q, enlargedStoppedPotential b u q
      ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T p).restrict B) ≤
        enlargedStoppedPotential b u p := by
  by_cases hb : p.time < b
  · rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hb.le]
    let ep := densityClockPole c p hv
    let E := stripExit hlam hLam A c.activeInterval b
      (stripPoleFinite c.activeInterval ep b hb)
    have he : enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p = E := by
      rw [enlarged_activeUnion_eq c J hJ]
      change (if ht : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then
        finiteUnionExit hlam hLam A _ b (enlargedVisitPole _ _ ⟨p, ht⟩) else 0) = E
      rw [dite_eq_left ⟨hb, by rw [Interval.toFiniteUnion_carrier]; exact ep.2.2⟩]
      rfl
    have hs :=
      (stripExitOfRealization_ae_closed_future hlam hLam A c.activeInterval
        (stripEvolution hlam hLam A c.activeInterval)
        (stripEvolution_spec hlam hLam A c.activeInterval) b
        (stripPoleFinite c.activeInterval ep b hb)).mono fun _ hq => hq.2.1
    have hd :
      enlargedActiveTerminalFamily hlam hLam A c J b p +
      (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T p).restrict B ≤
        enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p := by
      let H := c.activeInterval.toFiniteUnion
      have hp : p ∈ enlargedVisitPoleSet H b :=
        ⟨hb, by
          rw [show H.carrier = c.activeInterval.carrier from Interval.toFiniteUnion_carrier _]
          assumption⟩
      unfold enlargedActiveTerminalFamily
      rw [enlarged_activeUnion_eq c J hJ]
      rw [ite_eq_right ((ne_of_lt hb) ·.1)]
      change (if h : p ∈ enlargedVisitPoleSet H b then
        finiteUnionExit hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩)
          else 0).restrict {q | q.time = b} +
        (if h : p ∈ enlargedVisitPoleSet H T then
          finiteUnionExit hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩)
            else 0).restrict B ≤
          (if h : p ∈ enlargedVisitPoleSet H b then
            finiteUnionExit hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩) else 0)
      rw [dite_eq_left hp, dite_eq_left ⟨hb.trans_le hBT, hp.2⟩]
      exact enlarged_stripExit_cap_and_early_le hlam hLam A c.activeInterval
        ⟨p, WithTop.coe_lt_top _, (densityClockPole c p hv).2.2⟩ b T
        hb hBT B hB hsub
    rw [he] at hd
    have hm := integral_mono_measure hd (hs.mono fun q hq => by
      change 0 ≤ (if q.time ≤ b then u q else 0)
      rw [ite_eq_left hq]
      exact hn q hq) (enlargedStoppedPotential_integrable b u hc M hM hbound E)
    rw [integral_add_measure (enlargedStoppedPotential_integrable b u hc M hM hbound
      (enlargedActiveTerminalFamily hlam hLam A c J b p)) (enlargedStoppedPotential_integrable b u hc M hM hbound
      ((enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T p).restrict B))] at hm
    have heq : (enlargedStoppedPotential b u) =ᵐ[E] u := hs.mono fun _ hq => ite_eq_left hq
    rw [integral_congr_ae heq, enlarged_stripExit_potential_identity hlam hLam A
      c.activeInterval ep b hb u hphi hc M hM hbound hop] at hm
    exact hm
  · have hz : (∫ q, enlargedStoppedPotential b u q
        ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T p).restrict B) =
        0 := by
      apply integral_eq_zero_of_ae
      apply (ae_restrict_of_ae
        (enlargedVisitExitKernel_ae_time_gt hlam hLam A (visitActiveUnion c J) T p)).mono
      intro q hq
      exact ite_eq_right (not_le_of_gt ((le_of_not_gt hb).trans_lt hq))
    rw [hz, add_zero]
    by_cases he : p.time = b
    · have hterm : enlargedActiveTerminalFamily hlam hLam A c J b p =
          Measure.dirac p := by
        refine ite_eq_left ⟨he, ?_⟩
        rw [visitActiveUnion_carrier]
        exact ⟨hv, hJ (subset_closure hv)⟩
      rw [hterm, integral_dirac]
    · have hterm : enlargedActiveTerminalFamily hlam hLam A c J b p = 0 := by
        unfold enlargedActiveTerminalFamily
        rw [ite_eq_right (he ·.1)]
        change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
          finiteUnionExit hlam hLam A _ b (enlargedVisitPole _ _ ⟨p, ht⟩)
            else 0).restrict {q | q.time = b} = 0
        rw [dite_eq_right (hb ·.1), Measure.restrict_zero]
      rw [hterm, integral_zero_measure]
      rw [show enlargedStoppedPotential b u p = 0 from
        ite_eq_right (fun h => he (le_antisymm h (le_of_not_gt hb)))]

/-- A waiting piece returns only the potential carried by poles strictly before observation. -/
theorem enlarged_waiting_stopped_step
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H b T (hBT : b ≤ T)
    (u : Point → ℝ) (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) M (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p)
    p B (_hB : MeasurableSet B) :
    (∫ q, enlargedStoppedPotential b u q
      ∂(enlargedVisitExitKernel hlam hLam A H T p).restrict B) ≤
        {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p := by
  by_cases hp : p.time < b
  · rw [show {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p =
      enlargedStoppedPotential b u p from
      Set.indicator_of_mem (show p ∈ {q : Point | q.time < b} from hp) _]
    exact (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun q => by
      unfold enlargedStoppedPotential
      split
      · exact hn q ‹q.time ≤ b›
      · exact le_rfl)
      (enlargedStoppedPotential_integrable b u hc M hM hbound
        (enlargedVisitExitKernel hlam hLam A H T p))).trans
      (by
        by_cases hp : p ∈ enlargedVisitPoleSet H T
        · by_cases hb : p.time < b
          · let e := enlargedVisitPole H T ⟨p, hp⟩
            have hi := enlarged_stripExit_stopped_potential_le hlam hLam A
              (H.component (finiteUnionPoleIndex H T e)) ⟨p, WithTop.coe_lt_top _,
              (finiteUnionComponentPole H T e).2.2⟩ b T
              hb hBT u hphi hc M hM hbound hop hn
            change (∫ q, enlargedStoppedPotential b u q ∂
              (if ht : p ∈ enlargedVisitPoleSet H T then _ else 0)) ≤ _
            rw [dite_eq_left hp]
            rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hb.le]
            exact hi
          · rw [show (∫ q, enlargedStoppedPotential b u q ∂enlargedVisitExitKernel hlam hLam A H T p) = 0 from by
                apply integral_eq_zero_of_ae
                exact (enlargedVisitExitKernel_ae_time_gt hlam hLam A H T p).mono
                  fun q hq => ite_eq_right (not_le_of_gt ((le_of_not_gt hb).trans_lt hq))]
            unfold enlargedStoppedPotential
            split
            · linarith
            · exact le_rfl
        · change (∫ q, enlargedStoppedPotential b u q ∂
            (if ht : p ∈ enlargedVisitPoleSet H T then _ else 0)) ≤ _
          rw [dite_eq_right hp, integral_zero_measure]
          unfold enlargedStoppedPotential
          split
          · exact hn p ‹p.time ≤ b›
          · exact le_rfl)
  · rw [show {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p =
      0 from Set.indicator_of_notMem (show p ∉ {q : Point | q.time < b} from hp) _]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    exact (ae_restrict_of_ae
      (enlargedVisitExitKernel_ae_time_gt hlam hLam A H T p)).mono
        fun q hq => ite_eq_right (not_le_of_gt ((le_of_not_gt hp).trans_lt hq))

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory

/-! # Integrating and telescoping stopped kernel inequalities -/

/-- Integrating two actual kernel actions preserves their pointwise sum inequality. -/
theorem enlarged_integral_kernel_pair_le
    (K L : Kernel Point Point) (mu : Measure Point) [IsFiniteMeasure mu]
    (f g : Point → ℝ) (hK : Integrable f (K ∘ₘ mu)) (hL : Integrable f (L ∘ₘ mu))
    (hg : Integrable g mu)
    (hstep : ∀ᵐ p ∂mu, (∫ q, f q ∂K p) + (∫ q, f q ∂L p) ≤ g p) :
    (∫ q, f q ∂K ∘ₘ mu) + (∫ q, f q ∂L ∘ₘ mu) ≤ ∫ p, g p ∂mu := by
  have hiK : Integrable (∫ q, f q ∂K ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hK
    exact hK.integral_comp
  have hiL : Integrable (∫ q, f q ∂L ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hL
    exact hL.integral_comp
  rw [nested_integral_bind mu K K.measurable f hK,
    nested_integral_bind mu L L.measurable f hL, ← integral_add hiK hiL]
  exact integral_mono_ae (hiK.add hiL) hg hstep

/-- Integrating one actual kernel action preserves a pointwise bound. -/
theorem enlarged_integral_kernel_le
    (K : Kernel Point Point) (mu : Measure Point) [IsFiniteMeasure mu]
    (f g : Point → ℝ) (hK : Integrable f (K ∘ₘ mu)) (hg : Integrable g mu)
    (hstep : ∀ᵐ p ∂mu, (∫ q, f q ∂K p) ≤ g p) :
    (∫ q, f q ∂K ∘ₘ mu) ≤ ∫ p, g p ∂mu := by
  rw [nested_integral_bind mu K K.measurable f hK]
  exact integral_mono_ae (by
    rw [Measure.comp_eq_comp_const_apply] at hK
    exact hK.integral_comp) hg hstep

/-- Finite nonnegative terminal spends telescope through successive active and waiting values. -/
theorem enlarged_terminal_values_telescope (U R D : ℕ → ℝ)
    (hU : ∀ n, 0 ≤ U n) (ha : ∀ n, D n + R n ≤ U n)
    (hw : ∀ n, U (n + 1) ≤ R n) N :
    (∑ n ∈ Finset.range N, D n) ≤ U 0 := by
  have hh : ∀ N, (∑ n ∈ Finset.range N, D n) + U N ≤ U 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [ha N, hw N]
  linarith [hh N, hU N]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory
open scoped Classical

/-! # Actual entrance and outgoing measures satisfy the strict source-pole support -/

/-- Active outgoing pieces of the canonical enlarged alternating recursion. -/
def enlargedVisitOutgoing
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  visitBeta P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T) n

/-- Every individual outgoing piece is finite. -/
instance enlargedVisitOutgoing_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (enlargedVisitOutgoing hlam hLam A c J s T P n) := by
  unfold enlargedVisitOutgoing
  infer_instance

/-- The actual entrance family satisfies the corrected nested theorem's source support. -/
theorem enlargedEntrance_ae_activePole
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T P
    (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n :
    ∀ᵐ p ∂enlargedVisitEntrance hlam hLam A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T :=
  by
    cases n with
    | zero =>
      change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
        (visitBoundary s T (visitEntranceInterval c) J) (enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T),
        s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
      unfold visitInitial
      split
      · rename_i hi
        apply (ae_dirac_iff ((isClosed_le continuous_const continuous_time).measurableSet.inter
          (measurableSet_enlargedVisitPoleSet _ T))).mpr
        refine ⟨hP.1, hP.2.1, ?_⟩
        rw [visitActiveUnion_carrier]
        exact ⟨visitClosedEntrance_subset_active c hi, hP.2.2⟩
      · exact (ae_restrict_mem
          (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => let h := visitIncomingFace_subset_activePole c J s T hp;
            ⟨h.1.le, h.2⟩)
    | succ n =>
      exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => let h := visitIncomingFace_subset_activePole c J s T hp;
            ⟨h.1.le, h.2⟩)

/-- The actual outgoing family satisfies the corrected nested theorem's source support. -/
theorem enlargedOutgoing_ae_waitingPole
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T P
    n :
    ∀ᵐ p ∂enlargedVisitOutgoing hlam hLam A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T :=
  (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
    (fun _ hp => let h := visitOutgoingFace_subset_waitingPole c J s T hp;
      ⟨h.1.le, h.2⟩)

open HypoellipticAleksandrov Parabolic
open SectionTwo TheoremA Evolution

/-! # Actual finite terminal visits telescope against a homogeneous stopped potential -/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
