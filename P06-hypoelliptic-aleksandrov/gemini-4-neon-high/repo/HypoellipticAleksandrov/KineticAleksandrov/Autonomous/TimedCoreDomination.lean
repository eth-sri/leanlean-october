module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VelocityReturnAction
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionLower
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceSlab
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisitMassCanonical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ActiveTerminalDominationPoint
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open ProbabilityTheory Filter
open scoped Topology
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

section
variable (c : Clock) (j : ℕ) (t : ℝ) (ht : (j : ℝ) * c.r ^ 2 ≤ t)
include ht

/-- Elapsed time after the start of bin `j` has at least its dimensionless bin index. -/
theorem timeBinCount_scaled_time_le :
    1 + (j : ℝ) ≤ 1 + t / c.r ^ 2 := by
  have h := (le_div_iff₀ (sq_pos_of_pos c.positive)).mpr ht
  linarith only [h]

/-- The source square-root decay is bounded by its value at the bin's left endpoint. -/
theorem timeBinCount_decay_le :
    (1 + t / c.r ^ 2) ^ (-1 / 2 : ℝ) ≤ (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) :=
  rpow_le_rpow_of_nonpos (by positivity) (timeBinCount_scaled_time_le c j t ht)
    (by norm_num)

end

/-- The actual active-velocity action has a uniform square-root bound throughout each bin. -/
theorem timeBinCount_velocity_decay_of_return_time
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hReturn : ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (F : BoundedBorel Z),
      (∀ z, 0 ≤ F z) → ∀ t s X v : ℝ,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ sqrt t →
      S hH hLE hlam hLam A t F (X, v) ≤ C * S hH hLE hlam hLam A s F (X, v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (P : Point),
      |c.vbar| = 2 * c.r → P.velocity 0 ∈ closure c.entrance →
      ∀ (j : ℕ) (t : ℝ), (j : ℝ) * c.r ^ 2 ≤ t →
      S hH hLE hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) ≤
        C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := velocity_return_action_of_return_time hH hLE hlam hLam hReturn
  refine ⟨C, hC, ?_⟩
  intro A c P hbar hv j t ht
  have hb := (c.active_abs_bounds (enlarged_closedEntrance_subset_active c hv)).2
  rw [hbar] at hb
  have hp : |P.velocity 0| ≤ 3 * c.r := by linarith only [hb, c.positive]
  have ht0 := (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg c.r)).trans ht
  exact (h A c (P.position 0, P.velocity 0) t hbar hp ht0).trans
    (mul_le_mul_of_nonneg_left (timeBinCount_decay_le c j t ht) hC.le)

/-- A uniform probability bound on a bin gives radius-squared times that bound in occupation. -/
theorem timeBinCount_integral_le {r a b D : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ r ^ 2) (hD : 0 ≤ D)
    (hi : IntegrableOn f (Ioc a b)) (hb : ∀ t ∈ Ioc a b, f t ≤ D) :
    (∫ t in Ioc a b, f t) ≤ r ^ 2 * D := by
  have hm := setIntegral_mono_on hi
    (integrableOn_const (C := D) (by simp : volume (Ioc a b) ≠ ⊤)) measurableSet_Ioc hb
  have hv : volume.real (Ioc a b) = b - a := by
    rw [measureReal_def, volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [setIntegral_const, hv, smul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hlen hD)

/-- A slab of length at most one bin inherits the source square-root decay. -/
theorem timeBinCount_slab_le
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (C : ℝ) (hC : 0 < C)
    (hDecay : ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (P : Point),
      |c.vbar| = 2 * c.r → P.velocity 0 ∈ closure c.entrance →
      ∀ (j : ℕ) (t : ℝ), (j : ℝ) * c.r ^ 2 ≤ t →
      S hH hLE hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) ≤
        C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ))
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point)
    (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier) (hT : 0 < T)
    (hvel : P.velocity 0 ∈ closure c.entrance) (j : ℕ) (a b : ℝ)
    (hja : (j : ℝ) * c.r ^ 2 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hlen : b - a ≤ c.r ^ 2) :
    (visitsFromZero hH hLE hlam hLam A c J T P
      {p | p.time ∈ Ioc (P.time + a) (P.time + b)}).toReal ≤
      (2 * entranceSlabConstant Lam * C) * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) := by
  let d := C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ)
  let f := fun t => S hH hLE hlam hLam A t (activeVelocityDatum c)
    (P.position 0, P.velocity 0)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have ha : 0 ≤ a := (by positivity : 0 ≤ (j : ℝ) * c.r ^ 2).trans hja
  have hp := hDecay A c P hbar hvel j b (hja.trans hab)
  have hg :=
    timeBinCount_integral_le hab hlen hd
      (entranceSlab_activeAction_integrableOn hH hLE hlam hLam A c
        (P.position 0, P.velocity 0) a b ha)
      (fun t ht => hDecay A c P hbar hvel j t (hja.trans ht.1.le))
  have hn : c.r ^ (-2 : ℤ) * c.r ^ 2 = 1 := by
    norm_num only [zpow_neg, zpow_ofNat]
    exact inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos c.positive))
  have hb : entranceSlabConstant Lam *
      (f b + c.r ^ (-2 : ℤ) * ∫ t in Ioc a b, f t) ≤
        (2 * entranceSlabConstant Lam * C) * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ entranceSlabConstant Lam * (d + c.r ^ (-2 : ℤ) * (c.r ^ 2 * d)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hp (mul_le_mul_of_nonneg_left hg (by positivity)))
          (entranceSlabConstant_pos hlam hLam).le
      _ = _ := by rw [← mul_assoc, hn]; dsimp only [d]; ring
  have hv := hJ
    (subset_closure (enlarged_closedEntrance_subset_active c hvel))
  have hm := entranceSlab_mass_le hH hLE hlam hLam A c J T a b hT ha hab hbT hJ P hv
  have hm' := hm.trans (ENNReal.ofReal_le_ofReal hb)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm'
  have hCs := entranceSlabConstant_pos hlam hLam
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr

/-- Later enlarged entrances have no mass at the lower observation endpoint. -/
theorem timeBinCount_later_initial_slice_zero (s T : ℝ)
    (P : Point) (n : ℕ) :
    enlargedVisitEntrance hH hLE hlam hLam A c J s T P (n + 1) {p | p.time = s} = 0 := by
  have hS : MeasurableSet {p : Point | p.time = s} :=
    (isClosed_eq continuous_time continuous_const).measurableSet
  change (_ : Measure Point).restrict (visitBoundary s T (visitEntranceInterval c) J)
    {p | p.time = s} = 0
  rw [Measure.restrict_apply hS]
  have he : {p : Point | p.time = s} ∩ visitBoundary s T (visitEntranceInterval c) J =
      ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (ne_of_lt hp.2.1) hp.1.symm
  rw [he, measure_empty]

section
variable (T : ℝ) (P : Point)

/-- Starting in the closed entrance interval contributes exactly one atom at its own time. -/
theorem timeBinCount_initial_slice
    (hv : P.velocity 0 ∈ closure c.entrance) :
    visitsFromZero hH hLE hlam hLam A c J T P {p | p.time = P.time} = 1 := by
  have hS : MeasurableSet {p : Point | p.time = P.time} :=
    (isClosed_eq continuous_time continuous_const).measurableSet
  let gm := enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P
  change Measure.sum gm {p | p.time = P.time} = 1
  rw [Measure.sum_apply _ hS]
  have hz : ∀ n : ℕ, n ≠ 0 → gm n {p | p.time = P.time} = 0 := by
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      exact timeBinCount_later_initial_slice_zero
        hH hLE hlam hLam A c J P.time (P.time + T) P n
  rw [tsum_eq_single 0 hz]
  have he : gm 0 = Measure.dirac P := by
    change visitInitial P (visitEntranceInterval c)
      (visitBoundary P.time (P.time + T) (visitEntranceInterval c) J)
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) (P.time + T)) = _
    unfold visitInitial
    exact ite_eq_left hv
  rw [he, Measure.dirac_apply_of_mem (show P ∈ {p : Point | p.time = P.time} from rfl)]

/-- A later bin entirely beyond the observation horizon contains no starts. -/
theorem timeBinCount_mass_eq_zero_of_horizon_le
    (hT : 0 < T) (j : ℕ) (hj : j ≠ 0) (hTJ : T ≤ (j : ℝ) * c.r ^ 2) :
    enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j = 0 := by
  have hs := enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
    P le_rfl (by linarith only [hT])
  have hz : visitsFromZero hH hLE hlam hLam A c J T P
      {p | p.time ∈ enlargedTimeBin c.r P.time j ∧
        p.velocity 0 ∈ closure c.entrance} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with p hp
    intro hcell
    have ht := hcell.1
    rw [enlargedTimeBin, ite_eq_right hj] at ht
    have hlate : P.time + T < p.time := lt_of_le_of_lt
      (by linarith only [hTJ]) ht.1
    exact (not_lt_of_ge hlate.le) hp.2.1
  exact congrArg ENNReal.toReal hz

end

/-- Later bins are bounded by the literal slab truncated at the supported horizon. -/
theorem timeBinCount_mass_le_truncated_slab (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s T : ℝ) (j : ℕ) (hj : j ≠ 0)
    (hnu : ∀ᵐ p ∂nu, p.time < s + T) :
    enlargedTimeVisitMass nu c s j ≤
      (nu {p | p.time ∈ Ioc (s + (j : ℝ) * c.r ^ 2)
        (s + min (((j : ℝ) + 1) * c.r ^ 2) T)}).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top nu _)
  apply measure_mono_ae
  filter_upwards [hnu] with p hp
  intro hcell
  have ht := hcell.1
  rw [enlargedTimeBin, ite_eq_right hj] at ht
  exact ⟨ht.1, by
    rw [add_min]
    exact le_min ht.2 hp.le⟩

/-- Bin zero charges its initial atom and its positive-time slab separately. -/
theorem timeBinCount_initial_mass_le_atom_add_slab
    (nu : Measure Point) [IsFiniteMeasure nu] (c : Clock) (s T : ℝ)
    (hnu : ∀ᵐ p ∂nu, p.time < s + T) :
    enlargedTimeVisitMass nu c s 0 ≤ (nu {p | p.time = s}).toReal +
      (nu {p | p.time ∈ Ioc s (s + min (c.r ^ 2) T)}).toReal := by
  let A : Set Point := {p | p.time = s}
  let B : Set Point := {p | p.time ∈ Ioc s (s + min (c.r ^ 2) T)}
  have hm : nu {p | p.time ∈ enlargedTimeBin c.r s 0 ∧
      p.velocity 0 ∈ closure c.entrance} ≤ nu A + nu B := by
    apply (measure_mono_ae ?_).trans (measure_union_le A B)
    filter_upwards [hnu] with p hp
    intro hcell
    have ht := hcell.1
    rw [enlargedTimeBin, ite_eq_left rfl] at ht
    rcases eq_or_lt_of_le ht.1 with he | hlt
    · exact Or.inl he.symm
    · right
      refine ⟨hlt, ?_⟩
      rw [add_min]
      exact le_min ht.2 hp.le
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top nu A, measure_ne_top nu B⟩) hm
  rw [ENNReal.toReal_add (measure_ne_top nu A) (measure_ne_top nu B)] at hr
  exact hr

/-- The actual canonical visits satisfy the exact uniform time-bin count from the source. -/
theorem timeBinCount_holds_of_return_time
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hReturn : ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (F : BoundedBorel Z),
      (∀ z, 0 ≤ F z) → ∀ t s X v : ℝ,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ sqrt t →
      S hH hLE hlam hLam A t F (X, v) ≤ C * S hH hLE hlam hLam A s F (X, v)) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)
      (T : ℝ) (P : Point), |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j : ℕ,
      enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j ≤
        Ct * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hDecay⟩ := timeBinCount_velocity_decay_of_return_time
    hH hLE hlam hLam hReturn
  let D := 2 * entranceSlabConstant Lam * C
  have hD : 0 < D := by
    exact mul_pos (mul_pos (by norm_num) (entranceSlabConstant_pos hlam hLam)) hC
  refine ⟨1 + D, by positivity, ?_⟩
  intro A c J T P hbar hJ hT hvel j
  let nu := visitsFromZero hH hLE hlam hLam A c J T P
  have : IsFiniteMeasure nu := enlargedVisitStarts_isFiniteMeasure
    hH hLE hlam hLam A c J (1 + T) T P (by linarith) hT
      (by nlinarith [sq_nonneg T]) hbar hJ hvel
  have hnu :=
    (enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl (by linarith)).mono fun _ hp => hp.2.1
  have hslab (a b : ℝ) (hja : (j : ℝ) * c.r ^ 2 ≤ a) (hab : a ≤ b)
      (hbT : b ≤ T) (hlen : b - a ≤ c.r ^ 2) :
      (nu {p | p.time ∈ Ioc (P.time + a) (P.time + b)}).toReal ≤
        D * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) :=
    timeBinCount_slab_le hH hLE hlam hLam C hC hDecay A c J T P
      hbar hJ hT hvel j a b hja hab hbT hlen
  by_cases hj : j = 0
  · subst j
    have hb := lt_min (sq_pos_of_pos c.positive) hT
    have hs := hslab 0 (min (c.r ^ 2) T) (by simp) hb.le (min_le_right _ _)
      (by linarith [min_le_left (c.r ^ 2) T])
    have hm := timeBinCount_initial_mass_le_atom_add_slab nu c P.time T hnu
    have he := timeBinCount_initial_slice hH hLE hlam hLam A c J T P hvel
    have hs' : (nu {p | p.time ∈ Ioc P.time (P.time + min (c.r ^ 2) T)}).toReal ≤ D := by
      simpa using hs
    have he' : (nu {p | p.time = P.time}).toReal = 1 :=
      congrArg ENNReal.toReal he
    simpa using
      hm.trans (by rw [he']; linarith only [hs'])
  · by_cases hlate : T ≤ (j : ℝ) * c.r ^ 2
    · rw [timeBinCount_mass_eq_zero_of_horizon_le hH hLE hlam hLam A c J T P hT j hj hlate]
      positivity
    · have haT : (j : ℝ) * c.r ^ 2 < T := lt_of_not_ge hlate
      let a := (j : ℝ) * c.r ^ 2
      let b := min (((j : ℝ) + 1) * c.r ^ 2) T
      have hab : a ≤ b := le_min (by
        nlinarith [sq_pos_of_pos c.positive]) haT.le
      have hs := hslab a b le_rfl hab (min_le_right _ _)
        (by dsimp only [a, b]; nlinarith [min_le_left (((j : ℝ) + 1) * c.r ^ 2) T])
      have hm := timeBinCount_mass_le_truncated_slab nu c P.time T j hj hnu
      exact (hm.trans hs).trans (mul_le_mul_of_nonneg_right (by linarith)
        (by positivity))

/-- Every actual waiting Green kernel gives zero occupation to the core. -/
theorem enlargedWaitingGreenKernel_core_zero (T : ℝ) (p : Point) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T p
      {q | q.velocity 0 ∈ c.core} = 0 := by
  classical
  change (if hp : p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T then
    finiteUnionGreen hH hLE hlam hLam A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0) {q | q.velocity 0 ∈ c.core} = 0
  split
  · rename_i hp
    have hae := visitUnionGreen_ae_velocity hH hLE hlam hLam A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)
    have hz := ae_iff.mp hae
    apply le_antisymm _ zero_le
    apply (measure_mono (show {q : Point | q.velocity 0 ∈ c.core} ⊆
        {q | q.velocity 0 ∉ (visitWaitingUnion c J).carrier} from
      fun _ hc hv => disjoint_left.mp (visitWaiting_disjoint_core c J) hv hc)).trans_eq hz
  · rfl

/-- Integrating any starting measure against the actual waiting kernel still avoids the core. -/
theorem enlargedWaitingGreenMixture_core_zero (T : ℝ) (mu : Measure Point) :
    (enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T ∘ₘ mu)
      {q | q.velocity 0 ∈ c.core} = 0 := by
  have hC : MeasurableSet {q : Point | q.velocity 0 ∈ c.core} :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
  simp only [enlargedWaitingGreenKernel_core_zero, lintegral_zero]

/-- The genuine outer Green continuation tends to zero for the actual entrance recursion. -/
theorem enlargedOuterGreen_remainder_tendsto_zero (s T : ℝ) (_hT : s < T)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
    [IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J s T P)] :
    Tendsto (fun n => (enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ
      enlargedVisitEntrance hH hLE hlam hLam A c J s T P n) univ) atTop (𝓝 0) := by
  have he (n : ℕ) := enlargedVisitGreen_comp_eq_clipped hH hLE hlam hLam A
    J.toFiniteUnion s T (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)
      ((enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hP.1 hP.2.1 n).mono
        fun _ hp => hp.1)
  have : IsFiniteMeasure (Measure.sum
      (enlargedVisitEntrance hH hLE hlam hLam A c J s T P)) := by
    change IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J s T P)
    infer_instance
  have hz := visit_green_mixture_remainder_tendsto_zero hH hLE hlam hLam A
    J.toFiniteUnion (s - 1) T (enlargedVisitEntrance hH hLE hlam hLam A c J s T P)
  simpa only [he] using hz

/-- The actual outer core occupation is exactly the sum of its active visit occupations. -/
theorem enlargedOuterGreen_core_identity_of_finite_count (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
    [IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J s T P)] :
    (enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} =
    Measure.sum (fun n => (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J)
      T ∘ₘ enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).restrict
        {q | q.velocity 0 ∈ c.core}) := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  let GA := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let GW := enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
  let GO := enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
  let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P
  have hi : (visitInitialGreen P (visitEntranceInterval c) GW).restrict C = 0 := by
    classical
    unfold visitInitialGreen
    split
    · exact Measure.restrict_zero C
    · exact Measure.restrict_eq_zero.mpr
        (enlargedWaitingGreenKernel_core_zero hH hLE hlam hLam A c J T P)
  have hw (n : ℕ) : (GW ∘ₘ beta n).restrict C = 0 :=
    Measure.restrict_eq_zero.mpr
      (enlargedWaitingGreenMixture_core_zero hH hLE hlam hLam A c J T (beta n))
  apply measure_eq_sum_of_remainder_mass_tendsto_zero _ _
    (fun n => (GO ∘ₘ gamma n).restrict C)
  · intro N
    have h := congrArg (fun m : Measure Point => m.restrict C)
      (enlargedAlternating_green hH hLE hlam hLam A c J s T hT P hP N)
    change (GO P).restrict C =
      (visitInitialGreen P (visitEntranceInterval c) GW +
        ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N).restrict C at h
    simpa only [Measure.restrict_add, visit_restrict_finset_sum, hi, hw,
      add_zero, zero_add] using h
  · have hz := enlargedOuterGreen_remainder_tendsto_zero hH hLE hlam hLam A c J s T hT P hP
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le) (fun n => Measure.restrict_le_self univ)

/-- Each actual clipped active Green kernel is bounded by the full all-time active-strip kernel. -/
theorem enlargedActiveGreenKernel_le_allTime (T : ℝ) (p : Point) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T p ≤
      enlargedActiveGreenKernel hH hLE hlam hLam A c p := by
  classical
  by_cases hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
  · have hv : p.velocity 0 ∈ c.active :=
      ((visitActiveUnion_carrier c J).le hp.2).1
    let H := visitActiveUnion c J
    let e := enlargedVisitPole H T ⟨p, hp⟩
    let i := finiteUnionPoleIndex H T e
    have hsub : (H.component i).carrier ⊆ (visitActiveInterval c).carrier := by
      intro v hv'
      exact ((visitActiveUnion_carrier c J).le (H.component_subset i hv')).1
    have h := stripGreen_mono hH hLE hlam hLam A (H.component i) (visitActiveInterval c)
      hsub T ⊤ le_top (finiteUnionComponentPole H T e)
    change (if ht : p ∈ enlargedVisitPoleSet H T then
      finiteUnionGreen hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, ht⟩) else 0) ≤
        (if ht : p.velocity 0 ∈ c.active then
          stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤
            (densityClockPole c p ht) else 0)
    rw [dite_eq_left hp, dite_eq_left hv]
    exact h
  · change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then _ else 0) ≤ _
    rw [dite_eq_right hp]
    intro B
    exact zero_le

/-- The genuine active Green mixture is bounded by its all-time active-strip extension. -/
theorem enlargedActiveGreenMixture_le_allTime (T : ℝ) (mu : Measure Point) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu ≤
      enlargedActiveGreen hH hLE hlam hLam A c mu := by
  unfold enlargedActiveGreen
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  exact lintegral_mono (fun p => enlargedActiveGreenKernel_le_allTime hH hLE hlam hLam A c J T p B)

/-- Core occupation is dominated by the actual all-time Green measure of the full visit count. -/
theorem enlargedOuterGreen_core_domination_of_finite_count (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
    [IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J s T P)] :
    (enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} ≤
    (enlargedActiveGreen hH hLE hlam hLam A c
      (Measure.sum (enlargedVisitEntrance hH hLE hlam hLam A c J s T P))).restrict
        {q | q.velocity 0 ∈ c.core} := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  have hC : MeasurableSet C :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  rw [enlargedOuterGreen_core_identity_of_finite_count hH hLE hlam hLam A c J s T hT P hP]
  unfold enlargedActiveGreen
  rw [Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.restrict_sum _ hC]
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum
  intro n
  exact Measure.restrict_mono_measure
    (enlargedActiveGreenMixture_le_allTime hH hLE hlam hLam A c J T
      (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)) C B

/-- The core domination statement, including initial poles at the named lower time. -/
theorem coreDominationStatement_holds : CoreDominationStatement := by
  classical
  intro hH hLE lam Lam hlam hLam A c J s T P hP _hbar _hJ hs
  have := enlargedVisitStarts_finite_of_outer_pole hH hLE hlam hLam A c J s T P
    ⟨hs, hP⟩
  have hT := hs.trans_lt hP.1
  have hi := enlargedOuterGreen_core_identity_of_finite_count hH hLE hlam hLam A c J s T
    hT P ⟨hs, hP⟩
  have hd := enlargedOuterGreen_core_domination_of_finite_count hH hLE hlam hLam A c J s T
    hT P ⟨hs, hP⟩
  have he : enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T P =
      stripGreen hH hLE hlam hLam A J T ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩ := by
    change (if hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then _ else 0) = _
    rw [dite_eq_left (⟨hP.1, by simpa only [Interval.toFiniteUnion_carrier] using hP.2⟩)]
    rfl
  rw [he] at hi hd
  exact ⟨hi, hd⟩

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
