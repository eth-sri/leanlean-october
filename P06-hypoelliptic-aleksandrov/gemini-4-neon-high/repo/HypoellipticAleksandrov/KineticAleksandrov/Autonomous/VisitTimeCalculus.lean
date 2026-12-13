module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassSummation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitConeTransition
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)

section
open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
/-- Positive terms of a finite alternating identity are bounded by the original measure. -/
theorem visit_positive_partial_le (mu initial remainder : Measure Point)
    (active waiting : ℕ → Measure Point) (N : ℕ)
    (h : mu = initial + ∑ n ∈ Finset.range N, (active n + waiting n) + remainder) :
    ∑ n ∈ Finset.range N, active n ≤ mu := by
  intro B
  rw [h]
  simp
  calc
    _ ≤ ∑ n ∈ Finset.range N, (active n B + waiting n B) :=
      Finset.sum_le_sum (fun n _ => le_add_of_nonneg_right zero_le)
    _ ≤ initial B + ∑ n ∈ Finset.range N, (active n B + waiting n B) :=
      le_add_of_nonneg_left zero_le
    _ ≤ _ := le_add_of_nonneg_right zero_le

section
variable (hT : s < T) (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ)
include hT hP

/-- The actual active Green occupations in any finite visit sum are dominated by the outer Green. -/
theorem visitActiveGreen_partial_le :
    ∑ n ∈ Finset.range N,
      visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hH hLE hlam hLam A c J s T P n ≤
          visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T P :=
  visit_positive_partial_le _ _ _ _ _ N
    (visitAlternating_green hH hLE hlam hLam A c J s T hT P hP N)

/-- Active outer-face exits in any finite visit sum are dominated by the outer exit. -/
theorem visitActiveExit_partial_le :
    ∑ n ∈ Finset.range N,
      (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hH hLE hlam hLam A c J s T P n).restrict
          (finiteUnionExitSet J.toFiniteUnion s T) ≤
            visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T P :=
  visit_positive_partial_le _ _ _ _ _ N
    (visitAlternating_exit hH hLE hlam hLam A c J s T hT P hP N)

end

/-- Finite sums of finite measures evaluate in real mass by summing their real masses. -/
theorem visit_partial_real_mass (mu : ℕ → Measure Point) [∀ n, IsFiniteMeasure (mu n)]
    (N : ℕ) (B : Set Point) (_hB : MeasurableSet B) :
    ((∑ n ∈ Finset.range N, mu n) B).toReal = ∑ n ∈ Finset.range N, (mu n B).toReal := by
  rw [Measure.finsetSum_apply]
  exact ENNReal.toReal_sum (fun n _ => measure_ne_top (mu n) B)

/-- Every actual zero-extended exit kernel has mass at most one. -/
theorem visitUnionExitKernel_mass_le_one
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) (p : Point) :
    visitUnionExitKernel hH hLE hlam hLam A H s T p univ ≤ 1 := by
  classical
  change (if hp : p ∈ visitPoleSet H s T then
    finiteUnionExit hH hLE hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩) else 0) univ ≤ 1
  split
  · simp only [measure_univ, le_refl]
  · exact zero_le

/-- The real masses of all retained active exits in a finite visit sum add to at most one. -/
theorem visitRetainedExit_partial_real_mass_le_one (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    ∑ n ∈ Finset.range N,
      (((visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hH hLE hlam hLam A c J s T P n).restrict
          (visitBoundary s T (visitActiveInterval c) J)ᶜ) univ).toReal ≤ 1 := by
  have he := visitActiveExit_partial_le hH hLE hlam hLam A c J s T hT P hP N
  have hm := (he univ).trans
    (visitUnionExitKernel_mass_le_one hH hLE hlam hLam A J.toFiniteUnion s T P)
  have hr := ENNReal.toReal_mono (by simp) hm
  rw [ENNReal.toReal_one, visit_partial_real_mass _ N univ MeasurableSet.univ] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro n _
  rw [visitActiveExitKernel_retained_eq_outer hH hLE hlam hLam A c J s T _
    (visitEntrancePiece_ae_activePole hH hLE hlam hLam A c J s T P hP n)]

/-- On an interior physical pole, the single-interval union kernel is the original strip Green. -/
theorem visitOuterGreen_eq_strip
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (J : Interval) (s T : ℝ) (P : Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T P =
      stripGreen hH hLE hlam hLam A J T
        ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩ := by
  classical
  have hp : P ∈ visitPoleSet J.toFiniteUnion s T := by
    exact ⟨hP.1, hP.2.1, by simpa only [Interval.toFiniteUnion_carrier] using hP.2.2⟩
  change (if ht : P ∈ visitPoleSet J.toFiniteUnion s T then
    finiteUnionGreen hH hLE hlam hLam A J.toFiniteUnion T
      (visitPoleInclusion _ s T ⟨P, ht⟩) else 0) = _
  rw [dite_eq_left hp]
  rfl

/-- Actual active Green mixtures are supported in the open active velocity interval. -/
theorem visitActiveGreenMixture_ae_active
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono fun q hq =>
        ((visitActiveUnion_carrier c J).le hq).1
  · simp

section
variable (hT : s < T) (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ)
include hT hP

/-- The partial sum of actual active Green masses has the source's velocity capacity bound. -/
theorem visitActiveGreen_partial_capacity :
    ∑ n ∈ Finset.range N,
      ((visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hH hLE hlam hLam A c J s T P n) univ).toReal ≤
          (J.hi - J.lo) / lam * (3 * c.r / 2) := by
  let gm := fun n => visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
    visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let U : Set Point := {p | p.velocity 0 ∈ c.active}
  have hU : MeasurableSet U :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have heq : ∀ n, gm n univ = gm n U := by
    intro n
    have hr := Measure.restrict_eq_self_of_ae_mem
      (visitActiveGreenMixture_ae_active hH hLE hlam hLam A c J s T
        (visitEntrancePiece hH hLE hlam hLam A c J s T P n))
    have hh := congrArg (fun m : Measure Point => m univ) hr
    change (gm n).restrict U univ = gm n univ at hh
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
    exact hh.symm
  have hm := visitActiveGreen_partial_le hH hLE hlam hLam A c J s T hT P hP N U
  rw [visitOuterGreen_eq_strip hH hLE hlam hLam A J s T P hP] at hm
  have hc := strip_capacity hH hLE hlam hLam A J T
    ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩ (visitActiveInterval c)
  have hw : (visitActiveInterval c).hi - (visitActiveInterval c).lo = 3 * c.r / 2 := by
    dsimp only [visitActiveInterval]
    ring
  rw [hw] at hc
  have hnon : 0 ≤ (J.hi - J.lo) / lam * (3 * c.r / 2) :=
    mul_nonneg (div_nonneg (sub_pos.mpr J.ordered).le hlam.le)
      (div_nonneg (mul_nonneg (by norm_num) c.positive.le) (by norm_num))
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans hc)
  rw [ENNReal.toReal_ofReal hnon, visit_partial_real_mass _ N U hU] at hb
  convert hb using 1
  exact Finset.sum_congr rfl (fun n _ => congrArg ENNReal.toReal (heq n))

/-- The actual finite entrance count satisfies the quadratic source estimate. -/
theorem visitCount_partial_quadratic_bound :
    5 / 16 * c.r ^ 2 *
      ((∑ n ∈ Finset.range N, visitEntrancePiece hH hLE hlam hLam A c J s T P n) univ).toReal ≤
        9 / 16 * c.r ^ 2 + 6 * Lam / lam * ((J.hi - J.lo) / 2) * c.r := by
  have h := visitQuadratic_partial_mass_bound hH hLE hlam hLam A c J s T P hP N
  have he := visitRetainedExit_partial_real_mass_le_one hH hLE hlam hLam A c J s T hT P hP N
  have hg := visitActiveGreen_partial_capacity hH hLE hlam hLam A c J s T hT P hP N
  dsimp only at h he hg
  have hh := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left hg (by linarith)))
  rw [visit_partial_real_mass _ N univ MeasurableSet.univ]
  convert hh using 1 <;> ring

end

/-- One ellipticity constant bounds the genuine full visit count in every bounded outer strip. -/
theorem exists_visitCount_mass_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
        (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (_hT : s < T)
        (P : Point) (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier),
        Measure.sum (visitEntrancePiece hH hLE hlam hLam A c J s T P) univ ≤
          ENNReal.ofReal (C * (1 + ((J.hi - J.lo) / 2) / c.r)) := by
  obtain ⟨C, hC, hc⟩ := exists_visit_mass_arithmetic_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro hH hLE A c J s T hT P hP
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  have hw := sub_pos.mpr J.ordered
  have hr := c.positive
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) (by positivity)).mpr
  exact hc ((J.hi - J.lo) / 2) c.r _ (by linarith [J.ordered]) c.positive
    (visitCount_partial_quadratic_bound hH hLE hlam hLam A c J s T hT P hP N)

/-- The actual full entrance count is finite, without assuming its finiteness in the proof. -/
theorem visitCount_isFiniteMeasure (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    IsFiniteMeasure (Measure.sum (visitEntrancePiece hH hLE hlam hLam A c J s T P)) := by
  obtain ⟨C, _, hc⟩ := exists_visitCount_mass_constant hlam hLam
  exact ⟨(hc hH hLE A c J s T hT P hP).trans_lt ENNReal.ofReal_lt_top⟩
end

section
open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory Filter
open scoped Topology
/-- Restriction distributes over every finite measure sum. -/
theorem visit_restrict_finset_sum (mu : ℕ → Measure Point) (N : ℕ) (B : Set Point) :
    (∑ n ∈ Finset.range N, mu n).restrict B = ∑ n ∈ Finset.range N, (mu n).restrict B :=
  map_sum (Measure.restrictₗ B) mu (Finset.range N)

section
variable (hT : s < T) (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
include hT hP

/-- The genuine outer Green continuation tends to zero for the actual entrance recursion. -/
theorem visitOuterGreen_remainder_tendsto_zero :
    Tendsto (fun n => (visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ
      visitEntrancePiece hH hLE hlam hLam A c J s T P n) univ) atTop (𝓝 0) := by
  let := visitCount_isFiniteMeasure hH hLE hlam hLam A c J s T hT P hP
  exact visit_green_mixture_remainder_tendsto_zero hH hLE hlam hLam A J.toFiniteUnion s T _

/-- The actual outer core occupation is exactly the sum of its active visit occupations. -/
theorem visitOuterGreen_core_identity :
    (visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T P).restrict
      {q | q.velocity 0 ∈ c.core} =
    Measure.sum (fun n => (visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J)
      s T ∘ₘ visitEntrancePiece hH hLE hlam hLam A c J s T P n).restrict
        {q | q.velocity 0 ∈ c.core}) := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  let GA := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let GW := visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T
  let GO := visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T
  let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P
  let beta := visitOutgoingPiece hH hLE hlam hLam A c J s T P
  have hi : (visitInitialGreen P (visitEntranceInterval c) GW).restrict C = 0 := by
    classical
    unfold visitInitialGreen
    split
    · exact Measure.restrict_zero C
    · exact Measure.restrict_eq_zero.mpr
        (visitWaitingGreenKernel_core_zero hH hLE hlam hLam A c J s T P)
  have hw (n : ℕ) : (GW ∘ₘ beta n).restrict C = 0 :=
    Measure.restrict_eq_zero.mpr
      (visitWaitingGreenMixture_core_zero hH hLE hlam hLam A c J s T (beta n))
  apply measure_eq_sum_of_remainder_mass_tendsto_zero _ _
    (fun n => (GO ∘ₘ gamma n).restrict C)
  · intro N
    have h := congrArg (fun m : Measure Point => m.restrict C)
      (visitAlternating_green hH hLE hlam hLam A c J s T hT P hP N)
    change (GO P).restrict C =
      (visitInitialGreen P (visitEntranceInterval c) GW +
        ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N).restrict C at h
    simpa only [Measure.restrict_add, visit_restrict_finset_sum, hi, hw,
      add_zero, zero_add] using h
  · have hz := visitOuterGreen_remainder_tendsto_zero hH hLE hlam hLam A c J s T hT P hP
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le) (fun n => Measure.restrict_le_self univ)
end

end

section
open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
/-- Each actual clipped active Green kernel is bounded by the full all-time active-strip kernel. -/
theorem visitActiveGreenKernel_le_allTime (p : Point) :
    visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T p ≤
      coreAllTimeGreenKernel hH hLE hlam hLam A c p := by
  classical
  by_cases hp : p ∈ visitPoleSet (visitActiveUnion c J) s T
  · have hv : p.velocity 0 ∈ c.active :=
      ((visitActiveUnion_carrier c J).le hp.2.2).1
    let H := visitActiveUnion c J
    let e := visitPoleInclusion H s T ⟨p, hp⟩
    let i := finiteUnionPoleIndex H T e
    have hsub : (H.component i).carrier ⊆ (visitActiveInterval c).carrier := by
      intro v hv'
      exact ((visitActiveUnion_carrier c J).le (H.component_subset i hv')).1
    have h := stripGreen_mono hH hLE hlam hLam A (H.component i) (visitActiveInterval c)
      hsub T ⊤ le_top (finiteUnionComponentPole H T e)
    change (if ht : p ∈ visitPoleSet H s T then
      finiteUnionGreen hH hLE hlam hLam A H T (visitPoleInclusion H s T ⟨p, ht⟩) else 0) ≤
        (if ht : p.velocity 0 ∈ c.active then
          stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤
            (coreAllTimePole c ⟨p, ht⟩) else 0)
    rw [dite_eq_left hp, dite_eq_left hv]
    exact h
  · change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then _ else 0) ≤ _
    rw [dite_eq_right hp]
    intro B
    exact zero_le

/-- The genuine active Green mixture is bounded by its all-time active-strip extension. -/
theorem visitActiveGreenMixture_le_allTime (mu : Measure Point) :
    visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu ≤
      coreAllTimeGreenMeasure hH hLE hlam hLam A c mu := by
  unfold coreAllTimeGreenMeasure
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  exact lintegral_mono (fun p => visitActiveGreenKernel_le_allTime hH hLE hlam hLam A c J s T p B)

/-- Core occupation is dominated by the actual all-time Green measure of the full visit count. -/
theorem visitOuterGreen_core_domination (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    (visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T P).restrict
      {q | q.velocity 0 ∈ c.core} ≤
    (coreAllTimeGreenMeasure hH hLE hlam hLam A c
      (Measure.sum (visitEntrancePiece hH hLE hlam hLam A c J s T P))).restrict
        {q | q.velocity 0 ∈ c.core} := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  have hC : MeasurableSet C :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  rw [visitOuterGreen_core_identity hH hLE hlam hLam A c J s T hT P hP]
  unfold coreAllTimeGreenMeasure
  rw [Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.restrict_sum _ hC]
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum
  intro n
  exact Measure.restrict_mono_measure
    (visitActiveGreenMixture_le_allTime hH hLE hlam hLam A c J s T
      (visitEntrancePiece hH hLE hlam hLam A c J s T P n)) C B
end

section
open Set MeasureTheory HypoellipticAleksandrov
/-- A forward-cylinder start has the literal strict physical pole support used by visits. -/
theorem visitCylinderStart_mem (Z0 : Point) (R : ℝ) (hR : 0 < R) (P : Point)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    Z0.time < P.time ∧ P.time < Z0.time + R ^ 2 ∧
      P.velocity 0 ∈ (capacityCylinderInterval Z0 R hR).carrier :=
  ⟨hP.1, hP.2.1, (capacityCylinderPole Z0 P R hR hP).2.2⟩

/-- The actual cylinder counting measure is finite. -/
theorem visitStartsQ_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (hP : P ∈ forwardCylinder Z0 R hR) :
    IsFiniteMeasure (visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP) :=
  visitCount_isFiniteMeasure hH hLE hlam hLam A c (capacityCylinderInterval Z0 R hR)
    Z0.time (Z0.time + R ^ 2) (by nlinarith [sq_pos_of_pos hR]) P
      (visitCylinderStart_mem Z0 R hR P hP)

/-- One ellipticity constant bounds every actual cylinder count by `C * (1 + R / r)`. -/
theorem exists_visitStartsQ_mass_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
        (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
        (P : Point) (hP : P ∈ forwardCylinder Z0 R hR),
        visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP univ ≤
          ENNReal.ofReal (C * (1 + R / c.r)) := by
  obtain ⟨C, hC, hc⟩ := exists_visitCount_mass_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro hH hLE A c Z0 R hR P hP
  have h := hc hH hLE A c (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2)
    (by nlinarith [sq_pos_of_pos hR]) P (visitCylinderStart_mem Z0 R hR P hP)
  have hw : ((capacityCylinderInterval Z0 R hR).hi -
      (capacityCylinderInterval Z0 R hR).lo) / 2 = R := by
    dsimp only [capacityCylinderInterval]
    ring
  simpa only [hw, visitStartsQ] using h
end

section
open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory Filter
open scoped Topology
/-- The original cylinder strip Green is dominated on the core by the actual visit Green measure. -/
theorem core_green_le_visitGreen
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (hP : P ∈ forwardCylinder Z0 R hR) :
    (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict
        {q | q.velocity 0 ∈ c.core} ≤
    (coreAllTimeGreenMeasure hH hLE hlam hLam A c
      (visitStartsQ hH hLE hlam hLam A c Z0 R hR P hP)).restrict
        {q | q.velocity 0 ∈ c.core} := by
  have hp := visitCylinderStart_mem Z0 R hR P hP
  have hd := visitOuterGreen_core_domination hH hLE hlam hLam A c
    (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2)
    (by nlinarith [sq_pos_of_pos hR]) P hp
  rw [visitOuterGreen_eq_strip hH hLE hlam hLam A _ _ _ P hp] at hd
  exact hd
end

section
open Set MeasureTheory
section
variable (a r : ℝ) (hr : 0 < r)
include a hr

/-- A translated cutoff with inner radius three quarters of the interval length. -/
def visitTimeCutoff (t : ℝ) : ℝ :=
  reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity) (t - (a + r ^ 2 / 2))

/-- The time cutoff is smooth and lies between zero and one. -/
theorem visitTimeCutoff_properties :
    ContDiff ℝ (⊤ : ℕ∞) (visitTimeCutoff a r hr) ∧
      (∀ t, 0 ≤ visitTimeCutoff a r hr t ∧ visitTimeCutoff a r hr t ≤ 1) :=
  ⟨(reconstructionPositionBump _ _).contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => ⟨(reconstructionPositionBump _ _).nonneg,
      (reconstructionPositionBump _ _).le_one⟩⟩

/-- It equals one on the whole closed interval, including a possible initial atom. -/
theorem visitTimeCutoff_eq_one {t : ℝ}
    (ht : t ∈ Icc a (a + r ^ 2)) : visitTimeCutoff a r hr t = 1 := by
  apply (reconstructionPositionBump _ _).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |t - (a + r ^ 2 / 2)| ≤ 3 * r ^ 2 / 4
  apply abs_le.mpr
  constructor <;> nlinarith [ht.1, ht.2, sq_nonneg r]

/-- Its nonzero support is confined to an interval of length three r squared. -/
theorem visitTimeCutoff_support :
    Function.support (visitTimeCutoff a r hr) ⊆ Ioo (a - r ^ 2) (a + 2 * r ^ 2) := by
  intro t ht
  have hb : t - (a + r ^ 2 / 2) ∈
      Function.support (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)) := ht
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hb
  change |t - (a + r ^ 2 / 2)| < 2 * (3 * r ^ 2 / 4) at hb
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  constructor <;> linarith

end

/-- A single constant controls the derivative of every rescaled time cutoff. -/
theorem visitTimeCutoff_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (a r : ℝ) (hr : 0 < r) (t : ℝ),
      |deriv (visitTimeCutoff a r hr) t| ≤ D / r ^ 2 := by
  obtain ⟨D, hD, hd⟩ := reconstructionUnitBump_properties.2.2.2
  refine ⟨4 * D / 3, by positivity, ?_⟩
  intro a r hr t
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity) : ℝ → ℝ) :=
    (reconstructionPositionBump _ _).contDiff
  have hc := (hs.differentiable (by norm_num) (t - (a + r ^ 2 / 2))).hasDerivAt.comp t
    ((hasDerivAt_id t).sub_const (a + r ^ 2 / 2))
  have he : deriv (visitTimeCutoff a r hr) t =
      deriv (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity))
        (t - (a + r ^ 2 / 2)) := by
    have hf : visitTimeCutoff a r hr = fun x =>
        reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)
          (x - (a + r ^ 2 / 2)) := rfl
    rw [hf]
    simpa only [id_eq, mul_one, Function.comp_def] using hc.deriv
  rw [he]
  have hb := reconstructionPositionBump_deriv_bound (3 * r ^ 2 / 4) (by positivity)
    D hd (t - (a + r ^ 2 / 2))
  convert hb using 1
  field_simp

section
variable (a r : ℝ) (hr : 0 < r)

/-- The closed support has the same length-three bounding interval. -/
theorem visitTimeCutoff_tsupport :
    tsupport (visitTimeCutoff a r hr) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) := by
  have h := closure_mono (visitTimeCutoff_support a r hr)
  have ho : a - r ^ 2 < a + 2 * r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  rwa [closure_Ioo ho.ne] at h

/-- The cutoff derivative vanishes outside the same closed time window. -/
theorem visitTimeCutoff_deriv_tsupport :
    tsupport (deriv (visitTimeCutoff a r hr)) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) :=
  tsupport_deriv_subset.trans (visitTimeCutoff_tsupport a r hr)
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
section
variable (c : Clock) (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
include heta

/-- The time-localized quadratic has exactly the source transport-diffusion operator. -/
theorem visitTimeQuadratic_operator (a : ℝ → ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => eta q.time * visitQuadratic c (q.velocity 0)) p =
      deriv eta p.time * visitQuadratic c (p.velocity 0) -
        2 * a (p.position 0) (p.velocity 0) * eta p.time := by
  have htime : deriv (fun t => eta t * visitQuadratic c (p.velocity 0)) p.time =
      deriv eta p.time * visitQuadratic c (p.velocity 0) :=
    ((heta.differentiable (by norm_num) p.time).hasDerivAt.mul_const _).deriv
  have hquad (v : ℝ) : HasDerivAt (visitQuadratic c) (-2 * (v - c.vbar)) v := by
    have h := ((visitQuadratic_smooth c).differentiable (by norm_num) v).hasDerivAt
    rwa [visitQuadratic_deriv] at h
  have hfirst :=
    funext fun v => ((hquad v).const_mul (eta p.time)).deriv
  have hsecond : deriv (deriv (fun v => eta p.time * visitQuadratic c v)) (p.velocity 0) =
      eta p.time * (-2) := by
    rw [hfirst]
    have hh := ((hasDerivAt_id (p.velocity 0)).sub_const c.vbar).const_mul (-2)
    simpa only [id_eq, mul_one] using (hh.const_mul (eta p.time)).deriv
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative, htime, deriv_const, mul_zero, add_zero, hsecond]
  ring

/-- Raw physical smoothness of the time-localized quadratic. -/
theorem visitTimeQuadratic_smooth :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => eta q.time * visitQuadratic c (q.velocity 0)) ∘
        (KineticPoint.equivProd 1).symm) :=
  (heta.comp contDiff_fst).mul (capacity_velocity_smooth (visitQuadratic_smooth c))
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
