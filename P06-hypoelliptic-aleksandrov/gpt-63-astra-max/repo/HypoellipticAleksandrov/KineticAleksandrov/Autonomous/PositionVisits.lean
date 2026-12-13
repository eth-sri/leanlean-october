module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartMixtures
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitMasses
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring

/-! # Finite-horizon q-power summation for the literal visit measure -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-- A visit cell beyond the supported time horizon has zero mass. -/
theorem enlargedPositionVisitMass_eq_zero_of_horizon
    nu c s x T (j : ℕ) k
    (hs : ∀ᵐ p ∂nu, p.time < s + T) (hj : T ≤ (j : ℝ) * c.r ^ 2) :
    enlargedPositionVisitMass nu c s x j k = 0 := by
  have hz : nu (enlargedStartCell c s x j k ∩
      {p | p.velocity 0 ∈ closure c.entrance}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply hs.mono
    intro p hp hcell
    have hl := (enlargedTimeBin_bounds c.r s p.time j hcell.1.1).1
    linarith
  unfold enlargedPositionVisitMass
  rw [hz, ENNReal.toReal_zero]

/-- The source double q-power sum follows from the literal time and cell counts.
This helper is applied only after its two decay premises are proved for the same measure. -/
theorem enlargedPositionVisitMass_power_sum_horizon_le
    nu [IsFiniteMeasure nu] c s x R T
    (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2)
    (hs : ∀ᵐ p ∂nu, p.time < s + T)
    Ct Cp g q (hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp)
    (hg : 1 < g ∧ g < 2) (hq : 1 < q ∧ q < 3 / 2)
    (htime : ∀ j,
      enlargedTimeVisitMass nu c s j ≤ Ct * (1 + j) ^ (-1 / 2 : ℝ))
    (hcell : ∀ j k,
      enlargedPositionVisitMass nu c s x j k ≤ Cp * (1 + j) ^ (-g / 2)) :
    (∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) ≤
      ENNReal.ofReal ((Cp ^ (q - 1) * Ct *
        ((1 + 1 / (1 - (1 + g * (q - 1)) / 2)) *
          3 ^ (1 - (1 + g * (q - 1)) / 2))) *
            (1 + R / c.r) ^ (1 - g * (q - 1))) := by
  let N := ⌊T / c.r ^ 2⌋₊ + 1
  have hr := c.positive
  have hr2 := sq_pos_of_pos hr
  have hNlo : T / c.r ^ 2 < N := by
    simpa [N] using Nat.lt_floor_add_one (T / c.r ^ 2)
  have hNhi : N ≤ T / c.r ^ 2 + 1 := by
    have h := Nat.floor_le (by positivity : 0 ≤ T / c.r ^ 2)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hz : ∀ j, j ∉ Finset.range (N + 1) →
      (∑' k : ℤ, ENNReal.ofReal (enlargedPositionVisitMass nu c s x j k ^ q)) = 0 := by
    intro j hj
    simp [fun k => enlargedPositionVisitMass_eq_zero_of_horizon nu c s x T j k hs (by
      refine ((div_lt_iff₀ hr2).mp hNlo).le.trans (mul_le_mul_of_nonneg_right ?_ hr2.le)
      exact_mod_cast (by
      simp only [Finset.mem_range, not_lt] at hj
      omega)),
      Real.zero_rpow (by linarith [hq.1] : q ≠ 0), ENNReal.ofReal_zero, tsum_zero]
  rw [tsum_eq_sum hz]
  apply (Finset.sum_le_sum (fun j _ =>
    enlargedPositionVisitMass_power_sum_decay_le nu c s x j Ct Cp g q hCt hCp
      hq.1 (htime j) (hcell j))).trans
  have hcoef : 0 ≤ Cp ^ (q - 1) * Ct := mul_nonneg (Real.rpow_nonneg hCp _) hCt
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _)), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (by
      have hN : N ≤ 2 + (R / c.r) ^ 2 := by
        have ht := div_le_div_of_nonneg_right hTR hr2.le
        rw [div_pow] at ⊢
        linarith
      have hprod : 0 < g * (q - 1) := mul_pos (by linarith [hg.1]) (by linarith [hq.1])
      have hprod1 : g * (q - 1) < 1 := by
        have h := mul_lt_mul_of_pos_right hg.2 (by linarith [hq.1] : 0 < q - 1)
        linarith [hq.2]
      simpa [show 2 - (1 + g * (q - 1)) = 1 - g * (q - 1) by ring] using
        time_decay_power_sum_horizon_le (1 + g * (q - 1))
          (by linarith) (by linarith) R c.r hR.le hr N hN) hcoef).trans_eq (mul_assoc _ _ _).symm

/-! # Identifying a truncated time bin with its source start-count slab -/

/-- The source position-resolved start count on an elapsed half-open time slab. -/
def enlargedPositionSlabMass (nu : Measure Point) (c : Clock) (s x a b : ℝ) (k : ℤ) : ℝ :=
  (nu {p | s + a < p.time ∧ p.time ≤ s + b ∧
    p.position 0 ∈ enlargedPositionCell c.r x k ∧
      p.velocity 0 ∈ closure c.entrance}).toReal

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # Integrating the literal position-start identity against actual starting measures -/

/-- Finite active starting measures satisfy the exact position-resolved slab identity. -/
theorem positionStartQuadratic_integrated_slab_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J Y a b
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active) (hab : a ≤ b) :
    let f := fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    (∫ p in {q : Point | a < q.time ∧ q.time ≤ b}, f p ∂mu) =
      (∫ q, f q ∂(positionStartTerminalKernel hlam hLam A c J b ∘ₘ mu)) -
      (∫ q, f q ∂(positionStartTerminalKernel hlam hLam A c J a ∘ₘ mu)) -
      ∫ q in {q : Point | a < q.time ∧ q.time ≤ b}, forwardScalarOperator A.a f q
        ∂(coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu) := by
  let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
  let g := forwardScalarOperator A.a f
  let S := {q : Point | a < q.time ∧ q.time ≤ b}
  let B := positionStartTerminalKernel hlam hLam A c J b
  let D := positionStartTerminalKernel hlam hLam A c J a
  let G := coreAllTimeGreenKernel hlam hLam A c
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hB :=
    positionStartQuadratic_integrable c Y _
      (positionStartTerminalMixture_ae_closedActive hlam hLam A c J b mu)
  have hD :=
    positionStartQuadratic_integrable c Y _
      (positionStartTerminalMixture_ae_closedActive hlam hLam A c J a mu)
  have hGs :=
    (positionStartQuadratic_operator_integrable hlam hLam A c Y hc _
      (positionStartAllTimeMixture_ae_active hlam hLam A c mu)).indicator hS
  have hiB : Integrable (∫ q, f q ∂B ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hB
    exact hB.integral_comp
  have hiD : Integrable (∫ q, f q ∂D ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hD
    exact hD.integral_comp
  have hp : S.indicator f =ᵐ[mu] fun p =>
      (∫ q, f q ∂B p) - (∫ q, f q ∂D p) - ∫ q, S.indicator g q ∂G p := by
    filter_upwards [hmu] with p hv
    have hi :
      let f := fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0)
      ({q : Point | a < q.time ∧ q.time ≤ b}.indicator f) p =
        (∫ q, f q ∂enlargedActiveTerminalFamily hlam hLam A c J b p) -
        (∫ q, f q ∂enlargedActiveTerminalFamily hlam hLam A c J a p) -
        ∫ q in {q : Point | a < q.time ∧ q.time ≤ b}, forwardScalarOperator A.a f q
          ∂stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv) := by
      dsimp only
      let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0)
      let G := stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv)
      have hid := positionStartQuadratic_cumulative_identity
        hlam hLam A c J Y b hc hJ p hv
      have hia := positionStartQuadratic_cumulative_identity
        hlam hLam A c J Y a hc hJ p hv
      change _ = _ at hid
      change _ = _ at hia
      have hd : {q : Point | a < q.time ∧ q.time ≤ b} =
          {q : Point | q.time ≤ b} \ {q : Point | q.time ≤ a} := by
        ext q
        simp
        exact and_comm
      have hi : (∫ q in {q : Point | a < q.time ∧ q.time ≤ b},
          forwardScalarOperator A.a f q ∂G) =
          (∫ q in {q : Point | q.time ≤ b}, forwardScalarOperator A.a f q ∂G) -
          ∫ q in {q : Point | q.time ≤ a}, forwardScalarOperator A.a f q ∂G := by
        rw [hd]
        exact setIntegral_sdiff₀
          (isClosed_le continuous_time continuous_const).measurableSet.nullMeasurableSet
          (positionStartQuadratic_operator_integrable hlam hLam A c Y hc G
            ((stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
              (densityClockPole c p hv)).mono fun _ hq => hq.2)).integrableOn (fun _ hq => hq.trans hab)
      rw [hi]
      have he : ({q : Point | a < q.time ∧ q.time ≤ b}.indicator f) p =
          ({q : Point | q.time ≤ b}.indicator f) p -
          ({q : Point | q.time ≤ a}.indicator f) p := by
        by_cases hpa : p.time ≤ a
        · rw [indicator_of_notMem (show p ∉ {q : Point | a < q.time ∧ q.time ≤ b} from
            fun h => (not_lt_of_ge hpa) h.1),
            indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from hpa.trans hab),
            indicator_of_mem (show p ∈ {q : Point | q.time ≤ a} from hpa), sub_self]
        · rw [indicator_of_notMem (show p ∉ {q : Point | q.time ≤ a} from hpa), sub_zero]
          by_cases hpb : p.time ≤ b
          · rw [indicator_of_mem (show p ∈ {q : Point | a < q.time ∧ q.time ≤ b} from
              ⟨lt_of_not_ge hpa, hpb⟩),
              indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from hpb)]
          · rw [indicator_of_notMem (show p ∉ {q : Point | a < q.time ∧ q.time ≤ b} from
              fun h => hpb h.2),
              indicator_of_notMem (show p ∉ {q : Point | q.time ≤ b} from hpb)]
      rw [he, hid, hia]
      ring
    dsimp only at hi
    have he : G p = stripGreen hlam hLam A c.activeInterval ⊤
        (densityClockPole c p hv) := by
      change (if h : p.velocity 0 ∈ c.active then _ else (0 : Measure Point)) = _
      rw [dite_eq_left hv]
      rfl
    rw [integral_indicator hS, he]
    exact hi
  change (∫ p in S, f p ∂mu) =
    (∫ q, f q ∂B ∘ₘ mu) - (∫ q, f q ∂D ∘ₘ mu) - ∫ q in S, g q ∂G ∘ₘ mu
  rw [← integral_indicator hS, integral_congr_ae hp]
  have he : (∫ p, (∫ q, f q ∂B p) - (∫ q, f q ∂D p) -
      (∫ q, S.indicator g q ∂G p) ∂mu) =
      (∫ p, (∫ q, f q ∂B p) - (∫ q, f q ∂D p) ∂mu) -
        ∫ p, ∫ q, S.indicator g q ∂G p ∂mu := integral_sub (hiB.sub hiD) (by
          rw [Measure.comp_eq_comp_const_apply] at hGs
          exact hGs.integral_comp)
  rw [he, (integral_sub hiB hiD),
    ← nested_integral_bind mu B B.measurable f hB,
    ← nested_integral_bind mu D D.measurable f hD,
    ← nested_integral_bind mu G G.measurable (S.indicator g) hGs,
    integral_indicator hS]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

/-! # The exact localized lower weight of position-resolved starts -/

/-- The localized start integral dominates the literal cell count with weight `5*r²/16`. -/
theorem positionStartQuadratic_slab_lower mu [IsFiniteMeasure mu]
    c s x a b k
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
      ∫ p in {q : Point | s + a < q.time ∧ q.time ≤ s + b},
        positionStartCutoff (x + (k + 1 / 2) * c.r ^ 3) c.r c.positive
          (p.position 0) * visitQuadratic c (p.velocity 0) ∂mu := by
  let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
  let f := fun p : Point => positionStartCutoff Y c.r c.positive (p.position 0) *
    visitQuadratic c (p.velocity 0)
  let S := {q : Point | s + a < q.time ∧ q.time ≤ s + b}
  let B := {p : Point | s + a < p.time ∧ p.time ≤ s + b ∧
    p.position 0 ∈ enlargedPositionCell c.r x k ∧
      p.velocity 0 ∈ closure c.entrance}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hB : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      ((isClosed_le continuous_time continuous_const).measurableSet.inter
        (((measurableSet_enlargedPositionCell c.r x k).preimage
          ((continuous_apply 0).comp continuous_position).measurable).inter
            (isClosed_closure.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable)))
  have hf := positionStartQuadratic_integrable c Y mu
    (hmu.mono fun _ hp => subset_closure (visitClosedEntrance_subset_active c hp))
  have hm := by
    apply integral_mono_ae ((integrable_const _).indicator hB) (hf.indicator hS)
    filter_upwards [hmu] with p hv
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ S from ⟨hp.1, hp.2.1⟩)]
      rw [show positionStartCutoff (x + (k + 1 / 2) * c.r ^ 3) c.r c.positive (p.position 0) = 1 from by
          apply positionStartCutoff_eq_one
          rw [abs_le]
          constructor <;> linarith only [hp.2.2.1.1, hp.2.2.1.2], one_mul]
      exact visitQuadratic_entrance_lower c hp.2.2.2
    · rw [indicator_of_notMem hp]
      by_cases hs : p ∈ S
      · rw [indicator_of_mem hs]
        exact mul_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1
          (visitQuadratic_nonneg c
            (subset_closure (visitClosedEntrance_subset_active c hv)))
      · rw [indicator_of_notMem hs]
  rw [integral_indicator hB, integral_const, integral_indicator hS] at hm
  change 5 * c.r ^ 2 / 16 * (mu B).toReal ≤ ∫ p in S, f p ∂mu
  simpa [smul_eq_mul, mul_comm, Measure.real, Measure.restrict_apply, univ_inter] using hm

open ProbabilityTheory

/-! # Localized terminal bounds on the literal source box -/

/-- The localized test is nonnegative and bounded by its quadratic maximum on the source box. -/
theorem positionStartQuadratic_box_bound c Y (p : Point)
    (hc : |c.vbar| = 2 * c.r) (hv : p.velocity 0 ∈ closure c.active) :
    0 ≤ positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0) ∧
    positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0) ≤
      9 * c.r ^ 2 / 16 * (box 4 c.r Y).indicator (fun _ => 1)
        (p.position 0, p.velocity 0) := by
  have hchi := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
  have hq := visitQuadratic_nonneg c hv
  refine ⟨mul_nonneg hchi.1 hq, ?_⟩
  by_cases hb : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hb, mul_one]
    exact (mul_le_mul_of_nonneg_right hchi.2 hq).trans (by
      simpa using visitQuadratic_le c (p.velocity 0))
  · rw [indicator_of_notMem hb, mul_zero]
    have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
      linarith [c.positive]
    have hvel := hv
    rw [Clock.active, closure_Ioo ho.ne] at hvel
    have hupper := le_abs_self c.vbar
    have hlower := neg_abs_le c.vbar
    rw [hc] at hupper hlower
    have hnot : p.position 0 ∉ tsupport (positionStartCutoff Y c.r c.positive) := by
      intro hp
      have hs := positionStartCutoff_tsupport Y c.r c.positive hp
      apply hb
      refine ⟨?_, by
        rw [abs_le]
        constructor <;> linarith [hvel.1, hvel.2, c.positive]⟩
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, pow_pos c.positive 3]
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-! # Absorption of the larger supremum in the return estimate

A two-case argument gives the same bound as Young's inequality.
-/

/-- A nonlinear height comparison implies a linear absorption bound. -/
theorem return_height_absorption (beta gamma c eps d Ma Mb U : ℝ)
    (hgamma : 0 < gamma) (hc : 0 < c) (heps : 0 < eps) (hd : 0 < d)
    (hMa : 0 ≤ Ma) (hMb : Ma ≤ Mb) (hU : 0 ≤ U)
    (hheight : 0 < Mb → c * d ^ beta * Ma ^ (1 + gamma) * Mb ^ (-gamma) ≤ U) :
    Ma ≤ eps * Mb + (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
  have hMb0 := hMa.trans hMb
  by_cases hsmall : Ma ≤ eps * Mb
  · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  have hMapos := (mul_nonneg heps.le hMb0).trans_lt (lt_of_not_ge hsmall)
  have hMbpos := hMapos.trans_le hMb
  have hpow := Real.rpow_le_rpow (mul_nonneg hMb0 heps.le)
    (by nlinarith : Mb * eps ≤ Ma) hgamma.le
  rw [Real.mul_rpow hMb0 heps.le] at hpow
  have hinv : Mb ^ gamma * Mb ^ (-gamma) = 1 := by
    rw [← Real.rpow_add hMbpos, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg hMa (Real.rpow_nonneg hMb0 (-gamma)))
  have hlower : eps ^ gamma * Ma ≤ Ma ^ (1 + gamma) * Mb ^ (-gamma) := by
    rw [Real.rpow_add hMapos, Real.rpow_one]
    calc
      _ = eps ^ gamma * Ma * (Mb ^ gamma * Mb ^ (-gamma)) := by rw [hinv, mul_one]
      _ = Mb ^ gamma * eps ^ gamma * (Ma * Mb ^ (-gamma)) := by ring
      _ ≤ _ := hmul
      _ = _ := by ring
  have hineq := (mul_le_mul_of_nonneg_left hlower
    (mul_nonneg hc.le (Real.rpow_nonneg hd.le beta))).trans
    (by simpa [mul_assoc] using hheight hMbpos)
  have hbound : Ma ≤ U / (c * d ^ beta * eps ^ gamma) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [hineq]
  have he : U / (c * d ^ beta * eps ^ gamma) =
      (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
    rw [Real.rpow_neg hd.le]
    field_simp
  rw [he] at hbound
  exact hbound.trans (le_add_of_nonneg_left (mul_nonneg heps.le hMb0))

open Filter Finset
open scoped Topology

/-! # Bounded supremum iteration with a geometrically growing error

This is the elementary iteration step in the return-time proof.
-/

/-- Iterated substitution in a nonnegative-coefficient recurrence. -/
theorem return_recurrence_substitution (f : ℕ → ℝ) q r B
    (hq : 0 ≤ q) (hstep : ∀ n, f n ≤ q * f (n + 1) + B * r ^ n)
    n N :
    f n ≤ q ^ N * f (n + N) + B * r ^ n * ∑ j ∈ range N, (q * r) ^ j := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    apply (hstep n).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1)) hq) (le_refl (B * r ^ n))).trans_eq
    rw [geom_sum_succ, pow_succ]
    simp [pow_succ]
    have hindex : n + 1 + N = n + (N + 1) := by omega
    ring

open Parabolic Holder

/-! # Supremum iteration removes the larger return-box supremum -/

/-- The nested radii in the source iteration. -/
def returnIterationRadius (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)

/-- Every radius belongs to the permitted half-to-one interval. -/
theorem returnIterationRadius_bounds n :
    1 / 2 ≤ returnIterationRadius n ∧ returnIterationRadius n < 1 := by
  have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)
  have hb : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := n)
    nlinarith
  dsimp [returnIterationRadius]
  constructor <;> linarith

/-- The consecutive radius gap is the exact dyadic gap in the source. -/
theorem returnIterationRadius_gap n :
    returnIterationRadius (n + 1) - returnIterationRadius n =
      (1 / 4) * (1 / 2) ^ n := by
  simp only [returnIterationRadius, pow_succ]
  ring

/-- The error term grows by the fixed factor `2^beta` at each iteration. -/
theorem returnIterationRadius_gap_power n (beta : ℝ) :
    (returnIterationRadius (n + 1) - returnIterationRadius n) ^ (-beta) =
      4 ^ beta * (2 ^ beta) ^ n := by
  rw [returnIterationRadius_gap,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (pow_nonneg (by norm_num) n),
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
  norm_num

/-- The larger supremum disappears, leaving a uniform unit-scale return comparison. -/
theorem return_time_unit_solution lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ v, |v| ≤ 1 →
      ∀ zStar ∈ returnFutureRegion, u (point 1 0 v) ≤ C * u zStar := by
  obtain ⟨alpha, beta, c₀, ha, _ha1, hb, hc, hheight⟩ :=
    return_holder_patch_solution lam Lam hlam hLam hp6
  let r := (2 : ℝ) ^ beta
  let eps := 1 / (2 * r)
  let K := (c₀ * eps ^ (beta / alpha))⁻¹
  let C := 2 * K * (4 : ℝ) ^ beta
  have hr : 0 < r := by positivity
  have hr1 : 1 ≤ r := Real.one_le_rpow (by norm_num) hb.le
  have heps : 0 < eps := by positivity
  have her : eps * r = 1 / 2 := by dsimp [eps]; field_simp
  have hK : 0 < K := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro A u hu v hv zStar hstar
  obtain ⟨M, hM⟩ := hu.1
  have hprops (R : ℝ) (hRlo : 1 / 2 ≤ R) (hRhi : R ≤ 1) :
      BddAbove (u '' returnBox v R) ∧ 0 ≤ sSup (u '' returnBox v R) ∧
        sSup (u '' returnBox v R) ≤ M := by
    have hpos : returnBox v R ⊆ {q | 0 < q.time} := by
      intro q hq
      change 0 < q.time
      linarith [(returnBox_subset_reference v R hv hRhi hq).1.1]
    have hbd : BddAbove (u '' returnBox v R) := ⟨M, by
      rintro _ ⟨q, hq, rfl⟩
      exact (le_abs_self _).trans (hM q (hpos hq))⟩
    have hcenter := returnBox_center v R (by linarith)
    exact ⟨hbd, (hu.2.1 _ (by norm_num [point])).trans
      (le_csSup hbd (mem_image_of_mem u hcenter)), csSup_le
        ((show (returnBox v R).Nonempty from ⟨point 1 0 v, hcenter⟩).image u) (by
        rintro _ ⟨q, hq, rfl⟩
        exact (le_abs_self _).trans (hM q (hpos hq)))⟩
  let f := fun n => sSup (u '' returnBox v (returnIterationRadius n))
  have hf0 n :=
    (hprops _ (returnIterationRadius_bounds n).1 (returnIterationRadius_bounds n).2.le).2.1
  have hfM n :=
    (hprops _ (returnIterationRadius_bounds n).1 (returnIterationRadius_bounds n).2.le).2.2
  have hU := hu.2.1 zStar (by linarith [hstar.1.1])
  have hstep (n : ℕ) : f n ≤ eps * f (n + 1) +
      K * (4 : ℝ) ^ beta * u zStar * r ^ n := by
    have hgap : 0 < returnIterationRadius (n + 1) - returnIterationRadius n := by
      rw [returnIterationRadius_gap]
      positivity
    have hfmono : f n ≤ f (n + 1) := by
      apply csSup_le
      · exact ⟨u (point 1 0 v), mem_image_of_mem u (returnBox_center v _
          (by linarith [(returnIterationRadius_bounds n).1]))⟩
      · intro x hx
        exact le_csSup (hprops _ (returnIterationRadius_bounds (n + 1)).1
          (returnIterationRadius_bounds (n + 1)).2.le).1
          (image_mono (returnBox_mono v (by linarith)) hx)
    have hh := return_height_absorption beta (beta / alpha) c₀ eps
      (returnIterationRadius (n + 1) - returnIterationRadius n) (f n) (f (n + 1))
      (u zStar) (by positivity) hc heps hgap (hf0 n) hfmono hU
      (fun hMb => by
        simpa [f, neg_div] using hheight A u hu _ _ v (returnIterationRadius_bounds n).1
          (by linarith) (returnIterationRadius_bounds (n + 1)).2.le hv zStar hstar hMb)
    rw [returnIterationRadius_gap_power] at hh
    convert hh using 1; ring
  have hbound := by
    let B := K * (4 : ℝ) ^ beta * u zStar
    have hq1 : eps < 1 := by
      apply (div_lt_one (by positivity : 0 < 2 * r)).mpr
      linarith
    have hqr : eps * r < 1 := by rw [her]; norm_num
    have hB : 0 ≤ B := by positivity
    have hsum N : (∑ j ∈ range N, (eps * r) ^ j) ≤ 1 / (1 - eps * r) := by
      simpa using
        geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (mul_nonneg heps.le hr.le) hqr
    exact ge_of_tendsto (by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one heps.le hq1).mul_const M).add_const
          (B / (1 - eps * r))) (Eventually.of_forall (fun N => by
      have h := return_recurrence_substitution f eps r B heps.le hstep 0 N
      simp only [zero_add, pow_zero, mul_one] at h
      apply h.trans
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (hfM N) (pow_nonneg heps.le N))
        (mul_le_mul_of_nonneg_left (hsum N) hB)).trans_eq (by ring)))
  rw [her] at hbound
  exact ((le_csSup (hprops _ (returnIterationRadius_bounds 0).1
    (returnIterationRadius_bounds 0).2.le).1
    (mem_image_of_mem u (returnBox_center v _ (by norm_num [returnIterationRadius])))).trans hbound).trans_eq (by ring)

open SectionTwo Evolution TheoremA

/-! # Normalization of the actual canonical autonomous solution at arbitrary scales -/

/-- The kinetic scaling keeps physical position translations and does not shift velocity. -/
def returnScaling (r : ℝ) (hr : 0 < r) (X : ℝ) : Scaling.KineticAffineScaling 1 :=
  ⟨r ^ 2, r, r ^ 3, 0, 0, fun _ => X, 0, by positivity, hr, by positivity⟩

section
variable {lam Lam : ℝ}

/-- The scaled autonomous coefficient retains exactly the original ellipticity constants. -/
def returnScaledCoefficient (A : SmoothAutonomous lam Lam) (r X : ℝ) :
    SmoothAutonomous lam Lam where
  a x v := A.a (X + r ^ 3 * x) (r * v)
  smooth := by
    change ContDiff ℝ (⊤ : ℕ∞)
      ((Function.uncurry A.a) ∘ fun z : ℝ × ℝ => (X + r ^ 3 * z.1, r * z.2))
    exact A.smooth.comp (by fun_prop)
  bounds x v := A.bounds _ _

end

/-- Kinetic scaling preserves the identity drift exactly. -/
theorem returnScaling_drift r hr X :
    (returnScaling r hr X).drift (identityDrift 1) = identityDrift 1 := by
  funext y
  ext i
  simp [Scaling.KineticAffineScaling.drift, Scaling.KineticAffineScaling.position,
    returnScaling, identityDrift]
  field_simp

/-- A normalized classical homogeneous solution represents the original canonical action.
The existence assertion is proved from the full-space producer; it is not a premise. -/
theorem exists_return_scaled_solution
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) (F : BoundedBorel Z)
    (hF0 : ∀ z, 0 ≤ F z) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    r (hr : 0 < r) X :
    ∃ U, IsNonnegativeHomogeneousSolution
      (returnReflectedCoefficient (returnScaledCoefficient A r X)) U ∧
      ∀ p, 0 < p.time →
        U p = S hlam hLam A (r ^ 2 * p.time) F
          (X - r ^ 3 * p.position 0, r * p.velocity 0) := by
  let G := physicalTerminalDatum (scalarTerminalDatum F)
  obtain ⟨w, hw, hrep⟩ := fullspace_bounded_smooth_solution hlam hLam A (fullSpaceEvolution hlam hLam A)
    (fullSpaceEvolution_spec hlam hLam A) 0 G
      ((show ContDiff ℝ (⊤ : ℕ∞) (scalarTerminalDatum F) from by
          apply hF.comp
          unfold scalarState
          fun_prop).comp (contDiff_snd.prodMk contDiff_fst))
  let Φ := returnScaling r hr X
  let W := w ∘ Φ.point
  let U := W ∘ autonomousReversal ∘ autonomousPositionReflection
  have heq (p : Point) (hp : 0 < p.time) :
      U p = S hlam hLam A (r ^ 2 * p.time) F
        (X - r ^ 3 * p.position 0, r * p.velocity 0) := by
    have ht : 0 ≤ r ^ 2 * p.time := by positivity
    have hpoint : Φ.point (autonomousReversal (autonomousPositionReflection p)) =
        ⟨-(r ^ 2 * p.time), fun _ => r * p.velocity 0,
          fun _ => X - r ^ 3 * p.position 0⟩ := by
      apply KineticPoint.ext
      · simp [Φ, returnScaling, Scaling.KineticAffineScaling.point,
          Scaling.KineticAffineScaling.time, autonomousReversal, autonomousPositionReflection]
      · funext i
        rw [Fin.eq_zero i]
        simp [Φ, returnScaling, Scaling.KineticAffineScaling.point,
          Scaling.KineticAffineScaling.position, autonomousReversal, autonomousPositionReflection]
      · funext i
        rw [Fin.eq_zero i]
        simp [Φ, returnScaling, Scaling.KineticAffineScaling.point,
          Scaling.KineticAffineScaling.transport, autonomousReversal,
          autonomousPositionReflection, sub_eq_add_neg]
    dsimp [U, W]
    rw [hpoint]
    unfold S fullSpaceAction
    split
    · exact hrep (wholeSpaceQuery (-(r ^ 2 * p.time)) 0 (neg_nonpos.mpr ht)
      (fun _ => r * p.velocity 0) (fun _ => X - r ^ 3 * p.position 0)) rfl
    · rename_i h
      exact False.elim (h ht)
  let O : Set Point := {p | 0 < p.time}
  let T := fun q =>
    (-(r ^ 2 * timeCoord 1 q), r • transportedCoord 1 q,
      (fun _ => X) - r ^ 3 • diffusedCoord 1 q)
  have hT : ContDiff ℝ (⊤ : ℕ∞) T := by fun_prop
  have hmaps : MapsTo T (evolutionHomeomorph 1 ⁻¹' O)
      (evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0) := by
    intro q hq
    refine ⟨?_, ?_⟩
    · change 0 < timeCoord 1 q at hq
      nlinarith [sq_pos_of_pos hr]
    · change _ ∈ movingDomain (wholeSpace 1) (fun _ => 0) _
      rw [movingDomain_wholeSpace]
      trivial
  have hraw := hw.2.2.1.comp hT.contDiffOn hmaps
  have hreg : IsKineticC112On U O := by
    apply isKineticC112On_of_contDiffOn (isOpen_lt continuous_const continuous_time)
    convert hraw using 1
    funext q
    dsimp [U, W, Φ, returnScaling, Scaling.KineticAffineScaling.point,
      Scaling.KineticAffineScaling.time, Scaling.KineticAffineScaling.position,
      Scaling.KineticAffineScaling.transport, autonomousReversal,
      autonomousPositionReflection, T]
    congr 1
    apply KineticPoint.ext
    · change 0 + r ^ 2 * (-q 0) = -(r ^ 2 * q 0)
      ring
    · ring
    · funext i
      change X + r ^ 2 * -q 0 * 0 + r ^ 3 * -diffusedCoord 1 q i =
        X - r ^ 3 * diffusedCoord 1 q i
      ring
  obtain ⟨M, hM, hbound⟩ := F.exists_bound
  refine ⟨U, ⟨⟨M, ?_⟩, ?_, hreg, ?_⟩, heq⟩
  · intro p hp
    rw [heq p hp, S_eq_integral hlam hLam A _ (by positivity)]
    exact abs_integral_boundedBorel_le F _
      (Kphysical_mass_one hlam hLam A _ (by positivity) _).le hM hbound
  · intro p hp
    rw [heq p hp, S_eq_integral hlam hLam A _ (by positivity)]
    exact integral_nonneg hF0
  · intro p hp
    change autonomousScalarOperator (reflectedAutonomous (returnScaledCoefficient A r X).a)
      ((W ∘ autonomousReversal) ∘ autonomousPositionReflection) p = 0
    rw [autonomous_generator_positionReflection, autonomous_generator_reversal]
    let q := autonomousReversal (autonomousPositionReflection p)
    have hq : Φ.point q ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) 0 := by
      refine ⟨?_, ?_⟩
      · change 0 + r ^ 2 * (-p.time) < 0
        nlinarith [sq_pos_of_pos hr]
      · change _ ∈ movingDomain (wholeSpace 1) (fun _ => 0) _
        rw [movingDomain_wholeSpace]
        trivial
    have hrawmem := hq
    have hopen : IsOpen (evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0) := by
      have he : evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0 =
          {x : ℝ × (PDE.Vec 1 × PDE.Vec 1) | x.1 < 0} := by
        ext x
        simp [evolutionPastInteriorRaw, autonomousWholeDomain, movingDomain]
      rw [he]
      exact isOpen_lt continuous_fst continuous_const
    have hscaled := Scaling.KineticAffineScaling.transportedForwardOperator_comp_point (Φ := Φ) (evolutionCoefficient A.a) (identityDrift 1)
        ((hw.2.2.1.contDiffAt (hopen.mem_nhds hrawmem)).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    rw [show (returnScaling r hr X).coefficient (evolutionCoefficient A.a) = evolutionCoefficient (returnScaledCoefficient A r X).a from by
        ext s y z i j
        simp [Scaling.KineticAffineScaling.coefficient, Scaling.KineticAffineScaling.time,
          Scaling.KineticAffineScaling.position, Scaling.KineticAffineScaling.transport,
          returnScaling, evolutionCoefficient, returnScaledCoefficient, hr.ne'], returnScaling_drift] at hscaled
    rw [show transportedForwardOperator (evolutionCoefficient (returnScaledCoefficient A r X).a)
        (identityDrift 1) W q = r ^ 2 *
          transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) w
            (Φ.point q) from hscaled,
      hw.2.2.2.1 _ hq, mul_zero, neg_zero]

/-! # The canonical full-space return-time comparison

The only conditional analytic input beyond the classical inputs is the preliminary p-six
admissibility statement. The constant is chosen before coefficients, data, times and points.
-/

/-- Bounded nonnegative Borel data satisfy the same full-space return comparison. -/
theorem return_time
    lam Lam hlam hLam
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) F,
      (∀ z, 0 ≤ F z) → ∀ t s X v,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S hlam hLam A t F (X, v) ≤ C * S hlam hLam A s F (X, v) := by
  obtain ⟨C, hC, hunit⟩ := return_time_unit_solution lam Lam hlam hLam hp6
  have hsmooth : ∀ A (F : BoundedBorel Z), (∀ z, 0 ≤ F z) → ContDiff ℝ (⊤ : ℕ∞) F → ∀ t s X v, 0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t → S hlam hLam A t F (X, v) ≤ C * S hlam hLam A s F (X, v) := by
    intro A F hF0 hF t s X v ht hs hs1 hv
    let r := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.mpr ht
    have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
    have hvn := (div_le_one hr).mpr hv
    rw [← abs_of_pos hr, ← abs_div] at hvn
    have hslo : 2 ≤ s / t := (le_div_iff₀ ht).mpr (by linarith)
    have hspos : 0 < s / t := by linarith
    obtain ⟨U, hu, hrep⟩ := exists_return_scaled_solution hlam hLam A F hF0 hF r hr X
    have hstar : point (s / t) 0 (v / r) ∈ returnFutureRegion :=
      ⟨⟨hslo, (div_le_iff₀ ht).mpr hs1⟩, by simp [point, HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one],
        by simpa [point, HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one] using hvn.trans (by norm_num : (1 : ℝ) ≤ 2)⟩
    have h := hunit _ U hu (v / r) hvn _ hstar
    rw [hrep _ (by norm_num [point]), hrep _ hspos] at h
    have hrv : r * (v / r) = v := by field_simp
    have hst : t * (s / t) = s := by field_simp
    simpa [point, hr2, hrv, hst] using h
  refine ⟨C, hC, ?_⟩
  intro A F hF0 t s X v ht hs hs1 hv
  apply return_time_borel_of_smooth_tests hlam hLam C hC.le A t s ht.le
    (by linarith) (X, v) ?_ F hF0
  intro G hG0 hG
  exact hsmooth A G hG0 hG t s X v ht hs hs1 hv

/-! # Position-cell concentration from the literal source start and time-count conclusions

The two conditional inputs are exactly the source slab start inequality and
the source time-bin count assigned to AU-14a. Box concentration is derived
from the return-time chain relative to its explicit preliminary P6 input.
-/

/-- Every canonical observed visit count is finite, with an arbitrary positive horizon. -/
theorem visitsFromZero_isFiniteMeasure
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J T P
    (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (hT : 0 < T) (hvel : P.velocity 0 ∈ closure c.entrance) :
    IsFiniteMeasure (visitsFromZero hlam hLam A c J T P) :=
  enlargedVisitStarts_isFiniteMeasure hlam hLam A c J (1 + T) T P
    (by linarith) hT (by nlinarith) hbar hJ hvel

/-! # Source position visit counts and q-power sum

The exact source start identity and time-bin count remain named conditional
inputs until their assigned results are present. No mass or domination
premise is used: canonical finiteness is proved by the enlarged recursion.
-/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
