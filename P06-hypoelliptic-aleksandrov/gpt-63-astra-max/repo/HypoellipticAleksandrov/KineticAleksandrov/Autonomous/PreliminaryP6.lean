module
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BorelTransfer
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartMixtures
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Admissible
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Vanishing individual masses in a finite counting measure -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory Filter
open scoped Topology

open ProbabilityTheory HypoellipticAleksandrov

/-! # Actual finite-strip Green mixtures have vanishing remainder mass -/

/-- A finite counting measure makes the actual outer Green continuation masses vanish. -/
theorem visit_green_mixture_remainder_tendsto_zero
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H s T
    (mu : ℕ → Measure Point) [IsFiniteMeasure (Measure.sum mu)] :
    Tendsto (fun n => (visitUnionGreenKernel hlam hLam A H s T ∘ₘ mu n) univ)
      atTop (𝓝 0) := by
  have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (T - s)) (show Tendsto (fun n => mu n univ) atTop (𝓝 0) from by
      apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      rw [← Measure.sum_apply _ MeasurableSet.univ]
      exact measure_ne_top _ _)
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => zero_le) (fun n => (by
        rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
        calc
          _ ≤ ∫⁻ _p, ENNReal.ofReal (T - s) ∂(mu n) :=
            lintegral_mono (visitUnionGreenKernel_mass_le hlam hLam A H s T)
          _ = _ := lintegral_const _))

/-! # Removing a positive measure remainder from finite decompositions -/

/-- Finite positive decompositions become an exact measure sum when remainder mass vanishes. -/
theorem measure_eq_sum_of_remainder_mass_tendsto_zero mu
    (piece remainder : ℕ → Measure Point)
    (hsplit : ∀ N, mu = ∑ n ∈ Finset.range N, piece n + remainder N)
    (hr : Tendsto (fun N => remainder N univ) atTop (𝓝 0)) :
    mu = Measure.sum piece := by
  ext B hB
  have hsum := (ENNReal.tendsto_nat_tsum (fun n => piece n B)).add
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => zero_le) (fun _ => measure_mono (subset_univ B)))
  have he (N : ℕ) : mu B = (∑ n ∈ Finset.range N, piece n B) + remainder N B := by
    rw [hsplit, Measure.add_apply, Measure.finsetSum_apply]
  rw [Measure.sum_apply _ hB]
  simpa using tendsto_nhds_unique tendsto_const_nhds (hsum.congr (fun N => (he N).symm))

/-! # The actual core occupation identity after removing the continuation remainder -/

/-- Restriction distributes over every finite measure sum. -/
theorem visit_restrict_finset_sum (mu : ℕ → Measure Point) N B :
    (∑ n ∈ Finset.range N, mu n).restrict B = ∑ n ∈ Finset.range N, (mu n).restrict B :=
  map_sum (Measure.restrictₗ B) mu (Finset.range N)

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point)
  (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
include hT hP

/-- The actual outer core occupation is exactly the sum of its active visit occupations. -/
theorem visitOuterGreen_core_identity :
    (visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T P).restrict
      {q | q.velocity 0 ∈ c.core} =
    Measure.sum (fun n => (visitUnionGreenKernel hlam hLam A (visitActiveUnion c J)
      s T ∘ₘ visitEntrancePiece hlam hLam A c J s T P n).restrict
        {q | q.velocity 0 ∈ c.core}) := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  let GW := visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T
  let GO := visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T
  let gamma := visitEntrancePiece hlam hLam A c J s T P
  let beta := visitOutgoingPiece hlam hLam A c J s T P
  have hi : (visitInitialGreen P (visitEntranceInterval c) GW).restrict C = 0 := by
    classical
    unfold visitInitialGreen
    split
    · simp
    · exact Measure.restrict_eq_zero.mpr
        (visitWaitingGreenKernel_core_zero hlam hLam A c J s T P)
  have hw (n : ℕ) : (GW ∘ₘ beta n).restrict C = 0 :=
    Measure.restrict_eq_zero.mpr
      (show (visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T ∘ₘ (beta n)) {q | q.velocity 0 ∈ c.core} = 0 from by
          have hC : MeasurableSet {q : Point | q.velocity 0 ∈ c.core} :=
            isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
          rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
          simp [visitWaitingGreenKernel_core_zero, lintegral_zero])
  apply measure_eq_sum_of_remainder_mass_tendsto_zero _ _
    (fun n => (GO ∘ₘ gamma n).restrict C)
  · intro N
    have h := congrArg (fun m : Measure Point => m.restrict C)
      (visitAlternating_green hlam hLam A c J s T hT P hP N)
    change _ =
      (visitInitialGreen P (visitEntranceInterval c) GW +
        ∑ n ∈ Finset.range N, ((visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T) ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N).restrict C at h
    simpa [Measure.restrict_add, visit_restrict_finset_sum, hi, hw, add_zero, zero_add] using h
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        let := visitCount_isFiniteMeasure hlam hLam A c J s T hT P hP
        exact visit_green_mixture_remainder_tendsto_zero hlam hLam A J.toFiniteUnion s T _)
      (fun _ => zero_le) (fun n => Measure.restrict_le_self univ)

end

/-! # Genuine core domination by the all-time Green measure of the actual entrance count -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Each actual clipped active Green kernel is bounded by the full all-time active-strip kernel. -/
theorem visitActiveGreenKernel_le_allTime c J s T p :
    visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T p ≤
      coreAllTimeGreenKernel hlam hLam A c p := by
  classical
  by_cases hp : p ∈ visitPoleSet (visitActiveUnion c J) s T
  · let H := visitActiveUnion c J
    let e := visitPoleInclusion H s T ⟨p, hp⟩
    let i := finiteUnionPoleIndex H T e
    have h := stripGreen_mono hlam hLam A (H.component i) (visitActiveInterval c)
      (by
        intro v hv'
        exact ((visitActiveUnion_carrier c J).le (H.component_subset i hv')).1) T ⊤ le_top (finiteUnionComponentPole H T e)
    change (if ht : p ∈ visitPoleSet H s T then
      finiteUnionGreen hlam hLam A H T (visitPoleInclusion H s T ⟨p, ht⟩) else 0) ≤
        (if ht : p.velocity 0 ∈ c.active then
          stripGreen hlam hLam A (visitActiveInterval c) ⊤
            (coreAllTimePole c ⟨p, ht⟩) else 0)
    rw [dite_eq_left hp, dite_eq_left (((visitActiveUnion_carrier c J).le hp.2.2).1)]
    exact h
  · change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then _ else 0) ≤ _
    rw [dite_eq_right hp]
    intro B
    exact zero_le

/-- The genuine active Green mixture is bounded by its all-time active-strip extension. -/
theorem visitActiveGreenMixture_le_allTime c J s T mu :
    visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu ≤
      coreAllTimeGreenMeasure hlam hLam A c mu := by
  unfold coreAllTimeGreenMeasure
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  exact lintegral_mono (fun p => visitActiveGreenKernel_le_allTime hlam hLam A c J s T p B)

end

/-! # The cylinder core domination and continuation conclusions -/

/-- The original cylinder strip Green is dominated on the core by the actual visit Green measure. -/
theorem core_green_le_visitGreen
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c Z0 R hR
    P hP :
    (stripGreen hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP)).restrict
        {q | q.velocity 0 ∈ c.core} ≤
    (coreAllTimeGreenMeasure hlam hLam A c
      (visitStartsQ hlam hLam A c Z0 R hR P hP)).restrict
        {q | q.velocity 0 ∈ c.core} := by
  have hp := visitCylinderStart_mem Z0 R hR P hP
  have hd :
    (visitUnionGreenKernel hlam hLam A (capacityCylinderInterval Z0 R hR).toFiniteUnion Z0.time (Z0.time + R ^ 2) P).restrict
      {q | q.velocity 0 ∈ c.core} ≤
    (coreAllTimeGreenMeasure hlam hLam A c
      (Measure.sum (visitEntrancePiece hlam hLam A c (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2) P))).restrict
        {q | q.velocity 0 ∈ c.core} := by
    let J := capacityCylinderInterval Z0 R hR
    let T := (Z0.time + R ^ 2)
    have hT : Z0.time < T := (by nlinarith [sq_pos_of_pos hR])
    let C : Set Point := {q | q.velocity 0 ∈ c.core}
    have hC : MeasurableSet C :=
      isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
    rw [visitOuterGreen_core_identity hlam hLam A c J Z0.time T hT P hp]
    unfold coreAllTimeGreenMeasure
    rw [Measure.bind_sum _ _ (Kernel.aemeasurable _), Measure.restrict_sum _ hC]
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    apply ENNReal.tsum_le_tsum
    intro n
    exact Measure.restrict_mono_measure
      (visitActiveGreenMixture_le_allTime hlam hLam A c J Z0.time T
        (visitEntrancePiece hlam hLam A c J Z0.time T P n)) C B
  rw [visitOuterGreen_eq_strip hlam hLam A _ _ _ P hp] at hd
  exact hd

/-! # The literal cylinder entrance-counting lemma

Source: companion paper, Lemma 8.6. This count is clipped to J_Q, as in the
lemma; enlarged-strip counts used later are separately defined.
-/

/-- All clauses of the source entrance lemma on its canonical clipped-cylinder count. -/
def EntranceStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    (∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty →
      let nu := visitStartsQ hlam hLam A c Z₀ R hR P hP
      IsFiniteMeasure nu ∧
      (∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) ∧
      nu univ ≤ ENNReal.ofReal (C * (1 + R / c.r)) ∧
      (∀ a : ℝ, nu {p | p.time ∈ Ioc a (a + c.r ^ 2)} ≤ ENNReal.ofReal C) ∧
      (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
        (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
          {p | p.velocity 0 ∈ c.core} ≤
        (enlargedActiveGreen hlam hLam A c nu).restrict
          {p | p.velocity 0 ∈ c.core}) ∧
    (∀ q : ℝ, (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
        (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
        (hP : P ∈ forwardCylinder Z₀ R hR),
        (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty →
        enlargedDensityBound
          ((stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
            (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
              {p | p.velocity 0 ∈ c.core})
          (densityObservationStrip Z₀ R hR) q
          (C * c.r ^ (6 / q - 4) * (1 + R / c.r) ^ (1 / q)))

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # Coordinate and support bridges for the entrance surface

Mass, short-time counts and core domination are imported from the companion modules unchanged.
-/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The two active all-time families use exactly the same canonical strip and physical poles. -/
theorem entrance_coreAllTimeGreen_eq c nu :
    coreAllTimeGreenMeasure hlam hLam A c nu =
      enlargedActiveGreen hlam hLam A c nu := by
  refine congrArg (fun K : Kernel Point Point => K ∘ₘ nu) ?_
  apply Kernel.ext
  intro p
  change (if hp : p.velocity 0 ∈ c.active then
    stripGreen hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c ⟨p, hp⟩)
    else 0) = (if hp : p.velocity 0 ∈ c.active then
    stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hp) else 0)
  split <;> rfl

/-- The actual clipped cylinder entrance count retains closed-entrance velocity support. -/
theorem entrance_visitStartsQ_ae_closedEntrance c Z0 R hR
    P hP :
    ∀ᵐ p ∂visitStartsQ hlam hLam A c Z0 R hR P hP,
      p.velocity 0 ∈ closure c.entrance := by
  have hI : (visitEntranceInterval c).carrier = c.entrance := rfl
  apply Measure.ae_sum_iff.mpr
  intro n
  cases n with
  | zero =>
    unfold visitEntrancePiece visitGamma visitInitial
    split
    · rename_i hi
      apply (ae_dirac_iff (isClosed_closure.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)).mpr
      exact hi
    · filter_upwards [ae_restrict_mem (measurableSet_visitBoundary Z0.time
        (Z0.time + R ^ 2) (visitEntranceInterval c) (capacityCylinderInterval Z0 R hR))]
        with p hp
      have hv := frontier_subset_closure hp.2.2.1
      exact hv
  | succ n =>
    filter_upwards [ae_restrict_mem (measurableSet_visitBoundary Z0.time
      (Z0.time + R ^ 2) (visitEntranceInterval c) (capacityCylinderInterval Z0 R hR))]
      with p hp
    have hv := frontier_subset_closure hp.2.2.1
    exact hv

/-- The actual cylinder Green measure lies inside its literal observation strip. -/
theorem entrance_cylinderGreen_ae_observation Z0 R hR
    P hP :
    ∀ᵐ p ∂stripGreen hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP),
      p ∈ densityObservationStrip Z0 R hR := by
  let H := capacityCylinderInterval Z0 R hR
  let ep := capacityCylinderPole Z0 P R hR hP
  let K := (stripEvolution hlam hLam A H).2
  filter_upwards [reconstruction_green_ae_time_gt H K (Z0.time + R ^ 2) ep,
    stripGreenOfKernel_ae_mem_stripPast H K (Z0.time + R ^ 2) ep] with p hp hq
  exact ⟨hP.1.trans hp, hq.1, hq.2⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-! # Summable powers in the preliminary entrance estimate -/

/-- The sixth-fifths power of the core estimate has a summable positive scale power. -/
theorem preliminary_core_power_le (C R r : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hr : 0 < r) (hrR : r ≤ 6 * R) :
    (C * r * (1 + R / r) ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) ≤
      7 * C ^ (6 / 5 : ℝ) * R ^ (6 / 5 : ℝ) * (r / R) ^ (1 / 5 : ℝ) := by
  have hnon : 0 ≤ 1 + R / r := by positivity
  have he : (C * r * (1 + R / r) ^ (5 / 6 : ℝ)) ^ (6 / 5 : ℝ) =
      C ^ (6 / 5 : ℝ) * (r ^ (1 / 5 : ℝ) * (r + R)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC.le hr.le, ← Real.rpow_mul hnon]
    norm_num
    have hx : r ^ (6 / 5 : ℝ) = r ^ (1 / 5 : ℝ) * r := by
      calc
        _ = r ^ ((1 / 5 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
    rw [hx]
    field_simp
  have he' : 7 * C ^ (6 / 5 : ℝ) * R ^ (6 / 5 : ℝ) *
      (r / R) ^ (1 / 5 : ℝ) =
      C ^ (6 / 5 : ℝ) * r ^ (1 / 5 : ℝ) * (7 * R) := by
    rw [Real.div_rpow hr.le hR.le]
    have hx : R ^ (6 / 5 : ℝ) = R ^ (1 / 5 : ℝ) * R := by
      calc
        _ = R ^ ((1 / 5 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hR, Real.rpow_one]
    rw [hx]
    field_simp
  rw [he, he']
  have hp : 0 ≤ C ^ (6 / 5 : ℝ) * r ^ (1 / 5 : ℝ) := by positivity
  have hh : r + R ≤ 7 * R := by linarith only [hrR]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh hp

/-- A real norm bound also bounds its positive power integral. -/
theorem preliminary_density_power_le {X} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (f : X → ℝ) q K (hq : 0 < q) (hK : 0 ≤ K)
    (hf : MeasureTheory.MemLp f (ENNReal.ofReal q) m)
    (hn : (MeasureTheory.eLpNorm f (ENNReal.ofReal q) m).toReal ≤ K) :
    (∫⁻ x, ‖f x‖ₑ ^ q ∂m) ≤ ENNReal.ofReal (K ^ q) := by
  apply density_power_integral_le m f q (K ^ q) hq (by positivity) hf
  rw [← Real.rpow_mul hK, mul_one_div_cancel hq.ne', Real.rpow_one]
  exact hn

open Set MeasureTheory

/-! # Preliminary core density from the literal entrance estimate -/

open HypoellipticAleksandrov
open scoped ENNReal

/-! # Preliminary cylinder density near zero velocity

A countable subcover of the closed cores supplies the same summable positive
power as the continuous logarithmic covering. No return estimate is used.
-/

/-- The preliminary sixth-fifths density in cylinders near zero velocity. -/
theorem preliminary_near_density_of_entrance (hentrance : EntranceStatement)
    lam Lam hlam hLam :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      Z₀ R hR P
      hP,
      |Z₀.velocity 0| ≤ 8 * R →
      enlargedDensityBound
        ((stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR)) (forwardCylinder Z₀ R hR) (6 / 5) (C * R) := by
  obtain ⟨C, hC, hc⟩ := (hentrance lam Lam hlam hLam).2 (6 / 5)
    (by norm_num)
  have hc : ∀ (A : SmoothAutonomous lam Lam) (c : Clock) Z₀ R hR P hP, (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty → enlargedDensityBound ((stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict {p | p.velocity 0 ∈ c.core}) (densityObservationStrip Z₀ R hR) (6 / 5) (C * c.r * (1 + R / c.r) ^ (5 / 6 : ℝ)) := by
    intro A c Z₀ R hR P hP hmeet
    simpa only [show (6 / (6 / 5) - 4 : ℝ) = 1 by norm_num,
      show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num, Real.rpow_one]
      using hc A c Z₀ R hR P hP hmeet
  let total := ∑' j, geometricBandPower (1 / 5) j
  have ht : 0 < total := geometricBandPower_tsum_pos _ (by norm_num)
  let B := 7 * C ^ (6 / 5 : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨(2 * B * total) ^ (5 / 6 : ℝ), by positivity, ?_⟩
  intro A Z₀ R hR P hP hnear
  let Q := forwardCylinder Z₀ R hR
  let D := densityObservationStrip Z₀ R hR
  let ν := stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
    (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)
  let S : Bool × ℕ → Set Point := fun i =>
    {z | z.velocity 0 ∈ (geometricCoreClock R hR i.2 i.1).core}
  have hS (i : Bool × ℕ) : MeasurableSet (S i) :=
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have hQ := (isOpen_forwardCylinder Z₀ R hR).measurableSet
  have hQD : Q ⊆ D := cylinder_subset_density_strip Z₀ R hR
  have hlocal (i : Bool × ℕ) : ∃ f : Point → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      (ν.restrict Q).restrict (S i) =
        (volume.restrict Q).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      MemLp f (ENNReal.ofReal (6 / 5)) (volume.restrict Q) ∧
      (∫⁻ z, ‖f z‖ₑ ^ (6 / 5 : ℝ) ∂volume.restrict Q) ≤
        ENNReal.ofReal (B * R ^ (6 / 5 : ℝ) * geometricBandPower (1 / 5) i.2) := by
    classical
    by_cases hm : (Q ∩ S i).Nonempty
    · obtain ⟨z, hzQ, hzS⟩ := hm
      obtain ⟨f, ⟨hfm, hf0, hfd⟩, hfp, hfn⟩ := hc A
        (geometricCoreClock R hR i.2 i.1) Z₀ R hR P hP
          ⟨z.velocity 0, hzS, (capacityCylinderPole Z₀ z R hR hzQ).2.2⟩
      have hfpQ := hfp.mono_measure (Measure.restrict_mono_set volume hQD)
      refine ⟨f, hfm, hf0, (by
        rw [Measure.restrict_comm (hS i), hfd, restrict_withDensity hQ,
          Measure.restrict_restrict hQ, inter_eq_left.mpr hQD]), hfpQ, ?_⟩
      have hi := preliminary_density_power_le (volume.restrict Q) f (6 / 5)
        (C * (geometricCoreClock R hR i.2 i.1).r *
          (1 + R / (geometricCoreClock R hR i.2 i.1).r) ^ (5 / 6 : ℝ))
        (by norm_num) (by
          have hr := (geometricCoreClock R hR i.2 i.1).positive
          positivity) hfpQ ((ENNReal.toReal_mono hfp.ne
            (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hQD))).trans hfn)
      have hb := preliminary_core_power_le C R (geometricCoreClock R hR i.2 i.1).r
        hC hR (geometricCoreClock R hR i.2 i.1).positive
        (geometricCoreClock_radius R hR i.2 i.1)
      have hr : (geometricCoreClock R hR i.2 i.1).r / R =
          4 * (7 / 8 : ℝ) ^ i.2 := by
        dsimp [geometricCoreClock, geometricCoreScale]
        field_simp [ne_of_gt hR]
        ring
      rw [hr] at hb
      exact hi.trans (ENNReal.ofReal_le_ofReal (hb))
    · refine ⟨0, measurable_const, fun _ => le_rfl, ?_, MemLp.zero, ?_⟩
      · rw [Measure.restrict_restrict (hS i), inter_comm, (not_nonempty_iff_eq_empty.mp hm), Measure.restrict_empty]
        simp only [Pi.zero_apply, ENNReal.ofReal_zero]
        exact withDensity_zero.symm
      simp
  choose f hfm hf0 hfd hfp hfi using hlocal
  have hcover : (ν.restrict Q) (⋃ i, S i)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion hS).compl]
    apply measure_mono_null (t := {z | z.velocity 0 = 0})
    · intro z hz
      by_contra hv
      have hvQ := (capacityCylinderPole Z₀ z R hR hz.2).2.2
      obtain ⟨j, s, hs⟩ := geometricCoreClock_covers R (z.velocity 0) hR hv (by
        have h := abs_le.mp hnear
        change Z₀.velocity 0 - R < z.velocity 0 ∧
          z.velocity 0 < Z₀.velocity 0 + R at hvQ
        apply abs_le.mpr
        constructor <;> linarith [h.1, h.2, hvQ.1, hvQ.2])
      exact hz.1 (mem_iUnion.mpr ⟨(s, j), hs⟩)
    · exact cylinder_strip_velocity_slice_zero hlam hLam A Z₀ P R hR hP 0
  have : IsFiniteMeasure ν := stripGreen_isFiniteMeasure hlam hLam A
    (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2)
    (capacityCylinderPole Z₀ P R hR hP)
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgi⟩ := density_of_countable_cover
    (volume.restrict Q) (ν.restrict Q) S hS hcover f hfm hf0 (6 / 5)
    (by norm_num) (fun i => (hfd i).le)
  obtain ⟨hgp, hgn⟩ := density_norm_of_power_bound (volume.restrict Q) g hgm
    (6 / 5) (2 * B * total * R ^ (6 / 5 : ℝ)) (by norm_num) (by positivity) (by
      apply hgi.trans
      calc
        _ ≤ ∑' i : Bool × ℕ,
            ENNReal.ofReal (B * R ^ (6 / 5 : ℝ) * geometricBandPower (1 / 5) i.2) :=
          ENNReal.tsum_le_tsum hfi
        _ = _ := geometricBandPower_sum B R (1 / 5) (6 / 5) hB.le hR (by norm_num))
  refine ⟨g, ⟨hgm, hg0, hgd⟩, hgp, hgn.trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
  norm_num

open Parabolic Holder Evolution TheoremA
open scoped MatrixOrder

/-! # The autonomous lift and smooth-near test regularity -/

/-- The scalar autonomous lift is Borel on the literal kinetic carrier. -/
theorem autonomous_lift_measurable {a}
    (ha : Measurable (Function.uncurry a)) :
    Measurable (fullKineticCoefficientAt (autonomousCoefficient a)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ha.comp (((continuous_apply 0).comp continuous_position).measurable.prodMk
    (((continuous_apply 0).comp continuous_velocity).measurable))

/-- The one-dimensional lift is symmetric at every point. -/
theorem autonomous_lift_symm a (P : Point) :
    (fullKineticCoefficientAt (autonomousCoefficient a) P).IsSymm := by
  ext i j
  rfl

/-- The scalar range gives pointwise matrix ellipticity without an exceptional set. -/
theorem autonomous_lift_elliptic {a} {lam Lam}
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) (P : Point) :
    lam • 1 ≤ fullKineticCoefficientAt (autonomousCoefficient a) P ∧
      fullKineticCoefficientAt (autonomousCoefficient a) P ≤ Lam • 1 := by
  have he : fullKineticCoefficientAt (autonomousCoefficient a) P =
      a (P.position 0) (P.velocity 0) • (1 : PDE.Mat 1) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [fullKineticCoefficientAt, autonomousCoefficient]
  rw [he]
  have hI : (0 : PDE.Mat 1) ≤ 1 :=
    Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one
  exact ⟨smul_le_smul_of_nonneg_right (hb _ _).1 hI,
    smul_le_smul_of_nonneg_right (hb _ _).2 hI⟩

open scoped Matrix.Norms.Elementwise

/-! # The preliminary forward autonomous maximum principle -/

/-- The preliminary forward estimate depends only on entrance counting and classical inputs. -/
theorem preliminary_forward_abp_of_entrance
    (hentrance : EntranceStatement)
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) R hR (u g : Point → ℝ),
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
  obtain ⟨C₁, hC₁, hn⟩ := preliminary_near_density_of_entrance hentrance
    lam Lam hlam hLam
  obtain ⟨C₂, hC₂, hf⟩ := cylinder_density_far (pushforwardStatement_holds)
    lam Lam hlam hLam (6 / 5) (by norm_num)
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hden : ∀ (A : SmoothAutonomous lam Lam) Z₀ R hR P hP, enlargedDensityBound ((stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR) (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict (forwardCylinder Z₀ R hR)) (forwardCylinder Z₀ R hR) (6 / 5) (C * R) := by
    intro A Z₀ R hR P hP
    by_cases hnear : |Z₀.velocity 0| ≤ 8 * R
    · obtain ⟨g, hg, hgp, hgn⟩ := hn A Z₀ R hR P hP hnear
      exact ⟨g, hg, hgp, hgn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)⟩
    · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hf A Z₀ R hR P hP (lt_of_not_ge hnear)
      norm_num only [show (6 / (6 / 5) - 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hgn
      exact ⟨g, ⟨hgm, hg0, hgd⟩, hgp,
        hgn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)⟩
  have hid : (6 / (6 - 1)) / (6 / (6 - 1) - 1) = (6 : ℝ) ∧
      6 / (6 / (6 - 1)) - 4 = 2 - 6 / (6 : ℝ) := by norm_num
  refine ⟨C, hC, ?_⟩
  intro A Z₀ R hR u g hcont hreg hg0 hLp hsub
  have hden' : ∀ P ∈ forwardCylinder Z₀ R hR, ∃ G : Point → ℝ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      autonomousCylinderGreen hlam hLam A Z₀ R hR P =
        (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
          (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal (6 / (6 - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (2 - 6 / (6 : ℝ)) ∧
      MemLp G (ENNReal.ofReal (6 / (6 - 1)))
        (volume.restrict (forwardCylinder Z₀ R hR)) := by
    intro P hP
    obtain ⟨G, ⟨hG, hG0, heq⟩, hGLp, hGN⟩ := hden A Z₀ R hR P hP
    have hpower : R ^ (2 - 6 / (6 : ℝ)) = R := by norm_num
    refine ⟨G, hG, hG0, ?_, (by
      simpa only [hpower, show (6 / (6 - 1) : ℝ) = 6 / 5 by norm_num] using hGN), ?_⟩
    · simp [autonomousCylinderGreen, dite_eq_left hP]
      exact heq
    · simpa [show (6 / (6 - 1) : ℝ) = 6 / 5 by norm_num] using hGLp
  have hb := kinetic_abp_abstract_of_continuous Z₀ R hR (autonomousCoefficient A.a)
    (by
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      exact (A.smooth.continuous.comp
        (((continuous_apply 0).comp continuous_position).prodMk
          ((continuous_apply 0).comp continuous_velocity))).continuousOn) (by
      intro P _
      have heq : autonomousCoefficient A.a P.time P.position P.velocity =
          A.a (P.position 0) (P.velocity 0) • (1 : PDE.Mat 1) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [autonomousCoefficient]
      rw [heq]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
        (hlam.le.trans (A.bounds _ _).1)) (6 / (6 - 1)) (by norm_num) (C * R ^ (2 - 6 / (6 : ℝ)))
    (mul_pos hC (Real.rpow_pos_of_pos hR _))
    (autonomousCylinderGreen hlam hLam A Z₀ R hR)
    (autonomous_cylinder_green_potentials hlam hLam A Z₀ R hR)
    hden' u g hcont hreg hg0 (by rwa [hid.1]) (by
      simpa [forwardOperator_autonomous] using hsub)
  simpa only [hid.1] using hb

/-! # Reflection of the preliminary smooth estimate -/

/-! # Preliminary autonomous admissibility without return-time estimates -/

/-- Smooth autonomous homogeneous solutions satisfy the preliminary exponent-six comparison. -/
theorem smoothAutonomousP6_of_entrance (hentrance : EntranceStatement)
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    SmoothAutonomousP6Statement lam Lam := by
  obtain ⟨C_A, hC, hforward⟩ := preliminary_forward_abp_of_entrance hentrance
    lam Lam hlam hLam
  have hestimate : ∀ (A : SmoothAutonomous lam Lam) (P₀ : Point) R, 0 < R → ∀ (u f : Point → ℝ), ContinuousOn u (closure (backwardCylinder P₀ R)) → IsKineticC112On u (backwardCylinder P₀ R) → MemLp (fun P => max (f P) 0) (ENNReal.ofReal 6) (volume.restrict (backwardCylinder P₀ R)) → (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R), autonomousScalarOperator A.a u P ≤ f P) → ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C_A * R ^ (2 - 6 / (6 : ℝ)) * (eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal 6) (volume.restrict (backwardCylinder P₀ R))).toReal := by
    intro A P₀ R hR u f hcont hreg hLp hsub P hP
    let B : SmoothAutonomous lam Lam :=
      ⟨reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩
    let Z₀ := kineticReflection P₀
    let Q := forwardCylinder Z₀ R hR
    let U := u ∘ kineticReflection
    let g := (fun P => max (f P) 0) ∘ kineticReflection
    have hmp := measurePreserving_reflection_forward P₀ R hR
    have hbound := hforward B Z₀ R hR U g (by
      simpa only [preimage_closure_backwardCylinder_reflection P₀ R hR] using
        (hcont.comp (continuous_kineticReflection 1).continuousOn
          (fun x hx => hx : MapsTo kineticReflection
            (kineticReflection ⁻¹' closure (backwardCylinder P₀ R)) _))) (by
      simpa only [preimage_backwardCylinder_reflection P₀ R hR] using
        isKineticC112On_kineticReflection u (backwardCylinder P₀ R) hreg) (fun _ _ => le_max_right _ _)
      (hLp.comp_measurePreserving hmp) (by
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with P hP
      rw [autonomousScalarOperator_reflection]
      exact neg_le_neg (hP.trans (le_max_left _ _)))
    have hresult := hbound (kineticReflection P) (by
      rw [← preimage_closure_backwardCylinder_reflection]
      change _ ∈ closure (backwardCylinder P₀ R)
      rw [kineticReflection_involutive]
      exact hP)
    have hnorm : eLpNorm ({P | 0 < U P}.indicator g) (ENNReal.ofReal 6)
        (volume.restrict Q) =
        eLpNorm ({P | 0 < u P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal 6)
          (volume.restrict (backwardCylinder P₀ R)) := by
      have hL := borelSource_memLp (isOpen_backwardCylinder P₀ R hR) true u f
        hreg.continuousOn hLp
      have hfun : {P | 0 < U P}.indicator g =
          ({P | 0 < u P}.indicator (fun P => max (f P) 0)) ∘ kineticReflection := rfl
      exact eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hmp
    rw [hnorm, boundarySup_reflection P₀ R hR u] at hresult
    simpa [U, Function.comp_apply, kineticReflection_involutive P] using hresult
  refine ⟨C_A, hC, ?_⟩
  intro A O hO u hu heq
  apply admissible_of_localised hO hu _ hlam hLam
    (autonomous_lift_measurable A.smooth.continuous.measurable)
    (Filter.Eventually.of_forall fun P => (autonomous_lift_elliptic A.bounds P).1)
    (Filter.Eventually.of_forall fun P => (autonomous_lift_elliptic A.bounds P).2)
  · intro P R hR f v _ hcont hv hsub hlp
    simp only [backwardOperator_autonomous] at hsub
    simpa only [show 4 * ((1 : ℕ) : ℝ) + 2 = 6 by norm_num] using hestimate A P R hR v f hcont hv hlp hsub
  · simpa only [backwardOperator_autonomous] using heq

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
