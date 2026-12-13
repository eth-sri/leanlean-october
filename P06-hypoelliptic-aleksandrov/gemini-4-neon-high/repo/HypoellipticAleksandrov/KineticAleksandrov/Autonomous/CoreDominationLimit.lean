module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

section
open HypoellipticAleksandrov.Parabolic MeasureTheory Set
/-- Source lemma `l:borel#autonomous`, class (b), with C₀ fixed before all coefficient and
  solution data. -/
theorem autonomous_abp_smooth_to_borel
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (p : ℝ) (hp : 1 ≤ p) (alpha C₀ : ℝ) (localised : Bool)
    (hsmoothEstimate :
      ∀ a : ℝ → ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) →
        (∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) →
        ∀ (P₀ : Point) (R : ℝ), 0 < R →
        ∀ u f : Point → ℝ,
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        Measurable f → MemLp (fun P => max (f P) 0)
          (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          autonomousScalarOperator a u P ≤ f P) →
        ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
          sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal)
    (a : ℝ → ℝ → ℝ) (ha : Measurable (Function.uncurry a))
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam)
    (P₀ : Point) (R : ℝ) (hR : 0 < R)
    (u f : Point → ℝ)
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hreg : IsKineticC112On u (backwardCylinder P₀ R))
    (hf : Measurable f) (hLp : MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      autonomousScalarOperator a u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C,hC,hc⟩ := scalar_borel_coefficient_approximation hlam a ha hb
  apply borel_boundary_limit p hp alpha C₀ localised P₀ R hR u f hcont hLp
  intro n P hP
  have hk := isCompact_closure_reflected_innerCylinder P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  have hKD := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  rw [kineticReflection_image_innerCylinder] at hk hKD
  have hμ := Measure.restrict_mono_set volume (subset_closure.trans hKD)
  exact scalar_borel_smooth_inner_limit lam Lam hlam hLam p hp alpha C₀ localised hsmoothEstimate
    a ha hb C hC hc u f hreg (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
    (borelInnerRadius_pos R hR n) hk hKD hf (hLp.mono_measure hμ)
    (hsub.filter_mono (ae_mono hμ)) P hP
end

section
open MeasureTheory
/-- The preliminary comparison constant is chosen before the coefficient and solution. -/
def SmoothAutonomousP6Statement (lam Lam : ℝ) : Prop :=
  ∃ C_A : ℝ, 0 < C_A ∧ ∀ (A : SmoothAutonomous lam Lam)
    (O : Set Point) (_hO : IsOpen O) (u : Point → ℝ),
    Parabolic.IsKineticC112On u O →
    (∀ᵐ p ∂volume.restrict O, autonomousScalarOperator A.a u p = 0) →
    Holder.IsAdmissibleSolution (autonomousCoefficient A.a) O 6 C_A u
end

/-- Cancel the positive quadratic scale in the exact source estimate. -/
theorem visit_mass_quadratic_bound {lam Lam R r M : ℝ} (hlam : 0 < lam)
    (hr : 0 < r)
    (h : 5 / 16 * r ^ 2 * M ≤ 9 / 16 * r ^ 2 + 6 * Lam / lam * R * r) :
    M ≤ 9 / 5 + 96 * Lam / (5 * lam) * (R / r) := by
  have hp : 0 < 5 / 16 * r ^ 2 := by positivity
  have he : (5 / 16 * r ^ 2) * (9 / 5 + 96 * Lam / (5 * lam) * (R / r)) =
      9 / 16 * r ^ 2 + 6 * Lam / lam * R * r := by
    field_simp
    ring
  rw [← he] at h
  nlinarith only [h, hp]

/-- A uniform constant depending only on ellipticity controls the resulting count bound. -/
theorem exists_visit_mass_arithmetic_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R r M : ℝ), 0 < R → 0 < r →
      (5 / 16 * r ^ 2 * M ≤ 9 / 16 * r ^ 2 + 6 * Lam / lam * R * r) →
      M ≤ C * (1 + R / r) := by
  let K := 96 * Lam / (5 * lam)
  have hK : 0 < K := div_pos (mul_pos (by norm_num) (hlam.trans_le hLam)) (by positivity)
  refine ⟨9 / 5 + K, by linarith, ?_⟩
  intro R r M hR hr h
  have hb := visit_mass_quadratic_bound hlam hr h
  change M ≤ 9 / 5 + K * (R / r) at hb
  have hp := div_pos hR hr
  nlinarith

section
open Set MeasureTheory ProbabilityTheory
open scoped Classical
section
variable (s T : ℝ) (I J : Interval)

/-- Internal velocity boundary in the literal open physical time slab. -/
def visitBoundary : Set Point :=
  {p | s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier I.carrier ∩ J.carrier}

/-- The internal boundary is measurable in physical coordinates. -/
theorem measurableSet_visitBoundary :
    MeasurableSet (visitBoundary s T I J) := by
  have ht : MeasurableSet {p : Point | p.time ∈ Ioo s T} :=
    isOpen_Ioo.measurableSet.preimage continuous_time.measurable
  have hv : MeasurableSet {p : Point | p.velocity 0 ∈ frontier I.carrier ∩ J.carrier} :=
    (isClosed_frontier.measurableSet.inter isOpen_Ioo.measurableSet).preimage
      ((continuous_apply 0).comp continuous_velocity).measurable
  convert ht.inter hv using 1
  ext p
  simp only [visitBoundary, mem_inter_iff, mem_ofPred_eq, mem_Ioo, and_assoc]

end

/-- Initial entrance, including the initial point exactly when it is already in the interval. -/
def visitInitial (P : Point) (I : Interval) (Sin : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then Measure.dirac P
  else (exitWaiting P).restrict Sin

/-- Entrance measures, with index zero denoting the source's first visit. -/
def visitGamma (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) : ℕ → Measure Point
  | 0 => visitInitial P I Sin exitWaiting
  | n + 1 => (exitWaiting ∘ₘ ((exitActive ∘ₘ
      visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout)).restrict Sin

/-- Exit from the active domain onto the internal outgoing face. -/
def visitBeta (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) : Measure Point :=
  (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout

/-- Every entrance is finite when both consumed exit kernels are finite. -/
instance visitGamma_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitGamma P I Sin Sout exitActive exitWaiting n) := by
  induction n with
  | zero =>
    dsimp only [visitGamma, visitInitial]
    split <;> infer_instance
  | succ n ih =>
    dsimp only [visitGamma]
    infer_instance

/-- Every active outgoing measure is finite. -/
instance visitBeta_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitBeta P I Sin Sout exitActive exitWaiting n) := by
  dsimp only [visitBeta]
  infer_instance

/-- A finite partial sum of entrance measures, including the initial visit once. -/
def visitPartialStarts (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) (N : ℕ) : Measure Point :=
  ∑ n ∈ Finset.range N, visitGamma P I Sin Sout exitActive exitWaiting n

/-- Every finite partial visit sum is finite; total visit mass is a separate later result. -/
instance visitPartialStarts_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (N : ℕ) :
    IsFiniteMeasure (visitPartialStarts P I Sin Sout exitActive exitWaiting N) := by
  dsimp only [visitPartialStarts]
  infer_instance
end

section
open MeasureTheory
/-- Finite telescoping retains the genuine continuation measure after the last visit. -/
theorem alternating_measure_telescope (total initial : Measure Point)
    (charge remainder : ℕ → Measure Point)
    (hzero : total = initial + remainder 0)
    (hstep : ∀ n, remainder n = charge n + remainder (n + 1)) (N : ℕ) :
    total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := by
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hzero
  | succ N ih =>
    calc
      total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := ih
      _ = initial + ∑ n ∈ Finset.range (N + 1), charge n + remainder (N + 1) := by
        rw [hstep N, Finset.sum_range_succ]
        ac_rfl
end

section
open Set MeasureTheory ProbabilityTheory
open scoped Classical
section
variable (P : Point) (I : Interval)

/-- Exit onto the outer face before the first entrance, with zero for an initial visit. -/
def visitInitialExit (outer : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else (exitWaiting P).restrict outer

/-- The finite alternating exit identity under the exact consumed AU-06 exit splits. -/
theorem alternating_exit_of_nested_splitting (Sin Sout outer : Set Point)
    (exitActive exitWaiting exitOuter : Kernel Point Point)
    (hinitial : exitOuter P = visitInitialExit P I outer exitWaiting +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    (N : ℕ) :
    exitOuter P = visitInitialExit P I outer exitWaiting +
      ∑ n ∈ Finset.range N,
        ((exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer) +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive n, hwaiting n]
  ac_rfl

/-- Occupation before the first entrance; zero if the initial point is already inside. -/
def visitInitialGreen
    (greenWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else greenWaiting P

/-- The finite alternating identity under the exact three consumed AU-06 Green splits.
Index `N` in the remainder is the source's entrance number `N + 1`. -/
theorem alternating_green_of_nested_splitting (Sin Sout : Set Point)
    (exitActive exitWaiting greenActive greenWaiting greenOuter : Kernel Point Point)
    (hinitial : greenOuter P = visitInitialGreen P I greenWaiting +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    (N : ℕ) :
    greenOuter P = visitInitialGreen P I greenWaiting +
      ∑ n ∈ Finset.range N,
        (greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n) +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive n, hwaiting n]
  ac_rfl
end

end

section
open Set MeasureTheory Filter
open scoped Topology
/-- A finite sum of positive measures forces each individual total mass to tend to zero. -/
theorem visit_measure_mass_tendsto_zero (mu : ℕ → Measure Point)
    [IsFiniteMeasure (Measure.sum mu)] :
    Tendsto (fun n => mu n univ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
  rw [← Measure.sum_apply _ MeasurableSet.univ]
  exact measure_ne_top _ _

/-- Finite positive decompositions become an exact measure sum when remainder mass vanishes. -/
theorem measure_eq_sum_of_remainder_mass_tendsto_zero (mu : Measure Point)
    (piece remainder : ℕ → Measure Point)
    (hsplit : ∀ N, mu = ∑ n ∈ Finset.range N, piece n + remainder N)
    (hr : Tendsto (fun N => remainder N univ) atTop (𝓝 0)) :
    mu = Measure.sum piece := by
  ext B hB
  have hrB :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => zero_le) (fun _ => measure_mono (subset_univ B))
  have hsum := (ENNReal.tendsto_nat_tsum (fun n => piece n B)).add hrB
  have he (N : ℕ) : mu B = (∑ n ∈ Finset.range N, piece n B) + remainder N B := by
    rw [hsplit N, Measure.add_apply, Measure.finsetSum_apply]
  have hc :=
    hsum.congr (fun N => (he N).symm)
  rw [Measure.sum_apply _ hB]
  simpa only [add_zero] using tendsto_nhds_unique tendsto_const_nhds hc
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
