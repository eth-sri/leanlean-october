module

public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Metric
open scoped ENNReal NNReal
universe u

namespace DOZZ

/-- Transition density for the negative of the positive conditioned diffusion. -/
def negativeConditionedTransitionDensity (ν t x y : ℝ) : ℝ :=
  conditionedPositiveTransitionDensity ν t (-x) (-y)

/-- A finite-dimensional density after the entrance time, with the state at time zero fixed. -/
def negativeConditionedTransitionChainDensity (ν t₀ x₀ : ℝ) :
    List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      negativeConditionedTransitionDensity ν (t - t₀) x₀ x *
        negativeConditionedTransitionChainDensity ν t x ts xs
  | _, _ => 0

/-- The entrance finite-dimensional density of the negative conditioned path. The first time is
sampled from the entrance law; later coordinates use the Doob transition density. -/
def negativeConditionedFDDDensity (ν : ℝ) : List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      conditionedPositiveEntranceDensity ν t (-x) *
        negativeConditionedTransitionChainDensity ν t x ts xs
  | _, _ => 0

/-- A probability law on continuous paths is the drift-`ν` Brownian law conditioned to stay
negative, with entrance at zero, exactly when its finite-dimensional laws have the entrance and
Doob-transition densities above. This is a source characterization, not a chosen representative. -/
def IsNegativeConditionedBrownianLaw (ν : ℝ) (P : Measure BrownianPath) : Prop :=
  0 ≤ ν ∧ IsProbabilityMeasure P ∧
    (∀ᵐ p ∂P, p 0 = 0) ∧
      ∀ (n : ℕ), 0 < n →
        ∀ times : Fin n → ℝ≥0,
          (∀ i, 0 < (times i : ℝ)) → StrictMono times →
            P.map (fun p i => p (times i)) =
              (volume : Measure (Fin n → ℝ)).withDensity
                (fun x => ENNReal.ofReal
                  (max 0 (negativeConditionedFDDDensity ν
                    (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i))))

/-- A random continuous path has the source-characterized conditioned law if its path-space
pushforward has the finite-dimensional laws in `IsNegativeConditionedBrownianLaw`. -/
def IsNegativeConditionedBrownianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → BrownianPath) (ν : ℝ) : Prop :=
  AEMeasurable B P ∧ IsNegativeConditionedBrownianLaw ν (P.map B)

/-- Two independent copies of the negative conditioned entrance path form the two-sided radial
path. The positive and negative half-lines are retained as separate continuous paths. -/
def IsTwoSidedConditionedBrownianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → BrownianPath × BrownianPath) (ν : ℝ) : Prop :=
  IsNegativeConditionedBrownianProcess P (fun ω => (B ω).1) ν ∧
    IsNegativeConditionedBrownianProcess P (fun ω => (B ω).2) ν ∧
      IndepFun (fun ω => (B ω).1) (fun ω => (B ω).2) P

/-- Join two entrance paths on the two half-lines. At the origin the two versions agree almost
surely by the entrance condition. -/
def twoSidedConditionedValue {Ω : Type*}
    (B : Ω → BrownianPath × BrownianPath) (ω : Ω) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then (B ω).1 ⟨s, hs⟩ else (B ω).2 ⟨-s, by linarith⟩

/-- A simultaneous all-parameter coupling of the two independent negative conditioned paths.
The order and path continuity fields are the quantitative output used at zero-drift endpoints. -/
def IsOrderedTwoSidedConditionedCoupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ → Ω → BrownianPath × BrownianPath) : Prop :=
  (∀ ν : ℝ, 0 ≤ ν → IsTwoSidedConditionedBrownianProcess P (B ν) ν) ∧
    ∀ᵐ ω ∂P,
      (∀ ν ν' : ℝ, 0 ≤ ν → ν ≤ ν' →
        ∀ t : ℝ≥0,
          (B ν' ω).1 t ≤ (B ν ω).1 t ∧
            (B ν ω).1 t ≤ (B ν' ω).1 t + (ν' - ν) * (t : ℝ) ∧
            (B ν' ω).2 t ≤ (B ν ω).2 t ∧
              (B ν ω).2 t ≤ (B ν' ω).2 t + (ν' - ν) * (t : ℝ)) ∧
        Tendsto (fun ν : ℝ => B ν ω) (𝓝[>] 0) (𝓝 (B 0 ω))

/-- Remove the radial Brownian Wick factor from the plane GMC and project by logarithmic radius.
Its reference intensity is `2π ds`; this is the measure-valued lateral-chaos interface used by
the reflection integral. -/
def lateralProjectedGMC (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) : Measure ℝ :=
  (M.withDensity fun x =>
    ENNReal.ofReal (if ‖x‖ = 0 then 0 else
      Real.exp (-γ * A (-Real.log ‖x‖) +
        γ * Q γ * |Real.log ‖x‖|))).map (fun x => -Real.log ‖x‖)

end DOZZ
