module

public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Distributions

namespace DOZZ

/-- Positive-drift Brownian motion stopped at its first hit of `m`. -/
def positiveDriftFirstHitSegment (ν m : ℝ) (p : BrownianPath) :
    StoppedBrownianPath :=
  let U := driftedBrownianPath ν p
  let τ := firstPassageTime U m
  (τ, stopBrownianPath U τ)

/-- Reverse and recenter the positive-drift first-hit path at `c`. -/
def reversedPositiveFirstHitSegment (ν c : ℝ) (p : BrownianPath) :
    StoppedBrownianPath :=
  let U := driftedBrownianPath ν p
  let τ := firstPassageTime U c
  (τ, ⟨fun t => U (τ - min t τ) - c, by fun_prop⟩)

/-- Stop a negative conditioned path at its last visit to `-c`. -/
def negativeConditionedLastExitSegment (c : ℝ) (p : BrownianPath) :
    StoppedBrownianPath :=
  let τ := negativeLastExitTime p c
  (τ, stopBrownianPath p τ)

/-- The rate-`2ν` exponential law of the Brownian maximum, written as a measure on the real
line. -/
def brownianMaximumReferenceLaw (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun m =>
    ENNReal.ofReal (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0))

/-- Recenter the part of a negative conditioned path after its last visit to `-c`. -/
def negativeConditionedPostLastExitPath (c : ℝ) (p : BrownianPath) : BrownianPath :=
  let τ := negativeLastExitTime p c
  ⟨fun t => p (τ + t) + c, by fun_prop⟩

/-- Admissible logarithmic regularization on the open chart `U`: a centered Gaussian family in
`(ε, x)`, jointly measurable at each scale, with the mixed logarithmic covariance bound, the
coarse variance and same-center bounds, the separated off-diagonal limit `log (1/|x-y|) + H x y`
with a continuous regular part, and fixed-coarse-scale limits. -/
structure IsAdmissibleLogRegularization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) : Prop where
  measurableAtScale : ∀ ε, Measurable (fun q : Ω × ℂ => Y q.1 ε q.2)
  openChart : IsOpen U
  densityContinuous : ContinuousOn dens U
  densityPositive : ∀ x ∈ U, 0 < dens x
  cutoffPositive : 0 < ε₀
  gaussian : ∀ (n : ℕ) (q : Fin n → ℝ × ℂ), (∀ i, 0 < (q i).1 ∧ (q i).1 ≤ ε₀) →
    IsCenteredJointlyGaussian P (fun ω i => Y ω (q i).1 (q i).2)
  covarianceBound : ∀ K, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε δ, 0 < ε → ε ≤ ε₀ → 0 < δ → δ ≤ ε₀ →
      ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y) -
          Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C
  coarseVarianceBound : ∀ K, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ε₀ →
      ∀ x ∈ K,
        |gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x) - (k : ℝ)| ≤ C
  coarseMixedBound : ∀ K, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ε₀ →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) →
        ∀ x ∈ K,
          |gaussianCovariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x)
              (fun ω => Y ω ε x) - (k : ℝ)| ≤ C
  offDiagonalLimit : ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
    ∀ K, IsCompact K → K ⊆ U → ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε', 0 < ε → ε ≤ min δ ε₀ → 0 < ε' → ε' ≤ min δ ε₀ →
        ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ →
          |gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω ε' y) -
            (Real.log (1 / ‖x - y‖) + H x y)| < η
  fixedCoarseLimit : ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ,
    ∀ K, IsCompact K → K ⊆ U → ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ε₀ → ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ ε₀ →
        ∀ x ∈ K, ∀ y ∈ K,
          |gaussianCovariance P (fun ω => Y ω ε x)
              (fun ω => Y ω (Real.exp (-(k : ℝ))) y) - coarseKernel k x y| < η

/-- The reduced four-point correlation `T`, literally as in [KRV, (Tdefi0)]. -/
def fourPointT {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ : ℝ)
    (α₀ α₁ α₂ α₃ : ℝ) (z : ℂ) : ℝ :=
  2 * μ ^ (-fourPointSExp γ α₀ α₁ α₂ α₃) / γ *
    Real.Gamma (fourPointSExp γ α₀ α₁ α₂ α₃) *
      (∫⁻ ω, ENNReal.rpow
        (coulombMass γ (M ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
        (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P).toReal

end DOZZ
