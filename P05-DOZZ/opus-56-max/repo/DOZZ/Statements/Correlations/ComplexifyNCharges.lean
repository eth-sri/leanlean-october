module

public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import Mathlib.Analysis.Analytic.Basic

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal Distributions
universe u

namespace DOZZ

/-- The regularized Wick integral of a bounded continuous test against an admissible field. -/
def regularizedLogChaosTestMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (γ r : ℝ) (ω : Ω) (f : BoundedContinuousFunction ℂ ℝ) : ℝ :=
  ∫ x, f x * Real.exp
    (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) ∂logRegularizationReference U dens

/-- A measurable random measure carried by `U`, finite on compact subsets of `U`, whose integrals
of continuous tests with compact support in `U` are the limits in probability of the
regularized Wick integrals. -/
def IsAdmissibleGMCVersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (γ : ℝ) (M : Ω → Measure ℂ) : Prop :=
  Measurable M ∧ (∀ ω, M ω Uᶜ = 0) ∧ (∀ ω K, IsCompact K → K ⊆ U → M ω K < ⊤) ∧
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport (f : ℂ → ℝ) → tsupport (f : ℂ → ℝ) ⊆ U →
        TendstoInMeasure P
          (fun r ω => regularizedLogChaosTestMass P U dens Y γ r ω f) atTop
          (fun ω => ∫ x, f x ∂M ω)

/-- Two admissible regularizations of one field are compatible when they are jointly Gaussian,
their mixed covariance obeys the logarithmic bound, the second has the same-center coarse estimate
against the first one's coarse barrier family, and both the separated off-diagonal and the
fixed-coarse covariances of the second approach those of the first. -/
def IsCompatibleAdmissibleRegularizations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ) : Prop :=
  (∀ (n : ℕ) (q : Fin n → Bool × ℝ × ℂ),
      (∀ i, 0 < (q i).2.1 ∧ (q i).2.1 ≤ min ε₀ ε₁) →
      IsCenteredJointlyGaussian P (fun ω i =>
        if (q i).1 then Y ω (q i).2.1 (q i).2.2 else Z ω (q i).2.1 (q i).2.2)) ∧
  (∀ K, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε δ, 0 < ε → ε ≤ ε₀ → 0 < δ → δ ≤ ε₁ →
      ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Z ω δ y) -
          Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C) ∧
  (∀ K, IsCompact K → K ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ε₀ →
      ∀ ε, 0 < ε → ε ≤ min ε₁ (Real.exp (-(k : ℝ))) → ∀ x ∈ K,
        |gaussianCovariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x)
            (fun ω => Z ω ε x) - (k : ℝ)| ≤ C) ∧
  (∀ K, IsCompact K → K ⊆ U → ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε δ' : ℝ, 0 < ε → ε ≤ min δ (min ε₀ ε₁) →
      0 < δ' → δ' ≤ min δ (min ε₀ ε₁) → ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ →
        |gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Z ω δ' y) -
            gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ' y)| < η ∧
        |gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Z ω δ' y) -
            gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ' y)| < η) ∧
  (∀ K, IsCompact K → K ⊆ U → ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ min ε₀ ε₁ →
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ (min ε₀ ε₁) →
      ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Y ω (Real.exp (-(k : ℝ))) y) -
          gaussianCovariance P (fun ω => Y ω ε x)
            (fun ω => Y ω (Real.exp (-(k : ℝ))) y)| < η)

/-- The retained half-line mass after the last exit of the negative-side path from `-c`. -/
def twoSidedReflectionCutMass {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s, (if -((negativeLastExitTime (B ω).2 c : ℝ)) ≤ s then
      ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) else 0) ∂Z ω

/-- The reflection coefficient is defined on the physical interval away from the Gamma poles
`p_α∈ℕ_{>0}`. At those points the statement is its meromorphic continuation, not the totalized
point value of `Real.Gamma` or `Complex.Gamma`. -/
def ReflectionPoleFree (γ α : ℝ) : Prop :=
  ∀ n : ℕ, reflectionExponent γ α ≠ (n + 1 : ℕ)

/-- The charge sum in the N-insertion zero-mode exponent. -/
def nPointSExp {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) : ℝ :=
  ((∑ i : Fin N, α i) - 2 * Q γ) / γ

/-- The extended Seiberg domain of [KRV, (ThextendedSeibergbounds)], for N charges. -/
def ExtendedSeibergN {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) : Prop :=
  (∀ i, α i < Q γ) ∧
    -nPointSExp γ α < 4 / γ ^ 2 ∧
      ∀ i, -nPointSExp γ α < 2 / γ * (Q γ - α i)

/-- The finite-position Coulomb prefactor in [KRV, (Z1)]. Its real-power totalization at coincident
positions lies outside the domain of that formula; all theorems using it require pairwise distinct
points. -/
def nPointCoulombPrefactor {N : ℕ}
    (α : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N,
    if i < j then Real.rpow ‖z i - z j‖ (-(α i * α j)) else 1

/-- The unit-volume N-point moment, literally extending the formulas [KRV, (Z1)] and
[KRV, (unitvol)]. Its interpretation in [KRV] and all theorems using it are restricted to
`ExtendedSeibergN`, where the moment is finite; `toReal` is only a totalized extension away from
that domain. -/
def unitVolumeNPointCorrelation {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (M : Ω → Measure ℂ) (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  2 / γ * nPointCoulombPrefactor α z *
    (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z 0) (-nPointSExp γ α) ∂P).toReal

/-- Embed real charges in the complex charge space. -/
def complexifyNCharges {N : ℕ} (α : Fin N → ℝ) : Fin N → ℂ :=
  fun i => (α i : ℂ)

end DOZZ
