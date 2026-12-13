/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace DOZZ

open Complex Filter MeasureTheory Set Topology

/-! ## Defs -/

/-- `Q = 2/γ + γ/2` ([KRV, (valueQ)]). -/
def Q (γ : ℝ) : ℝ := 2 / γ + γ / 2

/-- `l(x) = Γ(x)/Γ(1-x)` ([KRV, (Defl)]). Literal quotient; Mathlib's `Gamma` is totalized to `0`
at nonpositive integers, so identities involving `l` are stated away from poles. -/
def lFun (x : ℂ) : ℂ := Gamma x / Gamma (1 - x)

/-- The integrand of `ln Υ_{γ/2}(z)` in [KRV, (def:upsilon)], as a function of `t > 0`. -/
def upsilonLogIntegrand (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((Q γ / 2 - z) ^ 2 * Real.exp (-t)
    - Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2
      / (Real.sinh (t * γ / 4) * Real.sinh (t / γ))) / t

/-- `ln Υ_{γ/2}(z) = ∫₀^∞ …` ([KRV, (def:upsilon)]), meaningful on the strip `0 < Re z < Q`. -/
def upsilonLog (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), upsilonLogIntegrand γ z t

/-- `U` is the function `Υ_{γ/2}` of [KRV, (def:upsilon)]: entire, and equal to
`exp (upsilonLog γ z)` on the strip `0 < Re z < Q`. (Uniqueness is the identity theorem;
existence is part of `dozz_existence`.) -/
def IsUpsilon (γ : ℝ) (U : ℂ → ℂ) : Prop :=
  Differentiable ℂ U ∧
    ∀ z : ℂ, 0 < z.re → z.re < Q γ → U z = Complex.exp (upsilonLog γ z)

/-- The positive real base `π μ l(γ²/4)` shared by `C^{DOZZ}` and `R^{DOZZ}`
([KRV, (DOZZformula) and (defRDOZZ)]); `l(γ²/4)` is real for real `γ`. -/
def dozzBase (γ μ : ℝ) : ℝ := Real.pi * μ * (lFun ((γ : ℂ) ^ 2 / 4)).re

/-- The DOZZ formula `C_γ^{DOZZ}` ([KRV, (DOZZformula)]), built from a given `Υ_{γ/2} = U`;
`ᾱ = α₁ + α₂ + α₃`. -/
def dozzFormula (γ μ : ℝ) (U : ℂ → ℂ) (α₁ α₂ α₃ : ℂ) : ℂ :=
  ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ ((2 * Q γ - (α₁ + α₂ + α₃)) / γ) *
    (deriv U 0 * U α₁ * U α₂ * U α₃) /
    (U ((α₁ + α₂ + α₃ - 2 * Q γ) / 2) * U ((α₁ + α₂ + α₃) / 2 - α₁) *
      U ((α₁ + α₂ + α₃) / 2 - α₂) * U ((α₁ + α₂ + α₃) / 2 - α₃))

/-- `R^{DOZZ}(α)` ([KRV, (defRDOZZ)]). -/
def reflectionDOZZ (γ μ : ℝ) (α : ℂ) : ℂ :=
  -(((dozzBase γ μ : ℝ) : ℂ) ^ (2 * (Q γ - α) / γ)) *
    (Gamma (-(γ * (Q γ - α) / 2)) / Gamma (γ * (Q γ - α) / 2)) *
    (Gamma (-(2 * (Q γ - α) / γ)) / Gamma (2 * (Q γ - α) / γ))

/-- `s = (Σ α_k - 2Q)/γ` ([KRV, (defs)]) for three insertions. -/
def sExp (γ : ℝ) (α₁ α₂ α₃ : ℝ) : ℝ := (α₁ + α₂ + α₃ - 2 * Q γ) / γ

/-- Extended Seiberg bounds ([KRV, (ThextendedSeibergbounds)]) for `N = 3`: `α_k < Q` and
`-s < min (4/γ²) (min_k 2(Q-α_k)/γ)`. -/
def ExtendedSeiberg3 (γ α₁ α₂ α₃ : ℝ) : Prop :=
  α₁ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧
    -sExp γ α₁ α₂ α₃ <
      min (4 / γ ^ 2) (min (2 / γ * (Q γ - α₁)) (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃))))

/-- `𝒜_γ(χ, α₁, α₂, α₃)` ([KRV, (Aformula)]), `ᾱ = α₁ + α₂ + α₃`. -/
def shiftCoeffA (γ : ℝ) (χ α₁ α₂ α₃ : ℂ) : ℂ :=
  lFun (-χ ^ 2) * lFun (χ * α₁) * lFun (χ * α₁ - χ ^ 2) *
      lFun (χ / 2 * ((α₁ + α₂ + α₃) - 2 * α₁ - χ)) /
    (lFun (χ / 2 * ((α₁ + α₂ + α₃) - χ - 2 * Q γ)) * lFun (χ / 2 * ((α₁ + α₂ + α₃) - 2 * α₃ - χ)) *
      lFun (χ / 2 * ((α₁ + α₂ + α₃) - 2 * α₂ - χ)))

/-- The dual cosmological constant `μ̃ = (μ π l(γ²/4))^{4/γ²} / (π l(4/γ²))` ([KRV, §1.2]). It
may be negative or singular; it is an algebraic coefficient, not a coupling. -/
def dualMu (γ μ : ℝ) : ℂ :=
  ((dozzBase γ μ : ℝ) : ℂ) ^ ((4 / γ ^ 2 : ℝ) : ℂ) / (Real.pi * lFun ((4 / γ ^ 2 : ℝ) : ℂ))

end DOZZ

namespace DOZZ

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal NNReal

/-- `|x|_+ = max(1, |x|)` (notation of [KRV, §2.1]). -/
def normPlus (x : ℂ) : ℝ := max 1 ‖x‖

/-- The covariance kernel `G(x,y) = log(1/|x-y|) + log|x|_+ + log|y|_+` ([KRV, (hatGformula)]),
off the diagonal (the diagonal is Lebesgue-null and circle-measure-null wherever used). -/
def gffKernel (x y : ℂ) : ℝ := -Real.log ‖x - y‖ + Real.log (normPlus x) + Real.log (normPlus y)

/-- Smooth compactly supported real test functions on `ℂ`. -/
abbrev TestFn := 𝓓((⊤ : Opens ℂ), ℝ)

/-- Real distributions on `ℂ`. -/
abbrev Distr := 𝓓'((⊤ : Opens ℂ), ℝ)

/-- The covariance form `∬ f(x) G(x,y) g(y) dx dy`. -/
def gffCov (f g : TestFn) : ℝ := ∫ x, ∫ y, f x * gffKernel x y * g y

/-- `X` is the equator-pinned GFF of [KRV, §2.1] under `P`: each test evaluation is measurable
and centered Gaussian with variance `gffCov f f`. Since `X ω` is linear, this fixes every
finite-dimensional law (joint Gaussianity with covariance `gffCov`). -/
def IsEquatorGFF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ f : TestFn, Measurable (fun ω => X ω f) ∧
      ∃ v : ℝ≥0, (v : ℝ) = gffCov f f ∧ P.map (fun ω => X ω f) = gaussianReal 0 v

/-- Uniform probability measure on the circle of center `x` and radius `e^{-r}`. -/
def circleMeasure (x : ℂ) (r : ℝ) : Measure ℂ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume.restrict (Ioc 0 (2 * Real.pi))).map (circleMap x (Real.exp (-r)))

/-- Cross energy `∬ f(y) G(y,z) dy dσ_{x,r}(z)`. -/
def circleCross (x : ℂ) (r : ℝ) (f : TestFn) : ℝ :=
  ∫ y, f y * ∫ z, gffKernel y z ∂circleMeasure x r

/-- Self-energy `∬ G dσ_{x,r} dσ_{x,r}` of the circle measure (`= E[X_r(x)²]`). -/
def circleSelfEnergy (x : ℂ) (r : ℝ) : ℝ :=
  ∫ z, ∫ w, gffKernel z w ∂circleMeasure x r ∂circleMeasure x r

/-- Log-energy `∬ G d(f dx − σ) d(f dx − σ)` of the signed measure `f dx − σ_{x,r}`. -/
def circleEnergyGap (x : ℂ) (r : ℝ) (f : TestFn) : ℝ :=
  gffCov f f - 2 * circleCross x r f + circleSelfEnergy x r

/-- `Xc ω x r` is the circle average `X_r(x)` of [KRV, (circleav)] (radius `e^{-r}`): jointly
measurable in `(ω, x)` for each `r`, and the `L²(P)` limit of `X(f_n)` along every test sequence
converging to the circle measure in log-energy. -/
def IsCircleAverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) : Prop :=
  (∀ r : ℝ, Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r)) ∧
    (∀ (x : ℂ) (r : ℝ), MemLp (fun ω => Xc ω x r) 2 P) ∧
    ∀ (x : ℂ) (r : ℝ) (f : ℕ → TestFn),
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) →
        Tendsto (fun n => eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P) atTop (𝓝 0)

/-- The regularized chaos `e^{γ X_r(x) − γ² E[X_r(x)²]/2} |x|_+^{-4} d²x` ([KRV, (Meps1)]). -/
def regularizedGMC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) : Measure ℂ :=
  volume.withDensity fun x =>
    ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)
      * normPlus x ^ (-4 : ℝ))

/-- `M` is the GMC `M_γ` of the field `X` ([KRV, (law)]): a finite random measure such that, for
some (hence, a.s., every) circle-average process `Xc` of `X`, `∫ f dM_r → ∫ f dM` in probability
as `r → ∞` for every bounded continuous `f` (convergence in probability in the weak topology).
The `∃` keeps the predicate non-vacuous. -/
def IsGMCOf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (γ : ℝ)
    (M : Ω → Measure ℂ) : Prop :=
  (∀ ω, IsFiniteMeasure (M ω)) ∧
    ∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
      ∀ f : BoundedContinuousFunction ℂ ℝ,
        TendstoInMeasure P (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
          (fun ω => ∫ x, f x ∂M ω)

/-- `ρ(α₁,α₂,α₃) = ∫ |x|_+^{γᾱ} |x|^{-γα₁} |x-1|^{-γα₂} M_γ(d²x)` ([KRV, §2.3]). -/
def rho (γ : ℝ) (M : Measure ℂ) (α₁ α₂ α₃ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (normPlus x ^ (γ * (α₁ + α₂ + α₃))
    / (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))) ∂M

/-- The structure constant by the moment formula [KRV, (expression3pointstruct)]:
`C_γ = 2 μ^{-s} γ^{-1} Γ(s) E[ρ^{-s}]`. -/
def structureConstant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ) : ℝ :=
  2 * μ ^ (-sExp γ α₁ α₂ α₃) / γ * Real.Gamma (sExp γ α₁ α₂ α₃) *
    (∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P).toReal

/-- The unit-volume structure constant `C̄ = μ^s C / Γ(s) = (2/γ) E[ρ^{-s}]` ([KRV, (unitvol)]). -/
def unitVolumeStructureConstant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) : ℝ :=
  2 / γ * (∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P).toReal

/-! ## Brownian -/

/-- A continuous real path indexed by nonnegative time. -/
abbrev BrownianPath := C(ℝ≥0, ℝ)

/-- Two-sided continuous paths use the evaluation-generated Borel structure. -/
abbrev TwoSidedPath := C(ℝ, ℝ)

/-- The heat-kernel density for a Brownian increment of duration `t`. -/
def brownianHeatDensity (t x : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(x ^ 2) / (2 * t)) / Real.sqrt (2 * Real.pi * t) else 0

/-- The positive harmonic function for Brownian motion with drift `ν`, with its BES(3) limit at
`ν = 0`. -/
def conditionedH (ν x : ℝ) : ℝ :=
  if ν = 0 then x else 1 - Real.exp (-2 * ν * x)

/-- The Doob `h`-transform transition density on `(0,∞)`. At zero drift this is the BES(3)
transition density obtained from `h(x)=x`. See [KRV, §12.4]. -/
def conditionedPositiveTransitionDensity (ν t x y : ℝ) : ℝ :=
  if 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y then
    Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
      (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
      conditionedH ν y / conditionedH ν x
  else 0

/-- The entrance density at zero for the drift-`ν` positive conditioned process. At `ν=0` it is
the Maxwell density of BES(3). See [KRV, §12.4]. -/
def conditionedPositiveEntranceDensity (ν t y : ℝ) : ℝ :=
  if 0 ≤ ν ∧ 0 < t ∧ 0 < y then
    if ν = 0 then
      Real.sqrt (2 / Real.pi) * y ^ 2 / t ^ (3 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * t))
    else
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * (y * Real.sinh (ν * y) / ν) *
        Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2)
  else 0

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

/-- A lateral chaos is the stationary, locally finite Radon-measure law obtained after removing
the radial Wick factor. This output predicate is intentionally measure-valued: no angular density
is asserted. The radial witness is tied to the circle average: for each fixed `s`,
`A ω s = Xc ω 0 s` almost surely. The polar decomposition `equatorGFF_lateral_GMC_decomposition`
ties it to `IsGMCOf`. -/
def IsSourceLateralProjection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ)
    (Z : Ω → Measure ℝ) : Prop :=
  IsEquatorGFF P X ∧ IsGMCOf P X γ M ∧
    ∃ A : Ω → TwoSidedPath,
      (∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
        ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω 0 = 0) ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (t : ℝ)) P ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (-(t : ℝ))) P ∧
        IndepFun (fun ω => fun t : ℝ≥0 => A ω (t : ℝ))
          (fun ω => fun t : ℝ≥0 => A ω (-(t : ℝ))) P ∧
        AEMeasurable
          (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IndepFun (fun ω => A ω)
          (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        (∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω))

/-- Source carrier: the lateral projection along the circle-average radial path.
The moment, stationarity, and symmetry fields are
consequences of this polar projection; they do not by themselves characterize a lateral GMC law. -/
def IsLateralGMCOf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) : Prop :=
  0 < γ ∧ γ < 2 ∧ IsProbabilityMeasure P ∧ AEMeasurable Z P ∧
    (∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Set.Icc a b) < ⊤) ∧
      (∀ t : ℝ,
        P.map (fun ω => (Z ω).map (fun s => s + t)) = P.map Z) ∧
      P.map (fun ω => (Z ω).map (fun s => -s)) = P.map Z ∧
        (∀ a b : ℝ, a < b →
          ∫⁻ ω, Z ω (Set.Ioc a b) ∂P = ENNReal.ofReal (2 * Real.pi * (b - a))) ∧
        ∃ X : Ω → Distr, ∃ M : Ω → Measure ℂ,
          IsSourceLateralProjection P X γ M Z

/-- The two-sided Wick integral against the angularly projected chaos measure. -/
def twoSidedReflectionMass {Ω : Type*} (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) ∂Z ω

/-- `p_α = 2(Q−α)/γ`, the reflection exponent in [KRV, (defunitR) and (deffullR)]. -/
def reflectionExponent (γ α : ℝ) : ℝ := 2 * (Q γ - α) / γ

/-- The reflection data predicate binds two independent conditioned paths and one independent
stationary lateral chaos. -/
def IsReflectionData {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ α : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) : Prop :=
  IsTwoSidedConditionedBrownianProcess P B (Q γ - α) ∧
    IsLateralGMCOf P γ Z ∧ IndepFun B Z P

/-- The unit-volume reflection moment `R̄(α)` of [KRV, (defunitR)]. -/
def reflectionBarR {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ α : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) (reflectionExponent γ α) ∂P).toReal

/-- The probabilistic full reflection coefficient of [KRV, (deffullR)]. -/
def reflectionR {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ μ α : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) : ℝ :=
  μ ^ (reflectionExponent γ α) * Real.Gamma (-(reflectionExponent γ α)) *
    reflectionExponent γ α * reflectionBarR P γ α B Z

/-- A lifetime-marked continuous path, held constant after its lifetime. -/
abbrev StoppedBrownianPath := ℝ≥0 × BrownianPath

/-- Add a deterministic drift to a continuous path. -/
def driftedBrownianPath (ν : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p t + ν * (t : ℝ), by fun_prop⟩

/-- Stop a continuous path at the given lifetime and hold its endpoint afterwards. -/
def stopBrownianPath (p : BrownianPath) (τ : ℝ≥0) : BrownianPath :=
  ⟨fun t => p (min t τ), by fun_prop⟩

/-- First passage time of the path `p` to the upper level `c`. -/
def firstPassageTime (p : BrownianPath) (c : ℝ) : ℝ≥0 :=
  sInf {t | c ≤ p t}

/-- Last exit time of a negative conditioned path from `-c`. It is measurable on the
continuous-path carrier; finiteness and attainment are conclusions under the conditioned law. -/
def negativeLastExitTime (p : BrownianPath) (c : ℝ) : ℝ≥0 :=
  sSup {t | p t = -c}

/-- The maximum value of a continuous path with drift `-ν`, totalized by `sSup` off the
almost-sure finite-attained locus. -/
def driftedBrownianMaximum (ν : ℝ) (p : BrownianPath) : ℝ :=
  sSup (Set.range fun t : ℝ≥0 => p t - ν * (t : ℝ))

/-- The least time at which the totalized maximum is attained. -/
def driftedBrownianMaximumTime (ν : ℝ) (p : BrownianPath) : ℝ≥0 :=
  sInf {t | p t - ν * (t : ℝ) = driftedBrownianMaximum ν p}

/-- The path before its maximum, recorded as a lifetime-marked stopped path. -/
def brownianPreMaximumSegment (ν : ℝ) (p : BrownianPath) : StoppedBrownianPath :=
  let σ := driftedBrownianMaximumTime ν p
  (σ, stopBrownianPath ⟨fun t => p t - ν * (t : ℝ), by fun_prop⟩ σ)

/-- The path after its maximum, recentered to start at zero. -/
def brownianPostMaximumPath (ν : ℝ) (p : BrownianPath) : BrownianPath :=
  let σ := driftedBrownianMaximumTime ν p
  let m := driftedBrownianMaximum ν p
  ⟨fun t => p (σ + t) - ν * ((σ + t : ℝ≥0) : ℝ) - m, by fun_prop⟩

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

/-! The statement `DOZZ.brownianPath_measurableSpace_eq_iSup_comap_eval`, proved in this file. -/

/-- The standard compact-open Borel sigma algebra is generated by path evaluations. -/
theorem brownianPath_measurableSpace_eq_iSup_comap_eval :
    (inferInstance : MeasurableSpace BrownianPath) =
      ⨆ t : ℝ≥0, (inferInstance : MeasurableSpace ℝ).comap (fun p : BrownianPath => p t) :=
  ContinuousMap.measurableSpace_eq_iSup_comap_eval

/-! ## Complex -/

/-- Literal finite-coordinate polydisc. -/
def complexPolydisc {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) : Set (Fin N → ℂ) :=
  {z | ∀ i, ‖z i - a i‖ < R i}

/-- Finite probability upper tail, the literal object of [KRV, Lemma 10.4]. -/
def realUpperTail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (_hY : AEMeasurable Y P) (t : ℝ) : ℝ := (P {ω | t < Y ω}).toReal

/-- The two subtracted terms of [KRV, Lemma 10.4]; c₁,c₂ > 0 and β₁ < β₂ in the theorem. -/
def twoTailRational (c₁ c₂ β₁ β₂ : ℝ) (s : ℂ) : ℂ :=
  (c₁ : ℂ) * s / ((β₁ : ℂ) - s) + (c₂ : ℂ) * s / ((β₂ : ℂ) - s)

/-- Horizontal strip, for germ continuation in the final quotient argument and in
`meromorphicOn_strip_constant_of_dense_periods`; see [KRV, §10.6 and §11]. -/
def horizontalStrip (h : ℝ) : Set ℂ := {z | |z.im| < h}

end DOZZ

/-! ## GFFStructure -/

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Literal closed circle potential on its domain `d ≥ 0`, `a, b > 0` (see [KRV, (hatGformula)] and
[KRV, (circleav)]). The series also covers `u = 1`. -/
def circleLogPotential (d₀ : ℝ≥0)
    (a₀ b₀ : {r : ℝ // 0 < r}) : ℝ :=
  let d : ℝ := d₀
  let a : ℝ := a₀
  let b : ℝ := b₀
  if d = 0 then Real.log (max a b)
  else if d + a ≤ b then Real.log b
  else if b ≤ |d - a| then Real.log (max d a)
  else
    let θ := Real.arccos ((b ^ 2 - d ^ 2 - a ^ 2) / (2 * d * a))
    let c := max d a
    let u := min d a / c
    Real.log b + θ / Real.pi * Real.log (c / b) +
      (1 / Real.pi) * ∑' k : ℕ,
        (-1 : ℝ) ^ k * u ^ (k + 1) * Real.sin ((k + 1 : ℕ) * θ) /
          ((k + 1 : ℕ) : ℝ) ^ 2

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Evaluation of `Y = X - m_R(X)` for the exterior-pinned Markov decomposition
`DOZZ.exists_exteriorPinned_markov_uniform` (see [KRV, Lemma 7.3]). -/
def exteriorPinnedEvaluation {Ω : Type*} (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (_hR : 0 < R) (ω : Ω) (f : TestFn) : ℝ :=
  X ω f - Xc ω 0 (-Real.log R) * (∫ x : ℂ, f x)

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Correlated equator-restoration scalar `L = m₁(Y)`, used in
`DOZZ.exists_exteriorPinned_markov_uniform`. -/
def equatorRestorationScalar {Ω : Type*}
    (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (_hR : 0 < R) (ω : Ω) : ℝ :=
  Xc ω 0 0 - Xc ω 0 (-Real.log R)

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Exterior-pinned kernel, used for `R > 1`. -/
def exteriorPinnedKernel (R : ℝ) (_hR : 0 < R) (x y : ℂ) : ℝ :=
  -Real.log ‖x - y‖ + Real.log (max ‖x‖ R) + Real.log (max ‖y‖ R) - Real.log R

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Disk Green integrand, zero-extended off the positive-radius disk product and at its diagonal.
The diagonal choice is null for area integrals and for products of two circle measures. -/
def diskGreenKernel (c : ℂ) (ρ : ℝ) (_hρ : 0 < ρ) (z w : ℂ) : ℝ := by
  classical
  exact if z ∈ ball c ρ ∧ w ∈ ball c ρ ∧ z ≠ w then
    Real.log ‖((ρ : ℂ) ^ 2 - (z - c) * star (w - c)) / ((ρ : ℂ) * (z - w))‖
  else 0

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Zero-extension covariance on global tests, used in `DOZZ.exists_exteriorPinned_markov_uniform`.
The inner integral is explicitly parenthesized. Diagonal `log 0` is used only under volume. -/
def diskGreenCovariance (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (f g : TestFn) : ℝ :=
  ∫ z in ball c ρ, f z * (∫ w in ball c ρ, diskGreenKernel c ρ hρ z w * g w)

end DOZZ

end

section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

universe u

namespace DOZZ

/-- Smooth Poisson collar density in Cartesian coordinates. -/
def poissonCollarValue (c z : ℂ) (ρ : ℝ) (_hρ : 0 < ρ)
    (_hz : z ∈ ball c ρ) (q : ℝ → ℝ) (w : ℂ) : ℝ :=
  q (‖w - c‖ - ρ) * (ρ ^ 2 - ‖z - c‖ ^ 2) /
    (2 * Real.pi * ‖w - c‖ * ‖c + (ρ : ℂ) * (w - c) / (‖w - c‖ : ℂ) - z‖ ^ 2)

end DOZZ

end

namespace DOZZ

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal NNReal

/-! ## GMC -/

/-- A finite family is centered jointly Gaussian when each real linear combination is a centered
Gaussian and is in `L²`. See [KRV, Theorem 12.1]. -/
def IsCenteredJointlyGaussian {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i, AEMeasurable (fun ω => Z ω i) P) ∧
      ∀ a : ι → ℝ,
        MemLp (fun ω => ∑ i, a i * Z ω i) 2 P ∧
          ∃ v : ℝ≥0,
            P.map (fun ω => ∑ i, a i * Z ω i) = gaussianReal 0 v

/-- The mixed second moment of centered square-integrable real random variables; it is their
covariance under those centering hypotheses. All uses below supply centering and `L²`, so the
Bochner integral is genuine. See [KRV, Theorem 12.1]. -/
def gaussianCovariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y Z : Ω → ℝ) : ℝ :=
  ∫ ω, Y ω * Z ω ∂P

/-- The variance of a centered square-integrable real random variable. See [KRV, Theorem 12.1]. -/
def gaussianVariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  gaussianCovariance P Z Z

/-- `L` belongs to the Gaussian `L²(P)` closure of the real test evaluations of `X`.
See [KRV, Theorem 12.1]. -/
def IsGaussianL2Limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (L : Ω → ℝ) : Prop :=
  MemLp L 2 P ∧
    ∃ f : ℕ → TestFn,
      Tendsto (fun n => eLpNorm (fun ω => L ω - X ω (f n)) 2 P) atTop (𝓝 0)

/-- A finite Wick chaos sum with the actual diagonal variance normalization. See the Kahane
comparison used in [KRV, §9.2] and [KRV, §12.2]. -/
def finiteChaosMass {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (a : ι → ℝ) (γ : ℝ) (ω : Ω) : ℝ :=
  ∑ i, a i * Real.exp
    (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P (fun ω => Z ω i))

/-- A jointly measurable centered Gaussian field; its finite coordinate families use the
a.e.-measurable Gaussian predicate. -/
def IsCenteredGaussianField {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) : Prop :=
  Measurable (fun q : Ω × S => Φ q.1 q.2) ∧
    ∀ (n : ℕ) (x : Fin n → S), IsCenteredJointlyGaussian P (fun ω i => Φ ω (x i))

/-- Finite-cutoff continuum Wick chaos mass. -/
def fieldChaosMass {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (ν : Measure S) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, (h x : ℝ≥0∞) *
    ENNReal.ofReal (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P)) ∂ν

/-- The deterministic reference measure `σ(dx)=|x|_+^{-4}d²x` of the equator GMC. See
[KRV, (Meps1) and (law)]. -/
def gmcReferenceMeasure : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)))

/-- The rooted measure `e^{γ²G(u,·)}M(d·)` appearing in the rooted identity of
[KRV, Corollary 12.2]. -/
def gmcRootedMeasure (γ : ℝ) (u : ℂ) (M : Measure ℂ) : Measure ℂ :=
  M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)))

/-- The covariance of a test evaluation with the point-root potential, `∫G(u,x)f(x)dx`.
See [KRV, Corollary 12.2]. -/
def gffRootCovariance (u : ℂ) (f : TestFn) : ℝ :=
  ∫ x, gffKernel u x * f x ∂volume

/-- Cutoff weighted GMC mass with the distance singularity regularized at scale `δ`. See
[KRV, §7.2]. -/
def cutoffWeightedGmcBallMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ α : ℝ) (z : ℂ)
    (R δ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball z R,
    ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂
      regularizedGMC P Xc γ (Real.log (1 / δ)) ω

/-- Extended expectation of the `p`th power of the GMC mass on a set. Using `ENNReal.rpow`
retains infinite negative moments at zero. See [KRV, (condmom)]. -/
def gmcMassMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (A : Set ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.rpow (M ω A) p ∂P

/-- Weighted local GMC mass `∫_{B(z,r)} |x-z|^{-γα} M(dx)`, with the singular value at the
center interpreted as an extended nonnegative real. See [KRV, (annulus)] and
[KRV, (ThextendedSeibergbounds)]. -/
def weightedGmcBallMass (γ : ℝ) (M : Measure ℂ) (α : ℝ)
    (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball z r,
    ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) ∂M

/-- Extended `p`th moment of a weighted local GMC mass. See [KRV, (annulus)]. -/
def weightedGmcBallMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α : ℝ) (z : ℂ) (r p : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.rpow (weightedGmcBallMass γ (M ω) α z r) p ∂P

/-- Coulomb weighted mass with `N` distinct finite roots and one optional root at infinity.
At a finite root, the displayed `ENNReal.ofReal` convention gives value `0` for a positive
charge exponent and `⊤` for a negative one, opposite the extended singular weight; these values
are harmless when the random measure has no atoms at the roots. The definition `rho` is the
`N = 2` case at `0,1` with the third charge at infinity. See [KRV, (coulomb)]. -/
def coulombMass {N : ℕ} (γ : ℝ) (M : Measure ℂ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z k‖)) (γ * α k)) *
    ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf) ∂M

/-- A fixed partition of unity between the finite and inverted charts of the sphere. -/
structure GMCChartPartition where
  finiteWeight : BoundedContinuousFunction ℂ ℝ≥0
  infinityWeight : BoundedContinuousFunction ℂ ℝ≥0
  finite_hasCompactSupport : HasCompactSupport (finiteWeight : ℂ → ℝ≥0)
  infinity_hasCompactSupport : HasCompactSupport (infinityWeight : ℂ → ℝ≥0)
  sum_one : ∀ x, x ≠ 0 → finiteWeight x + infinityWeight x⁻¹ = 1

/-- Chartwise regularized `U_N` mass `Z_r`. The finite chart softens each root distance at
`e^{-r}` and uses `normPlus` for a root at infinity. In the inverted chart finite roots have
weight `normPlus u / (‖1-z*u‖+e^{-r})`, while the root at infinity has
`normPlus u / (‖u‖+e^{-r})`. Its cutoff field is `Xc(1/u,e^{-r})`; pulling the original circle
back through inversion gives center `u/(1-e^{-2r}‖u‖²)` and radius
`e^{-r}‖u‖²/(1-e^{-2r}‖u‖²)`. -/
def regularizedCoulombMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (partition : GMCChartPartition)
    {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (∫⁻ x, (partition.finiteWeight x : ℝ≥0∞) *
      (∏ k, ENNReal.rpow
        (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r)))) (γ * α k)) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * αinf)
        ∂regularizedGMC P Xc γ r ω) +
    ∫⁻ u, (partition.infinityWeight u : ℝ≥0∞) *
      (∏ k, ENNReal.rpow
        (ENNReal.ofReal (normPlus u / (‖1 - z k * u‖ + Real.exp (-r)))) (γ * α k)) *
      ENNReal.rpow (ENNReal.ofReal
        (normPlus u / (‖u‖ + Real.exp (-r)))) (γ * αinf)
        ∂regularizedGMC P (fun ω' u' δ => Xc ω' (u'⁻¹) δ) γ r ω

/-- Reference measure with density `dens` on the chart `U`. -/
def logRegularizationReference (U : Set ℂ) (dens : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict U).withDensity (fun x => ENNReal.ofReal (dens x))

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

/-! ## Correlations -/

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

/-- A class of measurable real weights with common open-neighborhood regularity, positivity at the
center, and uniform global/local bounds. The derivative bound is on a smaller closed ball whose
points lie inside the `ContDiffOn` domain, so `fderiv` cannot use its zero junk at a boundary. -/
def UniformPositiveC1Family (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ) : Prop :=
  0 < radius ∧ 0 ≤ supBound ∧ 0 ≤ derivBound ∧ 0 < lowerBound ∧
    ∀ z ∈ K, ∀ F ∈ Family z, Measurable F ∧
      (∀ x, 0 ≤ F x ∧ |F x| ≤ supBound) ∧ lowerBound ≤ F z ∧
        ContDiffOn ℝ 1 F (Metric.ball z (2 * radius)) ∧
        ∀ w ∈ Metric.closedBall z radius, ‖fderiv ℝ F w‖ ≤ derivBound

/-- The local singular mass at a center. The open unit ball is the source's insertion domain.
The extended-real power retains the source's infinite singularity at the center for `γα > 0`. -/
def localSingularMass {Ω : Type*} (M : Ω → Measure ℂ)
    (F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ∫⁻ x, (if x ∈ Metric.ball z 1 then
    ENNReal.ofReal (F x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) else 0) ∂M ω

/-- The tail exponent of [KRV, Lemma 7.1] used below is `reflectionExponent`. -/
def oneInsertionMomentCeiling (γ α : ℝ) : ℝ :=
  min (reflectionExponent γ α + 2 / γ ^ 2) (4 / γ ^ 2)

def oneInsertionErrorCeiling (γ α : ℝ) : ℝ :=
  (oneInsertionMomentCeiling γ α - reflectionExponent γ α) /
    (1 + oneInsertionMomentCeiling γ α)

/-- The exact coefficient in the one-insertion tail of [KRV, Lemma 7.1] (erratum K17, see
docs/ERRATA-AND-DEVIATIONS.md): the domain has `‖z‖ ≥ 2`, so the background factor is `‖z‖`, not
`normPlus z`. -/
def oneInsertionTailCoefficient (γ α : ℝ) (z : ℂ)
    (Fz Rbar : ℝ) : ℝ :=
  Real.rpow ‖z‖ (-4 * α * (Q γ - α)) *
    Real.rpow Fz (reflectionExponent γ α) * Rbar

/-- The loss in the one-point tail error used by the two-insertion sum estimate. -/
def twoInsertionPointLoss (γ α αother : ℝ) : ℝ :=
  min (oneInsertionErrorCeiling γ α)
    (min ((Q γ - αother) / γ) (1 / 2 : ℝ))

/-- The improved exponent available to the two-insertion sum tail. -/
def twoInsertionTailCeiling (γ α2 α3 : ℝ) : ℝ :=
  min (reflectionExponent γ α2 + twoInsertionPointLoss γ α2 α3)
    (reflectionExponent γ α3 + twoInsertionPointLoss γ α3 α2)

def bridgeMultiplicity (α2 α3 : ℝ) : ℝ :=
  if α2 = α3 then 4 else 2

/-! ## Hypergeom -/

/-- The principal continuation domain ℂ \ [1,∞), see [KRV, (Fpmdef)]. -/
def gaussSlitPlane : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 1}

/-- The common principal-power domain ℂ \ ((−∞,0] ∪ [1,∞)), see [KRV, (Fpmdef)]. -/
def gaussCutPlane : Set ℂ := {z | z.im ≠ 0 ∨ (0 < z.re ∧ z.re < 1)}

/-- The regular PDE domain, see [KRV, (Tsolution)] and [KRV-local, Lemma 4.4]. -/
def gaussRegularPlane : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

/-- Predicate characterization of the principal Gauss continuation [KRV, (Fpmdef)]: holomorphic on
the slit and equal to the series on the open unit disk. Off-slit values are unconstrained. -/
def IsGaussHypergeometric (a b c : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F gaussSlitPlane ∧
    ∀ z : ℂ, ‖z‖ < 1 → F z = ordinaryHypergeometric a b c z

/-- The parameterized Gauss hypergeometric function, characterized separately at every denominator
parameter away from nonpositive integers. No connection/PDE/classification result is a field. -/
def IsGaussHypergeometricFamily (H : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∀ a b c : ℂ, (∀ n : ℕ, c ≠ -(n : ℂ)) → IsGaussHypergeometric a b c (H a b c)

/-- The first 0-basis function, [KRV, (Fpmdef)]. -/
def gaussFMinus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c z : ℂ) : ℂ := H a b c z

/-- The second 0-basis function, with the principal complex power, [KRV, (Fpmdef)]. -/
def gaussFPlus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c z : ℂ) : ℂ :=
  z ^ (1 - c) * H (a - c + 1) (b - c + 1) (2 - c) z

/-- The first 1-basis function, c′ = 1+a+b−c, [KRV, (Fpmdef')]. -/
def gaussGMinus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c z : ℂ) : ℂ :=
  H a b (1 + a + b - c) (1 - z)

/-- The second 1-basis function already contains (1−z)^(c−a−b), [KRV, (Fpmdef')]. Its parameters are
reversed relative to DLMF's printed order; symmetry of the series and characterization give equality
on the slit. No additional power is applied (erratum K1, see docs/ERRATA-AND-DEVIATIONS.md). -/
def gaussGPlus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c z : ℂ) : ℂ :=
  (1 - z) ^ (c - a - b) * H (c - b) (c - a) (1 + c - a - b) (1 - z)

/-- The Gauss holomorphic differential operator, [KRV, (hypergeo)]. -/
def gaussHolomorphicOperator (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (1 - z) * deriv (deriv f) z + (c - (a + b + 1) * z) * deriv f z - a * b * f z

/-- Literal ∂z = (∂x−i∂y)/2, using the real Fréchet derivative, as in [KRV, (hypergeo)] and
[KRV-local, Lemma 4.4]. Applied only on C² open domains. -/
def wirtingerZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Real, single-valued C² solutions of the normalized Gauss PDE [KRV, (hypergeo)], see
[KRV, (Tsolution)] and [KRV-local, Lemma 4.4]; the codomain is restricted to ℝ. -/
def IsRealGaussSolution (a b c : ℝ) (T : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 T gaussRegularPlane ∧
    ∀ z ∈ gaussRegularPlane,
      wirtingerZ (wirtingerZ (fun w => (T w : ℂ))) z +
        ((c : ℂ) - z * ((a : ℂ) + b + 1)) / (z * (1 - z)) *
          wirtingerZ (fun w => (T w : ℂ)) z -
        (a : ℂ) * b / (z * (1 - z)) * (T z : ℂ) = 0

/-- First undivided real coefficient, as in [KRV-local, Lemma 4.4]. Reciprocal Gamma retains its
genuine zero at denominator Gamma poles. -/
def gaussK₁ (a b c : ℝ) : ℝ :=
  Real.Gamma c ^ 2 * (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹ *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹

/-- Second undivided coefficient, as in [KRV-local, Lemma 4.4]. -/
def gaussK₂ (a b c : ℝ) : ℝ :=
  Real.Gamma (2 - c) ^ 2 * (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹ *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹

/-- Literal coefficient ratio of [KRV, (Fundrelation)]. Results using it require `K₂ ≠ 0`, which
makes every extra numerator Gamma finite. Denominator poles give reciprocal zeros. -/
def gaussCoefficientRatio (a b c : ℝ) : ℝ :=
  -(Real.Gamma c ^ 2 * Real.Gamma (1 - a) * Real.Gamma (1 - b) *
      Real.Gamma (a - c + 1) * Real.Gamma (b - c + 1)) /
    (Real.Gamma (2 - c) ^ 2 * Real.Gamma (c - a) * Real.Gamma (c - b) *
      Real.Gamma a * Real.Gamma b)

/-- The parameter `a` of [KRV, (defabcfirst)], with α₀=−χ. -/
def gaussParameterA (γ χ α₁ α₂ α₃ : ℝ) : ℝ :=
  -(χ / 2) * (Q γ + 2 * χ - α₁ - α₂ - α₃) - 1 / 2

/-- The parameter `b` of [KRV, (defabcfirst)], with α₀=−χ. -/
def gaussParameterB (γ χ α₁ α₂ α₃ : ℝ) : ℝ :=
  -(χ / 2) * (Q γ - α₁ - α₂ + α₃) + 1 / 2

/-- The parameter `c` of [KRV, (defabcfirst)], with α₀=−χ. -/
def gaussParameterC (γ χ α₁ : ℝ) : ℝ := 1 - χ * (Q γ - α₁)

/-- The common constant of [KRV, (gammaz)] and [KRV, (gammazbarz)] (erratum K8, see
docs/ERRATA-AND-DEVIATIONS.md). In 0<k<β<2 every l factor is finite and nonzero; the endpoint
totalizations are never asserted as residues. -/
def planarGaussConstant (k β : ℝ) : ℂ :=
  (Real.pi : ℂ) / (lFun (β / 2 : ℝ) * lFun (-k / 2 : ℝ) *
    lFun (2 - β / 2 + k / 2 : ℝ))

/-- The corrected PLUS Taylor counterterm of [KRV, §12.8] (erratum K8, see
docs/ERRATA-AND-DEVIATIONS.md). Conjugates are literal; values at the null singularities use Mathlib
totalization. -/
def planarTaylorRemainder (k β : ℝ) (z u : ℂ) : ℝ :=
  (‖u - z‖ ^ k - ‖u‖ ^ k +
    (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re) / ‖u‖ ^ β

/-- The pure Wirtinger differentiated kernel of [KRV, (gammaz)]. -/
def planarWirtingerKernel (k β : ℝ) (z u : ℂ) : ℂ :=
  (‖u - z‖ ^ k : ℝ) / ((z - u) ^ 2 * (‖u‖ ^ β : ℝ))

/-- The mixed differentiated kernel of [KRV, (gammazbarz)]. -/
def planarMixedKernel (k β : ℝ) (z u : ℂ) : ℝ :=
  ‖u - z‖ ^ (k - 2) / ‖u‖ ^ β

/-- The kernel of [KRV-local, (selberg)] and [KRV-local, (formuleint2)], used in the restricted
collision limit `DOZZ.gammaHalf_KRV_restricted_fusion`: no Taylor counterterm. -/
def planarDifferenceKernel (k β : ℝ) (z u : ℂ) : ℝ :=
  (‖u - z‖ ^ k - ‖u‖ ^ k) / ‖u‖ ^ β

/-! ## FourPoint -/

/-- The zero-mode exponent for the four-point function `T`, [KRV, (Tdefi0)]. -/
def fourPointSExp (γ α₀ α₁ α₂ α₃ : ℝ) : ℝ :=
  (α₀ + α₁ + α₂ + α₃ - 2 * Q γ) / γ

/-- The reduced four-point correlation `T`, literally as in [KRV, (Tdefi0)]. -/
def fourPointT {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ : ℝ)
    (α₀ α₁ α₂ α₃ : ℝ) (z : ℂ) : ℝ :=
  2 * μ ^ (-fourPointSExp γ α₀ α₁ α₂ α₃) / γ *
    Real.Gamma (fourPointSExp γ α₀ α₁ α₂ α₃) *
      (∫⁻ ω, ENNReal.rpow
        (coulombMass γ (M ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
        (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P).toReal

/-- The exact ordinary crossing multiplier `T` of [KRV, Proposition 9.8]. -/
def gammaHalfCrossingMultiplier (γ μ α' ε α : ℝ) : ℝ :=
  -μ * Real.pi *
    ((lFun ((gaussParameterA γ (γ / 2) α' ε α : ℝ) : ℂ)).re *
      (lFun ((gaussParameterB γ (γ / 2) α' ε α : ℝ) : ℂ)).re) /
    ((lFun ((gaussParameterC γ (γ / 2) α' : ℝ) : ℂ)).re *
      (lFun ((gaussParameterA γ (γ / 2) α' ε α +
        gaussParameterB γ (γ / 2) α' ε α -
        gaussParameterC γ (γ / 2) α' : ℝ) : ℂ)).re *
      (lFun ((-(γ ^ 2) / 4 : ℝ) : ℂ)).re * (lFun ((γ * ε / 2 : ℝ) : ℂ)).re *
      (lFun ((2 + γ ^ 2 / 4 - γ * ε / 2 : ℝ) : ℂ)).re)

/-- The exact unit-volume `γ/2` crossing multiplier of [KRV, Proposition 9.8]. -/
def gammaHalfUnitCrossingMultiplier
    (γ μ α' ε α : ℝ) : ℝ :=
  μ⁻¹ *
    (Real.Gamma ((α + α' + ε + γ / 2 - 2 * Q γ) / γ) /
      Real.Gamma ((α + α' + ε - γ / 2 - 2 * Q γ) / γ)) *
        gammaHalfCrossingMultiplier γ μ α' ε α

/-- Localized truncated singular mass on the annulus `ε < |x-z| < R`. -/
def freezingAnnulusMassLocal (γ α : ℝ) (M : Measure ℂ)
    (z : ℂ) (ε R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x - z‖ ^ (-(γ * α)))
    ∂(M.restrict {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R})

/-- The actual K(z,x) kernel for the gamma/2 degenerate insertion. -/
def gammaHalfKernel (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  ‖x - z‖ ^ (γ ^ 2 / 2) *
    normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) /
      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))

/-- The negative p moment of the literal gamma/2 kernel mass. -/
def gammaHalfMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ)
    (p : ℝ) (z : ℂ) : ℝ :=
  (∫⁻ ω, ENNReal.rpow
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) (-p) ∂P).toReal

/-- The first-root covariance-shifted mass in the coefficient `A` of [KRV, Lemma 9.2]. -/
def gammaHalfRootedMass {Ω : Type*}
    (γ α₁ α₂ α₃ : ℝ) (M : Ω → Measure ℂ) (ω : Ω) : ℝ≥0∞ :=
  coulombMass γ (gmcRootedMeasure γ 0 (M ω)) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃

/-- The exact coefficient `A` in the one-rooted Taylor asymptotic of [KRV, Lemma 9.2]. -/
def gammaHalfRootedCoefficient {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) : ℝ :=
  (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
    (∫⁻ ω, ENNReal.rpow (gammaHalfRootedMass γ α₁ α₂ α₃ M ω)
      (-p - 1) ∂P).toReal

/-- The one-rooted z second-derivative contribution r1, defined by its literal source integral. -/
def gammaHalfRootedR1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
    (∫ t in Set.Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃)
        (-p - 1)).toReal : ℂ) *
        (∫ x, ((gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) /
          (x - t * z) ^ 2) ∂M ω) ∂P) ∂volume)

/-- The one-rooted mixed z-zbar contribution r2. -/
def gammaHalfRootedR2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
    (∫ t in Set.Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃)
        (-p - 1)).toReal : ℂ) *
        (∫ x, ((gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) /
          (‖x - t * z‖ ^ 2)) ∂M ω) ∂P) ∂volume)

/-- The one-rooted zbar second-derivative contribution r3. -/
def gammaHalfRootedR3 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  star (gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z)

/-- The source aggregate r1+r2+r3. -/
def gammaHalfOneRootedTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z +
    gammaHalfRootedR2 P M γ α₁ α₂ α₃ p z +
    gammaHalfRootedR3 P M γ α₁ α₂ α₃ p z

/-- The raw first-root kernel integral used in the two-rooted Taylor contribution. -/
def gammaHalfRootKernelZ {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) : ℂ :=
  ∫ x, ((gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z)) ∂M ω

/-- The raw conjugate-root kernel integral. -/
def gammaHalfRootKernelBar {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) : ℂ :=
  ∫ x, ((gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / star (x - z)) ∂M ω

/-- The two-rooted z-z contribution p1. -/
def gammaHalfTwoRootedP1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z ^ 2 *
    (∫ t in Set.Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃)
        (-p - 2)).toReal : ℂ) *
        gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (t * z) ^ 2 ∂P) ∂volume)

/-- The two-rooted mixed contribution p2. -/
def gammaHalfTwoRootedP2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
    (∫ t in Set.Icc (0 : ℝ) 1, (1 - t : ℝ) *
      (∫ ω, ((ENNReal.rpow
        (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃)
        (-p - 2)).toReal : ℂ) *
        gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (t * z) *
          gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (t * z) ∂P) ∂volume)

/-- The two-rooted zbar-zbar contribution p3. -/
def gammaHalfTwoRootedP3 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  star (gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z)

/-- The source aggregate p1+p2+p3. -/
def gammaHalfTwoRootedTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℂ :=
  gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z +
    gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z +
    gammaHalfTwoRootedP3 P M γ α₁ α₂ α₃ p z

/-- Little-o at the punctured origin, with the norm convention made explicit. -/
def IsComplexLittleOAtZero (κ : ℝ) (f : ℂ → ℂ) : Prop :=
  Tendsto (fun z => ‖f z‖ / ‖z‖ ^ κ)
    (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0)

/-- The part of the gamma/2 kernel mass outside the moving fusion disk. -/
def gammaHalfOuterMass (γ α₁ α₂ α₃ : ℝ)
    (M : Measure ℂ) (z : ℂ) (ξ : ℝ) : ℝ≥0∞ :=
  coulombMass γ (M.restrict {x | ‖x‖ ≥ ‖z‖ ^ (1 - ξ)}) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃

/-- The negative moment of the outer mass. -/
def gammaHalfOuterMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ)
    (z : ℂ) (ξ : ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.rpow
    (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ) (-p) ∂P).toReal

/-- The dual crossing multiplier tilde T. -/
def dualCrossingMultiplier (γ α' α ε : ℝ) : ℝ :=
  (lFun ((gaussParameterA γ (2 / γ) α ε α' : ℝ) : ℂ)).re *
    (lFun ((gaussParameterB γ (2 / γ) α ε α' : ℝ) : ℂ)).re /
      ((lFun ((gaussParameterC γ (2 / γ) α : ℝ) : ℂ)).re *
        (lFun ((gaussParameterA γ (2 / γ) α ε α' +
          gaussParameterB γ (2 / γ) α ε α' - gaussParameterC γ (2 / γ) α : ℝ) : ℂ)).re)

/-- The coefficient `L` in `DOZZ.dual_crossing_seed_two`, the second dual crossing relation
[KRV, Proposition 9.10]. -/
def dualCrossingL (γ ε α α' : ℝ) : ℝ :=
  (lFun ((gaussParameterC γ (2 / γ) ε - 1 : ℝ) : ℂ)).re *
    (lFun ((gaussParameterC γ (2 / γ) ε -
      gaussParameterA γ (2 / γ) α ε α' - gaussParameterB γ (2 / γ) α ε α' + 1 : ℝ) : ℂ)).re /
      ((lFun ((gaussParameterC γ (2 / γ) ε - gaussParameterA γ (2 / γ) α ε α' : ℝ) : ℂ)).re *
        (lFun ((gaussParameterC γ (2 / γ) ε - gaussParameterB γ (2 / γ) α ε α' : ℝ) : ℂ)).re)

/-! ## ShiftEquations -/

/-- The coefficient of [KRV, (formulaforbarR)] with the corrected constant `+2π/γ` (erratum K29, see
docs/ERRATA-AND-DEVIATIONS.md); the printed `−π/γ` is off by a factor of `−2` and would force
`Rbar ≤ 0`. -/
def rbarCoefficient (γ : ℝ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) / γ) *
    lFun ((γ : ℂ) / 2 * z - (γ : ℂ) ^ 2 / 4 - 1) /
      (lFun (1 + (γ : ℂ) / 2 * (z - (Q γ : ℂ))) *
        lFun (-((γ : ℂ) ^ 2) / 4) * lFun ((γ : ℂ) ^ 2 / 4))

def poleTotalMass (γ ε α₂ α₃ : ℝ)
    (M : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ x,
    ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x‖) (γ * ε) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x - (2 : ℂ)‖)
        (γ * α₂) *
      ENNReal.rpow (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x + (2 : ℂ)‖)
        (γ * α₃) ∂M

def poleLocalMass (γ α₂ α₃ : ℝ)
    (M : Measure ℂ) : ℝ≥0∞ := by
  classical
  exact
  ∫⁻ x, if x ∈ Metric.ball (2 : ℂ) 1 ∨ x ∈ Metric.ball (-2 : ℂ) 1 then
      ENNReal.rpow
          (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x - (2 : ℂ)‖) (γ * α₂) *
        ENNReal.rpow
          (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x + (2 : ℂ)‖) (γ * α₃)
    else 0 ∂M

/-- The base mass `Z_C_t(0)` in [KRV, Lemma 10.3], integrated against the limit chaos `M`. Only the
domain `C_t = {|x| ≥ e^{-t}}` varies; the insertion at zero has parameter epsilon zero, while the
two separated insertions remain fixed. -/
def poleCutoffBaseMass {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure ℂ) (γ η : ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, if Real.exp (-(n : ℝ)) ≤ ‖x‖ then
      ENNReal.rpow
          (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x - (2 : ℂ)‖)
          (γ * (2 / γ + η)) *
        ENNReal.rpow
          (ENNReal.ofReal (normPlus x) / ENNReal.ofReal ‖x + (2 : ℂ)‖)
          (γ * (2 / γ - η))
    else 0 ∂M ω

/-- The limit-chaos analytic family `F_t` from [KRV, Lemma 10.3]: only the spatial domain is cut
off; the circle average supplies its Gaussian tilt and variance correction. -/
def poleSubtractedCutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ)
    (γ η : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, Complex.exp (z * (Xc ω 0 n : ℂ) - (n : ℂ) * z ^ 2 / 2) *
    (((poleCutoffBaseMass M γ η n ω).toReal : ℂ) ^
        (1 - z / γ) -
      ((poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal : ℂ) ^
        (1 - z / γ)) ∂P

/-- The real restriction of the pole-subtracted observable in [KRV, Lemma 10.3]. On the two unit
balls the epsilon-dependent factor cancels because `|x|_+ = |x|`; this is the actual local
subtraction used by the proof. -/
def poleSubtractedObservable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ η ε : ℝ) : ℝ :=
  ∫ ω,
    (poleTotalMass γ ε (2 / γ + η) (2 / γ - η) (M ω)).toReal ^
        (1 - ε / γ) -
      (poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω)).toReal ^
        (1 - ε / γ) ∂P

def twoPoleFirstResidue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (B : ℝ → Ω →
      BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (η : ℝ) : ℝ :=
  4 / γ * (Q γ - (2 / γ + η)) *
    reflectionBarR P γ (2 / γ + η) (B (2 / γ + η)) Z

def twoPoleSecondResidue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (B : ℝ → Ω →
      BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (η : ℝ) : ℝ :=
  4 / γ * (Q γ - (Q γ - η) + γ / 2) *
    reflectionBarR P γ (Q γ - η - γ / 2)
      (B (Q γ - η - γ / 2)) Z

/-- An admissible eta-window for [KRV, Proposition 10.1]. These bounds put both charges in the
physical reflection interval, leave the next possible pole below `-2η`, and keep the remainder
exponent of `DOZZ.structureConstant_two_pole_expansion` below the two-insertion tail ceiling
`twoInsertionTailCeiling`. -/
def TwoPoleWindow (γ η δ : ℝ) : Prop :=
  0 < η ∧ η < min (2 / γ - γ / 2) (min (γ / 4) (1 / (2 * γ))) ∧
    0 < δ ∧ 2 * η + δ < 4 / γ - γ ∧ 4 * η + δ < γ ∧
      1 + (2 * η + δ) / γ <
        twoInsertionTailCeiling γ (2 / γ + η) (Q γ - η - γ / 2)

end DOZZ
