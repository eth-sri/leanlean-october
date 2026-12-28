module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import DOZZ.GMC.FieldChaosConvexPower
import DOZZ.GMC.FieldChaosConvexPower

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Metric
open scoped ENNReal NNReal Distributions
universe u

namespace DOZZ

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

/-- The deterministic reference measure `σ(dx)=|x|_+^{-4}d²x` of the equator GMC. See
[KRV, (Meps1) and (law)]. -/
def gmcReferenceMeasure : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)))

/-- The rooted measure `e^{γ²G(u,·)}M(d·)` appearing in the rooted identity of
[KRV, Corollary 12.2]. -/
def gmcRootedMeasure (γ : ℝ) (u : ℂ) (M : Measure ℂ) : Measure ℂ :=
  M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)))

end DOZZ
