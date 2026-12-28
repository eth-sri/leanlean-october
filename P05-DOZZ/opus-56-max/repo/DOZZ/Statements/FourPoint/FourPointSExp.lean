module

public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Distributions

namespace DOZZ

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

/-- The zero-mode exponent for the four-point function `T`, [KRV, (Tdefi0)]. -/
def fourPointSExp (γ α₀ α₁ α₂ α₃ : ℝ) : ℝ :=
  (α₀ + α₁ + α₂ + α₃ - 2 * Q γ) / γ

end DOZZ
