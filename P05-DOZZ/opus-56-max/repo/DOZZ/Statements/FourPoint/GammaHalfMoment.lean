module

public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Correlations.SeparatedTail.JointTail
import DOZZ.Correlations.Tails.OneInsertionTail

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ

/-- The two subtracted terms of [KRV, Lemma 10.4]; c₁,c₂ > 0 and β₁ < β₂ in the theorem. -/
def twoTailRational (c₁ c₂ β₁ β₂ : ℝ) (s : ℂ) : ℂ :=
  (c₁ : ℂ) * s / ((β₁ : ℂ) - s) + (c₂ : ℂ) * s / ((β₂ : ℂ) - s)

/-- Horizontal strip, for germ continuation in the final quotient argument and in
`meromorphicOn_strip_constant_of_dense_periods`; see [KRV, §10.6 and §11]. -/
def horizontalStrip (h : ℝ) : Set ℂ := {z | |z.im| < h}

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

end DOZZ
