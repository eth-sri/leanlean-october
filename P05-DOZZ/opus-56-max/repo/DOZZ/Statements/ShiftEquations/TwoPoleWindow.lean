module

public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset
import DOZZ.Complex.TwoTail
import DOZZ.Complex.Basic

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ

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
