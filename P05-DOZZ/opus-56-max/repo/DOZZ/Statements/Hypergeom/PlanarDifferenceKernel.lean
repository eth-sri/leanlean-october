module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace DOZZ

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

/-- `|x|_+ = max(1, |x|)` (notation of [KRV, §2.1]). -/
def normPlus (x : ℂ) : ℝ := max 1 ‖x‖

/-- The covariance kernel `G(x,y) = log(1/|x-y|) + log|x|_+ + log|y|_+` ([KRV, (hatGformula)]),
off the diagonal (the diagonal is Lebesgue-null and circle-measure-null wherever used). -/
def gffKernel (x y : ℂ) : ℝ := -Real.log ‖x - y‖ + Real.log (normPlus x) + Real.log (normPlus y)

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

end DOZZ
