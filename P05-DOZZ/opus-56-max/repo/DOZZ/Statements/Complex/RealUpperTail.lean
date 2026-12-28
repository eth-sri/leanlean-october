module

public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Distributions

namespace DOZZ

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

/-- Finite probability upper tail, the literal object of [KRV, Lemma 10.4]. -/
def realUpperTail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (_hY : AEMeasurable Y P) (t : ℝ) : ℝ := (P {ω | t < Y ω}).toReal

end DOZZ
