module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import DOZZ.Hypergeom.PhysicalRange

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal

namespace DOZZ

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

/-- Literal finite-coordinate polydisc. -/
def complexPolydisc {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) : Set (Fin N → ℂ) :=
  {z | ∀ i, ‖z i - a i‖ < R i}

end DOZZ
