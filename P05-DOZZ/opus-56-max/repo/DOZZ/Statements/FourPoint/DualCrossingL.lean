module

public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ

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

end DOZZ
