module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import PDEFoundation.Sobolev.WeakDerivative

/-!
# The closed weak-gradient graph in `L^p`

For `1 ≤ p`, weak differentiation is encoded by continuous scalar constraints
on a product of quotient `L^p` spaces. Intersecting their kernels gives a
closed submodule, hence a complete subtype.

The vector-valued factor uses the internal Hilbert realization from
`PDEFoundation.Ambient.HilbertVec`; its coordinate and norm bridges keep the
native `PDE.Vec` convention at the project boundary.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace PDE

open MeasureTheory

/-- The conjugate exponent of an exponent at least one is at least one. -/
instance factOneLeConjExponent (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (1 ≤ p.conjExponent) :=
  ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩

namespace WeakTestFunction

section
variable {d : ℕ} {U : Set (Vec d)}

section
variable (φ : WeakTestFunction U)

/-- A bundled test function belongs to every scalar `L^r(U)`. -/
theorem memLp_toFun r :
    MemLp φ.toFun r (volumeOn U) :=
  (φ.contDiff.continuous.memLp_of_hasCompactSupport
    φ.hasCompactSupport).restrict U

/-- A directional derivative of a bundled test function belongs to every
scalar `L^r(U)`. -/
theorem memLp_partialDeriv (i : Fin d) r :
    MemLp (φ.partialDeriv i) r (volumeOn U) := by
  have hcontinuous :
      Continuous (φ.partialDeriv i) := by
    simpa only [WeakTestFunction.partialDeriv] using!
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  refine (hcontinuous.memLp_of_hasCompactSupport ?_).restrict U
  simpa only [WeakTestFunction.partialDeriv] using!
    φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)

end

/-- A bundled test function as an element of scalar `L^r(U)`. -/
def toScalarLp
    (φ : WeakTestFunction U) (r : ℝ≥0∞) :
    ScalarLp U r :=
  (φ.memLp_toFun r).toLp φ.toFun

/-- A directional derivative of a bundled test function as an element of
scalar `L^r(U)`. -/
def partialDerivToScalarLp
    (φ : WeakTestFunction U) (i : Fin d) (r : ℝ≥0∞) :
    ScalarLp U r :=
  (φ.memLp_partialDeriv i r).toLp (φ.partialDeriv i)

theorem coeFn_toScalarLp (φ : WeakTestFunction U) r :
    ⇑(φ.toScalarLp r) =ᵐ[volumeOn U] φ.toFun :=
  (φ.memLp_toFun r).coeFn_toLp

end

end WeakTestFunction

/-- The ambient product containing value and weak-gradient `L^p` classes. -/
abbrev WeakGradientLpPair {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) :=
  ScalarLp U p × HilbertVectorLp U p

/-- Coordinate projection on Hilbert-vector-valued `L^p` classes. -/
def hilbertVectorLpCoord {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (i : Fin d) :
    HilbertVectorLp U p →L[ℝ] ScalarLp U p :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).compLpL p (volumeOn U)

theorem coeFn_hilbertVectorLpCoord {d} U
    p [Fact (1 ≤ p)] (i : Fin d)
    F :
    ⇑(hilbertVectorLpCoord U p i F) =ᵐ[volumeOn U]
      fun x => F x i := by
  simpa only [hilbertVectorLpCoord] using!
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ => ℝ) i).coeFn_compLpL F

/-- The scalar Hölder pairing between `L^p(U)` and `L^{p'}(U)`. -/
def scalarLpDualPairing {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ScalarLp U p →L[ℝ] ScalarLp U p.conjExponent →L[ℝ] ℝ := by
  exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (volumeOn U) p p.conjExponent

theorem scalarLpDualPairing_apply_eq_integral
    {d} (U : Set (Vec d)) p [Fact (1 ≤ p)]
    f g :
    scalarLpDualPairing U p f g =
      ∫ x, f x * g x ∂(volumeOn U) := ContinuousLinearMap.lpPairing_eq_integral
    (ContinuousLinearMap.mul ℝ ℝ) f g

/-- The integration-by-parts constraint for coordinate `i` and test function
`φ`. Membership in its kernel says
`∫ u ∂ᵢφ + ∫ (Dᵢu) φ = 0`. -/
def weakGradientConstraint {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (i : Fin d) (φ : WeakTestFunction U) :
    WeakGradientLpPair U p →L[ℝ] ℝ :=
  ((scalarLpDualPairing U p).flip
      (φ.partialDerivToScalarLp i p.conjExponent)).comp
      (ContinuousLinearMap.fst ℝ (ScalarLp U p) (HilbertVectorLp U p)) +
    ((scalarLpDualPairing U p).flip
      (φ.toScalarLp p.conjExponent)).comp
      ((hilbertVectorLpCoord U p i).comp
        (ContinuousLinearMap.snd ℝ (ScalarLp U p) (HilbertVectorLp U p)))

/-- Evaluation of a weak-gradient constraint as the two restricted-volume
integrals in the distributional integration-by-parts identity. -/
theorem weakGradientConstraint_apply_eq_integral
    {d} U p [Fact (1 ≤ p)]
    (i : Fin d) φ v :
    weakGradientConstraint U p i φ v =
      (∫ x, v.1 x * φ.partialDeriv i x ∂(volumeOn U)) +
        ∫ x, v.2 x i * φ x ∂(volumeOn U) := by
  simp only [weakGradientConstraint, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [scalarLpDualPairing_apply_eq_integral,
    scalarLpDualPairing_apply_eq_integral]
  congr 1
  · apply integral_congr_ae
    have coeFn_partialDerivToScalarLp : ⇑(φ.partialDerivToScalarLp i p.conjExponent) =ᵐ[volumeOn U] φ.partialDeriv i :=
      (φ.memLp_partialDeriv i p.conjExponent).coeFn_toLp
    filter_upwards [coeFn_partialDerivToScalarLp]
      with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [coeFn_hilbertVectorLpCoord U p i v.2,
      φ.coeFn_toScalarLp p.conjExponent] with x hcoord hφ
    rw [hcoord, hφ]

/-- The closed submodule of value-gradient pairs satisfying every weak
integration-by-parts constraint. -/
def weakGradientGraph {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ClosedSubmodule ℝ (WeakGradientLpPair U p) :=
  ⨅ i : Fin d, ⨅ φ : WeakTestFunction U,
    (⊥ : ClosedSubmodule ℝ ℝ).comap (weakGradientConstraint U p i φ)

section
variable {d : ℕ}

/-- Membership in the weak-gradient graph is exactly vanishing of every
coordinate test-function constraint. -/
theorem mem_weakGradientGraph_iff {U}
    {p} [Fact (1 ≤ p)] v :
    v ∈ weakGradientGraph U p ↔
      ∀ i : Fin d, ∀ φ,
        weakGradientConstraint U p i φ v = 0 := by
  simp only [weakGradientGraph, ClosedSubmodule.mem_iInf,
    ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]

/-- Integral form of membership in the closed weak-gradient graph. -/
theorem mem_weakGradientGraph_iff_integral {U} {p} [Fact (1 ≤ p)]
    v :
    v ∈ weakGradientGraph U p ↔
      ∀ i : Fin d, ∀ φ : WeakTestFunction U,
        (∫ x, v.1 x * φ.partialDeriv i x ∂(volumeOn U)) +
          ∫ x, v.2 x i * φ x ∂(volumeOn U) = 0 := by
  rw [mem_weakGradientGraph_iff]
  constructor
  · intro h i φ
    rw [← weakGradientConstraint_apply_eq_integral]
    exact h i φ
  · intro h i φ
    rw [weakGradientConstraint_apply_eq_integral]
    exact h i φ

end

end PDE
