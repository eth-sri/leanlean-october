module

public import DOZZ.FourPoint.BPZ.SoftLimitC
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.BPZ.WardG
import DOZZ.FourPoint.BPZ.FourPointWardExt
import DOZZ.FourPoint.BPZ.GCutoff
import DOZZ.FourPoint.Reflected.FreezingInput
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- Integrals of a strongly measurable function with values in a finite-dimensional space depend
measurably on the measure. -/
theorem bpz_stronglyMeasurable_integral_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ℂ → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable  fun m : Measure ℂ => ∫ x, f x ∂m  := by
  set A : Set (Measure ℂ) := {m | ∫⁻ x, ‖f x‖ₑ ∂m < ⊤} with hA
  let b := Module.finBasis ℝ E
  rw [show (fun m  => ∫ x, f x ∂m) = fun m =>
      ∑ i, A.indicator (fun m => ∫ x, b.coord i (f x) ∂m) m • b i by
      funext m
      by_cases hm : m ∈ A
      · conv_lhs => rw [← b.sum_repr (∫ x, f x ∂m)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem hm]
        congr 1
        have h := ContinuousLinearMap.integral_comp_comm
          (LinearMap.toContinuousLinearMap (b.coord i)) ⟨hf.aestronglyMeasurable, hm⟩
        simp_all
      · rw [integral_undef fun h => hm h.2]
        simp_all]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (((measurable_integral_measure ((LinearMap.continuous_of_finiteDimensional _).comp_stronglyMeasurable hf).measurable).indicator (by measurability)).stronglyMeasurable).smul_const _

/-- The first derivative factor is strongly measurable in the integration variable. -/
theorem bpz_stronglyMeasurable_softDeriv (a ε : ℝ) (z : ℂ) {w : ℂ → ℝ} (hw : Measurable w) :
    StronglyMeasurable  fun x  => w x • bpzSoftDeriv a ε x z  := hw.stronglyMeasurable.smul ((((show Measurable  fun x  => Complex.normSq (x - z) + ε ^ 2  by fun_prop).pow_const _).const_mul _).stronglyMeasurable.smul ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable)

/-- The second derivative factor is strongly measurable in the integration variable. -/
theorem bpz_stronglyMeasurable_softDeriv2 (a ε : ℝ) (z : ℂ) {w : ℂ → ℝ} (hw : Measurable w) :
    StronglyMeasurable  fun x  => w x • bpzSoftDeriv2 a ε x z  := by
  have hL : Continuous  fun x : ℂ => innerSL ℝ (x - z)  :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact hw.stronglyMeasurable.smul (((((show Measurable  fun x  => Complex.normSq (x - z) + ε ^ 2 by fun_prop).pow_const _).const_mul _).stronglyMeasurable.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL).stronglyMeasurable).add
    (by fun_prop))

/-- The softened mass is a measurable function of the measure. -/
theorem bpz_measurable_softMassReal (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w) (z : ℂ) :
    Measurable  fun m  => bpzSoftMassReal a ε w m z  :=
  measurable_integral_measure (by fun_prop)

/-- The first derivative mass is a strongly measurable function of the measure. -/
theorem bpz_stronglyMeasurable_softMassDeriv (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w)
    (z : ℂ) : StronglyMeasurable  fun m  => bpzSoftMassDeriv a ε w m z  :=
  bpz_stronglyMeasurable_integral_measure (bpz_stronglyMeasurable_softDeriv a ε z hw)

/-- The second derivative mass is a strongly measurable function of the measure. -/
theorem bpz_stronglyMeasurable_softMassDeriv2 (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w)
    (z : ℂ) : StronglyMeasurable  fun m  => bpzSoftMassDeriv2 a ε w m z  :=
  bpz_stronglyMeasurable_integral_measure (bpz_stronglyMeasurable_softDeriv2 a ε z hw)

end DOZZ.Proofs

end

section

open MeasureTheory

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ χ α₁ α₂ α₃ : ℝ}

/-- The left side of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWardLHS (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : ℝ :=
  ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1)) *
    ∫ x, fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
      normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P

/-- The right side of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWardRHS (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : ℝ :=
  ∫ ω, (s + 1) * ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1) - 1) *
    (γ ^ 2 * ∫ x, ∫ y, (ℓ (bpzG z x) - ℓ (bpzG z y)) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
      bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P

/-- `J = E[I^{-s}]`. -/
def bpzMomJ (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℝ :=
  ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s) ∂P

/-- `E₁ = E[I^{-s-1} ∫ k(x)/(z - x) dM(x)]`. -/
def bpzMomE1 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
    ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω ∂P

/-- `D₁ = E[I^{-s-1} ∫ k(x)/(z - x)² dM(x)]`. -/
def bpzMomD1 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) : ℂ) *
    ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂M ω ∂P

/-- `D₂ = E[I^{-s-2} (∫ k(x)/(z - x) dM(x))²]`. -/
def bpzMomD2 (P : Measure Ω) (M : Ω → Measure ℂ) (γ χ α₁ α₂ α₃ s : ℝ) (z : ℂ) :
    ℂ :=
  ∫ ω, (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) : ℂ) *
    (∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂M ω) ^ 2 ∂P

end DOZZ.Proofs

end
