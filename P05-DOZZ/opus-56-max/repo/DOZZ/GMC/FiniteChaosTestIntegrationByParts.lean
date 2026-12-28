module

public import DOZZ.GMC.Moments.GaussianFDD
public import Mathlib.Analysis.Calculus.ParametricIntegral
import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import DOZZ.GMC.FiniteGaussianIntegrationByPartsGrowth

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators Distributions

namespace DOZZ.Proofs

/-- The pointwise derivative of a scalar test of the Wick-normalized interpolation mass. -/
def kahaneInterpolatedTestDerivative
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ : ℝ) (F' : ℝ → ℝ)
    (s : ℝ) (ω : ΩX × ΩY) : ℝ :=
  F' (kahaneInterpolatedMass X Y vX vY a γ s ω) *
    ∑ i, a i * Real.exp
      (γ * (Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i) -
        γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i)) *
      (γ * (X ω.1 i / (2 * Real.sqrt s) -
          Y ω.2 i / (2 * Real.sqrt (1 - s))) -
        γ ^ 2 / 2 * (vX i - vY i))

variable {ι : Type*} [Fintype ι] (β x : ℝ)

/-- Dominated differentiation of the finite-chaos interpolation expectation at an interior time.
The pointwise derivative is supplied by `kahaneInterpolatedTest_hasDerivAt`; the hypotheses here
are precisely the local measurability, integrability, and common integrable derivative bound used
by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem kahaneInterpolatedExpectation_hasDerivAt {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] {PX : Measure ΩX} {PY : Measure ΩY} (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ) (vX vY a : ι → ℝ) (γ : ℝ) {t ε : ℝ} {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hε : 0 < ε) (hεleft : ε ≤ t) (hεright : ε ≤ 1 - t) (hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun ω  => F (kahaneInterpolatedMass X Y vX vY a γ s ω)) (PX.prod PY)) (hInt : Integrable
      (fun ω  => F (kahaneInterpolatedMass X Y vX vY a γ t ω)) (PX.prod PY)) (hDMeas : AEStronglyMeasurable
      (fun ω  => kahaneInterpolatedTestDerivative
        X Y vX vY a γ F' t ω) (PX.prod PY)) {b : ΩX × ΩY → ℝ} (hb : Integrable b (PX.prod PY)) (hbound : ∀ᵐ ω ∂(PX.prod PY), ∀ s ∈ Metric.ball t ε,
      ‖kahaneInterpolatedTestDerivative X Y vX vY a γ F' s ω‖ ≤ b ω) :
    HasDerivAt
      (fun s => ∫ ω ,
        F (kahaneInterpolatedMass X Y vX vY a γ s ω) ∂(PX.prod PY))
      (∫ ω ,
        kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) t := by
  let I : ℝ → ΩX × ΩY → ℝ := fun s ω =>
    F (kahaneInterpolatedMass X Y vX vY a γ s ω)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε) hMeas (by assumption) (by assumption) (by assumption) hb (by
      filter_upwards [] with ω s hs
      have hdist : |s - t| < ε := by
        assumption
      exact (hF _).comp s (by
         have ht : 0 < s := (by grind)
         have ht1 : s < 1 := (by grind)
         classical
         have hA : HasDerivAt _
             (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt (ne_of_gt ht)
         convert (HasDerivAt.fun_sum (u := Finset.univ) fun i hi => by
       let E : ℝ → ℝ := fun s =>
        γ * (Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i) -
          γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i)
       exact ((Real.hasDerivAt_exp (E s)).comp s (by
       dsimp [E]
       convert ((show HasDerivAt
          (fun s => Real.sqrt s * X ω.1 i + Real.sqrt (1 - s) * Y ω.2 i)
          (X ω.1 i / (2 * Real.sqrt s) -
            Y ω.2 i / (2 * Real.sqrt (1 - s))) s by
           convert (hA.const_mul _).add ((show HasDerivAt (fun s : ℝ => Real.sqrt (1 - s))
                (-1 / (2 * Real.sqrt (1 - s))) s by
               have ht1pos : 0 < 1 - s := by linarith
               have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
                 convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
                 · rfl
                 simp
               convert ((Real.hasDerivAt_sqrt (ne_of_gt ht1pos)).comp s hinner) using 1
               · rfl
               ring).const_mul _) using 1
           · ext s
             change _ =
               X ω.1 i * _ + Y ω.2 i * _
             ring
           ring).const_mul γ).sub ((show HasDerivAt (fun s => s * vX i + (1 - s) * vY i)
          (vX i - vY i) s by
           convert (hasDerivAt_id s).const_mul _ |>.add
             ((hasDerivAt_const ..).sub (hasDerivAt_id s) |>.const_mul (vY i))
             using 1
           · ext s
             change _ =
               vX i * s + _ * (1 - s)
             ring
           ring).const_mul _) using 1)).const_mul (a i)) using 1
         · rfl
         grind) )
  grind

/-- Weighted first and second moments control the weighted variance. -/
theorem weighted_variance_bounds {a w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) {B : ℝ} (_hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    |(∑ i, a i * w i) / (∑ i, w i)| ≤ B ∧
      0 ≤ ((∑ i, a i ^ 2 * w i) *  ∑ i, w i  - (∑ i, a i * w i) ^ 2) /
        (∑ i, w i) ^ 2 ∧
      ((∑ i, a i ^ 2 * w i) *  ∑ i, w i  - (∑ i, a i * w i) ^ 2) /
        (∑ i, w i) ^ 2 ≤ B ^ 2 := by
  classical
  have hfirst : |∑ i, a i * w i| ≤ B * ∑ i, w i := by
    calc
      _ ≤ ∑ i, B * w i := (Finset.abs_sum_le_sum_abs _ _).trans (Eq.trans_le (by grind [abs_of_nonneg]) (Finset.sum_le_sum fun i _ =>
mul_le_mul_of_nonneg_right (ha i) (hw i)))
      _ = _ := by rw [Finset.mul_sum]
  have hsecond :  ∑ i, a i ^ 2 * w i  ≤ B ^ 2 * ∑ i, w i := by
    calc
      _ ≤ ∑ i, B ^ 2 * w i := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_right _ (hw i)
        have h := abs_le.mp (ha i)
        nlinarith only [h.1, h.2]
      _ = _ := by rw [Finset.mul_sum]
  have hCS : (∑ i, a i * w i) ^ 2 ≤
      (∑ i, a i ^ 2 * w i) * ∑ i, w i := by
    grind [Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul, mul_nonneg, sq_nonneg]
  refine ⟨?_, by positivity, ?_⟩
  · rw [abs_div, abs_of_pos hW]
    exact (div_le_iff₀ hW).mpr hfirst
  · apply (div_le_iff₀ (sq_pos_of_pos hW)).mpr
    have h := mul_le_mul_of_nonneg_right hsecond hW.le
    grind [sq_nonneg]

/-- The exponential sum of a finite family of affine functions. -/
def affineSoftMaxSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, Real.exp (β * (a i * x + b i))

/-- The first weighted affine-slope sum. -/
def affineSoftMaxSlopeSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, a i * Real.exp (β * (a i * x + b i))

/-- The second weighted affine-slope sum. -/
def affineSoftMaxSlopeSquareSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, a i ^ 2 * Real.exp (β * (a i * x + b i))

/-- A smooth maximum of finitely many affine functions. -/
def affineSoftMax {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := Real.log (affineSoftMaxSum a b β x) / β

/-- The derivative of the smooth affine maximum is the weighted mean slope. -/
def affineSoftMaxDeriv {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := affineSoftMaxSlopeSum a b β x / affineSoftMaxSum a b β x

/-- The second derivative is the weighted variance of the affine slopes. -/
def affineSoftMaxSecondDeriv {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := β *
      ((affineSoftMaxSlopeSquareSum a b β x) * affineSoftMaxSum a b β x -
        (affineSoftMaxSlopeSum a b β x) ^ 2) / (affineSoftMaxSum a b β x) ^ 2

theorem affineSoftMaxSum_pos [Nonempty ι] (a b : ι → ℝ) : 0 < affineSoftMaxSum a b β x := by
  classical
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem affineSoftMaxSum_hasDerivAt (a b : ι → ℝ) :
    HasDerivAt (affineSoftMaxSum a b β) (β * affineSoftMaxSlopeSum a b β x) x := by
  classical
  convert  HasDerivAt.fun_sum  fun i _ =>
  ((((hasDerivAt_id x).const_mul (a i)).add_const (b i)).const_mul β).exp  using 1
  · rfl
  grind [affineSoftMaxSlopeSum, Finset.mul_sum]

theorem affineSoftMax_hasDerivAt [Nonempty ι] (a b : ι → ℝ) (hβ : β ≠ 0) :
    HasDerivAt (affineSoftMax a b β) (affineSoftMaxDeriv a b β x) x := by
  convert ((affineSoftMaxSum_hasDerivAt β x a b).log (affineSoftMaxSum_pos ..).ne').div_const β using 1
  · rfl
  · dsimp [affineSoftMaxDeriv]
    field_simp

/-- Smooth affine maxima have globally bounded derivatives and nonnegative second derivative. -/
theorem affineSoftMax_derivative_bounds [Nonempty ι] (a b : ι → ℝ) (hβ : 0 ≤ β) :
    ∃ B₁ B₂ , (∀ x, ‖affineSoftMaxDeriv a b β x‖ ≤ B₁) ∧
      (∀ x, ‖affineSoftMaxSecondDeriv a b β x‖ ≤ B₂) ∧
        ∀ x, 0 ≤ affineSoftMaxSecondDeriv a b β x := by
  classical
  let B  := 1 + ∑ i, |a i|
  have ha i : |a i| ≤ B := by
    have h := Finset.single_le_sum 
      (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    linarith
  have hb x := weighted_variance_bounds (fun i => Real.exp_nonneg _) (affineSoftMaxSum_pos β x a b) (by positivity) ha
  have hsecond x : 0 ≤ affineSoftMaxSecondDeriv a b β x := by
    dsimp [affineSoftMaxSecondDeriv]
    rw [mul_div_assoc]
    exact mul_nonneg hβ (hb x).2.1
  refine ⟨B, β * B ^ 2, ?_, ?_, hsecond⟩
  · intro x
    exact (hb x).1
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hsecond x)]
    dsimp [affineSoftMaxSecondDeriv]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb x).2.2 hβ

/-- The field derivative of one Wick weight times a scalar test derivative. -/
def finiteChaosVectorTestScore
    {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (F' : ℝ → ℝ)
    (x : ι → ℝ) (i : ι) : ℝ :=
  finiteChaosVectorWeight a v γ x i * F' (finiteChaosVectorMass a v γ x)

/-- The coordinate derivative of `finiteChaosVectorTestScore`. -/
def finiteChaosVectorTestScoreDerivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ : ℝ) (F' F'' : ℝ → ℝ)
    (x : ι → ℝ) (i j : ι) : ℝ :=
  γ * (if i = j then
      finiteChaosVectorWeight a v γ x i * F' (finiteChaosVectorMass a v γ x) else 0) +
    γ * finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
      F'' (finiteChaosVectorMass a v γ x)

end DOZZ.Proofs
