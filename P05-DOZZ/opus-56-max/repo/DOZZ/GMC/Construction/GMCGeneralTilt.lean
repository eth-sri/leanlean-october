module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.GMC.FieldChaosConstantTrick
public import Mathlib.MeasureTheory.Constructions.Cylinders

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

def testCircleCoordinate {Ω : Type*} (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (r : ℝ) : ℂ ⊕ TestFn → Ω → ℝ :=
  Sum.elim (fun x ω => Xc ω x r) (fun f ω => X ω f)

/-- Finite-dimensional tilt for any selected collection of test and circle-average coordinates.
The only nonzero tilt coefficient is on `L`; consequently all selected coordinates shift by their
covariance with `L`. -/
theorem equatorGFF_finite_test_circle_tilt {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (r : ℝ) {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) (coord : T → ℂ ⊕ TestFn) (t : ℝ) (F : (Option T → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * L ω - t ^ 2 / 2 * gaussianVariance P L)) *
      F (fun i => match i with
        | none => L ω
        | some j => testCircleCoordinate X Xc r (coord j) ω) ∂P) =
    ∫⁻ ω, F (fun i =>
      (match i with
        | none => L ω
        | some j => testCircleCoordinate X Xc r (coord j) ω) +
      match i with
        | none => t * gaussianVariance P L
        | some j => t * gaussianCovariance P
            (fun ω => testCircleCoordinate X Xc r (coord j) ω) L) ∂P := by
  let Z : Ω → Option T → ℝ := fun ω i =>
    match i with
    | none => L ω
    | some j => testCircleCoordinate X Xc r (coord j) ω
  let a (i : Option T) := if i.isNone then t else 0
  let _  := hX.1
  have hProc : IsGaussianProcess
          (fun i : Option T => fun ω =>
            match i with
            | none => L ω
            | some t => testCircleCoordinate X Xc r (coord t) ω) P := by
      let _  := hX.1
      obtain ⟨hLmem, fL, hLapprox⟩ := hL
      let Z : ℕ → Option T → Ω → ℝ := fun n i ω =>
        match i with
        | none => X ω (fL n)
        | some t => testCircleCoordinate X Xc r (coord t) ω
      let W : Option T → Ω → ℝ := fun i ω =>
        match i with
        | none => L ω
        | some t => testCircleCoordinate X Xc r (coord t) ω
      exact isGaussianProcess_of_eLpNorm_sub Z W (by
          intro n
          convert ((show IsGaussianProcess
          (testCircleCoordinate X Xc r) P by
              convert (circleAverage_tests_isGaussianProcess X Xc hX hXc).comp_right (Sum.elim (fun x => Sum.inl (x, r)) Sum.inr) using 1
              funext c ω
              cases c <;> rfl).comp_right fun i  =>
    match i with
    | none => Sum.inr (fL n)
    | some t => coord t) using 1
          funext i ω
          cases i <;> rfl) (by
          intro i
          cases i with
          | none => assumption
          | some t =>
              cases hcoord : coord t with
              | inl x =>
                  simpa [W, testCircleCoordinate, hcoord] using hXc.2.1 x r
              | inr f =>
                  simpa [W, testCircleCoordinate, hcoord] using equatorGFF_test_memLp X hX f) (by
          intro i
          cases i with
          | none =>
              have hcomm n : eLpNorm (fun ω => _ - L ω) 2 P =
                           eLpNorm (fun ω => _ - X ω (fL n)) 2 P := eLpNorm_sub_comm ..
              simpa only [Z, W, hcomm] using hLapprox
          | some t =>
              simp [Z, W])
  have hMeanL : (∫ ω, L ω ∂P) = 0 := by
    obtain ⟨hLmem, fL, hLapprox⟩ := hL
    have hcomm n : eLpNorm (fun ω => _ - L ω) 2 P =
                 eLpNorm (fun ω => _ - X ω (fL n)) 2 P := eLpNorm_sub_comm ..
    exact integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX _) hLmem
      (fun n => equatorGFF_test_integral X hX (fL n)) (by simp_all)
  have hMeanCoord j :
    (∫ ω, testCircleCoordinate X Xc r (coord j) ω ∂P) = 0 := by
    cases hcoord : coord j with
    | inl x =>
        exact (circleAverage_isGaussianProcess P X Xc hX hXc).2 x r
    | inr f => exact equatorGFF_test_integral X hX f
  have hExponent ω :
      (∑ i, a i * Z ω i) -
        (∑ i, ∑ j, a i * gaussianCovariance P (fun ω => Z ω i)
          (fun ω => Z ω j) * a j) / 2 =
      t * L ω - t ^ 2 / 2 * gaussianVariance P L := by
    simp [a, Z, gaussianVariance, gaussianCovariance]
    ring
  have hShift ω i :
      Z ω i + ∑ j, gaussianCovariance P (fun ω => Z ω i)
        (fun ω => Z ω j) * a j =
      Z ω i + match i with
        | none => t * gaussianVariance P L
        | some j => t * gaussianCovariance P (fun ω => Z ω j) L := by
    cases i with
    | none =>
        simp [a, Z, gaussianVariance, gaussianCovariance]
        ring
    | some k =>
        simp [a, Z, gaussianCovariance]
        ring
  exact (Eq.trans (by
     grind) (finite_gaussian_tilt (P := P) (Z := Z) (by
    grind [centeredJointlyGaussian_of_isGaussianProcess]) a F hF)).trans (by
          apply lintegral_congr_ae
          exact ae_of_all _ fun ω => by
           apply congrArg F
           funext i
           exact hShift ..)

end DOZZ.Proofs
