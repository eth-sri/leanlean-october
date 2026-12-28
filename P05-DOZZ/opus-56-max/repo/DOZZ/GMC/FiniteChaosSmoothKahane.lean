module

public import DOZZ.GMC.FiniteChaosTestIntegrationByParts
public import DOZZ.GMC.FiniteGaussianProduct
public import DOZZ.GMC.KahaneAffineSoftMaxBounds
import DOZZ.GMC.Moments.GaussianFDD
import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Distributions Topology

namespace DOZZ.Proofs

/-- The interpolated field as a linear function of the two concatenated Gaussian blocks. -/
def kahaneSumVectorField {ι : Type*}
    (t : ℝ) (z : Sum ι ι → ℝ) : ι → ℝ := fun i =>
  Real.sqrt t * z (Sum.inl i) + Real.sqrt (1 - t) * z (Sum.inr i)

/-- The score of one Wick weight times `F'` of the interpolated chaos mass. -/
def kahaneSumVectorScore {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i : ι) : ℝ :=
  finiteChaosVectorTestScore a v γ F' (kahaneSumVectorField t z) i

/-- The field-coordinate derivative of the score in the interpolated vector. -/
def kahaneSumVectorFieldScoreDerivative {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i j : ι) : ℝ :=
  finiteChaosVectorTestScoreDerivative a v γ F' F''
    (kahaneSumVectorField t z) i j

/-- The score derivative with respect to one coordinate of the concatenated Gaussian vector. -/
def kahaneSumVectorScoreDerivative {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (z : Sum ι ι → ℝ) (i : ι) (k : Sum ι ι) : ℝ :=
  match k with
  | Sum.inl j => Real.sqrt t * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j
  | Sum.inr j => Real.sqrt (1 - t) * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j

/-- Directional differentiation of a smooth Wick score along the concatenated Gaussian blocks. -/
theorem kahaneSumVectorScore_directional_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {a v : ι → ℝ} {γ t : ℝ} {F' F'' : ℝ → ℝ} (hF' : ∀ x, HasDerivAt F' (F'' x) x) {z d : Sum ι ι → ℝ} {i : ι} {s : ℝ} :
    HasDerivAt (fun r => kahaneSumVectorScore a v γ t F'
      (fun k => z k + r * d k) i)
      (∑ k, d k * kahaneSumVectorScoreDerivative a v γ t F' F''
        (fun k => z k + s * d k) i k) s := by
  classical
  let x  := kahaneSumVectorField t z
  let d' (j : ι) := Real.sqrt t * d (Sum.inl j) + Real.sqrt (1 - t) * d (Sum.inr j)
  have hpath : (fun r => kahaneSumVectorField t fun k => z k + r * d k) =
      fun r j => x j + r * d' j := by
    grind [kahaneSumVectorField]
  have hpath_at r  := congrFun hpath r
  have hbase : HasDerivAt (fun s => finiteChaosVectorWeight a v γ (fun j => x j + s * d' j) i * F' (finiteChaosVectorMass a v γ fun j => x j + s * d' j)) (∑ j, d' j * (γ * (if i = j then finiteChaosVectorWeight a v γ (fun k => x k + s * d' k) i * F' (finiteChaosVectorMass a v γ fun k => x k + s * d' k) else 0) + γ * finiteChaosVectorWeight a v γ (fun k => x k + s * d' k) i * finiteChaosVectorWeight a v γ (fun k => x k + s * d' k) j * F'' (finiteChaosVectorMass a v γ fun k => x k + s * d' k))) s := by
      classical
      let z : ℝ → _ := fun s j => x j + s * d' j
      have hz j : HasDerivAt (z · j) (d' j) s := by
        convert ((hasDerivAt_id s).const_mul (d' j)).add
          (hasDerivAt_const s (x j)) using 1
        · ext s
          change _ + _ = _ * s + x j
          ring
        simp
      have hweight j : HasDerivAt
          (fun s => finiteChaosVectorWeight a v γ (z s) j)
          (γ * d' j * finiteChaosVectorWeight a v γ (z s) j) s := by
        have hlin : HasDerivAt (fun s => γ * z s j - γ ^ 2 / 2 * v j)
            (γ * d' j) s := by
          convert ((hz j).const_mul γ).sub
            (hasDerivAt_const s _) using 1
          ring
        convert ((Real.hasDerivAt_exp
      _).comp s hlin).const_mul (a j) using 1
        · rfl
        · simp [finiteChaosVectorWeight]
          ring
      have hFcomp : HasDerivAt (fun s => F' (finiteChaosVectorMass ..))
          _ s :=
        (hF' _).comp s (HasDerivAt.fun_sum (u := Finset.univ) fun j hj => hweight j)
      convert ((hweight i).mul hFcomp) using 1
      let w  := finiteChaosVectorWeight a v γ (z s)
      let m  := finiteChaosVectorMass a v γ (z s)
      have hdiag : (∑ j, d' j * (γ * (if i = j then w i * F' m else 0))) =
          γ * d' i * w i * F' m := by
        rw [Finset.sum_eq_single i]
        · grind
        · grind
        simp
      have hmix : (∑ j, d' j * (γ * w i * w j * F'' m)) =
          (γ * w i * F'' m) * ∑ j, d' j * w j := by
        calc
          _ = ∑ j, (γ * w i * F'' m) * (d' j * w j) := by
            grind
          _ = _ := by rw [Finset.mul_sum]
      have hsum : (∑ j, γ * d' j * w j) = γ * ∑ j, d' j * w j := by
        calc
          _ = ∑ j, γ * (d' j * w j) := by
            ring_nf
          _ = _ := by rw [Finset.mul_sum]
      calc
        _
            = (∑ j, d' j * (γ * (if i = j then w i * F' m else 0))) +
              ∑ j, d' j * (γ * w i * w j * F'' m) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib]
        _ = γ * d' i * w i * F' m +
              (γ * w i * F'' m) * ∑ j, d' j * w j := by grind
        _ = γ * d' i * w i * F' m +
              w i * (F'' m * ∑ j, γ * d' j * w j) := by
              grind
        _ = _ := by
              rfl
  have hsum : (∑ k, d k * kahaneSumVectorScoreDerivative a v γ t F' F''
      (fun k => z k + s * d k) i k) =
      ∑ j, d' j * finiteChaosVectorTestScoreDerivative a v γ F' F''
        (kahaneSumVectorField t fun k => z k + s * d k) i j := by
    rw [Fintype.sum_sum_type]
    simp only [kahaneSumVectorScoreDerivative, kahaneSumVectorFieldScoreDerivative]
    simp_rw [d']
    exact (rfl.trans (by
rw [← Finset.sum_add_distrib]
grind)).trans rfl
  have hbase' : HasDerivAt
      (fun r => finiteChaosVectorTestScore a v γ F'
        (fun j => x j + r * d' j) i)
      (∑ j, d' j * finiteChaosVectorTestScoreDerivative a v γ F' F''
        (fun j => x j + s * d' j) i j) s := by
    assumption
  convert hbase' using 1
  · funext r
    change finiteChaosVectorTestScore .. =
      _
    simp_all
  simp_all

end DOZZ.Proofs
