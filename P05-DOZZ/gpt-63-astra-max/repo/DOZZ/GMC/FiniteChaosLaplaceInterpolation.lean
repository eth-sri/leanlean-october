/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.GaussianTailBound
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

section

/-! The Laplace score chain rule along an arbitrary finite-dimensional linear image. -/

namespace DOZZ.Proofs

open Filter
open MeasureTheory ProbabilityTheory
open scoped Topology

/-- The linear image of a finite field vector. -/
def finiteChaosLinearImageVector {ι : Type*}
    [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => ∑ l, A i l * x l

/-- Varying one standard Gaussian coordinate through a linear image differentiates the
finite-chaos Laplace score by the corresponding linear combination of its field-coordinate
derivatives. This is the test-specific chain rule needed to use the singular-safe standard
Gaussian Stein formula along a covariance square root. -/
theorem finiteChaos_laplace_score_hasDerivAt_linearImage_coordinate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (a v : ι → ℝ) (γ s : ℝ)
    (x : ι → ℝ) (i k : ι) :
    HasDerivAt
      (fun r => finiteChaosVectorWeight a v γ
        (finiteChaosLinearImageVector A (Function.update x k r)) i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ
          (finiteChaosLinearImageVector A (Function.update x k r)))) )
      (∑ j, A j k * (γ * (if i = j then
          finiteChaosVectorWeight a v γ (finiteChaosLinearImageVector A x) i *
            (-s * Real.exp (-s * finiteChaosVectorMass a v γ
              (finiteChaosLinearImageVector A x))) else 0) +
        γ * finiteChaosVectorWeight a v γ (finiteChaosLinearImageVector A x) i *
          finiteChaosVectorWeight a v γ (finiteChaosLinearImageVector A x) j *
            (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
              (finiteChaosLinearImageVector A x))))) (x k) := by
  classical
  let T := finiteChaosLinearImageVector A
  let F' : ℝ → ℝ := fun z => -s * Real.exp (-s * z)
  let F'' : ℝ → ℝ := fun z => s ^ 2 * Real.exp (-s * z)
  have hT (j : ι) : HasDerivAt (fun r => T (Function.update x k r) j)
      (A j k) (x k) := by
    have hform (r : ℝ) : T (Function.update x k r) j = T x j + A j k * (r - x k) := by
      dsimp [T, finiteChaosLinearImageVector]
      trans ∑ l, (A j l * x l + A j l * (if l = k then r - x k else 0))
      · grind
      simp [Finset.sum_add_distrib]
    have hmul := ((hasDerivAt_id (x k)).sub_const (x k)).const_mul (A j k)
    have hsum := (hasDerivAt_const (x k) (T x j)).add hmul
    simpa using hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hform)
  have hExp (j : ι) : HasDerivAt
      (fun r => γ * T (Function.update x k r) j - γ ^ 2 / 2 * v j)
      (γ * A j k) (x k) := by
    convert ((hT j).const_mul γ).sub
      (hasDerivAt_const _ _) using 1; simp
  have hWeight (j : ι) : HasDerivAt
      (fun r => finiteChaosVectorWeight a v γ (T (Function.update x k r)) j)
      (γ * A j k * finiteChaosVectorWeight a v γ (T x) j) (x k) := by
    have hexp := (Real.hasDerivAt_exp
      (γ * T (Function.update x k (x k)) j - γ ^ 2 / 2 * v j)).comp (x k) (hExp j)
    convert hexp.const_mul (a j) using 1
    · rfl
    · simp [finiteChaosVectorWeight, Function.update_eq_self]
      ring
  have hMass : HasDerivAt
      (fun r => finiteChaosVectorMass a v γ (T (Function.update x k r)))
      (γ * ∑ j, A j k * finiteChaosVectorWeight a v γ (T x) j) (x k) := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j hj => hWeight j)
    have hderiv :
        (∑ j, γ * A j k * finiteChaosVectorWeight a v γ (T x) j) =
          γ * ∑ j, A j k * finiteChaosVectorWeight a v γ (T x) j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simpa [finiteChaosVectorMass, hderiv] using hsum
  have hF' : ∀ z, HasDerivAt F' (F'' z) z := by
    intro z
    have hlin : HasDerivAt (-s * ·) (-s) z := by
      simpa using (hasDerivAt_id z).const_mul (-s)
    have hexp : HasDerivAt (fun u => Real.exp (-s * u))
        (Real.exp (-s * z) * (-s)) z :=
      (Real.hasDerivAt_exp (-s * z)).comp z hlin
    have hmul := hexp.const_mul (-s)
    have hmul' : HasDerivAt (fun u => -s * Real.exp (-s * u))
        (s ^ 2 * Real.exp (-s * z)) z := by
      convert hmul using 1
      ring
    simpa [F', F''] using hmul'
  convert (hWeight i).mul (by
    have h := (hF' (finiteChaosVectorMass a v γ (T (Function.update x k (x k))))).comp
      (x k) hMass
    simpa only [Function.comp_def, Function.update_eq_self] using h) using 1
  trans γ * A i k * finiteChaosVectorWeight a v γ (T x) i *
      F' (finiteChaosVectorMass a v γ (T x)) +
    finiteChaosVectorWeight a v γ (T x) i * F'' (finiteChaosVectorMass a v γ (T x)) *
      (γ * ∑ j, A j k * finiteChaosVectorWeight a v γ (T x) j)
  · simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hdiag :
        (∑ j, A j k * (γ * (if i = j then
          finiteChaosVectorWeight a v γ (T x) i * F' (finiteChaosVectorMass a v γ (T x))
            else 0)) =
          A i k * (γ * finiteChaosVectorWeight a v γ (T x) i *
            F' (finiteChaosVectorMass a v γ (T x)))) := by
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        ring_nf
      · grind
      · simp
    rw [hdiag]
    have hmix :
        (∑ j, A j k * (γ * finiteChaosVectorWeight a v γ (T x) i *
          finiteChaosVectorWeight a v γ (T x) j * F'' (finiteChaosVectorMass a v γ (T x)))) =
          γ * finiteChaosVectorWeight a v γ (T x) i *
            F'' (finiteChaosVectorMass a v γ (T x)) *
              (∑ j, A j k * finiteChaosVectorWeight a v γ (T x) j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hmix]
    ring
  simp [F', F'', Function.update_eq_self]
  ring

/-- Casts the real derivative statement from the inner-product-space module structure to the
semiring module structure used by the bounded standard-Gaussian Stein lemma
`gaussianLinearImage_pi_integration_by_parts_of_bounded`. The two module structures act by the same
real multiplication. -/
theorem real_hasDerivAt_to_semiring_module
    {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    @HasDerivAt ℝ DenselyNormedField.toNontriviallyNormedField ℝ
      Real.instAddCommGroup Semiring.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' x := by
  assumption

/-- The bounded Laplace score satisfies covariance integration by parts under every square linear
image of a standard Gaussian vector. The row-Gram covariance may be singular. -/
theorem finiteChaos_laplace_score_standardGaussian_ibp
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a v : Fin (n + 1) → ℝ) (γ s : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (i : Fin (n + 1)) :
    ∫ x, (∑ k, A i k * x k) *
        (finiteChaosVectorWeight a v γ (fun j => ∑ k, A j k * x k) i *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ
            (fun j => ∑ k, A j k * x k))))
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∑ j, (∑ k, A i k * A j k) *
        ∫ x,
          (γ * (if i = j then
              finiteChaosVectorWeight a v γ (fun l => ∑ k, A l k * x k) i *
                (-s * Real.exp (-s * finiteChaosVectorMass a v γ
                  (fun l => ∑ k, A l k * x k))) else 0) +
            γ * finiteChaosVectorWeight a v γ (fun l => ∑ k, A l k * x k) i *
              finiteChaosVectorWeight a v γ (fun l => ∑ k, A l k * x k) j *
                (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
                  (fun l => ∑ k, A l k * x k))))
          ∂Measure.pi fun _ => gaussianReal 0 1 := by
  classical
  let T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun x j => ∑ k, A j k * x k
  let G : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    finiteChaosVectorWeight a v γ x i *
      (-s * Real.exp (-s * finiteChaosVectorMass a v γ x))
  let D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j =>
    γ * (if i = j then finiteChaosVectorWeight a v γ x i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ x)) else 0) +
      γ * finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))
  have hLin (z : Fin (n + 1) → ℝ) :
      finiteChaosLinearImageVector A z = fun j => ∑ l, A j l * z l := by
    funext j
    rfl
  have hderiv : ∀ k (y : Fin n → ℝ) r,
      HasDerivAt
        (fun u => G (fun j => ∑ l, A j l *
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (u, y) l))
        (∑ j, A j k * D
          (fun j => ∑ l, A j l *
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (r, y) l) j) r := by
    intro k y r
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    let x := e.symm (r, y)
    have hxk : x k = r := by simp [x, e]
    have hpath (u : ℝ) : e.symm (u, y) = Function.update x k u := by
      exact (Fin.update_insertNth (α := fun _ => ℝ) k r u y).symm
    have hfun : (fun u => G (T (e.symm (u, y)))) =
        (fun u => finiteChaosVectorWeight a v γ
          (finiteChaosLinearImageVector A (Function.update x k u)) i *
            (-s * Real.exp (-s * finiteChaosVectorMass a v γ
              (finiteChaosLinearImageVector A (Function.update x k u))))) := by
      funext u
      rw [hpath u]
      rfl
    simpa [e, x, hxk, G, D, T, finiteChaosLinearImageVector,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, hLin] using real_hasDerivAt_to_semiring_module ((finiteChaos_laplace_score_hasDerivAt_linearImage_coordinate
        A a v γ s x i k).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq hfun))
  simpa [T, G, D] using
    gaussianLinearImage_pi_integration_by_parts_of_bounded A G D hderiv
      (by
        fun_prop [finiteChaosVectorWeight, finiteChaosVectorMass]) (by
        apply measurable_pi_iff.mpr
        intro j
        by_cases hij : i = j
        · simp [D, hij]
          fun_prop [finiteChaosVectorWeight, finiteChaosVectorMass]
        · simp [D, hij]
          fun_prop [finiteChaosVectorWeight, finiteChaosVectorMass]) 1 _ (by
        intro x
        simpa [G, T] using
          finiteChaos_laplace_first_weight_bound a v γ s ha hs _ i) (by
        intro x j
        simpa [D, T] using
          finiteChaos_laplace_score_derivative_norm_le a v γ s ha hs _ i j) i

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! Scaled covariance integration by parts for one block of a finite interpolation. -/

/-- The shifted Laplace-score IBP after scaling one standard-Gaussian block by a positive
interpolation coefficient. The covariance on the right is that of the unscaled field, with the
single expected factor of `scale` left outside. -/
theorem finiteChaos_laplace_score_scaled_shifted_standardGaussian_ibp
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a v c : Fin (n + 1) → ℝ) (γ s scale : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (hscale : 0 < scale)
    (i : Fin (n + 1)) :
    let V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j =>
      scale * (∑ k, A j k * x k) + c j
    let W : (Fin (n + 1) → ℝ) → ℝ := fun x =>
      finiteChaosVectorWeight a v γ (V x) i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ (V x)))
    let D : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ := fun x p q =>
      γ * (if p = q then
          finiteChaosVectorWeight a v γ (V x) p *
            (-s * Real.exp (-s * finiteChaosVectorMass a v γ (V x))) else 0) +
        γ * finiteChaosVectorWeight a v γ (V x) p *
          finiteChaosVectorWeight a v γ (V x) q *
            (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ (V x)))
    ∫ x, (∑ k, A i k * x k) * W x
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      scale * ∑ j, (∑ k, A i k * A j k) *
        ∫ x, D x i j ∂Measure.pi fun _ => gaussianReal 0 1 := by
  classical
  let V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j =>
    scale * (∑ k, A j k * x k) + c j
  let W : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    finiteChaosVectorWeight a v γ (V x) i *
      (-s * Real.exp (-s * finiteChaosVectorMass a v γ (V x)))
  let D : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ := fun x p q =>
    γ * (if p = q then
        finiteChaosVectorWeight a v γ (V x) p *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ (V x))) else 0) +
        γ * finiteChaosVectorWeight a v γ (V x) p *
          finiteChaosVectorWeight a v γ (V x) q *
            (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ (V x)))
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun p q => scale * A p q
  let Wraw : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    finiteChaosVectorWeight a v γ (fun j => (∑ k, B j k * x k) + c j) i *
      (-s * Real.exp (-s * finiteChaosVectorMass a v γ
        (fun j => (∑ k, B j k * x k) + c j)))
  let Draw : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ := fun x p q =>
    γ * (if p = q then
        finiteChaosVectorWeight a v γ
          (fun j => (∑ k, B j k * x k) + c j) p *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ
            (fun j => (∑ k, B j k * x k) + c j))) else 0) +
      γ * finiteChaosVectorWeight a v γ
          (fun j => (∑ k, B j k * x k) + c j) p *
        finiteChaosVectorWeight a v γ
          (fun j => (∑ k, B j k * x k) + c j) q *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
          (fun j => (∑ k, B j k * x k) + c j)))
  /- Conditional form of the Laplace-score IBP with a deterministic field shift. It is the
single-block identity used after fixing the other independent interpolation block. -/
  have hbase :
      ∫ x, (∑ k, B i k * x k) *
          (finiteChaosVectorWeight a v γ
            (fun j => ∑ k, B j k * x k + c j) i *
            (-s * Real.exp (-s * finiteChaosVectorMass a v γ
              (fun j => ∑ k, B j k * x k + c j))))
          ∂(Measure.pi fun _ => gaussianReal 0 1) =
        ∑ j, (∑ k, B i k * B j k) *
          ∫ x,
            (γ * (if i = j then
                finiteChaosVectorWeight a v γ
                  (fun l => ∑ k, B l k * x k + c l) i *
                  (-s * Real.exp (-s * finiteChaosVectorMass a v γ
                    (fun l => ∑ k, B l k * x k + c l))) else 0) +
              γ * finiteChaosVectorWeight a v γ
                (fun l => ∑ k, B l k * x k + c l) i *
                finiteChaosVectorWeight a v γ
                  (fun l => ∑ k, B l k * x k + c l) j *
                  (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
                    (fun l => ∑ k, B l k * x k + c l))))
            ∂Measure.pi fun _ => gaussianReal 0 1 := by
    let a' : Fin (n + 1) → ℝ := fun j => a j * Real.exp (γ * c j)
    have hweight (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
        finiteChaosVectorWeight a' v γ
            (fun l => ∑ k, B l k * x k) j =
      finiteChaosVectorWeight a v γ
            (fun l => ∑ k, B l k * x k + c l) j := by
      simp only [finiteChaosVectorWeight, a']
      trans a j * Real.exp
        (γ * c j + (γ * ∑ k, B j k * x k - γ ^ 2 / 2 * v j))
      · rw [Real.exp_add]
        ring
      ring
    have hmass (x : Fin (n + 1) → ℝ) :
        finiteChaosVectorMass a' v γ
            (fun l => ∑ k, B l k * x k) =
          finiteChaosVectorMass a v γ
            (fun l => ∑ k, B l k * x k + c l) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hweight x j
    simpa [hweight, hmass] using
      finiteChaos_laplace_score_standardGaussian_ibp B a' v γ s (by
        intro j
        exact mul_nonneg (ha j) (Real.exp_nonneg _)) hs i
  have hfield (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
      (∑ k, B j k * x k) + c j = V x j := by
    change (∑ k, (scale * A j k) * x k) + c j =
      scale * (∑ k, A j k * x k) + c j
    congr 1
    refine Eq.trans ?_ (Finset.mul_sum Finset.univ _ scale).symm
    ring
  have hscore (x : Fin (n + 1) → ℝ) : Wraw x = W x := by
    simp [Wraw, W, hfield]
  have hderiv (x : Fin (n + 1) → ℝ) (p q : Fin (n + 1)) :
      Draw x p q = D x p q := by
    simp [Draw, D, hfield]
  have hcov (j : Fin (n + 1)) :
      (∑ k, B i k * B j k) = scale ^ 2 * ∑ k, A i k * A j k := by
    rw [Finset.mul_sum]
    grind
  have hbase' :
      (∫ x, (∑ k, B i k * x k) * W x
          ∂Measure.pi fun _ => gaussianReal 0 1) =
        ∑ j, (∑ k, B i k * B j k) *
          ∫ x, D x i j ∂Measure.pi fun _ => gaussianReal 0 1 := by
    trans ∫ x, (∑ k, B i k * x k) * Wraw x
      ∂Measure.pi fun _ => gaussianReal 0 1
    · apply integral_congr_ae
      filter_upwards [] with x
      rw [hscore x]
    refine Eq.trans hbase ?_
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact integral_congr_ae (ae_of_all _ (hderiv · i j))
  have hleft :
      (∫ x, (∑ k, B i k * x k) * W x
          ∂Measure.pi fun _ => gaussianReal 0 1) =
        scale * (∫ x, (∑ k, A i k * x k) * W x
          ∂Measure.pi fun _ => gaussianReal 0 1) := by
    have hlinear (x : Fin (n + 1) → ℝ) :
        (∑ k, B i k * x k) = scale * (∑ k, A i k * x k) := by
      change (∑ k, (scale * A i k) * x k) =
        _
      refine Eq.trans ?_ (Finset.mul_sum Finset.univ _ scale).symm
      ring
    rw [← integral_const_mul _ _]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hlinear x]
    ring
  have hright :
      (∑ j, (∑ k, B i k * B j k) *
          ∫ x, D x i j ∂Measure.pi fun _ => gaussianReal 0 1) =
        scale ^ 2 * (∑ j, (∑ k, A i k * A j k) *
          ∫ x, D x i j ∂Measure.pi fun _ => gaussianReal 0 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcov j]
    ring
  apply (mul_left_cancel₀ (ne_of_gt hscale))
  refine Eq.trans (hleft.symm.trans (hbase'.trans hright)) ?_
  ring

/-! Product-space forms of the conditional Laplace-score Gaussian IBP. -/

/-- The standard Gaussian law on a finite real coordinate space. -/
def standardGaussianFinMeasure (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1

instance standardGaussianFinMeasure_isProbability (n : ℕ) :
    IsProbabilityMeasure (standardGaussianFinMeasure n) := by
  dsimp [standardGaussianFinMeasure]
  infer_instance

/-- The linearly interpolated field with a deterministic shift supplied by the other block. -/
def finiteChaosTwoBlockField
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (t : ℝ)
    (x y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => Real.sqrt t * (∑ k, A j k * x k) + c y j

/-- One coordinate of the finite-chaos Laplace score along a two-block field. -/
def finiteChaosTwoBlockLaplaceScore
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (a v : Fin (n + 1) → ℝ) (γ s t : ℝ) (i : Fin (n + 1))
    (x y : Fin (n + 1) → ℝ) : ℝ :=
  finiteChaosVectorWeight a v γ (finiteChaosTwoBlockField A c t x y) i *
    (-s * Real.exp (-s * finiteChaosVectorMass a v γ
      (finiteChaosTwoBlockField A c t x y)))

/-- The field-coordinate derivative of the Laplace score, including the diagonal Wick term. -/
def finiteChaosTwoBlockLaplaceScoreDerivative
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (a v : Fin (n + 1) → ℝ) (γ s t : ℝ) (i j : Fin (n + 1))
    (x y : Fin (n + 1) → ℝ) : ℝ :=
  γ * (if i = j then
      finiteChaosVectorWeight a v γ (finiteChaosTwoBlockField A c t x y) i *
        (-s * Real.exp (-s * finiteChaosVectorMass a v γ
          (finiteChaosTwoBlockField A c t x y))) else 0) +
    γ * finiteChaosVectorWeight a v γ (finiteChaosTwoBlockField A c t x y) i *
      finiteChaosVectorWeight a v γ (finiteChaosTwoBlockField A c t x y) j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ
          (finiteChaosTwoBlockField A c t x y)))

/-- Integrating the conditional `X`-block Laplace-score IBP over an independent standard Gaussian
block gives the covariance identity on the product Gaussian space. The integrability premises are
exactly those needed for Fubini; the uniform Laplace-score bounds supply them in applications. -/
theorem finiteChaos_laplace_X_block_ibp_on_product
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a v : Fin (n + 1) → ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (γ s t : ℝ) (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (ht : 0 < t)
    (i : Fin (n + 1))
    (hleft : Integrable
      (fun z =>
        (∑ k, A i k * z.2 k) *
          finiteChaosTwoBlockLaplaceScore A c a v γ s t i z.2 z.1)
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hderiv : ∀ (j : Fin (n + 1)), Integrable
      (fun z =>
        finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.2 z.1)
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n))) :
    ∫ z, (∑ k, A i k * z.2 k) *
        finiteChaosTwoBlockLaplaceScore A c a v γ s t i z.2 z.1
      ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) =
      Real.sqrt t * ∑ j, (∑ k, A i k * A j k) *
        ∫ z, finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.2 z.1
          ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) := by
  classical
  let μ := standardGaussianFinMeasure n
  let W := finiteChaosTwoBlockLaplaceScore A c a v γ s t i
  let D := finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i
  have hconditional (y : Fin (n + 1) → ℝ) := finiteChaos_laplace_score_scaled_shifted_standardGaussian_ibp
      A a v (c y) γ s _ ha hs (Real.sqrt_pos.2 ht) i
  rw [integral_prod _ hleft]
  trans Real.sqrt t * ∑ j, (∑ k, A i k * A j k) *
    ∫ y, ∫ x, D j x y ∂μ ∂μ
  · trans ∫ y, Real.sqrt t * ∑ j, (∑ k, A i k * A j k) *
      ∫ x, D j x y ∂μ ∂μ
    · apply integral_congr_ae
      filter_upwards [] with y
      exact hconditional y
    rw [integral_const_mul, integral_finsetSum]
    · apply congrArg (Real.sqrt t * ·)
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul]
    · intro j hj
      exact (hderiv j).integral_prod_left.const_mul _
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact (integral_prod _ (hderiv j)).symm

/-- The product-integrability conditions for the `X`-block identity follow from the uniform
Laplace-score bounds whenever the deterministic shift is measurable. -/
theorem finiteChaos_laplace_X_block_ibp_on_product_of_measurable_shift
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a v : Fin (n + 1) → ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hc : Measurable c)
    (γ s t : ℝ) (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (ht : 0 < t)
    (i : Fin (n + 1)) :
    ∫ z, (∑ k, A i k * z.2 k) *
        finiteChaosTwoBlockLaplaceScore A c a v γ s t i z.2 z.1
      ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) =
      Real.sqrt t * ∑ j, (∑ k, A i k * A j k) *
        ∫ z, finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.2 z.1
          ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) := by
  classical
  let μ := standardGaussianFinMeasure n
  let V := finiteChaosTwoBlockField A c t
  let scoreField : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    finiteChaosVectorWeight a v γ x i *
      (-s * Real.exp (-s * finiteChaosVectorMass a v γ x))
  let derivField : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x =>
    γ * (if i = j then
        finiteChaosVectorWeight a v γ x i *
          (-s * Real.exp (-s * finiteChaosVectorMass a v γ x)) else 0) +
      γ * finiteChaosVectorWeight a v γ x i * finiteChaosVectorWeight a v γ x j *
        (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ x))
  let score := fun x y => scoreField (V x y)
  let deriv := fun j x y => derivField j (V x y)
  have hcoord (k : Fin (n + 1)) : Integrable (· k) μ := by
    simpa [μ, standardGaussianFinMeasure] using
      (integrable_eval IsGaussian.integrable_id)
  have hterm (k : Fin (n + 1)) :
      Integrable (A i k * · k) μ :=
    (hcoord k).const_mul _
  have hlinear : Integrable
      (fun x => ∑ k, A i k * x k) μ := by
    fun_prop
  have hlinearProd : Integrable
      (fun z =>
        ∑ k, A i k * z.2 k) (μ.prod μ) := by
    simpa only [Function.comp_def] using
      measurePreserving_snd.integrable_comp_of_integrable hlinear
  have hVmeas : Measurable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        V z.2 z.1) := by
    refine Measurable.add ?_ (hc.comp measurable_fst)
    apply Measurable.of_eval
    intro j
    fun_prop
  have hscoreMeas : Measurable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => score z.2 z.1) := by
    have hweight (j : Fin (n + 1)) :
        Continuous (finiteChaosVectorWeight a v γ · j) := by
      fun_prop [finiteChaosVectorWeight]
    have hmass : Continuous (fun x : Fin (n + 1) → ℝ =>
        finiteChaosVectorMass a v γ x) := by
      exact continuous_finsetSum Finset.univ (fun j hj => hweight j)
    have hcont : Continuous scoreField := by
      fun_prop
    exact hcont.measurable.comp hVmeas
  have hderivMeas : ∀ j : Fin (n + 1), Measurable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => deriv j z.2 z.1) := by
    intro j
    have hweight (k : Fin (n + 1)) :
        Continuous (finiteChaosVectorWeight a v γ · k) := by
      fun_prop [finiteChaosVectorWeight]
    have hmass : Continuous (fun x : Fin (n + 1) → ℝ =>
        finiteChaosVectorMass a v γ x) := by
      exact continuous_finsetSum Finset.univ (fun k hk => hweight k)
    have hcont : Continuous (derivField j) := by
      by_cases hij : i = j
      · simp only [derivField, ite_eq_left hij]
        fun_prop
      · simp only [derivField, ite_eq_right hij]
        fun_prop
    exact hcont.measurable.comp hVmeas
  have hscoreBound (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      ‖score z.2 z.1‖ ≤ 1 := by
    simpa [score, finiteChaosTwoBlockLaplaceScore,
      scoreField, V, finiteChaosTwoBlockField] using
      finiteChaos_laplace_first_weight_bound a v γ s ha hs
        _ i
  have hleft : Integrable
      (fun z =>
        (∑ k, A i k * z.2 k) * score z.2 z.1) (μ.prod μ) := by
    apply hlinearProd.norm.mono'
    · exact hlinearProd.aestronglyMeasurable.mul hscoreMeas.aestronglyMeasurable
    · filter_upwards [] with z
      rw [norm_mul]
      bound
  have hderiv : ∀ j : Fin (n + 1), Integrable
      (fun z => deriv j z.2 z.1)
      (μ.prod μ) := by
    intro j
    refine Integrable.of_bound (hderivMeas j).aestronglyMeasurable
      (5 * |γ|) (ae_of_all _ fun z => ?_)
    simpa [deriv, derivField, V, finiteChaosTwoBlockLaplaceScoreDerivative,
      finiteChaosTwoBlockField] using
      finiteChaos_laplace_score_derivative_norm_le a v γ s ha hs
        _ i j
  simpa [μ, score, deriv, standardGaussianFinMeasure,
    V, scoreField, derivField, finiteChaosTwoBlockField,
    finiteChaosTwoBlockLaplaceScore,
    finiteChaosTwoBlockLaplaceScoreDerivative] using
    finiteChaos_laplace_X_block_ibp_on_product
      A a v c γ s t ha hs ht i hleft hderiv

/-- The same product-space identity with the differentiated Gaussian block in the first product
coordinate. This form lets the `Y` block of the interpolation use the same conditional lemma. -/
theorem finiteChaos_laplace_X_block_ibp_on_product_first_of_measurable_shift
    {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a v : Fin (n + 1) → ℝ)
    (c : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hc : Measurable c)
    (γ s t : ℝ) (ha : ∀ j, 0 ≤ a j) (hs : 0 ≤ s) (ht : 0 < t)
    (i : Fin (n + 1)) :
    ∫ z, (∑ k, A i k * z.1 k) *
        finiteChaosTwoBlockLaplaceScore A c a v γ s t i z.1 z.2
      ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) =
      Real.sqrt t * ∑ j, (∑ k, A i k * A j k) *
        ∫ z, finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.1 z.2
          ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) := by
  classical
  let μ := standardGaussianFinMeasure n
  have hright (j : Fin (n + 1)) :
      ∫ z, finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.1 z.2
          ∂μ.prod μ =
      ∫ z, finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.2 z.1
          ∂μ.prod μ := by
    simpa only [Prod.swap] using
      (integral_prod_swap
        (f := fun z => finiteChaosTwoBlockLaplaceScoreDerivative A c a v γ s t i j z.2 z.1))
  refine Eq.trans (by
    simpa only [Prod.swap] using
      (integral_prod_swap (μ := μ) (ν := μ)
        (f := fun z => (∑ k, A i k * z.2 k) *
          finiteChaosTwoBlockLaplaceScore A c a v γ s t i z.2 z.1))) ?_
  rw [finiteChaos_laplace_X_block_ibp_on_product_of_measurable_shift
    A a v c hc γ s t ha hs ht i]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hright j]

/-! Laplace-test interpolation for finite Gaussian vectors represented on standard coordinates. -/

/-- The row Gram covariance of a square standard-Gaussian linear image. -/
def finiteChaosMatrixRowCovariance {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : ℝ := ∑ k, A i k * A j k

/-- The diagonal variance vector of a standard-Gaussian linear image. -/
def finiteChaosMatrixRowVariance {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun i => finiteChaosMatrixRowCovariance A i i

/-- The field along the independent two-block Gaussian interpolation. -/
def finiteChaosMatrixTwoBlockField {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ)
    (x y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => Real.sqrt t * finiteChaosLinearImageVector A x i +
    Real.sqrt (1 - t) * finiteChaosLinearImageVector B y i

/-- The linearly interpolated Wick variance vector. -/
def finiteChaosMatrixTwoBlockVariance {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun i => t * finiteChaosMatrixRowVariance A i +
    (1 - t) * finiteChaosMatrixRowVariance B i

/-- One Laplace-score coordinate on the matrix two-block interpolation. -/
def finiteChaosMatrixLaplaceScore {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ) (i : Fin (n + 1))
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  finiteChaosVectorWeight a (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2) i *
    (-s * Real.exp (-s * finiteChaosVectorMass a
      (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2)))

/-- The mixed second-derivative factor in the Laplace-test interpolation. -/
def finiteChaosMatrixLaplaceHessianFactor {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ) (i j : Fin (n + 1))
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  finiteChaosVectorWeight a (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2) i *
    finiteChaosVectorWeight a (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2) j *
    (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a
      (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2)) )

/-- The Laplace score's derivative with respect to a field coordinate. -/
def finiteChaosMatrixLaplaceScoreDerivative {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ) (i j : Fin (n + 1))
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  γ * (if i = j then finiteChaosMatrixLaplaceScore A B a γ s t i z else 0) +
    γ * finiteChaosMatrixLaplaceHessianFactor A B a γ s t i j z

/-- The pointwise derivative of the Laplace interpolation test expressed as its two Gaussian
linear coordinates and the changing Wick variance. -/
theorem kahaneInterpolatedLaplaceTestDerivative_eq_score_sum
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ)
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) t z =
    ∑ i, finiteChaosMatrixLaplaceScore A B a γ s t i z *
        (γ * (finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt t) -
          finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - t))) -
          γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i)) := by
  classical
  let V := finiteChaosMatrixTwoBlockField A B t
  let v := finiteChaosMatrixTwoBlockVariance A B t
  rw [kahaneInterpolatedTestDerivative]
  conv_lhs => lhs; rhs; rhs; rhs; equals finiteChaosVectorMass a v γ (V z.1 z.2) => rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [finiteChaosMatrixLaplaceScore, V, v, finiteChaosMatrixTwoBlockField,
    finiteChaosMatrixTwoBlockVariance, finiteChaosMatrixRowVariance,
    finiteChaosMatrixRowCovariance, finiteChaosLinearImageVector, finiteChaosVectorWeight]
  ring

/-- The finite Laplace expectation along two standard-Gaussian linear images. -/
def finiteChaosMatrixLaplaceInterpolationExpectation {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s : ℝ) : ℝ → ℝ := fun t =>
  ∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
    Real.exp (-s * kahaneInterpolatedMass
      (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
      (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z)
    ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n))

/-- The abstract dominated-differentiation contract specialized to a finite Gaussian Laplace
interpolation. The domination hypotheses are the local hypotheses required by
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem finiteChaosMatrixLaplaceInterpolationExpectation_hasDerivAt
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t ε : ℝ)
    (hε : 0 < ε) (hεleft : ε ≤ t) (hεright : ε ≤ 1 - t)
    (hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable
      (fun z =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ r z))
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hInt : Integrable
      (fun z =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z))
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hDMeas : AEStronglyMeasurable
      (kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t)
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (b : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ)
    (hb : Integrable b
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hbound : ∀ᵐ z ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n),
      ∀ r ∈ Metric.ball t ε,
        ‖kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) r z‖ ≤ b z) :
    HasDerivAt (finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s)
      (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z
        ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) t := by
  let F : ℝ → ℝ := fun x => Real.exp (-s * x)
  let F' : ℝ → ℝ := fun x => -s * Real.exp (-s * x)
  have hF (x : ℝ) : HasDerivAt F (F' x) x := by
    convert (Real.hasDerivAt_exp (-s * x)).comp x ((hasDerivAt_id x).const_mul (-s)) using 1
    · rfl
    · ring
  have h := kahaneInterpolatedExpectation_hasDerivAt
    _ _
    _ _ _ _ a γ t ε F F' hF hε hεleft hεright
    (by assumption)
    (by assumption)
    (by assumption)
    b hb (by assumption)
  assumption

/-- The product-space Laplace derivative after both block IBP substitutions. Entrywise covariance
order makes it nonpositive; the diagonal score term cancels the derivative of the Wick variance. -/
theorem finiteChaosMatrixLaplaceInterpolation_derivative_integral_nonpos
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t < 1)
    (hcov : ∀ i j, finiteChaosMatrixRowCovariance A i j ≤
      finiteChaosMatrixRowCovariance B i j) :
    ∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) t z
      ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n) ≤ 0 := by
  classical
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  let v := finiteChaosMatrixTwoBlockVariance A B t
  let V := finiteChaosMatrixTwoBlockField A B t
  let cY : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y i =>
    Real.sqrt (1 - t) * finiteChaosLinearImageVector B y i
  let cX : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x i =>
    Real.sqrt t * finiteChaosLinearImageVector A x i
  let S (i : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    finiteChaosMatrixLaplaceScore A B a γ s t i z
  let K (i j : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    finiteChaosMatrixLaplaceHessianFactor A B a γ s t i j z
  let G (i j : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    finiteChaosMatrixLaplaceScoreDerivative A B a γ s t i j z
  have hfieldY (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockField B cX (1 - t) z.2 z.1 = V z.1 z.2 := by
    funext i
    simp [finiteChaosTwoBlockField, V, cX, finiteChaosMatrixTwoBlockField,
      finiteChaosLinearImageVector]
    ring
  have hfieldX' (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockField A cY t z.1 z.2 =
        finiteChaosMatrixTwoBlockField A B t z.1 z.2 := by
    rfl
  have hfieldY' (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := hfieldY z
  have hscoreX (i : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockLaplaceScore A cY a v γ s t i z.1 z.2 = S i z := by
    simp [finiteChaosTwoBlockLaplaceScore, finiteChaosMatrixLaplaceScore, S, v, hfieldX' z]
  have hscoreY (i : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockLaplaceScore B cX a v γ s (1 - t) i z.2 z.1 = S i z := by
    dsimp [finiteChaosTwoBlockLaplaceScore, finiteChaosMatrixLaplaceScore,
      S, v]
    rw [hfieldY' z]
  have hderivX (i j : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockLaplaceScoreDerivative A cY a v γ s t i j z.1 z.2 =
        G i j z := by
    dsimp [finiteChaosTwoBlockLaplaceScoreDerivative,
      finiteChaosMatrixLaplaceScoreDerivative, finiteChaosTwoBlockLaplaceScore,
      finiteChaosMatrixLaplaceScore, finiteChaosMatrixLaplaceHessianFactor,
      S, K, G, v]
    rw [hfieldX' z]
    ring
  have hderivY (i j : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockLaplaceScoreDerivative B cX a v γ s (1 - t) i j z.2 z.1 =
        G i j z := by
    dsimp [finiteChaosTwoBlockLaplaceScoreDerivative,
      finiteChaosMatrixLaplaceScoreDerivative, finiteChaosTwoBlockLaplaceScore,
      finiteChaosMatrixLaplaceScore, finiteChaosMatrixLaplaceHessianFactor,
      S, K, G, v]
    rw [hfieldY' z]
    ring
  have hX (i : Fin (n + 1)) :
      ∫ z, (∑ k, A i k * z.1 k) * S i z ∂ν =
        Real.sqrt t * ∑ j, finiteChaosMatrixRowCovariance A i j *
          ∫ z, G i j z ∂ν := by
    simpa only [hscoreX, hderivX, finiteChaosMatrixRowCovariance, μ, ν] using
      (finiteChaos_laplace_X_block_ibp_on_product_first_of_measurable_shift
        A a v cY (by
          fun_prop [finiteChaosLinearImageVector]) γ s t ha hs ht i)
  have hY (i : Fin (n + 1)) :
      ∫ z, (∑ k, B i k * z.2 k) * S i z ∂ν =
        Real.sqrt (1 - t) * ∑ j, finiteChaosMatrixRowCovariance B i j *
          ∫ z, G i j z ∂ν := by
    simpa only [hscoreY, hderivY, finiteChaosMatrixRowCovariance, μ, ν] using
      (finiteChaos_laplace_X_block_ibp_on_product_of_measurable_shift
        B a v cX (by
          fun_prop [finiteChaosLinearImageVector]) γ s (1 - t) ha hs (by linarith) i)
  have hSmeas (i : Fin (n + 1)) : Measurable (S i) := by
    dsimp [S, finiteChaosMatrixLaplaceScore]
    fun_prop [finiteChaosMatrixTwoBlockField, finiteChaosMatrixTwoBlockVariance,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector, finiteChaosVectorWeight, finiteChaosVectorMass]
  have hKmeas (i j : Fin (n + 1)) : Measurable (K i j) := by
    dsimp [K, finiteChaosMatrixLaplaceHessianFactor]
    fun_prop [finiteChaosMatrixTwoBlockField, finiteChaosMatrixTwoBlockVariance,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector, finiteChaosVectorWeight, finiteChaosVectorMass]
  have hGmeas (i j : Fin (n + 1)) : Measurable (G i j) := by
    change Measurable (fun z => γ * (if i = j then S i z else 0) + γ * K i j z)
    by_cases hij : i = j
    · simp [hij]
      fun_prop
    · simp [hij]
      fun_prop
  have hSbound (i : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      ‖S i z‖ ≤ 1 := by
    simpa [S, finiteChaosMatrixLaplaceScore] using
      finiteChaos_laplace_first_weight_bound a v γ s ha hs _ i
  have hKbound (i j : Fin (n + 1))
      (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ‖K i j z‖ ≤ 4 := by
    simpa [K, finiteChaosMatrixLaplaceHessianFactor] using
      finiteChaos_laplace_second_weight_bound a v γ s ha hs _ i j
  have hSInt (i : Fin (n + 1)) :=
    Integrable.of_bound (hSmeas i).aestronglyMeasurable 1
      (ae_of_all ν (hSbound i))
  have hKInt (i j : Fin (n + 1)) :=
    Integrable.of_bound (hKmeas i j).aestronglyMeasurable 4
      (ae_of_all ν (hKbound i j))
  have hcoord (k : Fin (n + 1)) : Integrable (· k) μ := by
    simpa [μ, standardGaussianFinMeasure] using
      (integrable_eval IsGaussian.integrable_id)
  have hArow (i : Fin (n + 1)) : Integrable
      (fun z =>
        ∑ k, A i k * z.1 k) ν := by
    have hcoord' (k : Fin (n + 1)) : Integrable
        (·.1 k) ν := by
      exact measurePreserving_fst.integrable_comp_of_integrable (hcoord k)
    exact integrable_finsetSum Finset.univ (fun k hk => (hcoord' k).const_mul _)
  have hBrow (i : Fin (n + 1)) : Integrable
      (fun z =>
        ∑ k, B i k * z.2 k) ν := by
    have hcoord' (k : Fin (n + 1)) : Integrable
        (·.2 k) ν := by
      exact measurePreserving_snd.integrable_comp_of_integrable (hcoord k)
    exact integrable_finsetSum Finset.univ (fun k hk => (hcoord' k).const_mul _)
  have hAScore (i : Fin (n + 1)) : Integrable
      (fun z => (∑ k, A i k * z.1 k) * S i z) ν := by
    apply (hArow i).norm.mono'
    · fun_prop
    · filter_upwards [] with z
      rw [norm_mul]
      bound
  have hBScore (i : Fin (n + 1)) : Integrable
      (fun z => (∑ k, B i k * z.2 k) * S i z) ν := by
    apply (hBrow i).norm.mono'
    · fun_prop
    · filter_upwards [] with z
      rw [norm_mul]
      bound
  let AX (i : Fin (n + 1)) := γ * ∫ z, (∑ k, A i k * z.1 k) * S i z ∂ν
  let BY (i : Fin (n + 1)) := γ * ∫ z, (∑ k, B i k * z.2 k) * S i z ∂ν
  let H (i j : Fin (n + 1)) := γ * ∫ z, G i j z ∂ν
  let Kbar (i j : Fin (n + 1)) := ∫ z, K i j z ∂ν
  let Dbar (i : Fin (n + 1)) := ∫ z, S i z ∂ν
  have hXibp : ∀ i, AX i = Real.sqrt t * ∑ j,
      finiteChaosMatrixRowCovariance A i j * H i j := by
    intro i
    simp [AX, H, hX i]
    trans (γ * Real.sqrt t) *
      ∑ j, finiteChaosMatrixRowCovariance A i j * ∫ z, G i j z ∂ν
    · ring
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    ring
  have hHessian : ∀ i j, H i j = γ ^ 2 * Kbar i j +
      if i = j then γ ^ 2 * Dbar i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      have hpoint (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
          γ * G i i z = γ ^ 2 * S i z + γ ^ 2 * K i i z := by
        simp [G, finiteChaosMatrixLaplaceScoreDerivative, K, S,
          finiteChaosMatrixLaplaceScore]
        ring
      dsimp [H, Kbar, Dbar]
      calc
        γ * ∫ z, G i i z ∂ν = ∫ z, γ * G i i z ∂ν := by
          rw [integral_const_mul]
        _ = ∫ z, (γ ^ 2 * S i z + γ ^ 2 * K i i z) ∂ν := by
          apply integral_congr_ae
          exact ae_of_all ν hpoint
        _ = γ ^ 2 * ∫ z, S i z ∂ν + γ ^ 2 * ∫ z, K i i z ∂ν := by
          rw [integral_add (hSInt i |>.const_mul _) (hKInt i i |>.const_mul _),
            integral_const_mul, integral_const_mul]
      simp
      ring_nf
    · have hpoint (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
          γ * G i j z = γ ^ 2 * K i j z := by
        simp [G, finiteChaosMatrixLaplaceScoreDerivative, K,
          finiteChaosMatrixLaplaceHessianFactor, finiteChaosMatrixLaplaceScore, hij]
        ring
      dsimp [H, Kbar]
      calc
        γ * ∫ z, G i j z ∂ν = ∫ z, γ * G i j z ∂ν := by
          rw [integral_const_mul]
        _ = ∫ z, γ ^ 2 * K i j z ∂ν := by
          apply integral_congr_ae
          exact ae_of_all ν hpoint
        _ = γ ^ 2 * ∫ z, K i j z ∂ν := integral_const_mul _ _
      simp [hij]
  have hKnonneg : ∀ i j, 0 ≤ Kbar i j := by
    intro i j
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (by
      unfold finiteChaosVectorWeight
      exact mul_nonneg (ha i) (Real.exp_nonneg _)) (by
      unfold finiteChaosVectorWeight
      exact mul_nonneg (ha j) (Real.exp_nonneg _)))
      (mul_nonneg (sq_nonneg s) (Real.exp_nonneg _))
  have hderivIntegral :
      ∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z ∂ν =
        (∑ i, AX i) / (2 * Real.sqrt t) -
          (∑ i, BY i) / (2 * Real.sqrt (1 - t)) -
          γ ^ 2 / 2 * ∑ i, (finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i) * Dbar i := by
    let T (i : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      γ / (2 * Real.sqrt t) * ((∑ k, A i k * z.1 k) * S i z) -
        γ / (2 * Real.sqrt (1 - t)) * ((∑ k, B i k * z.2 k) * S i z) -
        γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
          finiteChaosMatrixRowVariance B i) * S i z
    have hpoint (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z = ∑ i, T i z := by
      rw [kahaneInterpolatedLaplaceTestDerivative_eq_score_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [T, S, finiteChaosLinearImageVector]
      ring_nf
    calc
      _ = ∫ z, ∑ i, T i z ∂ν := by
        apply integral_congr_ae
        exact ae_of_all ν hpoint
      _ = ∑ i, ∫ z, T i z ∂ν := by
        simpa using
          (integral_finsetSum Finset.univ (fun i hi => (by
            exact (((hAScore i).const_mul _).sub ((hBScore i).const_mul _)).sub
              ((hSInt i).const_mul _))))
      _ = ∑ i, (AX i / (2 * Real.sqrt t) - BY i / (2 * Real.sqrt (1 - t)) -
          γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i) * Dbar i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h1 := (hAScore i).const_mul (γ / (2 * Real.sqrt t))
        have h2 := (hBScore i).const_mul (γ / (2 * Real.sqrt (1 - t)))
        dsimp [T, AX, BY, Dbar]
        calc
          ∫ z, ((γ / (2 * Real.sqrt t) *
              ((∑ k, A i k * z.1 k) * S i z)) -
            (γ / (2 * Real.sqrt (1 - t)) *
              ((∑ k, B i k * z.2 k) * S i z))) -
              (γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
                finiteChaosMatrixRowVariance B i) * S i z) ∂ν =
            (∫ z, γ / (2 * Real.sqrt t) *
                ((∑ k, A i k * z.1 k) * S i z) ∂ν) -
              (∫ z, γ / (2 * Real.sqrt (1 - t)) *
                ((∑ k, B i k * z.2 k) * S i z) ∂ν) -
              ∫ z, γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
                finiteChaosMatrixRowVariance B i) * S i z ∂ν := by
                  exact (integral_sub h1 h2).symm ▸ integral_sub (h1.sub h2) ((hSInt i).const_mul
                    _)
          _ = (γ * ∫ z, (∑ k, A i k * z.1 k) * S i z ∂ν) /
                (2 * Real.sqrt t) -
              (γ * ∫ z, (∑ k, B i k * z.2 k) * S i z ∂ν) /
                (2 * Real.sqrt (1 - t)) -
              γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
                finiteChaosMatrixRowVariance B i) * ∫ z, S i z ∂ν := by
                  rw [integral_const_mul, integral_const_mul, integral_const_mul]
                  ring
      _ = (∑ i, AX i) / (2 * Real.sqrt t) -
          (∑ i, BY i) / (2 * Real.sqrt (1 - t)) -
          γ ^ 2 / 2 * (∑ i, (finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i) * Dbar i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.sum_div]
        congr 1
        refine Eq.trans ?_ (Finset.mul_sum Finset.univ _ _).symm
        ring
  refine hderivIntegral ▸ kahaneInterpolation_derivative_nonpos_of_covariance_order
    γ t (finiteChaosMatrixRowCovariance A) (finiteChaosMatrixRowCovariance B)
    AX BY H Kbar Dbar ht ht1 hcov hKnonneg
    hXibp ?_ hHessian
  intro i
  simp [BY, H, hY i]
  trans (γ * Real.sqrt (1 - t)) *
    ∑ j, finiteChaosMatrixRowCovariance B i j * ∫ z, G i j z ∂ν
  · ring
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  ring

end DOZZ.Proofs
