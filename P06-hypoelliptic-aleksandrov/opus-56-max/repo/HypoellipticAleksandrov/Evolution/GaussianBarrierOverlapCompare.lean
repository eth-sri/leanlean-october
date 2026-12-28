module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Floor.Ring
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology MatrixOrder ENNReal ProbabilityTheory BigOperators

namespace KineticAleksandrovChallenge

open Matrix in
/-- Additivity of the classical gradient. -/
theorem classicalGradient_add {n : ℕ} {g h : Vec n → ℝ} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    classicalGradient (fun y => g y + h y) x =
      classicalGradient g x + classicalGradient h x := by
  ext i
  simp
  rw [fderiv_fun_add hg hh]
  rfl

open Matrix in
/-- Homogeneity of the classical gradient. -/
theorem classicalGradient_const_mul {n : ℕ} {g : Vec n → ℝ} {x : Vec n} (c : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    classicalGradient (fun y => c * g y) x = c • classicalGradient g x := by
  ext i
  simp
  rw [fderiv_const_mul hg]
  rfl

/-- Explicit classical gradient of a scalar Euclidean quadratic with a linear term. -/
theorem classicalGradient_velocity_quadratic {d : ℕ} (C b c : ℝ) (y W : Vec d) :
    classicalGradient (fun V => C + 2 * b * vecDot y V + c * vecDot V V) W =
      (2 * b) • y + (2 * c) • W := by
  have hp := ((hasFDerivAt_const C W).add ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i W).const_mul (y i))).const_mul (2 * b))).add ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasFDerivAt_apply i W).pow 2)).const_mul c)
  have heq : (fun V => C + 2 * b * vecDot y V + c * vecDot V V) =
      (fun V => C + 2 * b * (∑ i, y i * V i) + c * (∑ i, (V i) ^ 2)) := by
    funext V
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  ext i
  unfold classicalGradient
  change HasFDerivAt (fun V =>
    C + 2 * b * (∑ j, y j * V j) + c * (∑ j, (V j) ^ 2)) _ W at hp
  rw [hp.fderiv]
  simp
  ring

/-- The velocity gradient is twice the velocity component of inverse covariance. -/
theorem kineticVelocityGradient_qform {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (sigma : ℝ) (y V : Vec d) :
    kineticVelocityGradient
      (fun P => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
      2 • pform lam h sigma y V := by
  have heq : (fun W => qform lam h sigma y W) =
      (fun W => (gramian lam h sigma)⁻¹ 0 0 * vecDot y y +
        2 * (gramian lam h sigma)⁻¹ 0 1 * vecDot y W +
        (gramian lam h sigma)⁻¹ 1 1 * vecDot W W) := rfl
  change classicalGradient (fun W => qform lam h sigma y W) V = _
  rw [heq, classicalGradient_velocity_quadratic]
  unfold pform
  rw [gramian_inv_blocks lam hh]
  ext i
  simp
  ring

/-- Differentiating a negative exponential gives its native classical gradient. -/
theorem classicalGradient_exp_neg {d : ℕ} {g : Vec d → ℝ} {W : Vec d}
    (hg : DifferentiableAt ℝ g W) :
    classicalGradient (fun V => Real.exp (-g V)) W =
      (-Real.exp (-g W)) • classicalGradient g W := by
  aesop

/-- For fixed covariance time the native velocity quadratic is smooth everywhere. -/
theorem contDiff_qform_velocity {d : ℕ} (lam h sigma : ℝ) (y : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun V => qform lam h sigma y V) := by
  unfold qform vecDot
  fun_prop

/-- The profile velocity slice factors into an exponential quadratic and a constant. -/
theorem gaussianProfile_velocitySlice {d : ℕ} (lam Lam H L ell sblock : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s - sblock) (y : Vec d) :
    (fun V => gaussianProfile lam Lam H h L ell sblock (s, (y, V))) =
      (fun V => (ell * Real.exp (-Xi d lam Lam H h * (s - sblock))) *
        Real.exp (-qform lam h (s - sblock) y V) + (-ell * Real.exp (-L ^ 2))) := by
  funext V
  rw [gaussianProfile_of_pos lam Lam H L ell sblock hh hs]
  rw [sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), Real.exp_add]
  ring

open Matrix in
/-- Additivity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_add {n : ℕ} {g h : Vec n → ℝ} {x : Vec n}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    sliceHessian (fun y => g y + h y) x = sliceHessian g x + sliceHessian h x := by
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv (hg.add hh), Matrix.add_apply,
    sliceHessian_apply_eq_sndFDeriv hg, sliceHessian_apply_eq_sndFDeriv hh]
  have hev : fderiv ℝ (fun y => g y + h y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y + fderiv ℝ h y := by
    filter_upwards [hg.eventually (by norm_num), hh.eventually (by norm_num)] with y hgy hhy
    exact fderiv_add (hgy.differentiableAt (by norm_num)) (hhy.differentiableAt (by norm_num))
  rw [hev.fderiv_eq, fderiv_fun_add ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rfl

open Matrix in
/-- Homogeneity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_const_mul {n : ℕ} {g : Vec n → ℝ} {x : Vec n} (c : ℝ)
    (hg : ContDiffAt ℝ 2 g x) :
    sliceHessian (fun y => c * g y) x = c • sliceHessian g x := by
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv (contDiffAt_const.mul hg), Matrix.smul_apply,
    sliceHessian_apply_eq_sndFDeriv hg]
  have hev : fderiv ℝ (fun y => c * g y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by norm_num)] with y hgy
    exact fderiv_const_mul (hgy.differentiableAt (by norm_num)) c
  rw [hev.fderiv_eq, fderiv_fun_const_smul ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp

/-- The velocity Hessian is twice the velocity block of inverse covariance. -/
theorem kineticVelocityHessian_qform {d : ℕ} (lam : ℝ) {h : ℝ}
    (sigma : ℝ) (y V : Vec d) :
    kineticVelocityHessian
      (fun P => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
      (2 * (gramian lam h sigma)⁻¹ 1 1) • 1 := by
  have hg : (classicalGradient (qform lam h sigma y)) =
      (fun W => (2 * (gramian lam h sigma)⁻¹ 0 1) • y +
        (2 * (gramian lam h sigma)⁻¹ 1 1) • W) := by
    funext W
    exact classicalGradient_velocity_quadratic
      ((gramian lam h sigma)⁻¹ 0 0 * vecDot y y)
      ((gramian lam h sigma)⁻¹ 0 1) ((gramian lam h sigma)⁻¹ 1 1) y W
  change (fun i j => (fderiv ℝ
    (classicalGradient (qform lam h sigma y)) V)
    (basisVec i) j) = _
  rw [hg]
  have hder : fderiv ℝ (fun W => (2 * (gramian lam h sigma)⁻¹ 0 1) • y +
      (2 * (gramian lam h sigma)⁻¹ 1 1) • W) V =
      (2 * (gramian lam h sigma)⁻¹ 1 1) • ContinuousLinearMap.id ℝ (Vec d) := by
    simpa using (((hasFDerivAt_id V).const_smul
    (2 * (gramian lam h sigma)⁻¹ 1 1)).const_add ((2 * (gramian lam h sigma)⁻¹ 0 1) • y)).fderiv
  rw [hder]
  ext i j
  simp [Matrix.one_apply, Matrix.smul_apply, eq_comm]

/-- The exponential Hessian includes both the gradient square and the quadratic Hessian. -/
theorem sliceHessian_exp_neg {d : ℕ} {g : Vec d → ℝ}
    (hg : ContDiff ℝ 2 g) (W : Vec d) (i j : Fin d) :
    sliceHessian (fun V => Real.exp (-g V)) W i j = Real.exp (-g W) *
      (classicalGradient g W i * classicalGradient g W j - sliceHessian g W i j) := by
  have hgrad : (classicalGradient (fun U => Real.exp (-g U))) =
      (fun V => (-Real.exp (-g V)) • classicalGradient g V) := by
    funext V
    exact classicalGradient_exp_neg (hg.differentiable (by norm_num) V)
  have hd := hg.differentiable (by norm_num) W
  have hfd :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) W
  have hgj : HasFDerivAt (fun V => classicalGradient g V j)
      (fderiv ℝ (fun V => classicalGradient g V j) W) W :=
    (hfd.clm_apply (differentiableAt_const (basisVec j))).hasFDerivAt
  have hp := (hd.hasFDerivAt.neg.exp.neg).mul hgj
  have heq : (fun V => ((-Real.exp (-g V)) • classicalGradient g V) j) =
      (fun V => (-Real.exp (-g V)) * classicalGradient g V j) := by
    simp
  unfold sliceHessian
  rw [hgrad]
  have hgjval : fderiv ℝ (fun V => classicalGradient g V j) W (basisVec i) =
      (fderiv ℝ (classicalGradient g) W (basisVec i)) j := (congrArg (fun L => L (basisVec i))
      ((hasFDerivAt_apply j (classicalGradient g W)).comp W
        (show DifferentiableAt ℝ (classicalGradient g) W from differentiableAt_pi.mpr (fun k =>
            hfd.clm_apply (differentiableAt_const (basisVec k)))).hasFDerivAt).fderiv)
  have hG : DifferentiableAt ℝ (fun V => (-Real.exp (-g V)) • classicalGradient g V) W :=
    (hd.neg.exp.neg).smul (differentiableAt_pi.mpr (fun k =>
      hfd.clm_apply (differentiableAt_const (basisVec k))))
  have hcomp := (hasFDerivAt_apply j
    ((-Real.exp (-g W)) • classicalGradient g W)).comp W hG.hasFDerivAt
  have hproj : (fderiv ℝ (fun V => (-Real.exp (-g V)) • classicalGradient g V) W
      (basisVec i)) j =
      fderiv ℝ (fun V => ((-Real.exp (-g V)) • classicalGradient g V) j) W
        (basisVec i) := by
    have hder := hcomp.fderiv
    simp only [Function.comp_def] at hder
    rw [hder]
    rfl
  have hpder := hp.fderiv
  change fderiv ℝ (fun V => -Real.exp (-g V) * classicalGradient g V j) W = _
    at hpder
  simp only [Pi.neg_apply] at hpder
  rw [hproj, heq, hpder]
  simp only [add_apply, smul_apply,
    neg_apply]
  rw [hgjval]
  simp
  ring

open Matrix in
/-- Ellipticity and the covariance trace give the source Gaussian differential sign. -/
theorem gaussianBarrier_sign {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    ∀ᵐ P ∂(volume.restrict {P |
      0 < P.time - tminus - sblock ∧ P.time - tminus - sblock ≤ h}),
      backwardOperator A (gaussianBarrier lam Lam H h L ell tminus sblock x v) P ≤
        -(3 * lam / 2) * ell *
          Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
            qform lam h (P.time - tminus - sblock)
              (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
          vecNormSq (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ∧
        -(3 * lam / 2) * ell *
          Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
            qform lam h (P.time - tminus - sblock)
              (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
          vecNormSq (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ≤ 0 := by
  have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
    (continuous_time.sub continuous_const).sub continuous_const
  filter_upwards [(hA.2.2.1.filter_mono (ae_restrict_le )), (hA.2.2.2.filter_mono (ae_restrict_le )), ae_restrict_mem ((isOpen_lt continuous_const ht).measurableSet.inter
      (isClosed_le ht continuous_const).measurableSet)] with P hl hu hP
  let sigma := P.time - tminus - sblock
  let y := P.position - x (P.time - tminus)
  let V := P.velocity - v (P.time - tminus)
  let pvec := pform lam h sigma y V
  let R := (gramian lam h sigma)⁻¹ 1 1
  let B := fullKineticCoefficientAt A P
  let G := Real.exp (-Xi d lam Lam H h * sigma - qform lam h sigma y V)
  have hs := hP
  have hstrip : -(h / 128) ≤ sigma := by linarith
  have hR := gramian_inv_velocity_nonneg hlam hh hstrip
  have hquad := loewner_quadratic_lower hl pvec
  have htrR := gramian_velocity_trace_le d hlam hh hs.1.le hs.2
  rw [Matrix.trace_smul] at htrR
  simp at htrR
  have htrace : 2 * R * B.trace ≤ 2 * Lam * (128 * d / lam) / h := by
    calc
      _ ≤ 2 * R * (d * Lam) :=
        mul_le_mul_of_nonneg_left (loewner_trace_upper hu) (mul_nonneg (by norm_num) hR)
      _ = (2 * Lam) * (R * d) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left htrR (mul_nonneg (by norm_num) (hlam.trans_le hLam).le)
      _ = _ := by ring
  have hyoung := acceleration_young hlam (deriv v (P.time - tminus)) pvec
    (vecEuclideanNorm_deriv_le hH (hv.differentiable (by norm_num)) hLip _)
  have hfactor : -Xi d lam Lam H h + lam * vecNormSq pvec +
      2 * vecDot (deriv v (P.time - tminus)) pvec + 2 * R * B.trace -
      4 * vecDot pvec (B.mulVec pvec) ≤ -(3 * lam / 2) * vecNormSq pvec := by
    unfold Xi
    linarith
  have hG : 0 ≤ ell * G := mul_nonneg hell (Real.exp_pos _).le
  have hsign := mul_le_mul_of_nonneg_left hfactor hG
  -- The source Gaussian operator identity without division by the amplitude.
  have gaussianBarrier_backwardOperator : backwardOperator A (gaussianBarrier lam Lam H h L ell tminus sblock x v) P =
        ell * Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
          qform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
        (-Xi d lam Lam H h +
          lam * vecNormSq (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) +
          2 * vecDot (deriv v (P.time - tminus))
            (pform lam h (P.time - tminus - sblock)
              (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) +
          2 * (gramian lam h (P.time - tminus - sblock))⁻¹ 1 1 *
            (fullKineticCoefficientAt A P).trace -
          4 * vecDot (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)))
            ((fullKineticCoefficientAt A P).mulVec
              (pform lam h (P.time - tminus - sblock)
                (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))))) := by
    let s := P.time - tminus
    let sigma := s - sblock
    let y := P.position - x s
    let V := P.velocity - v s
    let pvec := pform lam h sigma y V
    let G := Real.exp (-Xi d lam Lam H h * sigma - qform lam h sigma y V)
    -- The profile velocity gradient is exactly minus twice amplitude times Gaussian times `p`.
    have gaussianProfile_velocityGradient : classicalGradient
          (fun W => gaussianProfile lam Lam H h L ell sblock ((P.time - tminus), (y, W))) V =
          (-2 * ell * Real.exp (-Xi d lam Lam H h * ((P.time - tminus) - sblock) -
            qform lam h ((P.time - tminus) - sblock) y V)) • pform lam h ((P.time - tminus) - sblock) y V := by
      have hq := (contDiff_qform_velocity lam h ((P.time - tminus) - sblock) y).differentiable (by norm_num) V
      have hExp : DifferentiableAt ℝ (fun W => Real.exp (-qform lam h ((P.time - tminus) - sblock) y W)) V :=
        hq.neg.exp
      have hMul : DifferentiableAt ℝ (fun W =>
          (ell * Real.exp (-Xi d lam Lam H h * ((P.time - tminus) - sblock))) *
            Real.exp (-qform lam h ((P.time - tminus) - sblock) y W)) V :=
        (differentiableAt_const _).mul hExp
      rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs.1,
        classicalGradient_add hMul (differentiableAt_const _),
        classicalGradient_const_mul _ hExp,
        classicalGradient_exp_neg hq]
      have hzero : classicalGradient (fun _ => -ell * Real.exp (-L ^ 2)) V = 0 := by
        ext i
        simp
      rw [hzero]
      have hgrad := kineticVelocityGradient_qform lam hh ((P.time - tminus) - sblock) y V
      change classicalGradient (qform lam h ((P.time - tminus) - sblock) y) V = _ at hgrad
      rw [hgrad, sub_eq_add_neg (-Xi d lam Lam H h * ((P.time - tminus) - sblock)), Real.exp_add]
      ext i
      simp
      ring
    have hg : kineticVelocityGradient (fun Q : KineticPoint d =>
        gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
        ⟨0, y, V⟩ = (-2 * ell * G) • pvec :=
      gaussianProfile_velocityGradient
    have hHess : kineticVelocityHessian (fun Q =>
        gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
        ⟨0, y, V⟩ =
        (fun i j => ell * G * (4 * pvec i * pvec j -
          2 * (gramian lam h sigma)⁻¹ 1 1 * (1 : Mat d) i j)) := by
      rw [kineticVelocityHessian_eq_sliceHessian]
      ext i j
      -- The profile velocity Hessian has the exact Gaussian rank-one minus covariance form.
      show sliceHessian (fun W => gaussianProfile lam Lam H h L ell sblock ((P.time - tminus), (y, W))) V i j =
          ell * Real.exp (-Xi d lam Lam H h * ((P.time - tminus) - sblock) -
            qform lam h ((P.time - tminus) - sblock) y V) *
          (4 * pform lam h ((P.time - tminus) - sblock) y V i * pform lam h ((P.time - tminus) - sblock) y V j -
            2 * (gramian lam h ((P.time - tminus) - sblock))⁻¹ 1 1 * (1 : Mat d) i j)
      have hq : ContDiff ℝ 2 (fun W => qform lam h ((P.time - tminus) - sblock) y W) :=
        (contDiff_qform_velocity lam h ((P.time - tminus) - sblock) y).of_le (by norm_cast)
      rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs.1,
        sliceHessian_add (contDiffAt_const.mul hq.contDiffAt.neg.exp) contDiffAt_const,
        sliceHessian_const_mul _ hq.contDiffAt.neg.exp]
      have hz : sliceHessian (fun _ => -ell * Real.exp (-L ^ 2)) V = 0 := by
        have hc : (classicalGradient (fun _ : Vec d => -ell * Real.exp (-L ^ 2))) =
            (fun _ => 0) := by
          aesop
        ext k l
        change (fderiv ℝ (classicalGradient (fun _ => -ell * Real.exp (-L ^ 2))) V)
            (basisVec k) l = 0
        simp_all
      rw [hz, add_zero, Matrix.smul_apply, sliceHessian_exp_neg hq]
      have hgrad := kineticVelocityGradient_qform lam hh ((P.time - tminus) - sblock) y V
      change classicalGradient (qform lam h ((P.time - tminus) - sblock) y) V = _ at hgrad
      have hhess := kineticVelocityHessian_qform lam (h := h) ((P.time - tminus) - sblock) y V
      rw [kineticVelocityHessian_eq_sliceHessian] at hhess
      rw [hgrad, hhess]
      simp only [Pi.smul_apply, Matrix.smul_apply]
      rw [sub_eq_add_neg (-Xi d lam Lam H h * ((P.time - tminus) - sblock)), Real.exp_add]
      ring
    -- Transport cancellation gives the exact scalar Gaussian contribution to the operator.
    have gaussianProfile_transport : deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) (P.time - tminus) +
          deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
            ((P.time - tminus), (y + r • V, V))) 0 =
          ell * Real.exp (-Xi d lam Lam H h * ((P.time - tminus) - sblock) -
            qform lam h ((P.time - tminus) - sblock) y V) *
            (-Xi d lam Lam H h + lam * vecNormSq (pform lam h ((P.time - tminus) - sblock) y V)) := by
      rw [gaussianProfile_time_deriv hlam hh Lam H L ell sblock hs.1,
        gaussianProfile_position_deriv lam Lam H L ell sblock hh hs.1]
      have hq := quadratic_transport_identity lam h ((P.time - tminus) - sblock) hlam hh (by linarith) y V
      grind
    rw [gaussianBarrier_eq_movingLift,
      movingLift_backwardOperator A (contDiff_gaussianProfile hlam hh Lam H L ell sblock) hx hv hkin tminus P,
      gaussianProfile_transport]
    rw [hg, hHess, matrixContraction_gaussian]
    rw [vecDot_comm (deriv v s), vecDot_smul_left, vecDot_comm pvec]
    ring
  rw [gaussianBarrier_backwardOperator]
  constructor
  · convert hsign using 1; ring
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hell)
        (Real.exp_pos _).le) (vecNormSq_nonneg pvec)

/-- Initial-strip comparison propagates throughout the source block in the halved tube. -/
theorem propagation_one_block {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus sblock TP : ℝ)
    (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsComparable A O u)
    (hinit : ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      P.time - tminus - sblock ≤ 0 →
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P) :
    ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P := by
  let R := barrierW d lam Lam H T1 * Real.sqrt h
  let P₀ : KineticPoint d :=
    ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
  have hR : 0 < R := mul_pos
    (lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)) (Real.sqrt_pos.mpr hh)
  have hQO := (propagation_block_containment hH hT1 hkx hkv hh hhstar
    tminus sblock TP hsblock hblock hv.continuous hkin hLip).trans htube
  refine hu.2 P₀ R hR hQO _
    (gaussianBarrier_isSmoothNear hlam hh Lam H (barrierL d lam Lam H T1)
      ell tminus sblock hx hv _) ?_ ?_
  · intro P hP
    exact (gaussianBarrier_nonpos_boundary hd hlam hLam hH hT0 hT1 hh hhstar
      hell tminus sblock hv.continuous hkin hLip P hP).trans
      (hnonneg P (hQO (mem_kineticBoundary_iff.mp hP).1))
  · -- Initial-strip comparison and the multiplied sign annihilate the localized source.
    let S := {P : KineticPoint d | 0 < P.time - tminus - sblock ∧
      P.time - tminus - sblock ≤ h}
    have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
      (continuous_time.sub continuous_const).sub continuous_const
    let Q := backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ R
    filter_upwards [((ae_restrict_iff' ((isOpen_lt continuous_const ht).measurableSet.inter
        (isClosed_le ht continuous_const).measurableSet)).mp
      (gaussianBarrier_sign hlam hh Lam H (barrierL d lam Lam H T1) ell tminus sblock hLam hH hell A hA
        hx hv hkin hLip)).filter_mono (ae_restrict_le ),
      ae_restrict_mem (isOpen_backwardCylinder _ R hR).measurableSet] with P hsign hP
    by_cases hp : u P < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1) ell tminus sblock x v P
    · have hc := subset_closure hP
      have hpositive : 0 < P.time - tminus - sblock := by
        by_contra hn
        exact (not_lt_of_ge (hinit P hc (le_of_not_gt hn))) hp
      have hupper := (closure_backwardCylinder_bounds
        ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
        hR hc).2.1
      have hmem : P ∈ S := ⟨hpositive, by linarith⟩
      rw [localizedSource, Set.indicator_of_mem (show P ∈ {Q | u Q <
        gaussianBarrier lam Lam H h (barrierL d lam Lam H T1) ell tminus sblock x v Q} from hp)]
      exact max_eq_right ((hsign hmem).1.trans (hsign hmem).2)
    · rw [localizedSource, Set.indicator_of_notMem (show P ∉ {Q | u Q <
        gaussianBarrier lam Lam H h (barrierL d lam Lam H T1) ell tminus sblock x v Q} from hp)]
      rfl

open Matrix in
/-- The next-block overlap factor is the source's exact dimensionless factor. -/
theorem ghat_overlap {lam theta : ℝ} (hlam : 0 < lam)
    (ht0 : -(1 / 128) ≤ theta) (ht1 : theta ≤ 0) :
    ghat lam theta ≤ (13 / 50 : ℝ) • ghat lam (theta + 1) := by
  have ghat_unit_next_lower : (125 / 2048 : ℝ) • 1 ≤ ghat 1 (theta + 1) := by
    let u := theta + 1 / 128
    have ha : 0 < (1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048 := by
      nlinarith
    have hd : 0 <
        ((1 + (theta + 1) ^ 2) / 64 + (theta + 1) ^ 3 / 3 - 125 / 2048) *
          (1 / 64 + (theta + 1) - 125 / 2048) -
        ((theta + 1) / 64 + (theta + 1) ^ 2 / 2) ^ 2 := by
      nlinarith
    apply Matrix.le_iff.mpr
    convert (posDef_two_of_det ha hd).posSemidef using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ghat]
    all_goals ring
  have hlower := covariance_smul_le (ghat_unit_next_lower)
    (by norm_num : (0 : ℝ) ≤ 13 / 50)
  have heq : (13 / 50 : ℝ) • ((125 / 2048 : ℝ) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (65 / 4096 : ℝ) • 1 := by
    rw [smul_smul]
    norm_num
  rw [heq] at hlower
  rw [ghat_smul lam theta, ghat_smul lam (theta + 1)]
  have ghat_unit_cutoff_upper : ghat 1 theta ≤ (65 / 4096 : ℝ) • 1 := by
    have hsq : theta ^ 2 ≤ (1 / 128) ^ 2 := by nlinarith
    have hcube : theta ^ 3 ≤ 0 := by nlinarith [sq_nonneg theta]
    have hc : |theta / 64 + theta ^ 2 / 2| ≤ (1 / 8192) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg theta]
    have ha : |-(theta / 64 + theta ^ 2 / 2)| ≤
        65 / 4096 - ((1 + theta ^ 2) / 64 + theta ^ 3 / 3) := by
      rw [abs_neg]
      linarith
    have hb : |-(theta / 64 + theta ^ 2 / 2)| ≤ 65 / 4096 - (1 / 64 + theta) := by
      rw [abs_neg]
      linarith
    apply Matrix.le_iff.mpr
    convert posSemidef_two_of_diagonal ha hb using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.sub_apply, Matrix.smul_apply]
    all_goals ring
  simpa [smul_smul, mul_comm] using covariance_smul_le ((ghat_unit_cutoff_upper).trans hlower) hlam.le

/-- The source overlap contraction gives both preceding-block membership and height control. -/
theorem gaussianBarrier_overlap_compare {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (tminus sblock : ℝ) {x v : ℝ → Vec d} (hv : Continuous v)
    (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (P : KineticPoint d) (ht : P.time - tminus - sblock ≤ 0)
    (hp : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P) :
    P ∈ closure (backwardCylinder ⟨tminus + sblock, x sblock, v sblock⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)) ∧
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P ≤
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus (sblock - h) x v P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let sigma := P.time - tminus - sblock
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hgamma := (barrierGamma_bounds hL).1
  have hell' := mul_nonneg hgamma.le hell
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  obtain ⟨hs, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L
    (barrierGamma L * ell) tminus sblock hLam hell' hbudget x v P hp
  -- An initial-strip positive point lies strictly inside the preceding block spatial faces.
  obtain ⟨hvball, hxball⟩ := gaussianBarrier_pos_mem_ball hd hlam hLam hH hT0 hT1 hh hhstar hell'
    (b := sblock) hv hkin hLip (ht.trans hh.le) (by constructor <;> linarith only [ht, hs, hh]) rfl hp
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have hR := mul_pos (by linarith only [hW])
    (Real.sqrt_pos.mpr hh)
  constructor
  · apply mem_closure_backwardCylinder_of_strict_spatial _ P _ _ hvball hxball
    · rw [propagation_block_radius_sq hh.le]
      have he : 4 * h ≤ W ^ 2 * h :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hW]) hh.le
      linarith
    linarith
  · have qform_overlap : qform lam h ((P.time - tminus - sblock) + h) (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ (13 / 50) * qform lam h (P.time - tminus - sblock) (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) := by
      have ht0 : -(1 / 128) ≤ (P.time - tminus - sblock) / h := by
        apply (le_div_iff₀ hh).mpr
        linarith
      have hn : -(1 / 128) ≤ (P.time - tminus - sblock) / h + 1 := by linarith
      have hM := posDef_ghat hlam ht0
      have hN := posDef_ghat hlam hn
      have hc : (0 : ℝ) < 13 / 50 := by norm_num
      have hscaled := hN.smul hc
      have he := blockQuadratic_mono hscaled.inv.isHermitian.isSymm hM.inv.isHermitian.isSymm (covariance_inv_antitone hM hscaled (ghat_overlap hlam ht0 (div_nonpos_of_nonpos_of_nonneg ht hh.le)))
        ((h ^ (3 / 2 : ℝ))⁻¹ • (P.position - x (P.time - tminus))) ((h ^ (1 / 2 : ℝ))⁻¹ • (P.velocity - v (P.time - tminus)))
      rw [covariance_inv_smul hN hc, blockQuadratic_smul] at he
      have hm := mul_le_mul_of_nonneg_left he hc.le
      simp at hm
      rw [qform_eq_dimensionless lam hh, qform_eq_dimensionless lam hh]
      grind
    have hqover := qform_overlap
    have hqhalf : qform lam h (sigma + h)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2 := by
      nlinarith
    have hq' : qform lam h (P.time - tminus - (sblock - h))
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2 := by
      grind
    have hlower := gaussianBarrier_terminal_lower hh Lam H L ell tminus (sblock - h)
      hell (Xi_nonneg d hlam hLam hh) hbudget x v P (by linarith) (by linarith) hq'
    have hupper := gaussianBarrier_initial_upper hlam hh Lam H L (barrierGamma L * ell)
      tminus sblock hLam hell' hbudget x v P
    have heq : barrierGamma L * ell * Real.exp (L ^ 2 / 512) = ell * barrierCb L := by
      unfold barrierGamma
      have hexp : Real.exp (-L ^ 2 / 512) * Real.exp (L ^ 2 / 512) = 1 := by
        rw [← Real.exp_add]
        have he : -L ^ 2 / 512 + L ^ 2 / 512 = 0 := by ring
        rw [he, Real.exp_zero]
      grind
    linarith

end KineticAleksandrovChallenge
