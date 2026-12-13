module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.GaussianBarrierVelocity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.ProjIcc

/-! # The fixed smooth cutoff for kinetic Gaussian barriers -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

/-- A source-compatible cutoff, zero through `-1/128` and one from zero onward. -/
def barrierCutoff (theta : ℝ) : ℝ := Real.smoothTransition (128 * theta + 1)

/-- The internally chosen barrier cutoff is infinitely differentiable. -/
theorem contDiff_barrierCutoff : ContDiff ℝ (⊤ : ℕ∞) barrierCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)

/-- The barrier cutoff has values in the closed unit interval. -/
theorem barrierCutoff_bounds theta : 0 ≤ barrierCutoff theta ∧ barrierCutoff theta ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The barrier cutoff vanishes throughout the left cutoff region. -/
theorem barrierCutoff_zero {theta} (htheta : theta ≤ -(1 / 128)) :
    barrierCutoff theta = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [htheta])

/-- The barrier cutoff is exactly one on all nonnegative times. -/
theorem barrierCutoff_one {theta} (htheta : 0 ≤ theta) : barrierCutoff theta = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [htheta])

/-- The source damping coefficient, fixed before the block and amplitude. -/
def Xi (d : ℕ) (lam Lam H h : ℝ) : ℝ :=
  2 * Lam * (128 * (d : ℝ) / lam) / h + 2 * H ^ 2 / (3 * lam)

open Filter Set Parabolic Scaling
open scoped Topology

/-! # The source Gaussian barrier with its explicit smooth zero extension -/

section
variable {d : ℕ}

/-- The literal Gaussian formula, used analytically only on the definite covariance strip. -/
def gaussianFormula (chi : ℝ → ℝ)
    (lam Lam H h L ell tminus sblock : ℝ) (x v : ℝ → PDE.Vec d)
    (P : KineticPoint d) : ℝ :=
  let s := P.time - tminus
  let sigma := s - sblock
  ell * chi (sigma / h) *
    (Real.exp (-Xi d lam Lam H h * sigma -
      qform lam h sigma (P.position - x s) (P.velocity - v s)) - Real.exp (-L ^ 2))

/-- The source barrier, extended by zero from the positive-definite cutoff strip. -/
def gaussianBarrier (lam Lam H h L ell tminus sblock : ℝ)
    (x v : ℝ → PDE.Vec d) (P : KineticPoint d) : ℝ :=
  if -(1 / 128 : ℝ) < (P.time - tminus - sblock) / h then
    gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v P
  else 0

/-- Outside the covariance strip the source cutoff kills the entire formula. -/
theorem gaussianBarrier_eq_formula lam Lam H h L ell tminus sblock
    x v (P : KineticPoint d) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v P =
      gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v P := by
  unfold gaussianBarrier
  split_ifs with hs
  · rfl
  · unfold gaussianFormula
    dsimp only
    rw [barrierCutoff_zero (le_of_not_gt hs), mul_zero, zero_mul]

section
variable {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
  {x v : ℝ → PDE.Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
include hlam hh hx hv

/-- Global smoothness follows by gluing to zero, without a global inverse smoothness claim. -/
theorem contDiff_raw_gaussianBarrier :
    ContDiff ℝ (⊤ : ℕ∞)
      (rawLift (gaussianBarrier lam Lam H h L ell tminus sblock x v)) := by
  rw [contDiff_iff_contDiffAt]
  intro Q
  by_cases hs : -(1 / 128 : ℝ) ≤ (Q.1 - tminus - sblock) / h
  · have contDiffAt_raw_gaussianFormula :
      ContDiffAt ℝ (⊤ : ℕ∞)
      (rawLift (gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v)) Q := by
      have hmap : ContDiff ℝ (⊤ : ℕ∞)
          (fun T : ℝ × (PDE.Vec d × PDE.Vec d) =>
            (T.1 - tminus - sblock, (T.2.1 - x (T.1 - tminus),
              T.2.2 - v (T.1 - tminus)))) := by fun_prop
      have hq := (show ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : ℝ × (PDE.Vec d × PDE.Vec d) => qform lam h Q.1 Q.2.1 Q.2.2) (Q.1 - tminus - sblock, (Q.2.1 - x (Q.1 - tminus), Q.2.2 - v (Q.1 - tminus))) from by
          have heq : (fun Q : ℝ × (PDE.Vec d × PDE.Vec d) =>
              qform lam h Q.1 Q.2.1 Q.2.2) =
              (fun Q => (covarianceVV lam h Q.1 * PDE.vecDot Q.2.1 Q.2.1 -
                2 * covarianceXV lam h Q.1 * PDE.vecDot Q.2.1 Q.2.2 +
                covarianceXX lam h Q.1 * PDE.vecDot Q.2.2 Q.2.2) / covarianceDet lam h Q.1) := by
            funext Q
            exact qform_eq_scalar lam hh _ _ _
          rw [heq]
          apply ContDiffAt.div
          · unfold covarianceVV covarianceXV covarianceXX PDE.vecDot
            fun_prop
          · unfold covarianceDet covarianceVV covarianceXV covarianceXX
            fun_prop
          · refine (covarianceDet_pos hlam hh ?_).ne'
            linarith only [(le_div_iff₀ hh).mp hs]).comp Q hmap.contDiffAt
      have htime : ContDiff ℝ (⊤ : ℕ∞)
          (fun T : ℝ × (PDE.Vec d × PDE.Vec d) => T.1 - tminus - sblock) := by fun_prop
      exact (contDiffAt_const.mul (contDiff_barrierCutoff.comp (htime.div_const h)).contDiffAt).mul
        (((contDiffAt_const.mul htime.contDiffAt).sub hq).exp.sub contDiffAt_const)
    apply (contDiffAt_raw_gaussianFormula).congr_of_eventuallyEq
    exact Eventually.of_forall (fun T => gaussianBarrier_eq_formula _ _ _ _ _ _ _ _ _ _ _)
  · have ht : Continuous (fun T : ℝ × (PDE.Vec d × PDE.Vec d) =>
        (T.1 - tminus - sblock) / h) := by fun_prop
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hs))] with T hT
    exact ite_eq_right (not_lt.mpr hT.le)

end

end

/-! # The complete source operator in moving skeleton coordinates -/

section
variable {d : ℕ} {f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- Velocity translation leaves the velocity Hessian unchanged in moving coordinates. -/
theorem movingLift_velocityHessian tminus x v
    P :
    kineticVelocityHessian (movingLift f tminus x v) P =
      kineticVelocityHessian
        (fun Q : KineticPoint d => f (P.time - tminus, (Q.position, Q.velocity)))
        ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩ := by
  let s := P.time - tminus
  let y := P.position - x s
  let g := fun V => f (s, (y, V))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hslice : (movingLift f tminus x v ⟨P.time, P.position, ·⟩) =
      (fun V => g (-v s + (1 : ℝ) • V)) := by
    funext V
    simp only [movingLift, movingCoordinates, s, y, g, one_smul]
    congr 2
    abel_nf
  rw [kineticVelocityHessian_eq_sliceHessian, hslice,
    kineticVelocityHessian_eq_sliceHessian]
  simpa [one_smul, one_pow, neg_add_eq_sub] using
    sliceHessian_affine (y₀ := -v s) (c := 1) (Y := P.velocity)
      (hg.contDiffAt.of_le (by norm_cast))

/-- The source time slice is the raw time-direction derivative. -/
theorem deriv_raw_time_slice s y V :
    deriv (fun r => f (r, (y, V))) s = fderiv ℝ f (s, (y, V)) (1, (0, 0)) :=
      ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (y, V)))).deriv

/-- The source position-line derivative is the raw transport-direction derivative. -/
theorem deriv_raw_position_line s y V :
    deriv (fun r : ℝ => f (s, (y + r • V, V))) 0 =
      fderiv ℝ f (s, (y, V)) (0, (V, 0)) := by
  have hx : HasDerivAt (fun r : ℝ => y + r • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add y
  simpa [Function.comp_def, zero_smul, add_zero] using
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 s).prodMk (hx.prodMk (hasDerivAt_const 0 V)))).deriv

end

/-- The complete source chain rule, with precisely the acceleration correction. -/
theorem movingLift_backwardOperator {d} A
    {f} {x v}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    tminus P :
    backwardOperator A (movingLift f tminus x v) P =
      deriv (fun s => f (s, (P.position - x (P.time - tminus),
        P.velocity - v (P.time - tminus)))) (P.time - tminus) +
      deriv (fun r : ℝ => f (P.time - tminus,
        (P.position - x (P.time - tminus) + r • (P.velocity - v (P.time - tminus)),
          P.velocity - v (P.time - tminus)))) 0 -
      PDE.vecDot (deriv v (P.time - tminus))
        (kineticVelocityGradient (fun Q =>
          f (P.time - tminus, (Q.position, Q.velocity)))
          ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩) -
      matrixContraction (fullKineticCoefficientAt A P)
        (kineticVelocityHessian (fun Q : KineticPoint d =>
          f (P.time - tminus, (Q.position, Q.velocity)))
          ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩) := by
  let s := P.time - tminus
  let y := P.position - x s
  let V := P.velocity - v s
  have hslice : DifferentiableAt ℝ (rawLift (fun Q : KineticPoint d =>
      f (s, (Q.position, Q.velocity)))) (rawPoint (⟨0, y, V⟩ : KineticPoint d)) := (hf.comp (contDiff_const.prodMk contDiff_snd)).differentiable (by norm_num) _
  have movingLift_transport :
    kineticTimeDerivative (movingLift f tminus x v) P +
      PDE.vecDot P.velocity (kineticPositionGradient (movingLift f tminus x v) P) =
    fderiv ℝ f (movingCoordinates tminus x v P)
      (1, (P.velocity - v (P.time - tminus), 0)) -
    fderiv ℝ f (movingCoordinates tminus x v P)
      (0, (0, deriv v (P.time - tminus))) := by
    have hd : DifferentiableAt ℝ (rawLift (movingLift f tminus x v)) (rawPoint P) :=
      (hf.comp ((contDiff_fst.sub contDiff_const).prodMk
          ((contDiff_fst.comp contDiff_snd).sub
            (hx.comp (contDiff_fst.sub contDiff_const)) |>.prodMk
            ((contDiff_snd.comp contDiff_snd).sub
              (hv.comp (contDiff_fst.sub contDiff_const)))))).differentiable (by norm_num) _
    have hder := (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
      (by
        have ht : HasDerivAt (fun r : ℝ => P.time + r - tminus) 1 0 := ((hasDerivAt_id (0 : ℝ)).const_add P.time).sub_const tminus
        have hx' : HasDerivAt x (v (P.time - tminus)) (P.time + 0 - tminus) := by
          simpa using (hkin _)
        have hxc := hx'.scomp 0 ht
        have hv' : HasDerivAt v (deriv v (P.time - tminus)) (P.time + 0 - tminus) := by
          simpa using (hv.differentiable (by norm_num) _).hasDerivAt
        have hvc := hv'.scomp 0 ht
        have hpos : HasDerivAt (fun r : ℝ => P.position + r • P.velocity) P.velocity 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
        simpa only [movingCoordinates, Pi.sub_apply, Function.comp_def, mul_one, one_smul,
          zero_add, add_zero, zero_sub] using
          ht.prodMk ((hpos.sub hxc).prodMk ((hasDerivAt_const 0 P.velocity).sub hvc)))
    have heq := (hasDerivAt_kinetic_transport hd).unique hder
    simp only [add_zero, zero_smul] at heq
    rw [heq]
    rw [← map_sub]
    congr 1
    simp
  rw [backwardOperator, movingLift_transport,
    movingLift_velocityHessian hf, deriv_raw_time_slice hf, deriv_raw_position_line hf]
  rw [vecDot_kineticVelocityGradient hslice]
  have hvel : fderiv ℝ (rawLift (fun Q : KineticPoint d => f (s, (Q.position, Q.velocity))))
      (rawPoint (⟨0, y, V⟩ : KineticPoint d)) (0, (0, deriv v s)) =
      fderiv ℝ f (s, (y, V)) (0, (0, deriv v s)) := by
    have hc := (hasFDerivAt_const s (rawPoint (⟨0, y, V⟩ : KineticPoint d))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ))
    change fderiv ℝ (f ∘ fun Q : ℝ × (PDE.Vec d × PDE.Vec d) => (s, Q.2))
      (rawPoint (⟨0, y, V⟩ : KineticPoint d)) (0, (0, deriv v s)) = _
    rw [((hf.differentiable (by norm_num) _).hasFDerivAt.comp _ hc).fderiv]
    rfl
  rw [hvel]
  rw [← map_add]
  simp [movingCoordinates, s, y, V]

/-! # The smooth Gaussian profile and its literal moving-frame representation -/

section
variable {d : ℕ}

/-- The same source zero extension in stationary raw coordinates. -/
def gaussianProfile (lam Lam H h L ell sblock : ℝ)
    (Q : ℝ × (PDE.Vec d × PDE.Vec d)) : ℝ :=
  gaussianBarrier lam Lam H h L ell 0 sblock (fun _ => 0) (fun _ => 0)
    ⟨Q.1, Q.2.1, Q.2.2⟩

/-- Moving the stationary profile produces exactly the whole-carrier source barrier. -/
theorem gaussianBarrier_eq_movingLift lam Lam H h L ell tminus sblock
    (x v : ℝ → PDE.Vec d) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v =
      movingLift (gaussianProfile lam Lam H h L ell sblock) tminus x v := by
  funext P
  simp [gaussianBarrier, movingLift, movingCoordinates, gaussianProfile, gaussianFormula]

section
variable (lam Lam H L ell sblock : ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s - sblock)
  (y V : PDE.Vec d)
include hh hs

/-- On positive block times the stationary profile is the uncut Gaussian formula. -/
theorem gaussianProfile_of_pos :
    gaussianProfile lam Lam H h L ell sblock (s, (y, V)) =
      ell * (Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) - Real.exp (-L ^ 2)) := by
  unfold gaussianProfile
  rw [gaussianBarrier_eq_formula]
  dsimp [gaussianFormula]
  simp only [sub_zero]
  rw [barrierCutoff_one (div_nonneg hs.le hh.le), mul_one]

end

end

/-! # Velocity jets of the constructed Gaussian profile at positive block times -/

/-- For fixed covariance time the native velocity quadratic is smooth everywhere. -/
theorem contDiff_qform_velocity {d} lam h sigma (y : PDE.Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun V => qform lam h sigma y V) := by
  unfold qform PDE.vecDot
  fun_prop

section
variable {d : ℕ} (lam Lam H L ell sblock : ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s - sblock)
include hh hs

/-- The profile velocity slice factors into an exponential quadratic and a constant. -/
theorem gaussianProfile_velocitySlice (y : PDE.Vec d) :
    (fun V => gaussianProfile lam Lam H h L ell sblock (s, (y, V))) =
      (fun V => (ell * Real.exp (-Xi d lam Lam H h * (s - sblock))) *
        Real.exp (-qform lam h (s - sblock) y V) + (-ell * Real.exp (-L ^ 2))) := by
  funext V
  rw [gaussianProfile_of_pos lam Lam H L ell sblock hh hs]
  rw [sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), Real.exp_add]
  ring

/-- The profile velocity gradient is exactly minus twice amplitude times Gaussian times `p`. -/
theorem gaussianProfile_velocityGradient (y V : PDE.Vec d) :
    PDE.classicalGradient
      (fun W => gaussianProfile lam Lam H h L ell sblock (s, (y, W))) V =
      (-2 * ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V)) • pform lam h (s - sblock) y V := by
  have hq := (contDiff_qform_velocity lam h (s - sblock) y).differentiable (by norm_num) V
  have hExp : DifferentiableAt ℝ (fun W => Real.exp (-qform lam h (s - sblock) y W)) V :=
    hq.neg.exp
  have hMul : DifferentiableAt ℝ (fun W =>
      ell * Real.exp (-Xi d lam Lam H h * (s - sblock)) *
        Real.exp (-qform lam h (s - sblock) y W)) V :=
    (differentiableAt_const _).mul hExp
  rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs,
    classicalGradient_add hMul (differentiableAt_const _),
    classicalGradient_const_mul _ hExp,
    classicalGradient_exp_neg hq]
  have hzero : PDE.classicalGradient (fun _ => -ell * Real.exp (-L ^ 2)) V = 0 := by
    ext i
    simp
  rw [hzero, add_zero]
  have hgrad := kineticVelocityGradient_qform lam hh (s - sblock) y V
  change PDE.classicalGradient (qform lam h (s - sblock) y) V = _ at hgrad
  rw [hgrad, sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), Real.exp_add]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The profile velocity Hessian has the exact Gaussian rank-one minus covariance form. -/
theorem gaussianProfile_velocityHessian y V i j :
    sliceHessian (fun W => gaussianProfile lam Lam H h L ell sblock (s, (y, W))) V i j =
      ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
      (4 * pform lam h (s - sblock) y V i * pform lam h (s - sblock) y V j -
        2 * (gramian lam h (s - sblock))⁻¹ 1 1 * (1 : PDE.Mat d) i j) := by
  have hq : ContDiff ℝ 2 (fun W => qform lam h (s - sblock) y W) :=
    (contDiff_qform_velocity lam h (s - sblock) y).of_le (by norm_cast)
  rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs,
    sliceHessian_add (contDiffAt_const.mul hq.contDiffAt.neg.exp) contDiffAt_const,
    sliceHessian_const_mul _ hq.contDiffAt.neg.exp]
  have hz : sliceHessian (fun _ => -ell * Real.exp (-L ^ 2)) V = 0 := by
    have hc : (PDE.classicalGradient (fun _ => -ell * Real.exp (-L ^ 2))) =
        (fun _ => (0 : PDE.Vec d)) := by
      funext W
      ext k
      change (fderiv ℝ (fun _ => -ell * Real.exp (-L ^ 2)) W)
        (PDE.basisVec k) = 0
      simp
    ext k l
    change (fderiv ℝ (PDE.classicalGradient (fun _ => -ell * Real.exp (-L ^ 2))) V)
        (PDE.basisVec k) l = 0
    rw [hc, fderiv_const_apply]
    rfl
  rw [hz, add_zero, Matrix.smul_apply, sliceHessian_exp_neg hq]
  have hgrad := kineticVelocityGradient_qform lam hh (s - sblock) y V
  change PDE.classicalGradient (fun W => qform lam h (s - sblock) y W) V = _ at hgrad
  have hhess := kineticVelocityHessian_qform lam (h := h) (s - sblock) y V
  rw [kineticVelocityHessian_eq_sliceHessian] at hhess
  rw [hgrad, hhess]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), Real.exp_add]
  ring

end

/-! # Time and position transport derivatives of the smooth Gaussian profile -/

section
variable {d : ℕ}

/-- The profile position-line derivative at a positive block time. -/
theorem gaussianProfile_position_deriv lam Lam H L ell sblock {h s}
    (hh : 0 < h) (hs : 0 < s - sblock) (y V : PDE.Vec d) :
    deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) 0 =
      -ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        deriv (fun r : ℝ => qform lam h (s - sblock) (y + r • V) V) 0 := by
  have heq : (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) =
      (fun r : ℝ => ell * (Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) (y + r • V) V) - Real.exp (-L ^ 2))) := by
    funext r
    exact gaussianProfile_of_pos lam Lam H L ell sblock hh hs _ _
  rw [heq]
  have hq := hasDerivAt_qform_transport lam hh (s - sblock) y V
  have he := (((hasDerivAt_const 0 (-Xi d lam Lam H h * (s - sblock))).sub hq).exp.sub_const
    (Real.exp (-L ^ 2))).const_mul ell
  simp only [Pi.sub_apply] at he
  rw [he.deriv, hq.deriv]
  simp only [zero_smul, add_zero, zero_sub]
  ring

/-- Transport cancellation gives the exact scalar Gaussian contribution to the operator. -/
theorem gaussianProfile_transport {lam h s}
    (hlam : 0 < lam) (hh : 0 < h) Lam H L ell sblock
    (hs : 0 < s - sblock) (y V : PDE.Vec d) :
    deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) s +
      deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
        (s, (y + r • V, V))) 0 =
      ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h + lam * PDE.vecNormSq (pform lam h (s - sblock) y V)) := by
  have gaussianProfile_time_deriv :
    deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) s =
    ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
      qform lam h (s - sblock) y V) *
      (-Xi d lam Lam H h - deriv (qform lam h · y V) (s - sblock)) := by
    have hstrip : -(h / 128) ≤ s - sblock := by linarith
    have hqt := hasDerivAt_qform_time hlam hh hstrip y V
    have ht := (hasDerivAt_id s).sub_const sblock
    rw [(((((ht.const_mul (-Xi d lam Lam H h)).sub (hqt.comp s ht)).exp.sub_const
      (Real.exp (-L ^ 2))).const_mul ell).congr_of_eventuallyEq
      (show (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) =ᶠ[𝓝 s] (fun t => ell * (Real.exp (-Xi d lam Lam H h * (t - sblock) - qform lam h (t - sblock) y V) - Real.exp (-L ^ 2))) from by
          filter_upwards [(continuousAt_id.sub continuousAt_const).eventually (lt_mem_nhds hs)] with t ht
          exact gaussianProfile_of_pos lam Lam H L ell sblock hh ht y V)).deriv, hqt.deriv]
    simp only [Pi.sub_apply, Function.comp_def, id_eq, mul_one]
    ring
  rw [gaussianProfile_time_deriv,
    gaussianProfile_position_deriv lam Lam H L ell sblock hh hs]
  calc
    _ = ell * Real.exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h - (deriv (qform lam h · y V) (s - sblock) +
          deriv (fun r : ℝ => qform lam h (s - sblock) (y + r • V) V) 0)) := by ring
    _ = _ := by rw [(show deriv (fun s => qform lam h s y V) (s - sblock) + deriv (fun (r : ℝ) => qform lam h (s - sblock) (y + r • V) V) 0 = -lam * PDE.vecNormSq (pform lam h (s - sblock) y V) from by
        have hsigma : -(h / 128) < s - sblock := (by linarith)
        rw [(hasDerivAt_qform_time hlam hh hsigma.le y V).deriv,
          (hasDerivAt_qform_transport lam hh (s - sblock) y V).deriv, vecNormSq_pform lam hh]
        rw [PDE.vecDot_comm V y]
        field_simp
        unfold covarianceDet
        ring)]; ring

end

/-! # Exact multiplied operator formula for the constructed source barrier -/

/-!
# Compatible kinetic skeletons

A skeleton has position derivative equal to velocity and an acceleration bound expressed
as a Euclidean Lipschitz bound. Endpoint-constant extension of velocity preserves that bound.
-/

section
variable {d : ℕ}

/-- Position and velocity compatibility with Euclidean acceleration bound on a closed interval. -/
def IsSkeleton (x v : ℝ → PDE.Vec d) (H a b : ℝ) : Prop :=
  ContinuousOn v (Icc a b) ∧
  (∀ s ∈ Icc a b, HasDerivWithinAt x (v s) (Icc a b) s) ∧
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)

/-- A closed position–velocity corridor around a compatible path. -/
def corridor (tminus a b kx kv : ℝ) (x v : ℝ → PDE.Vec d) :
    Set (KineticPoint d) :=
  {P | P.time - tminus ∈ Icc a b ∧
    PDE.vecEuclideanNorm (P.position - x (P.time - tminus)) ≤ kx ∧
    PDE.vecEuclideanNorm (P.velocity - v (P.time - tminus)) ≤ kv}

/-- A skeleton's position is continuous on its defining interval. -/
theorem IsSkeleton.continuousOn_position {x v : ℝ → PDE.Vec d}
    {H a b} (hx : IsSkeleton x v H a b) : ContinuousOn x (Icc a b) :=
  fun s hs => (hx.2.1 s hs).continuousWithinAt

/-- Endpoint-constant extension of the velocity of a skeleton. -/
def extendVelocity (v : ℝ → PDE.Vec d) (a b : ℝ) (hab : a ≤ b) :
    ℝ → PDE.Vec d := fun s => v (projIcc a b hab s)

/-- The extension agrees with the original velocity on the closed interval. -/
theorem extendVelocity_eq (v : ℝ → PDE.Vec d) {a b}
    hab {s} (hs : s ∈ Icc a b) :
    extendVelocity v a b hab s = v s := by
  simp [extendVelocity, projIcc_of_mem hab hs]

/-- Extending velocity by endpoint constants preserves continuity. -/
theorem continuous_extendVelocity {v : ℝ → PDE.Vec d} {a b}
    hab (hv : ContinuousOn v (Icc a b)) :
    Continuous (extendVelocity v a b hab) :=
  hv.domRestrict.comp continuous_projIcc

/-- Extending velocity by endpoint constants preserves the Euclidean Lipschitz constant. -/
theorem extendVelocity_lipschitz {x v : ℝ → PDE.Vec d} {H a b}
    hab (hH : 0 ≤ H) (hx : IsSkeleton x v H a b) s t :
    PDE.vecEuclideanNorm
      (extendVelocity v a b hab s - extendVelocity v a b hab t) ≤ H * |s - t| := by
  refine (hx.2.2 _ (projIcc a b hab s).property _ (projIcc a b hab t).property).trans
    (mul_le_mul_of_nonneg_left ?_ hH)
  simpa [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc hab).dist_le_mul s t

end

open MeasureTheory

/-! # Compatible smooth approximation of Euclidean kinetic skeletons -/

section
variable {d : ℕ}

/-- Euclidean interval integral estimate, transported through the existing Hilbert carrier. -/
theorem vecEuclideanNorm_intervalIntegral_le {f : ℝ → PDE.Vec d}
    {a b C} (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ t ∈ uIoc a b, PDE.vecEuclideanNorm (f t) ≤ C) :
    PDE.vecEuclideanNorm (∫ t in a..b, f t) ≤ C * |b - a| := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he := e.toContinuousLinearMap.intervalIntegral_comp_comm hf
  rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  change ‖e (∫ t in a..b, f t)‖ ≤ C * |b - a|
  change _ = e (∫ t in a..b, f t) at he
  rw [← he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
    change ‖(f t).toHilbertVec‖ ≤ C
    rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact hbound t ht

/-- The position of a skeleton is the integral of its compatible velocity. -/
theorem IsSkeleton.position_eq_integral {x v : ℝ → PDE.Vec d}
    {H a b} (hx : IsSkeleton x v H a b) {s} (hs : s ∈ Icc a b) :
    x s = x a + ∫ t in a..s, v t := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hx.continuousOn_position.mono hsub) (fun t ht =>
      (hx.2.1 t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))) ((hx.1.mono hsub).intervalIntegrable_of_Icc hs.1)
  rw [hftc]
  abel

/-- Integrating the endpoint-constant velocity gives the tangent extension of position. -/
def extendPosition (x v : ℝ → PDE.Vec d) (a b : ℝ) (hab : a ≤ b) :
    ℝ → PDE.Vec d := fun s => x a + ∫ t in a..s, extendVelocity v a b hab t

section
variable {x v : ℝ → PDE.Vec d} {H a b : ℝ} (hab : a ≤ b) (hx : IsSkeleton x v H a b)
include hx

/-- The tangent extension agrees with the original position throughout its interval. -/
theorem extendPosition_eq {s} (hs : s ∈ Icc a b) :
    extendPosition x v a b hab s = x s := by
  rw [hx.position_eq_integral hs]
  unfold extendPosition
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact extendVelocity_eq v hab
    ⟨(mem_Icc.mp (uIcc_of_le hs.1 ▸ ht)).1,
      (mem_Icc.mp (uIcc_of_le hs.1 ▸ ht)).2.trans hs.2⟩

/-- The tangent extension is compatible with the endpoint-constant velocity globally. -/
theorem hasDerivAt_extendPosition s :
    HasDerivAt (extendPosition x v a b hab) (extendVelocity v a b hab s) s := by
  have hc := continuous_extendVelocity hab hx.1
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (x a)

end

/-- Before the initial time, the extension is exactly the initial tangent line. -/
theorem extendPosition_left (x v : ℝ → PDE.Vec d) {a b s}
    hab (hs : s ≤ a) :
    extendPosition x v a b hab s = x a + (s - a) • v a := by
  unfold extendPosition
  congr 1
  calc
    _ = ∫ _ in a..s, v a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_comm, uIcc_of_le hs] at ht
      simp [extendVelocity, projIcc_of_le_left hab ht.2]
    _ = _ := intervalIntegral.integral_const _

/-- The compatible tangent extension retains the original acceleration bound on any interval. -/
theorem extendPosition_isSkeleton {x v : ℝ → PDE.Vec d} {H a b}
    hab (hH : 0 ≤ H) (hx : IsSkeleton x v H a b) c e :
    IsSkeleton (extendPosition x v a b hab) (extendVelocity v a b hab) H c e :=
  ⟨(continuous_extendVelocity hab hx.1).continuousOn,
    fun s _ => (hasDerivAt_extendPosition hab hx s).hasDerivWithinAt,
    fun s _ t _ => extendVelocity_lipschitz hab hH hx s t⟩

/-- Smooth approximation preserves the acceleration bound and position–velocity compatibility. -/
theorem smooth_skeleton_approx x v
    H a b (hab : a < b) (hH : 0 ≤ H)
    (hx : IsSkeleton x v H a b) eps (heps : 0 < eps) :
    ∃ y w : ℝ → PDE.Vec d,
      ContDiff ℝ (⊤ : ℕ∞) y ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ s, HasDerivAt y (w s) s) ∧
      (∀ s t, PDE.vecEuclideanNorm (w s - w t) ≤ H * |s - t|) ∧
      (∀ s ∈ Icc a b, PDE.vecEuclideanNorm (y s - x s) < eps ∧
        PDE.vecEuclideanNorm (w s - v s) < eps) := by
  let delta := eps / (2 * (b - a + 1))
  have hden : 0 < 2 * (b - a + 1) := by linarith
  obtain ⟨w, hw, hwLip, hwclose⟩ := exists_smooth_lipschitz_approx
    (continuous_extendVelocity hab.le hx.1) hH
    (extendVelocity_lipschitz hab.le hH hx) (div_pos heps hden)
  let y := fun s => x a + ∫ t in a..s, w t
  have hy : ∀ s, HasDerivAt y (w s) s := by
    intro s
    exact (intervalIntegral.integral_hasDerivAt_right
      (hw.continuous.intervalIntegrable a s)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuous.continuousAt).const_add (x a)
  refine ⟨y, w, by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun s => (hy s).differentiableAt, (funext fun s => (hy s).deriv).symm ▸ hw⟩, hw, hy, hwLip, ?_⟩
  intro s hs
  have hvclose : ∀ t ∈ Icc a b, PDE.vecEuclideanNorm (w t - v t) ≤ delta := by
    intro t ht
    simpa only [extendVelocity_eq v hab.le ht] using hwclose t
  have hposclose : PDE.vecEuclideanNorm (y s - x s) ≤ delta * (s - a) := by
    have hiv : IntervalIntegrable v volume a s :=
      (hx.1.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have heq : y s - x s = ∫ t in a..s, w t - v t := by
      rw [hx.position_eq_integral hs]
      dsimp [y]
      rw [intervalIntegral.integral_sub (hw.continuous.intervalIntegrable a s) hiv]
      abel
    rw [heq]
    have hle := vecEuclideanNorm_intervalIntegral_le ((hw.continuous.intervalIntegrable a s).sub hiv) (fun t ht =>
      hvclose t ⟨(mem_Ioc.mp (uIoc_of_le hs.1 ▸ ht)).1.le,
        (mem_Ioc.mp (uIoc_of_le hs.1 ▸ ht)).2.trans hs.2⟩)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hle
  refine ⟨hposclose.trans_lt ?_, (hvclose s hs).trans_lt (by
    bound)⟩
  have hdeq := div_mul_cancel₀ eps hden.ne'
  have hsb := hs.2
  nlinarith

end

/-! # The exact Euclidean acceleration and Young bounds for the source Gaussian -/

/-- Young's inequality with exactly the source coefficient `3 lam / 2`. -/
theorem acceleration_young {d} {lam H} (hlam : 0 < lam)
    (a p : PDE.Vec d) (ha : PDE.vecEuclideanNorm a ≤ H) :
    2 * PDE.vecDot a p ≤ (3 * lam / 2) * PDE.vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
  have hdot := (le_abs_self (PDE.vecDot a p)).trans
    ((PDE.abs_vecDot_le_vecEuclideanNorm_mul a p).trans
      (mul_le_mul_of_nonneg_right ha (PDE.vecEuclideanNorm_nonneg p)))
  have hden : 0 < 3 * lam := by positivity
  have hy : 2 * H * PDE.vecEuclideanNorm p ≤
      3 * lam / 2 * PDE.vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    have hcancel : 3 * lam * (2 * H ^ 2 / (3 * lam)) = 2 * H ^ 2 := by
      field_simp
    rw [mul_add, hcancel, ← PDE.vecEuclideanNorm_sq p]
    nlinarith only [sq_nonneg (3 * lam * PDE.vecEuclideanNorm p - 2 * H)]
  bound

open Matrix
open scoped MatrixOrder

/-! # The reviewed multiplied Gaussian barrier inequality, including zero amplitude -/

/-- Ellipticity and the covariance trace give the source Gaussian differential sign. -/
theorem gaussianBarrier_sign {d} {lam h} (hlam : 0 < lam) (hh : 0 < h)
    Lam H L ell tminus sblock (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hell : 0 ≤ ell)
    A (hA : FullElliptic lam Lam A)
    {x v} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    ∀ᵐ P ∂(volume.restrict {P : KineticPoint d |
      0 < P.time - tminus - sblock ∧ P.time - tminus - sblock ≤ h}),
      backwardOperator A (gaussianBarrier lam Lam H h L ell tminus sblock x v) P ≤
        -(3 * lam / 2) * ell *
          Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
            qform lam h (P.time - tminus - sblock)
              (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
          PDE.vecNormSq (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ∧
        -(3 * lam / 2) * ell *
          Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
            qform lam h (P.time - tminus - sblock)
              (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
          PDE.vecNormSq (pform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ≤ 0 := by
  let S := {P : KineticPoint d | 0 < P.time - tminus - sblock ∧
    P.time - tminus - sblock ≤ h}
  have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
    (continuous_time.sub continuous_const).sub continuous_const
  filter_upwards [(hA.2.2.1.filter_mono (ae_restrict_le (μ := volume) (s := S))), (hA.2.2.2.filter_mono (ae_restrict_le (μ := volume) (s := S))), ae_restrict_mem ((isOpen_lt continuous_const ht).measurableSet.inter
    (isClosed_le ht continuous_const).measurableSet)] with P hl hu hP
  let sigma := P.time - tminus - sblock
  let y := P.position - x (P.time - tminus)
  let V := P.velocity - v (P.time - tminus)
  let pvec := pform lam h sigma y V
  let R := (gramian lam h sigma)⁻¹ 1 1
  let B := fullKineticCoefficientAt A P
  let G := Real.exp (-Xi d lam Lam H h * sigma - qform lam h sigma y V)
  have hs := hP
  have hR : 0 ≤ R := by
    have hs : -(h / 128) ≤ sigma := (by linarith)
    exact (posDef_gramian hlam hh hs).inv.posSemidef.diag_nonneg
  have hLam0 := (hlam.trans_le hLam).le
  have htrA := HypoellipticAleksandrov.KineticAleksandrov.trace_le_of_le_smul_one hu
  have htrR := gramian_velocity_trace_le d hlam hh hs.1.le hs.2
  rw [Matrix.trace_smul, Matrix.trace_one] at htrR
  simp only [Fintype.card_fin, smul_eq_mul] at htrR
  have htrace : 2 * R * B.trace ≤ 2 * Lam * (128 * (d : ℝ) / lam) / h := by
    calc
      _ ≤ 2 * R * ((d : ℝ) * Lam) :=
        mul_le_mul_of_nonneg_left htrA (mul_nonneg (by norm_num) hR)
      _ = (2 * Lam) * (R * (d : ℝ)) := by ring
      _ ≤ (2 * Lam) * ((128 * (d : ℝ) / lam) / h) :=
        mul_le_mul_of_nonneg_left htrR (mul_nonneg (by norm_num) hLam0)
      _ = _ := by ring
  have hfactor : -Xi d lam Lam H h + lam * PDE.vecNormSq pvec +
      2 * PDE.vecDot (deriv v (P.time - tminus)) pvec + 2 * R * B.trace -
      4 * PDE.vecDot pvec (B.mulVec pvec) ≤ -(3 * lam / 2) * PDE.vecNormSq pvec := by
    unfold Xi
    linarith only [(show lam * PDE.vecNormSq pvec ≤ PDE.vecDot pvec ((fullKineticCoefficientAt A P).mulVec pvec) from by
        have hp := (Matrix.le_iff.mp hl).dotProduct_mulVec_nonneg pvec
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
        change 0 ≤ PDE.vecDot pvec ((fullKineticCoefficientAt A P).mulVec pvec) - lam * PDE.vecNormSq pvec at hp
        linarith only [hp]), htrace, (acceleration_young hlam (deriv v (P.time - tminus)) pvec
      (show PDE.vecEuclideanNorm (deriv v (P.time - tminus)) ≤ H from by
          have hv₀ : Differentiable ℝ v := hv.differentiable (by norm_num)
          let s := P.time - tminus
          let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
          have he : HasDerivAt (fun t => e (v t)) (e (deriv v s)) s :=
            e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hv₀ s).hasDerivAt
          have hb : ∀ᶠ t in 𝓝 s, ‖e (v t) - e (v s)‖ ≤ H * ‖t - s‖ := Eventually.of_forall fun t => by
              rw [← map_sub, Real.norm_eq_abs]
              change ‖(v t - v s).toHilbertVec‖ ≤ _
              rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
              exact hLip t s
          have hnorm := norm_deriv_le_of_lip' hH hb
          rw [he.deriv] at hnorm
          rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
          exact hnorm))]
  have hG : 0 ≤ ell * G := mul_nonneg hell (Real.exp_pos _).le
  have hsign := mul_le_mul_of_nonneg_left hfactor hG
  have gaussianBarrier_backwardOperator :
    backwardOperator A (gaussianBarrier lam Lam H h L ell tminus sblock x v) P =
    ell * Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
      qform lam h (P.time - tminus - sblock)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) *
    (-Xi d lam Lam H h +
      lam * PDE.vecNormSq (pform lam h (P.time - tminus - sblock)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) +
      2 * PDE.vecDot (deriv v (P.time - tminus))
        (pform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) +
      2 * (gramian lam h (P.time - tminus - sblock))⁻¹ 1 1 *
        (fullKineticCoefficientAt A P).trace -
      4 * PDE.vecDot (pform lam h (P.time - tminus - sblock)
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
    let B := fullKineticCoefficientAt A P
    have hg : kineticVelocityGradient (fun Q : KineticPoint d =>
        gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
        ⟨0, y, V⟩ = (-2 * ell * G) • pvec :=
      gaussianProfile_velocityGradient lam Lam H L ell sblock hh hs.1 y V
    have hHess : kineticVelocityHessian (fun Q : KineticPoint d =>
        gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
        ⟨0, y, V⟩ =
        (fun i j => ell * G * (4 * pvec i * pvec j -
          2 * (gramian lam h sigma)⁻¹ 1 1 * (1 : PDE.Mat d) i j)) := by
      rw [kineticVelocityHessian_eq_sliceHessian]
      ext i j
      exact gaussianProfile_velocityHessian lam Lam H L ell sblock hh hs.1 y V i j
    have contDiff_gaussianProfile : ContDiff ℝ (⊤ : ℕ∞) (gaussianProfile (d := d) lam Lam H h L ell sblock) :=
      contDiff_raw_gaussianBarrier hlam hh Lam H L ell 0 sblock contDiff_const contDiff_const
    rw [gaussianBarrier_eq_movingLift,
      movingLift_backwardOperator A (contDiff_gaussianProfile) hx hv hkin tminus P,
      gaussianProfile_transport hlam hh Lam H L ell sblock hs.1 y V]
    rw [hg, hHess, matrixContraction_gaussian]
    rw [PDE.vecDot_comm (deriv v s), vecDot_smul_left, PDE.vecDot_comm pvec]
    ring
  rw [gaussianBarrier_backwardOperator]
  constructor
  · convert hsign using 1; ring
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hell)
        (Real.exp_pos _).le) (PDE.vecNormSq_nonneg pvec)

/-! # Cubic Hermite paths and their Euclidean acceleration estimate -/

section
variable {d : ℕ}

/-- The source's literal cubic Hermite position polynomial. -/
def hermitePosition (T : ℝ) (x0 v0 x1 v1 : PDE.Vec d) (s : ℝ) : PDE.Vec d :=
  let z := s / T
  (2 * z ^ 3 - 3 * z ^ 2 + 1) • x0 + ((z ^ 3 - 2 * z ^ 2 + z) * T) • v0 +
    (-2 * z ^ 3 + 3 * z ^ 2) • x1 + ((z ^ 3 - z ^ 2) * T) • v1

/-- Velocity in displacement-difference coordinates. -/
def hermiteVelocity (T : ℝ) (x0 v0 x1 v1 : PDE.Vec d) (s : ℝ) : PDE.Vec d :=
  let z := s / T
  v0 + ((6 * z - 6 * z ^ 2) / T) • (x1 - x0 - T • v0) +
    (3 * z ^ 2 - 2 * z) • (v1 - v0)

/-- Acceleration in displacement-difference coordinates. -/
def hermiteAcceleration (T : ℝ) (x0 v0 x1 v1 : PDE.Vec d) (s : ℝ) :
    PDE.Vec d :=
  let z := s / T
  ((6 - 12 * z) / T ^ 2) • (x1 - x0 - T • v0) +
    ((6 * z - 2) / T) • (v1 - v0)

/-- Equivalent displacement representation of the literal polynomial. -/
theorem hermitePosition_eq {T} (hT : T ≠ 0)
    (x0 v0 x1 v1 : PDE.Vec d) s :
    hermitePosition T x0 v0 x1 v1 s =
      x0 + s • v0 + (3 * (s / T) ^ 2 - 2 * (s / T) ^ 3) •
        (x1 - x0 - T • v0) + (T * ((s / T) ^ 3 - (s / T) ^ 2)) • (v1 - v0) := by
  ext i
  simp only [hermitePosition, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hT]
  ring

/-- Position takes the prescribed initial endpoint. -/
theorem hermitePosition_zero T (x0 v0 x1 v1 : PDE.Vec d) :
    hermitePosition T x0 v0 x1 v1 0 = x0 := by
  simp [hermitePosition]

/-- Position takes the prescribed terminal endpoint. -/
theorem hermitePosition_end {T} (hT : T ≠ 0)
    (x0 v0 x1 v1 : PDE.Vec d) : hermitePosition T x0 v0 x1 v1 T = x1 := by
  norm_num [hermitePosition, hT]

/-- Velocity takes the prescribed initial endpoint. -/
theorem hermiteVelocity_zero T (x0 v0 x1 v1 : PDE.Vec d) :
    hermiteVelocity T x0 v0 x1 v1 0 = v0 := by
  simp [hermiteVelocity]

/-- Velocity takes the prescribed terminal endpoint. -/
theorem hermiteVelocity_end {T} (hT : T ≠ 0)
    (x0 v0 x1 v1 : PDE.Vec d) : hermiteVelocity T x0 v0 x1 v1 T = v1 := by
  norm_num [hermiteVelocity, hT]

section
variable {T : ℝ} (hT : T ≠ 0) (x0 v0 x1 v1 : PDE.Vec d)
include hT

/-- The Hermite velocity is the derivative of position. -/
theorem hasDerivAt_hermitePosition s :
    HasDerivAt (hermitePosition T x0 v0 x1 v1)
      (hermiteVelocity T x0 v0 x1 v1 s) s := by
  have hz := (hasDerivAt_id s).div_const T
  have hpoly := ((hasDerivAt_const s x0).add ((hasDerivAt_id s).smul_const v0)).add
    ((((hz.pow 2).const_mul 3).sub ((hz.pow 3).const_mul 2)).smul_const
      (x1 - x0 - T • v0))
  have hp := hpoly.add ((((hz.pow 3).sub (hz.pow 2)).const_mul T).smul_const (v1 - v0))
  convert hp using 1
  · funext t
    exact hermitePosition_eq hT x0 v0 x1 v1 t
  · ext i
    simp only [hermiteVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hT]
    ring

/-- The displayed acceleration is the derivative of Hermite velocity. -/
theorem hasDerivAt_hermiteVelocity s :
    HasDerivAt (hermiteVelocity T x0 v0 x1 v1)
      (hermiteAcceleration T x0 v0 x1 v1 s) s := by
  have hz := (hasDerivAt_id s).div_const T
  have hp := ((hasDerivAt_const s v0).add
    ((((hz.const_mul 6).sub ((hz.pow 2).const_mul 6)).div_const T).smul_const
      (x1 - x0 - T • v0))).add
    ((((hz.pow 2).const_mul 3).sub (hz.const_mul 2)).smul_const (v1 - v0))
  convert hp using 1
  · rfl
  · ext i
    simp only [hermiteAcceleration, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hT]
    ring

end

/-- A continuous derivative bounded in Euclidean norm bounds increments with the same constant. -/
theorem euclidean_lipschitz_of_derivative {v acc : ℝ → PDE.Vec d}
    {a b H} (ha : Continuous acc)
    (hder : ∀ s, HasDerivAt v (acc s) s)
    (hbound : ∀ s ∈ Icc a b, PDE.vecEuclideanNorm (acc s) ≤ H) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t| := by
  have hkey : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      PDE.vecEuclideanNorm (v t - v s) ≤ H * |t - s| := by
    intro s hs t ht hst
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hder u) (ha.intervalIntegrable s t)]
    apply vecEuclideanNorm_intervalIntegral_le (ha.intervalIntegrable s t)
    intro u hu
    rw [uIoc_of_le hst] at hu
    grind
  intro s hs t ht
  rcases le_total t s with hts | hst
  · exact hkey t ht s hs hts
  · rw [PDE.vecEuclideanNorm_sub_comm, abs_sub_comm]
    exact hkey s hs t ht hst

/-- The cubic Hermite path is an admissible skeleton with the source acceleration constant. -/
theorem hermite_isSkeleton {T} (hT : 0 < T)
    (x0 v0 x1 v1 : PDE.Vec d) :
    IsSkeleton (hermitePosition T x0 v0 x1 v1)
      (hermiteVelocity T x0 v0 x1 v1)
      (6 * PDE.vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
        4 * PDE.vecEuclideanNorm (v1 - v0) / T) 0 T := by
  refine ⟨((show ContDiff ℝ (⊤ : ℕ∞) (hermiteVelocity T x0 v0 x1 v1) from by
      unfold hermiteVelocity
      fun_prop).continuous).continuousOn, fun s _ =>
    (hasDerivAt_hermitePosition hT.ne' x0 v0 x1 v1 s).hasDerivWithinAt, ?_⟩
  apply euclidean_lipschitz_of_derivative
    (show Continuous (hermiteAcceleration T x0 v0 x1 v1) by
      unfold hermiteAcceleration
      fun_prop)
    (hasDerivAt_hermiteVelocity hT.ne' x0 v0 x1 v1)
  exact fun s hs => by
      have hz0 := div_nonneg hs.1 hT.le
      have hz1 := (div_le_one hT).mpr hs.2
      have h6 : |6 - 12 * (s / T)| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h4 : |6 * (s / T) - 2| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine (PDE.vecEuclideanNorm_add_le _ _).trans ?_
      rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, abs_div, abs_div,
        abs_of_pos (sq_pos_of_pos hT), abs_of_pos hT]
      have hx := PDE.vecEuclideanNorm_nonneg (x1 - x0 - T • v0)
      have hv := PDE.vecEuclideanNorm_nonneg (v1 - v0)
      calc
        _ ≤ 6 / T ^ 2 * PDE.vecEuclideanNorm (x1 - x0 - T • v0) +
            4 / T * PDE.vecEuclideanNorm (v1 - v0) :=
          add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h6 (sq_nonneg T)) hx)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 hT.le) hv)
        _ = _ := by ring

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
