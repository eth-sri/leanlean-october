module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Calculus
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

variable {d : ℕ}

section
open Parabolic Scaling
section
variable {u : KineticPoint d → ℝ} {P : KineticPoint d} (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P))
include hu

/-- The position slice derivative is the corresponding raw coordinate direction. -/
theorem fderiv_positionSlice (w : Vec d) :
    fderiv ℝ (fun x => u ⟨P.time, x, P.velocity⟩) P.position w =
      fderiv ℝ (rawLift u) (rawPoint P) (0, (w, 0)) := by
  have hc : HasFDerivAt (fun x : Vec d => (P.time, (x, P.velocity)))
      ((0 : Vec d →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (Vec d)).prod
          (0 : Vec d →L[ℝ] Vec d))) P.position :=
    (hasFDerivAt_const P.time P.position).prodMk
      ((hasFDerivAt_id P.position).prodMk (hasFDerivAt_const P.velocity P.position))
  change (fderiv ℝ (rawLift u ∘ fun x => (P.time, (x, P.velocity))) P.position) w = _
  rw [(hu.hasFDerivAt.comp P.position hc).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply]

/-- The source time-plus-transport operator is the literal raw directional derivative. -/
theorem kinetic_transport_eq_fderiv :
    kineticTimeDerivative u P + vecDot P.velocity (kineticPositionGradient u P) =
      fderiv ℝ (rawLift u) (rawPoint P) (1, (P.velocity, 0)) := by
  rw [kineticTimeDerivative_eq_fderiv hu, vecDot_comm]
  change _ + vecDot
    (classicalGradient (fun x => u ⟨P.time, x, P.velocity⟩) P.position) P.velocity = _
  rw [← fderiv_apply_eq_vecDot_classicalGradient, fderiv_positionSlice hu]
  rw [← map_add]
  congr 1
  ext <;> simp

end

/-- The unit free-transport direction under the inverse physical affine coordinates. -/
theorem hasDerivAt_inverse_transport (P₀ P : KineticPoint d)
    (R : ℝ) :
    HasDerivAt (fun t : ℝ => KineticPoint.equivProd d
      (kineticAffineInverse P₀ R ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩))
      ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => P.time + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add P.time
  have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  have ht' := (ht.sub_const P₀.time).div_const (R ^ 2)
  have hx' := ((hx.sub_const P₀.position).sub
    ((ht.sub_const P₀.time).smul_const P₀.velocity)).const_smul ((R ^ 3)⁻¹)
  have hv' := hasDerivAt_const (0 : ℝ) (R⁻¹ • (P.velocity - P₀.velocity))
  change HasDerivAt (fun t : ℝ =>
    ((P.time + t - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • (P.position + t • P.velocity - P₀.position -
        (P.time + t - P₀.time) • P₀.velocity), R⁻¹ • (P.velocity - P₀.velocity))))
    ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0
  simpa only [one_div, Pi.sub_apply, Pi.smul_apply, one_smul] using
    ht'.prodMk (hx'.prodMk hv')

/-- Smoothness of a scaled cutoff in the existing raw product coordinates. -/
theorem contDiff_rawLift_scaledUnitCutoff
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P₀ : KineticPoint d) (R ell : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (scaledUnitCutoff f P₀ R ell)) :=
  contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))

/-- The physical free-transport curve differentiates to the source transport operator. -/
theorem hasDerivAt_kinetic_transport {u : KineticPoint d → ℝ}
    {P : KineticPoint d} (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P)) :
    HasDerivAt (fun t : ℝ => u ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩)
      (kineticTimeDerivative u P + vecDot P.velocity (kineticPositionGradient u P))
      0 := by
  have ht : HasDerivAt (fun t : ℝ => P.time + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add P.time
  have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  have hc := ht.prodMk (hx.prodMk (hasDerivAt_const (0 : ℝ) P.velocity))
  have heq : (P.time + (0 : ℝ), (P.position + (0 : ℝ) • P.velocity, P.velocity)) =
      rawPoint P := by simp [rawPoint]
  have hu' := hu
  rw [← heq] at hu'
  rw [kinetic_transport_eq_fderiv hu]
  simpa only [heq, rawLift, Function.comp_def] using
    hu'.hasFDerivAt.comp_hasDerivAt 0 hc

/-- The time-plus-transport jet scales by the exact inverse-square radius. -/
theorem scaledUnitCutoff_transport
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P₀ P : KineticPoint d) (R ell : ℝ) :
    kineticTimeDerivative (scaledUnitCutoff f P₀ R ell) P +
      vecDot P.velocity (kineticPositionGradient (scaledUnitCutoff f P₀ R ell) P) =
      ell * (R ^ 2)⁻¹ *
        fderiv ℝ f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
          (1, ((kineticAffineInverse P₀ R P).velocity, 0)) := by
  let Q := kineticAffineInverse P₀ R P
  have hi := hasDerivAt_inverse_transport P₀ P R
  have hq : KineticPoint.equivProd d
      (kineticAffineInverse P₀ R
        ⟨P.time + (0 : ℝ), P.position + (0 : ℝ) • P.velocity, P.velocity⟩) =
      KineticPoint.equivProd d Q := by simp only [add_zero, zero_smul, Q]
  have hd := (hf.differentiable (by simp)).differentiableAt
    (x := KineticPoint.equivProd d Q)
  rw [← hq] at hd
  have hc := (hd.hasFDerivAt.comp_hasDerivAt 0 hi).const_mul ell
  have ht := hasDerivAt_kinetic_transport
    ((contDiff_rawLift_scaledUnitCutoff hf P₀ R ell).differentiable (by simp)).differentiableAt
      (P := P)
  have hsame : kineticTimeDerivative (scaledUnitCutoff f P₀ R ell) P +
      vecDot P.velocity (kineticPositionGradient (scaledUnitCutoff f P₀ R ell) P) =
      ell * fderiv ℝ f (KineticPoint.equivProd d Q)
        ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) := by
    apply ht.unique
    simpa only [scaledUnitCutoff, Function.comp_apply, hq] using hc
  have hv : ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) =
      (R ^ 2)⁻¹ • ((1, (Q.velocity, 0)) : ℝ × (Vec d × Vec d)) := by
    ext i
    all_goals simp [Q, kineticAffineInverse, relativeVelocity]
    all_goals ring
  rw [hsame, hv, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Source moving-frame coordinates, without any change of velocity normalization. -/
def movingCoordinates (tminus : ℝ) (x v : ℝ → Vec d)
    (P : KineticPoint d) : ℝ × (Vec d × Vec d) :=
  (P.time - tminus, (P.position - x (P.time - tminus),
    P.velocity - v (P.time - tminus)))

/-- The literal scalar function in moving coordinates. -/
def movingLift (f : ℝ × (Vec d × Vec d) → ℝ)
    (tminus : ℝ) (x v : ℝ → Vec d) (P : KineticPoint d) : ℝ :=
  f (movingCoordinates tminus x v P)

/-- Smooth paths yield a smooth moving-coordinate map in native raw coordinates. -/
theorem contDiff_movingCoordinates {x v : ℝ → Vec d}
    (hx : ContDiff ℝ (⊤ : ℕ∞) x) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (tminus : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun Q : ℝ × (Vec d × Vec d) =>
      movingCoordinates tminus x v ⟨Q.1, Q.2.1, Q.2.2⟩) := by
  unfold movingCoordinates
  exact (contDiff_fst.sub contDiff_const).prodMk
    ((contDiff_fst.comp contDiff_snd).sub
      (hx.comp (contDiff_fst.sub contDiff_const)) |>.prodMk
      ((contDiff_snd.comp contDiff_snd).sub
        (hv.comp (contDiff_fst.sub contDiff_const))))

/-- Transport of the moving frame includes precisely the skeleton acceleration term. -/
theorem hasDerivAt_movingCoordinates_transport (tminus : ℝ)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hx : HasDerivAt x (v (P.time - tminus)) (P.time - tminus))
    (hv : DifferentiableAt ℝ v (P.time - tminus)) :
    HasDerivAt (fun r : ℝ => movingCoordinates tminus x v
      ⟨P.time + r, P.position + r • P.velocity, P.velocity⟩)
      (1, (P.velocity - v (P.time - tminus), -deriv v (P.time - tminus))) 0 := by
  have ht : HasDerivAt (fun r : ℝ => P.time + r - tminus) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add P.time).sub_const tminus
  have hx' : HasDerivAt x (v (P.time - tminus)) (P.time + 0 - tminus) := by
    simpa only [add_zero] using hx
  have hxc := hx'.scomp 0 ht
  have hv' : HasDerivAt v (deriv v (P.time - tminus)) (P.time + 0 - tminus) := by
    simpa only [add_zero] using hv.hasDerivAt
  have hvc := hv'.scomp 0 ht
  have hpos : HasDerivAt (fun r : ℝ => P.position + r • P.velocity) P.velocity 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  simpa only [movingCoordinates, Pi.sub_apply, Function.comp_def, mul_one, one_smul,
    zero_add, add_zero, zero_sub] using
    ht.prodMk ((hpos.sub hxc).prodMk ((hasDerivAt_const 0 P.velocity).sub hvc))

/-- The moving-frame transport identity, before the velocity Hessian is subtracted. -/
theorem movingLift_transport
    {f : ℝ × (Vec d × Vec d) → ℝ} {x v : ℝ → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (tminus : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (movingLift f tminus x v) P +
      vecDot P.velocity (kineticPositionGradient (movingLift f tminus x v) P) =
    fderiv ℝ f (movingCoordinates tminus x v P)
      (1, (P.velocity - v (P.time - tminus), 0)) -
    fderiv ℝ f (movingCoordinates tminus x v P)
      (0, (0, deriv v (P.time - tminus))) := by
  have hcomp := hf.comp (contDiff_movingCoordinates hx hv tminus)
  have hd : DifferentiableAt ℝ (rawLift (movingLift f tminus x v)) (rawPoint P) :=
    hcomp.differentiable (by norm_num) _
  have hcurve := hasDerivAt_movingCoordinates_transport tminus x v P
    (hkin _) (hv.differentiable (by norm_num) _)
  have hder := (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hcurve
  have htransport := hasDerivAt_kinetic_transport hd
  have heq := htransport.unique hder
  simp at heq
  rw [heq, ← map_sub]
  congr 1
  ext <;> simp
end

section
open Filter Set Parabolic Scaling
open scoped Topology
/-- The literal Gaussian formula, used analytically only on the definite covariance strip. -/
def gaussianFormula (chi : ℝ → ℝ)
    (lam Lam H h L ell tminus sblock : ℝ) (x v : ℝ → Vec d)
    (P : KineticPoint d) : ℝ :=
  let s := P.time - tminus
  let sigma := s - sblock
  ell * chi (sigma / h) *
    (exp (-Xi d lam Lam H h * sigma -
      qform lam h sigma (P.position - x s) (P.velocity - v s)) - exp (-L ^ 2))

section
variable (lam Lam H h L ell tminus sblock : ℝ) (x v : ℝ → Vec d) (P : KineticPoint d)
include lam Lam H h L ell tminus sblock x v P

/-- The source barrier, extended by zero from the positive-definite cutoff strip. -/
def gaussianBarrier : ℝ :=
  if -(1 / 128 : ℝ) < (P.time - tminus - sblock) / h then
    gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v P
  else 0

/-- Outside the covariance strip the source cutoff kills the entire formula. -/
theorem gaussianBarrier_eq_formula :
    gaussianBarrier lam Lam H h L ell tminus sblock x v P =
      gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v P := by
  unfold gaussianBarrier
  split_ifs with hs
  · rfl
  · unfold gaussianFormula
    dsimp only
    rw [barrierCutoff_zero (le_of_not_gt hs), mul_zero, zero_mul]

end

section
variable {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ) {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
include hlam hh hx hv

/-- Smoothness of the literal formula at each point of the closed definite strip. -/
theorem contDiffAt_raw_gaussianFormula (Q : ℝ × (Vec d × Vec d))
    (hQ : -(1 / 128 : ℝ) ≤ (Q.1 - tminus - sblock) / h) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (rawLift (gaussianFormula barrierCutoff lam Lam H h L ell tminus sblock x v)) Q := by
  have hs : -(h / 128) ≤ Q.1 - tminus - sblock := by
    have hz := (le_div_iff₀ hh).mp hQ
    linarith only [hz]
  have hmap : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : ℝ × (Vec d × Vec d) =>
        (T.1 - tminus - sblock, (T.2.1 - x (T.1 - tminus),
          T.2.2 - v (T.1 - tminus)))) := by
    exact ((contDiff_fst.sub contDiff_const).sub contDiff_const).prodMk
      ((contDiff_fst.comp contDiff_snd).sub
        (hx.comp (contDiff_fst.sub contDiff_const)) |>.prodMk
        ((contDiff_snd.comp contDiff_snd).sub
          (hv.comp (contDiff_fst.sub contDiff_const))))
  have hq := (contDiffAt_qform_raw hlam hh hs
    (Q.2.1 - x (Q.1 - tminus)) (Q.2.2 - v (Q.1 - tminus))).comp Q hmap.contDiffAt
  have htime : ContDiff ℝ (⊤ : ℕ∞)
      (fun T : ℝ × (Vec d × Vec d) => T.1 - tminus - sblock) := by fun_prop
  have hchi := contDiff_barrierCutoff.comp (htime.div_const h)
  exact (contDiffAt_const.mul hchi.contDiffAt).mul
    (((contDiffAt_const.mul htime.contDiffAt).sub hq).exp.sub contDiffAt_const)

/-- Global smoothness follows by gluing to zero, without a global inverse smoothness claim. -/
theorem contDiff_raw_gaussianBarrier :
    ContDiff ℝ (⊤ : ℕ∞)
      (rawLift (gaussianBarrier lam Lam H h L ell tminus sblock x v)) := by
  rw [contDiff_iff_contDiffAt]
  intro Q
  by_cases hs : -(1 / 128 : ℝ) ≤ (Q.1 - tminus - sblock) / h
  · have hf := contDiffAt_raw_gaussianFormula hlam hh Lam H L ell tminus sblock hx hv Q hs
    apply hf.congr_of_eventuallyEq
    exact Eventually.of_forall (fun T => gaussianBarrier_eq_formula _ _ _ _ _ _ _ _ _ _ _)
  · have ht : Continuous (fun T : ℝ × (Vec d × Vec d) =>
        (T.1 - tminus - sblock) / h) := by fun_prop
    have he :=
      ht.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hs))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with T hT
    change gaussianBarrier lam Lam H h L ell tminus sblock x v
      ⟨T.1, T.2.1, T.2.2⟩ = 0
    unfold gaussianBarrier
    exact ite_eq_right (not_lt.mpr hT.le)
end

end

section
open Parabolic Scaling
section
variable {f : ℝ × (Vec d × Vec d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- Velocity translation leaves the velocity Hessian unchanged in moving coordinates. -/
theorem movingLift_velocityHessian (tminus : ℝ) (x v : ℝ → Vec d)
    (P : KineticPoint d) :
    kineticVelocityHessian (movingLift f tminus x v) P =
      kineticVelocityHessian
        (fun Q : KineticPoint d => f (P.time - tminus, (Q.position, Q.velocity)))
        ⟨0, P.position - x (P.time - tminus), P.velocity - v (P.time - tminus)⟩ := by
  let s := P.time - tminus
  let y := P.position - x s
  let g := fun V : Vec d => f (s, (y, V))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hslice : (fun V : Vec d => movingLift f tminus x v ⟨P.time, P.position, V⟩) =
      (fun V => g (-v s + (1 : ℝ) • V)) := by
    funext V
    simp only [movingLift, movingCoordinates, s, y, g, one_smul]
    congr 2
    abel_nf
  rw [kineticVelocityHessian_eq_sliceHessian, hslice,
    kineticVelocityHessian_eq_sliceHessian]
  have h := sliceHessian_affine (y₀ := -v s) (c := (1 : ℝ)) (Y := P.velocity)
    (hg.contDiffAt.of_le (by norm_cast))
  simpa only [one_smul, one_pow, neg_add_eq_sub] using h

/-- The source time slice is the raw time-direction derivative. -/
theorem deriv_raw_time_slice (s : ℝ) (y V : Vec d) :
    deriv (fun r => f (r, (y, V))) s = fderiv ℝ f (s, (y, V)) (1, (0, 0)) := by
  have hc := (hasDerivAt_id s).prodMk (hasDerivAt_const s (y, V))
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hc).deriv

/-- The source position-line derivative is the raw transport-direction derivative. -/
theorem deriv_raw_position_line (s : ℝ) (y V : Vec d) :
    deriv (fun r : ℝ => f (s, (y + r • V, V))) 0 =
      fderiv ℝ f (s, (y, V)) (0, (V, 0)) := by
  have hx : HasDerivAt (fun r : ℝ => y + r • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add y
  have hc := (hasDerivAt_const 0 s).prodMk (hx.prodMk (hasDerivAt_const 0 V))
  simpa only [Function.comp_def, zero_smul, add_zero] using
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hc).deriv

end

/-- The complete source chain rule, with precisely the acceleration correction. -/
theorem movingLift_backwardOperator (A : FullKineticCoefficient d)
    {f : ℝ × (Vec d × Vec d) → ℝ} {x v : ℝ → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (tminus : ℝ) (P : KineticPoint d) :
    backwardOperator A (movingLift f tminus x v) P =
      deriv (fun s => f (s, (P.position - x (P.time - tminus),
        P.velocity - v (P.time - tminus)))) (P.time - tminus) +
      deriv (fun r : ℝ => f (P.time - tminus,
        (P.position - x (P.time - tminus) + r • (P.velocity - v (P.time - tminus)),
          P.velocity - v (P.time - tminus)))) 0 -
      vecDot (deriv v (P.time - tminus))
        (kineticVelocityGradient (fun Q : KineticPoint d =>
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
      f (s, (Q.position, Q.velocity)))) (rawPoint (⟨0, y, V⟩ : KineticPoint d)) := by
    exact (hf.comp (contDiff_const.prodMk contDiff_snd)).differentiable (by norm_num) _
  rw [backwardOperator, movingLift_transport hf hx hv hkin,
    movingLift_velocityHessian hf, deriv_raw_time_slice hf, deriv_raw_position_line hf]
  rw [vecDot_kineticVelocityGradient hslice]
  change _ = _
  have hvel : fderiv ℝ (rawLift (fun Q : KineticPoint d => f (s, (Q.position, Q.velocity))))
      (rawPoint (⟨0, y, V⟩ : KineticPoint d)) (0, (0, deriv v s)) =
      fderiv ℝ f (s, (y, V)) (0, (0, deriv v s)) := by
    have hc := (hasFDerivAt_const s (rawPoint (⟨0, y, V⟩ : KineticPoint d))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := rawPoint (⟨0, y, V⟩ : KineticPoint d)))
    change fderiv ℝ (f ∘ fun Q : ℝ × (Vec d × Vec d) => (s, Q.2))
      (rawPoint (⟨0, y, V⟩ : KineticPoint d)) (0, (0, deriv v s)) = _
    rw [((hf.differentiable (by norm_num) _).hasFDerivAt.comp _ hc).fderiv]
    simp [rawPoint]
  rw [hvel]
  rw [← map_add]
  simp only [movingCoordinates, s, y, V, Prod.mk_add_mk, zero_add, add_zero]
end

section
open Parabolic Scaling Filter
open scoped Topology
/-- The same source zero extension in stationary raw coordinates. -/
def gaussianProfile (lam Lam H h L ell sblock : ℝ)
    (Q : ℝ × (Vec d × Vec d)) : ℝ :=
  gaussianBarrier lam Lam H h L ell 0 sblock (fun _ => 0) (fun _ => 0)
    ⟨Q.1, Q.2.1, Q.2.2⟩

/-- The internally constructed stationary profile is smooth everywhere. -/
theorem contDiff_gaussianProfile {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell sblock : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianProfile (d := d) lam Lam H h L ell sblock) :=
  contDiff_raw_gaussianBarrier hlam hh Lam H L ell 0 sblock contDiff_const contDiff_const

/-- Moving the stationary profile produces exactly the whole-carrier source barrier. -/
theorem gaussianBarrier_eq_movingLift (lam Lam H h L ell tminus sblock : ℝ)
    (x v : ℝ → Vec d) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v =
      movingLift (gaussianProfile lam Lam H h L ell sblock) tminus x v := by
  funext P
  simp only [gaussianBarrier, movingLift, movingCoordinates, gaussianProfile,
    sub_zero, gaussianFormula]

section
variable (lam Lam H L ell sblock : ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s - sblock) (y V : Vec d)
include hh hs

/-- On positive block times the stationary profile is the uncut Gaussian formula. -/
theorem gaussianProfile_of_pos :
    gaussianProfile lam Lam H h L ell sblock (s, (y, V)) =
      ell * (exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) - exp (-L ^ 2)) := by
  unfold gaussianProfile
  rw [gaussianBarrier_eq_formula]
  dsimp only [gaussianFormula]
  simp only [sub_zero]
  rw [barrierCutoff_one (div_nonneg hs.le hh.le), mul_one]

/-- The time slice agrees locally with the uncut formula at a positive block time. -/
theorem gaussianProfile_time_eventuallyEq :
    (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) =ᶠ[𝓝 s]
      (fun t => ell * (exp (-Xi d lam Lam H h * (t - sblock) -
        qform lam h (t - sblock) y V) - exp (-L ^ 2))) := by
  have he :=
    (continuousAt_id.sub continuousAt_const).eventually (lt_mem_nhds hs)
  filter_upwards [he] with t ht
  exact gaussianProfile_of_pos lam Lam H L ell sblock hh ht y V
end

end

section
open Filter
open scoped Topology
/-- The profile time derivative on the positive block strip. -/
theorem gaussianProfile_time_deriv {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell sblock : ℝ)
    (hs : 0 < s - sblock) (y V : Vec d) :
    deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) s =
      ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h - deriv (fun t => qform lam h t y V) (s - sblock)) := by
  have hstrip : -(h / 128) ≤ s - sblock := by linarith only [hs, hh]
  have hqt := hasDerivAt_qform_time hlam hh hstrip y V
  have ht := (hasDerivAt_id s).sub_const sblock
  have hq := hqt.comp s ht
  have he := (((ht.const_mul (-Xi d lam Lam H h)).sub hq).exp.sub_const
    (exp (-L ^ 2))).const_mul ell
  have heq := gaussianProfile_time_eventuallyEq lam Lam H L ell sblock hh hs y V
  have he' := he.congr_of_eventuallyEq heq
  rw [he'.deriv, hqt.deriv]
  simp
  ring

/-- The profile position-line derivative at a positive block time. -/
theorem gaussianProfile_position_deriv (lam Lam H L ell sblock : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s - sblock) (y V : Vec d) :
    deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) 0 =
      -ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        deriv (fun r : ℝ => qform lam h (s - sblock) (y + r • V) V) 0 := by
  have heq : (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
      (s, (y + r • V, V))) =
      (fun r : ℝ => ell * (exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) (y + r • V) V) - exp (-L ^ 2))) := by
    funext r
    exact gaussianProfile_of_pos lam Lam H L ell sblock hh hs _ _
  rw [heq]
  have hq := hasDerivAt_qform_transport lam hh (s - sblock) y V
  have he := (((hasDerivAt_const 0 (-Xi d lam Lam H h * (s - sblock))).sub hq).exp.sub_const
    (exp (-L ^ 2))).const_mul ell
  simp only [Pi.sub_apply] at he
  rw [he.deriv, hq.deriv]
  simp only [zero_smul, add_zero, zero_sub]
  ring

/-- Transport cancellation gives the exact scalar Gaussian contribution to the operator. -/
theorem gaussianProfile_transport {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell sblock : ℝ)
    (hs : 0 < s - sblock) (y V : Vec d) :
    deriv (fun t => gaussianProfile lam Lam H h L ell sblock (t, (y, V))) s +
      deriv (fun r : ℝ => gaussianProfile lam Lam H h L ell sblock
        (s, (y + r • V, V))) 0 =
      ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h + lam * vecNormSq (pform lam h (s - sblock) y V)) := by
  rw [gaussianProfile_time_deriv hlam hh Lam H L ell sblock hs,
    gaussianProfile_position_deriv lam Lam H L ell sblock hh hs]
  have hstrip : -(h / 128) < s - sblock := by linarith only [hs, hh]
  have hq := quadratic_transport_identity lam h (s - sblock) hlam hh hstrip y V
  calc
    _ = ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
        (-Xi d lam Lam H h - (deriv (fun t => qform lam h t y V) (s - sblock) +
          deriv (fun r : ℝ => qform lam h (s - sblock) (y + r • V) V) 0)) := by ring
    _ = _ := by rw [hq]; ring
end

section
open Parabolic
/-- For fixed covariance time the native velocity quadratic is smooth everywhere. -/
theorem contDiff_qform_velocity (lam h sigma : ℝ) (y : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun V => qform lam h sigma y V) := by
  unfold qform vecDot
  fun_prop

section
variable (lam Lam H L ell sblock : ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s - sblock)
include hh hs

/-- The profile velocity slice factors into an exponential quadratic and a constant. -/
theorem gaussianProfile_velocitySlice (y : Vec d) :
    (fun V => gaussianProfile lam Lam H h L ell sblock (s, (y, V))) =
      (fun V => (ell * exp (-Xi d lam Lam H h * (s - sblock))) *
        exp (-qform lam h (s - sblock) y V) + (-ell * exp (-L ^ 2))) := by
  funext V
  rw [gaussianProfile_of_pos lam Lam H L ell sblock hh hs, sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), exp_add]
  ring

/-- The profile velocity gradient is exactly minus twice amplitude times Gaussian times `p`. -/
theorem gaussianProfile_velocityGradient (y V : Vec d) :
    classicalGradient
      (fun W => gaussianProfile lam Lam H h L ell sblock (s, (y, W))) V =
      (-2 * ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V)) • pform lam h (s - sblock) y V := by
  have hq := (contDiff_qform_velocity lam h (s - sblock) y).differentiable (by norm_num) V
  have hExp : DifferentiableAt ℝ (fun W => exp (-qform lam h (s - sblock) y W)) V :=
    hq.neg.exp
  have hMul : DifferentiableAt ℝ (fun W =>
      (ell * exp (-Xi d lam Lam H h * (s - sblock))) *
        exp (-qform lam h (s - sblock) y W)) V :=
    (differentiableAt_const _).mul hExp
  rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs,
    classicalGradient_add hMul (differentiableAt_const _),
    classicalGradient_const_mul _ hExp,
    classicalGradient_exp_neg hq]
  have hzero : classicalGradient (fun _ : Vec d => -ell * exp (-L ^ 2)) V = 0 := by
    ext i
    simp [classicalGradient]
  rw [hzero, add_zero]
  have hgrad := kineticVelocityGradient_qform lam hh (s - sblock) y V
  change classicalGradient (fun W => qform lam h (s - sblock) y W) V = _ at hgrad
  rw [hgrad, sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), exp_add]
  ext i
  simp
  ring

/-- The profile velocity Hessian has the exact Gaussian rank-one minus covariance form. -/
theorem gaussianProfile_velocityHessian (y V : Vec d) (i j : Fin d) :
    sliceHessian (fun W => gaussianProfile lam Lam H h L ell sblock (s, (y, W))) V i j =
      ell * exp (-Xi d lam Lam H h * (s - sblock) -
        qform lam h (s - sblock) y V) *
      (4 * pform lam h (s - sblock) y V i * pform lam h (s - sblock) y V j -
        2 * (gramian lam h (s - sblock))⁻¹ 1 1 * (1 : Mat d) i j) := by
  have hq : ContDiff ℝ 2 (fun W => qform lam h (s - sblock) y W) :=
    (contDiff_qform_velocity lam h (s - sblock) y).of_le (by norm_cast)
  rw [gaussianProfile_velocitySlice lam Lam H L ell sblock hh hs,
    sliceHessian_add (contDiffAt_const.mul hq.contDiffAt.neg.exp) contDiffAt_const,
    sliceHessian_const_mul _ hq.contDiffAt.neg.exp]
  have hz : sliceHessian (fun _ : Vec d => -ell * exp (-L ^ 2)) V = 0 := by
    have hc : (fun W : Vec d =>
        classicalGradient (fun _ : Vec d => -ell * exp (-L ^ 2)) W) =
        (fun _ => (0 : Vec d)) := by
      funext W
      ext k
      change (fderiv ℝ (fun _ : Vec d => -ell * exp (-L ^ 2)) W)
        (basisVec k) = 0
      rw [fderiv_const_apply]
      rfl
    ext k l
    change (fderiv ℝ (fun W : Vec d =>
        classicalGradient (fun _ : Vec d => -ell * exp (-L ^ 2)) W) V)
        (basisVec k) l = 0
    rw [hc, fderiv_const_apply]
    rfl
  rw [hz, add_zero, Matrix.smul_apply, sliceHessian_exp_neg hq]
  have hgrad := kineticVelocityGradient_qform lam hh (s - sblock) y V
  change classicalGradient (fun W => qform lam h (s - sblock) y W) V = _ at hgrad
  have hhess := kineticVelocityHessian_qform lam (h := h) (s - sblock) y V
  rw [kineticVelocityHessian_eq_sliceHessian] at hhess
  rw [hgrad, hhess]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [sub_eq_add_neg (-Xi d lam Lam H h * (s - sblock)), exp_add]
  ring
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
