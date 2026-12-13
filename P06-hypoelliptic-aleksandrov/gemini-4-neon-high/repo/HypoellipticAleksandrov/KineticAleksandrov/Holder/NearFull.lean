module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.GaussianBarrierProfileVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import HypoellipticAleksandrov.LinearAlgebra.LoewnerEntryBound
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE

variable {d : ℕ} {f : ℝ × (Vec d × Vec d) → ℝ}

section
open Parabolic Scaling
/-- The source Gaussian operator identity without division by the amplitude. -/
theorem gaussianBarrier_backwardOperator {d : ℕ} (A : FullKineticCoefficient d)
    {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (P : KineticPoint d) (hs : 0 < P.time - tminus - sblock) :
    backwardOperator A (gaussianBarrier lam Lam H h L ell tminus sblock x v) P =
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
  let B := fullKineticCoefficientAt A P
  have hf := contDiff_gaussianProfile (d := d) hlam hh Lam H L ell sblock
  have hg : kineticVelocityGradient (fun Q : KineticPoint d =>
      gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
      ⟨0, y, V⟩ = (-2 * ell * G) • pvec :=
    gaussianProfile_velocityGradient lam Lam H L ell sblock hh hs y V
  have hHess : kineticVelocityHessian (fun Q : KineticPoint d =>
      gaussianProfile lam Lam H h L ell sblock (s, (Q.position, Q.velocity)))
      ⟨0, y, V⟩ =
      (fun i j => ell * G * (4 * pvec i * pvec j -
        2 * (gramian lam h sigma)⁻¹ 1 1 * (1 : Mat d) i j)) := by
    rw [kineticVelocityHessian_eq_sliceHessian]
    ext i j
    exact gaussianProfile_velocityHessian lam Lam H L ell sblock hh hs y V i j
  rw [gaussianBarrier_eq_movingLift,
    movingLift_backwardOperator A hf hx hv hkin tminus P,
    gaussianProfile_transport hlam hh Lam H L ell sblock hs y V]
  change ell * G * (-Xi d lam Lam H h + lam * vecNormSq pvec) -
    vecDot (deriv v s) _ - matrixContraction B _ = _
  rw [hg, hHess, matrixContraction_gaussian]
  rw [vecDot_comm (deriv v s), vecDot_smul_left, vecDot_comm pvec]
  change _ = ell * G * (-Xi d lam Lam H h + lam * vecNormSq pvec +
    2 * vecDot (deriv v s) pvec + 2 * (gramian lam h sigma)⁻¹ 1 1 * B.trace -
    4 * vecDot pvec (B.mulVec pvec))
  ring
end

section
open MeasureTheory Set Matrix
open scoped MatrixOrder
/-- Ellipticity and the covariance trace give the source Gaussian differential sign. -/
theorem gaussianBarrier_sign {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    ∀ᵐ P ∂(volume.restrict {P : KineticPoint d |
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
  let S := {P : KineticPoint d | 0 < P.time - tminus - sblock ∧
    P.time - tminus - sblock ≤ h}
  have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
    (continuous_time.sub continuous_const).sub continuous_const
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const ht).measurableSet.inter
      (isClosed_le ht continuous_const).measurableSet
  have hlo := hA.2.2.1.filter_mono (ae_restrict_le (μ := volume) (s := S))
  have hup := hA.2.2.2.filter_mono (ae_restrict_le (μ := volume) (s := S))
  filter_upwards [hlo, hup, ae_restrict_mem hS] with P hl hu hP
  let sigma := P.time - tminus - sblock
  let y := P.position - x (P.time - tminus)
  let V := P.velocity - v (P.time - tminus)
  let pvec := pform lam h sigma y V
  let R := (gramian lam h sigma)⁻¹ 1 1
  let B := fullKineticCoefficientAt A P
  let G := Real.exp (-Xi d lam Lam H h * sigma - qform lam h sigma y V)
  have hs := hP
  have hstrip : -(h / 128) ≤ sigma := by linarith only [hh, hs.1]
  have hR := gramian_inv_velocity_nonneg hlam hh hstrip
  have hLam0 := (hlam.trans_le hLam).le
  have hquad := loewner_quadratic_lower hl pvec
  have htrA := loewner_trace_upper hu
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
  have hyoung := acceleration_young hlam (deriv v (P.time - tminus)) pvec
    (vecEuclideanNorm_deriv_le hH (hv.differentiable (by norm_num)) hLip _)
  have hfactor : -Xi d lam Lam H h + lam * vecNormSq pvec +
      2 * vecDot (deriv v (P.time - tminus)) pvec + 2 * R * B.trace -
      4 * vecDot pvec (B.mulVec pvec) ≤ -(3 * lam / 2) * vecNormSq pvec := by
    unfold Xi
    linarith only [hquad, htrace, hyoung]
  have hG : 0 ≤ ell * G := mul_nonneg hell (Real.exp_pos _).le
  have hsign := mul_le_mul_of_nonneg_left hfactor hG
  rw [gaussianBarrier_backwardOperator A hlam hh Lam H L ell tminus sblock hx hv hkin P hs.1]
  constructor
  · convert hsign using 1; ring
  · change -(3 * lam / 2) * ell * G * vecNormSq pvec ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hell)
        (Real.exp_pos _).le) (vecNormSq_nonneg pvec)
end

section
open Parabolic Scaling
/-- The velocity slice of the unit product cutoff. -/
def unitCutoffVelocitySlice {d : ℕ}
    (f : ℝ × (Vec d × Vec d) → ℝ) (Q : KineticPoint d) : Vec d → ℝ :=
  fun w => f (Q.time, (Q.position, w))

section
variable (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- A source-smooth product cutoff has smooth velocity slices. -/
theorem contDiff_unitCutoffVelocitySlice (Q : KineticPoint d) :
    ContDiff ℝ (⊤ : ℕ∞) (unitCutoffVelocitySlice f Q) :=
  hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The physical velocity Hessian scales by level times inverse-square radius. -/
theorem scaledUnitCutoff_velocityHessian (P₀ P : KineticPoint d) (R ell : ℝ) :
    kineticVelocityHessian (scaledUnitCutoff f P₀ R ell) P =
      (ell * (R ^ 2)⁻¹) • sliceHessian
        (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
        (kineticAffineInverse P₀ R P).velocity := by
  let Q := kineticAffineInverse P₀ R P
  let g := unitCutoffVelocitySlice f Q
  let w₀ := -(R⁻¹ • P₀.velocity)
  have hg : ContDiff ℝ 2 g :=
    (contDiff_unitCutoffVelocitySlice hf Q).of_le (by simp)
  have hmap : ContDiff ℝ 2 (fun w : Vec d => w₀ + R⁻¹ • w) := by fun_prop
  have heq : (fun w : Vec d => scaledUnitCutoff f P₀ R ell
      ⟨P.time, P.position, w⟩) = fun w => ell * g (w₀ + R⁻¹ • w) := by
    funext w
    change ell * f ((P.time - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • relativePosition P₀ P, R⁻¹ • (w - P₀.velocity))) =
        ell * f ((P.time - P₀.time) / R ^ 2,
          ((R ^ 3)⁻¹ • relativePosition P₀ P, w₀ + R⁻¹ • w))
    have hv : R⁻¹ • (w - P₀.velocity) = w₀ + R⁻¹ • w := by
      ext i
      simp [w₀]
      ring
    rw [hv]
  have hbase : w₀ + R⁻¹ • P.velocity = Q.velocity := by
    ext i
    simp [w₀, Q, kineticAffineInverse, relativeVelocity]
    ring
  have hgmap : ContDiff ℝ 2 (fun w => g (w₀ + R⁻¹ • w)) := by
    simpa only [Function.comp_def] using hg.comp hmap
  rw [kineticVelocityHessian_eq_sliceHessian, heq,
    sliceHessian_const_mul ell hgmap.contDiffAt,
    sliceHessian_affine (g := g) (y₀ := w₀) (c := R⁻¹) hg.contDiffAt, hbase]
  simp only [smul_smul, inv_pow]
  rfl

/-- The physical backward operator is the exact inverse-square unit jet expression. -/
theorem scaledUnitCutoff_backwardOperator (A : FullKineticCoefficient d)
    (P₀ P : KineticPoint d) (R ell : ℝ) :
    backwardOperator A (scaledUnitCutoff f P₀ R ell) P =
      ell * (R ^ 2)⁻¹ *
        (fderiv ℝ f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
          (1, ((kineticAffineInverse P₀ R P).velocity, 0)) -
          matrixContraction (fullKineticCoefficientAt A P)
            (sliceHessian (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
              (kineticAffineInverse P₀ R P).velocity)) := by
  rw [backwardOperator_apply, scaledUnitCutoff_transport hf,
    scaledUnitCutoff_velocityHessian hf, matrixContraction_smul_right]
  ring

end

/-- An affine slice Hessian is the restriction of the ambient second derivative. -/
theorem sliceHessian_comp_affine_embedding {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {ι : Vec d → E} (hιc : ContDiff ℝ 2 ι)
    {J : Vec d →L[ℝ] E} (hι : ∀ x, HasFDerivAt ι J x)
    (x : Vec d) (i j : Fin d) :
    sliceHessian (fun w => f (ι w)) x i j =
      fderiv ℝ (fderiv ℝ f) (ι x) (J (basisVec i)) (J (basisVec j)) := by
  have hg : ContDiffAt ℝ 2 (fun w => f (ι w)) x := (hf.comp hιc).contDiffAt
  rw [sliceHessian_apply_eq_sndFDeriv hg]
  have hd : ∀ w, DifferentiableAt ℝ f w := hf.differentiable (by norm_num)
  have hfd : ∀ w, fderiv ℝ (fun z => f (ι z)) w = (fderiv ℝ f (ι w)).comp J :=
    fun w => ((hd (ι w)).hasFDerivAt.comp w (hι w)).fderiv
  have hgd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [← fderiv_clm_apply_const_eval hgd (basisVec j) (basisVec i)]
  have hfun : (fun w => fderiv ℝ (fun z => f (ι z)) w (basisVec j)) =
      fun w => fderiv ℝ f (ι w) (J (basisVec j)) := by
    funext w
    rw [hfd w]
    rfl
  rw [hfun]
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x)
  have hh := (hdf.clm_apply (differentiableAt_const (J (basisVec j)))).hasFDerivAt
  have hc := hh.comp x (hι x)
  rw [show (fun w => fderiv ℝ f (ι w) (J (basisVec j))) =
    (fun z => fderiv ℝ f z (J (basisVec j))) ∘ ι from rfl, hc.fderiv]
  simp
  rw [fderiv_clm_apply_const_eval hdf]

section
variable (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- Unit velocity-Hessian entries are the corresponding ambient coordinate derivatives. -/
theorem unitCutoffVelocitySlice_hessian (Q : KineticPoint d) (i j : Fin d) :
    sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity i j =
      fderiv ℝ (fderiv ℝ f) (KineticPoint.equivProd d Q)
        (0, (0, basisVec i)) (0, (0, basisVec j)) := by
  let J :=
    (0 : Vec d →L[ℝ] ℝ).prod
      ((0 : Vec d →L[ℝ] Vec d).prod (ContinuousLinearMap.id ℝ (Vec d)))
  have hι : ∀ w, HasFDerivAt (fun z : Vec d => (Q.time, (Q.position, z))) J w :=
    fun w => (hasFDerivAt_const Q.time w).prodMk
      ((hasFDerivAt_const Q.position w).prodMk (hasFDerivAt_id w))
  have h := sliceHessian_comp_affine_embedding (hf.of_le (by simp))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)) hι Q.velocity i j
  change sliceHessian (fun w => f (Q.time, (Q.position, w))) Q.velocity i j =
    fderiv ℝ (fderiv ℝ f) (Q.time, (Q.position, Q.velocity))
      (0, (0, basisVec i)) (0, (0, basisVec j))
  simpa only [J, ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply,
    id_eq]
    using h

/-- The unit velocity Hessian depends continuously on the physical point. -/
theorem continuous_unitCutoffVelocityHessian :
    Continuous (fun Q : KineticPoint d =>
      sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity) := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (((hf.of_le (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h0 := (hc.comp (KineticPoint.homeomorphProd d).continuous).clm_apply
    (continuous_const (y := ((0, (0, basisVec i)) : ℝ × (Vec d × Vec d))))
  have h1 := h0.clm_apply (continuous_const
    (y := ((0, (0, basisVec j)) : ℝ × (Vec d × Vec d))))
  exact h1.congr (fun Q => (unitCutoffVelocitySlice_hessian hf Q i j).symm)

/-- The unit transport derivative depends continuously on the physical point. -/
theorem continuous_unitCutoffTransport :
    Continuous (fun Q : KineticPoint d =>
      fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0))) := by
  have h0 := ((hf.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
    (m := 1) (by norm_num)).continuous.comp (KineticPoint.homeomorphProd d).continuous
  exact h0.clm_apply
    (continuous_const.prodMk (continuous_velocity.prodMk continuous_const))
end

end

section
open Set MeasureTheory Parabolic
open scoped MatrixOrder
section
variable (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

/-- The unit jet expression is jointly continuous in point and matrix entries. -/
theorem continuous_unitCutoffJet :
    Continuous (fun z : KineticPoint d × Mat d =>
      fderiv ℝ f (KineticPoint.equivProd d z.1) (1, (z.1.velocity, 0)) -
        matrixContraction z.2 (sliceHessian (unitCutoffVelocitySlice f z.1) z.1.velocity)) := by
  have hD : Continuous (fun z : KineticPoint d × Mat d =>
      fderiv ℝ f (KineticPoint.equivProd d z.1) (1, (z.1.velocity, 0))) :=
    (continuous_unitCutoffTransport hf).comp continuous_fst
  apply hD.sub
  have hH : Continuous (fun z : KineticPoint d × Mat d =>
      sliceHessian (unitCutoffVelocitySlice f z.1) z.1.velocity) :=
    (continuous_unitCutoffVelocityHessian hf).comp continuous_fst
  unfold matrixContraction
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hH))

/-- Compact unit geometry gives a matrix-entry-uniform bound on the cutoff jet. -/
theorem exists_unitCutoffJet_bound (Lam : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Q ∈ closure
      (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1),
      ∀ B : Mat d, (∀ i j, |B i j| ≤ |Lam|) →
        |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
          matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ C₀ := by
  let K := closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
  let S : Set (Mat d) := {B | ∀ i j, B i j ∈ Icc (-|Lam|) |Lam|}
  have hK : IsCompact K := isCompact_closure_backwardCylinder _ 1 (by norm_num)
  have hS : IsCompact S :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  obtain ⟨M, hM⟩ := (hK.prod hS).exists_bound_of_continuousOn
    (continuous_unitCutoffJet hf).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun Q hQ B hB => ?_⟩
  have hBS : B ∈ S := fun i j => abs_le.mp (hB i j)
  exact (show |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
    matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ M by
      simpa using hM (Q, B) ⟨hQ, hBS⟩).trans (le_max_left _ _)

/-- Ellipticity and exact affine jets yield the source cutoff bound with uniform constants. -/
theorem exists_scaledUnitCutoff_operator_bound (Lam : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ lam : ℝ, 0 < lam →
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P₀ : KineticPoint d) (R ell : ℝ), 0 < R → 0 ≤ ell →
      ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
        |backwardOperator A (scaledUnitCutoff f P₀ R ell) P| ≤ C₀ * ell * (R ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_unitCutoffJet_bound hf Lam
  refine ⟨C₀, hC₀, fun lam hlam A hA P₀ R ell hR hell => ?_⟩
  have hQ := isOpen_backwardCylinder P₀ R hR
  filter_upwards [ae_restrict_mem hQ.measurableSet,
    ae_restrict_of_ae hA.2.2.1, ae_restrict_of_ae hA.2.2.2] with P hP hl hu
  have hunit : kineticAffineInverse P₀ R P ∈
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
    apply (kineticAffine_mem_cylinder P₀ _ hR).mp
    simpa only [kineticAffine_apply_inverse P₀ hR.ne' P] using hP
  have hB : ∀ i j, |fullKineticCoefficientAt A P i j| ≤ |Lam| :=
    fun i j =>
      (HypoellipticAleksandrov.abs_apply_le_of_loewner hlam hl hu i j).trans (le_abs_self Lam)
  have hb := hbound _ (subset_closure hunit) _ hB
  rw [scaledUnitCutoff_backwardOperator hf, abs_mul,
    abs_of_nonneg (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))]
  calc
    _ ≤ ell * (R ^ 2)⁻¹ * C₀ :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))
    _ = C₀ * ell * (R ^ 2)⁻¹ := by ring
end

end

section
open MeasureTheory Set Parabolic
open scoped ENNReal
/-- The full Borel coefficient and smooth jets give a measurable cutoff operator. -/
theorem measurable_scaledUnitCutoff_backwardOperator
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {A : FullKineticCoefficient d}
    (hA : Measurable (fullKineticCoefficientAt A))
    (P₀ : KineticPoint d) (R ell : ℝ) :
    Measurable (backwardOperator A (scaledUnitCutoff f P₀ R ell)) := by
  have hT := ((continuous_unitCutoffTransport hf).comp
    (continuous_kineticAffineInverse P₀ R)).measurable
  have hH := ((continuous_unitCutoffVelocityHessian hf).comp
    (continuous_kineticAffineInverse P₀ R)).measurable
  have hC : Measurable (fun P => matrixContraction (fullKineticCoefficientAt A P)
      (sliceHessian (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
        (kineticAffineInverse P₀ R P).velocity)) := by
    unfold matrixContraction
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH))
  have h := (measurable_const (a := ell * (R ^ 2)⁻¹)).mul (hT.sub hC)
  convert h using 1
  funext P
  exact scaledUnitCutoff_backwardOperator hf A P₀ P R ell

/-- Smooth tests with a measurable operator have measurable localized sources on open sets. -/
theorem localizedSource_aestronglyMeasurable {d : ℕ} (A : FullKineticCoefficient d)
    {psi u : KineticPoint d → ℝ} {Q : Set (KineticPoint d)} (hQ : IsOpen Q)
    (hpsi : ContinuousOn psi Q) (hu : ContinuousOn u Q)
    (hop : Measurable (backwardOperator A psi)) :
    AEStronglyMeasurable (localizedSource A psi u) (volume.restrict Q) := by
  have hE : MeasurableSet (Q ∩ {P | u P < psi P}) := by
    simpa only [Set.preimage, mem_Ioi, Pi.sub_apply, sub_pos] using
      ((hpsi.sub hu).isOpen_inter_preimage hQ (isOpen_Ioi (a := 0))).measurableSet
  have hm : AEStronglyMeasurable
      ((Q ∩ {P | u P < psi P}).indicator
        (fun P => max (backwardOperator A psi P) 0)) volume :=
    ((hop.max measurable_const).aestronglyMeasurable).indicator hE
  apply hm.restrict.congr
  filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
  simp only [localizedSource, indicator, mem_inter_iff, mem_ofPred_eq, hP, true_and]
end

section
open Set MeasureTheory
open scoped ENNReal
/-- A bounded localized positive source is controlled by the strict-sublevel volume. -/
theorem localizedSource_norm_le_sublevel_volume {d : ℕ} (A : FullKineticCoefficient d)
    {psi u : KineticPoint d → ℝ} {Q : Set (KineticPoint d)} (hQ : IsOpen Q)
    (hQfinite : volume Q ≠ ⊤) (hpsi : ContinuousOn psi Q) (hu : ContinuousOn u Q)
    (hopm : Measurable (backwardOperator A psi)) (ell B p : ℝ)
    (hB : 0 ≤ B) (hp : 1 ≤ p) (hlevel : ∀ P ∈ Q, psi P ≤ ell)
    (hop : ∀ᵐ P ∂(volume.restrict Q), |backwardOperator A psi P| ≤ B) :
    (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p) (volume.restrict Q)).toReal ≤
      B * (volume ({P | u P < ell} ∩ Q)).toReal ^ (1 / p) := by
  let E := {P | u P < ell} ∩ Q
  have hE : MeasurableSet E := by
    simpa only [E, Set.preimage, mem_Iio, inter_comm] using
      (hu.isOpen_inter_preimage hQ (isOpen_Iio (a := ell))).measurableSet
  have hm := localizedSource_aestronglyMeasurable A hQ hpsi hu hopm
  have hbound : ∀ᵐ P ∂(volume.restrict Q),
      ‖localizedSource A psi u P‖ ≤ ‖E.indicator (fun _ => B) P‖ := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hop] with P hP hb
    by_cases hs : u P < psi P
    · have hPE : P ∈ E := ⟨hs.trans_le (hlevel P hP), hP⟩
      rw [indicator_of_mem hPE]
      simp only [localizedSource, indicator, mem_ofPred_eq, hs, ite_true, Real.norm_eq_abs,
        abs_of_nonneg hB, abs_of_nonneg (le_max_right (backwardOperator A psi P) 0)]
      exact max_le ((le_abs_self _).trans hb) hB
    · simp only [localizedSource, indicator, mem_ofPred_eq, hs, ite_false, norm_zero]
      exact norm_nonneg _
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hnorm := eLpNorm_mono_ae (p := ENNReal.ofReal p) hm hbound
  rw [eLpNorm_indicator_const hE.nullMeasurableSet
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at hnorm
  have hmeasure : (volume.restrict Q) E = volume E := by
    rw [Measure.restrict_apply hE, inter_eq_left.mpr inter_subset_right]
  rw [hmeasure, ENNReal.toReal_ofReal hp0.le] at hnorm
  have hEfinite : volume E ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right hQfinite
  have hright : ‖B‖ₑ * volume E ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg
      (one_div_nonneg.mpr hp0.le) hEfinite)
  have hreal := ENNReal.toReal_mono hright hnorm
  simpa only [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB,
    ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow] using hreal
end

section
open Set MeasureTheory
/-- The source near-full estimate, with the nonnegative constant needed by its threshold. -/
theorem near_full_with_nonneg_constant (d : ℕ) (Lam p C_A : ℝ) (hp : 1 ≤ p) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Lam →
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P₀ : KineticPoint d) (R ell eta : ℝ),
        0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
      ∀ O : Set (KineticPoint d), IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
  obtain ⟨f, hf, hrange, hcap, _, hsupport⟩ := exists_unit_cutoff d
  obtain ⟨C₀, hC₀, hop⟩ := exists_scaledUnitCutoff_operator_bound hf Lam
  let V := (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal
  let C₁ := max C_A 0 * C₀ * V ^ (1 / p)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hCA : 0 ≤ max C_A 0 := le_max_right _ _
  refine ⟨C₁, mul_nonneg (mul_nonneg hCA hC₀) (Real.rpow_nonneg hV _), ?_⟩
  intro lam hlam hLam A hA P₀ R ell eta hR hell heta heta1 O hO hQO u hu0 hu hdensity P hP
  let Q := backwardCylinder P₀ R
  let psi := scaledUnitCutoff f P₀ R ell
  have hQU := subset_closure.trans hQO
  have hEll : 0 < lam ∧ lam ≤ Lam := ⟨hlam, hLam⟩
  have hEta : eta ∈ Ioo (0 : ℝ) 1 := ⟨heta, heta1⟩
  have hB :=
    mul_nonneg (mul_nonneg hC₀ hell) (inv_nonneg.mpr (sq_nonneg R))
  have hopQ := hop lam hEll.1 A hA P₀ R ell hR hell
  have hsmooth := scaledUnitCutoff_isSmoothNear hf P₀ R ell (closure Q)
  have hpsi := hsmooth.continuousOn
  have huQ := hu.1.mono hQU
  have hnorm := localizedSource_norm_le_sublevel_volume A
    (isOpen_backwardCylinder P₀ R hR) (volume_backwardCylinder_lt_top P₀ hR).ne
    (hpsi.mono subset_closure) huQ
    (measurable_scaledUnitCutoff_backwardOperator hf hA.1 P₀ R ell)
    ell (C₀ * ell * (R ^ 2)⁻¹) p hB hp
    (fun T _ => (scaledUnitCutoff_bounds hrange P₀ R ell hell T).2) hopQ
  have hdens := near_full_sublevel_volume hO hu.1 P₀ hR hQU ell eta hdensity
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hdens
    (one_div_nonneg.mpr hp0.le)
  have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left hrpow hB)
  rw [volume_backwardCylinder_toReal P₀ hR,
    Real.mul_rpow hEta.1.le (mul_nonneg (pow_pos hR _).le hV),
    Real.mul_rpow (pow_pos hR _).le hV] at hnorm'
  have hscale := near_full_radius_cancellation d hR p
  have hmul : max C_A 0 * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
      (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p) (volume.restrict Q)).toReal ≤
        C₁ * eta ^ (1 / p) * ell := by
    calc
      _ ≤ max C_A 0 * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
          (C₀ * ell * (R ^ 2)⁻¹ *
            (eta ^ (1 / p) * ((R ^ (4 * d + 2)) ^ (1 / p) * V ^ (1 / p)))) :=
        mul_le_mul_of_nonneg_left hnorm' (mul_nonneg hCA (Real.rpow_nonneg hR.le _))
      _ = C₁ * eta ^ (1 / p) * ell := by
        calc
          _ = (max C_A 0 * C₀ * V ^ (1 / p)) * eta ^ (1 / p) * ell *
              (R ^ (2 - (4 * (d : ℝ) + 2) / p) * (R ^ 2)⁻¹ *
                (R ^ (4 * d + 2)) ^ (1 / p)) := by ring
          _ = _ := by rw [hscale, mul_one]
  have hboundary : sSup ((fun T => max (psi T - u T) 0) '' kineticBoundary P₀ R) ≤ 0 := by
    apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
    rintro _ ⟨T, hT, rfl⟩
    have hz := scaledUnitCutoff_boundary_eq_zero hsupport P₀ hR ell hT
    have hn := hu0 T (hQO hT.1)
    change max (scaledUnitCutoff f P₀ R ell T - u T) 0 ≤ 0
    rw [hz, zero_sub]
    exact max_le (neg_nonpos.mpr hn) le_rfl
  have hPunit : P ∈ Q := by
    obtain ⟨T, hT, rfl⟩ := hP
    exact (kineticAffine_mem_cylinder P₀ T hR).mpr
      ((cap_compact_inside d).2 (subset_closure hT))
  have hbounded := (isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.sub (hu.1.mono hQO))
  have hpoint := (le_csSup hbounded (mem_image_of_mem (fun T => psi T - u T)
    (subset_closure hPunit))).trans (hu.nonnegative_constant.2 P₀ R hR hQO psi hsmooth)
  have hplateau : psi P = ell := scaledUnitCutoff_eq_level hcap P₀ hR ell hP
  rw [hplateau] at hpoint
  change ell - u P ≤ _ at hpoint
  have hlast := hpoint.trans (add_le_add hboundary hmul)
  simp only [zero_add] at hlast
  linarith only [hlast]

/-- The exact source near-full conditions, with its constant fixed before ellipticity data. -/
theorem near_full (d : ℕ) (hd : 1 ≤ d) (Lam p C_A : ℝ) (hp : 1 ≤ p) :
    ∃ C₁ : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ Lam →
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P₀ : KineticPoint d) (R ell eta : ℝ),
        0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
      ∀ O : Set (KineticPoint d), IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨C₁, _, hC₁⟩ := near_full_with_nonneg_constant (n + 1) Lam p C_A hp
    exact ⟨C₁, hC₁⟩
end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
