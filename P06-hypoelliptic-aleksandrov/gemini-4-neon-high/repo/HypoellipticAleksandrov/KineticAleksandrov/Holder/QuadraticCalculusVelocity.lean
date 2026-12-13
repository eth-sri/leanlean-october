module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE

variable {d : ℕ} {u : KineticPoint d → ℝ} {E : Set (KineticPoint d)}

section
open Set
/-- Values on a bounded image lie below its real supremum. -/
theorem le_sup_values (hE : BddAbove (u '' E)) {P : KineticPoint d}
    (hP : P ∈ E) : u P ≤ sSup (u '' E) := le_csSup hE (mem_image_of_mem u hP)

/-- Values on a bounded image lie above its real infimum. -/
theorem inf_values_le (hE : BddBelow (u '' E)) {P : KineticPoint d}
    (hP : P ∈ E) : sInf (u '' E) ≤ u P := csInf_le hE (mem_image_of_mem u hP)

/-- Nonempty bounded value sets have nonnegative oscillation. -/
theorem oscillationOn_nonneg (hne : E.Nonempty)
    (hab : BddAbove (u '' E)) (hbb : BddBelow (u '' E)) : 0 ≤ oscillationOn u E := by
  obtain ⟨P, hP⟩ := hne
  exact sub_nonneg.mpr ((inf_values_le hbb hP).trans (le_sup_values hab hP))

/-- Any difference of values is controlled by the literal oscillation. -/
theorem abs_sub_le_oscillationOn (hab : BddAbove (u '' E)) (hbb : BddBelow (u '' E))
    {P Q : KineticPoint d} (hP : P ∈ E) (hQ : Q ∈ E) :
    |u P - u Q| ≤ oscillationOn u E := by
  rw [abs_le, oscillationOn]
  constructor
  · linarith only [le_sup_values hab hQ, inf_values_le hbb hP]
  · exact sub_le_sub (le_sup_values hab hP) (inf_values_le hbb hQ)

/-- Passing to a smaller nonempty set cannot increase finite oscillation. -/
theorem oscillationOn_mono {d : ℕ} {u : KineticPoint d → ℝ}
    {E F : Set (KineticPoint d)} (hne : E.Nonempty) (hEF : E ⊆ F)
    (hab : BddAbove (u '' F)) (hbb : BddBelow (u '' F)) :
    oscillationOn u E ≤ oscillationOn u F := by
  exact sub_le_sub (csSup_le_csSup hab (hne.image u) (image_mono hEF))
    (csInf_le_csInf hbb (hne.image u) (image_mono hEF))

/-- Uniform upper and lower bounds control the real oscillation. -/
theorem oscillationOn_le (hne : E.Nonempty) {a b : ℝ}
    (hlo : ∀ P ∈ E, a ≤ u P) (hhi : ∀ P ∈ E, u P ≤ b) :
    oscillationOn u E ≤ b - a := by
  apply sub_le_sub
  · exact csSup_le (hne.image u) (by rintro _ ⟨P, hP, rfl⟩; exact hhi P hP)
  · exact le_csInf (hne.image u) (by rintro _ ⟨P, hP, rfl⟩; exact hlo P hP)

/-- Compact closures and continuity provide both boundedness conditions. -/
theorem bounded_values_of_compact (hE : IsCompact E) (hu : ContinuousOn u E) :
    BddAbove (u '' E) ∧ BddBelow (u '' E) :=
  ⟨hE.bddAbove_image hu, hE.bddBelow_image hu⟩

/-- Positive affine transformations transport a finite real supremum exactly. -/
theorem sup_values_pos_affine (hne : E.Nonempty) (hab : BddAbove (u '' E))
    (a b : ℝ) (ha : 0 < a) :
    sSup ((fun P => a * u P + b) '' E) = a * sSup (u '' E) + b := by
  have h := ((OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)).map_csSup'
    (hne.image u) hab
  simpa only [OrderIso.trans_apply, OrderIso.mulLeft₀_apply, OrderIso.addRight_apply,
    image_image, Function.comp_def] using h.symm

/-- Continuity preserves the upper value bound on the closure. -/
theorem closure_values_le_sup (hu : ContinuousOn u (closure E))
    (hab : BddAbove (u '' E)) {P : KineticPoint d} (hP : P ∈ closure E) :
    u P ≤ sSup (u '' E) := by
  have hsub : u '' E ⊆ Iic (sSup (u '' E)) := fun _ hv => le_csSup hab hv
  exact (closure_minimal hsub isClosed_Iic) (hu.image_closure (mem_image_of_mem u hP))

/-- Continuity preserves the lower value bound on the closure. -/
theorem inf_le_closure_values (hu : ContinuousOn u (closure E))
    (hbb : BddBelow (u '' E)) {P : KineticPoint d} (hP : P ∈ closure E) :
    sInf (u '' E) ≤ u P := by
  have hsub : u '' E ⊆ Ici (sInf (u '' E)) := fun _ hv => csInf_le hbb hv
  exact (closure_minimal hsub isClosed_Ici) (hu.image_closure (mem_image_of_mem u hP))

/-- Compact closure and continuity make closure oscillation equal open-set oscillation. -/
theorem oscillationOn_closure (hne : E.Nonempty) (hE : IsCompact (closure E))
    (hu : ContinuousOn u (closure E)) : oscillationOn u (closure E) = oscillationOn u E := by
  have hab := hE.bddAbove_image hu
  have hbb := hE.bddBelow_image hu
  have habe := hab.mono (image_mono subset_closure)
  have hbbe := hbb.mono (image_mono subset_closure)
  have hs : sSup (u '' closure E) = sSup (u '' E) := by
    apply le_antisymm
    · apply csSup_le ((hne.mono subset_closure).image u)
      rintro _ ⟨P, hP, rfl⟩
      exact closure_values_le_sup hu habe hP
    · exact csSup_le_csSup hab (hne.image u) (image_mono subset_closure)
  have hi : sInf (u '' closure E) = sInf (u '' E) := by
    apply le_antisymm
    · exact csInf_le_csInf hbb (hne.image u) (image_mono subset_closure)
    · apply le_csInf ((hne.mono subset_closure).image u)
      rintro _ ⟨P, hP, rfl⟩
      exact inf_le_closure_values hu hbbe hP
  simp only [oscillationOn, hs, hi]
end

section
open Matrix
open scoped BigOperators MatrixOrder
section
variable {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
include M

/-- Evaluation of a symmetric scalar block matrix on native Euclidean position and velocity. -/
def blockQuadratic (y V : Vec d) : ℝ :=
  M 0 0 * vecDot y y + 2 * M 0 1 * vecDot y V + M 1 1 * vecDot V V

/-- Block evaluation is the sum of its literal two-dimensional coordinate evaluations. -/
theorem blockQuadratic_eq_sum
    (hM : M.IsSymm) (y V : Vec d) :
    blockQuadratic M y V = ∑ i, dotProduct ![y i, V i] (M.mulVec ![y i, V i]) := by
  have h10 := hM.apply 0 1
  unfold blockQuadratic vecDot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h10]
  ring

end

/-- Scalar block Loewner order gives the actual native Euclidean quadratic order. -/
theorem blockQuadratic_mono {d : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A ≤ B) (y V : Vec d) :
    blockQuadratic A y V ≤ blockQuadratic B y V := by
  rw [blockQuadratic_eq_sum A hA, blockQuadratic_eq_sum B hB]
  apply Finset.sum_le_sum
  intro i _
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg ![y i, V i]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hp
  exact sub_nonneg.mp hp

/-- Positive definite block matrices have nonnegative native quadratic evaluations. -/
theorem blockQuadratic_nonneg {d : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (y V : Vec d) : 0 ≤ blockQuadratic M y V := by
  rw [blockQuadratic_eq_sum M hM.isHermitian.isSymm]
  exact Finset.sum_nonneg fun i _ => by
    simpa using hM.dotProduct_mulVec_nonneg ![y i, V i]

/-- Inversion reverses the exact scalar block Loewner order on the definite cone. -/
theorem covariance_inv_antitone {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let X := B⁻¹ - A⁻¹
  have hX : Xᴴ = X := by
    dsimp only [X]
    rw [Matrix.conjTranspose_sub, hB.inv.isHermitian, hA.inv.isHermitian]
  have hBinv := hB.inv.isHermitian
  have hp := (hA.posSemidef.conjTranspose_mul_mul_same X).add
    ((Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same B⁻¹)
  rw [hX, hBinv] at hp
  have ha := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hb := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have he : X * A * X + B⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    simp only [X, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv A ha,
      Matrix.nonsing_inv_mul_cancel_left A _ ha, Matrix.mul_nonsing_inv B hb,
      Matrix.mul_one]
    abel_nf
  exact Matrix.le_iff.mpr (he ▸ hp)

section
variable {d : ℕ}

/-- The actual physical covariance quadratic is nonnegative on the source cutoff strip. -/
theorem qform_nonneg {lam h sigma : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ sigma) (y V : Vec d) : 0 ≤ qform lam h sigma y V :=
  blockQuadratic_nonneg (posDef_gramian hlam hh hs).inv.posSemidef y V

/-- Native block evaluation commutes with scalar multiplication. -/
theorem blockQuadratic_smul (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (y V : Vec d) : blockQuadratic (c • M) y V = c * blockQuadratic M y V := by
  unfold blockQuadratic
  simp
  ring

/-- Evaluation of the identity is the sum of the two native squared Euclidean norms. -/
theorem blockQuadratic_one (y V : Vec d) :
    blockQuadratic (1 : Matrix (Fin 2) (Fin 2) ℝ) y V =
      vecNormSq y + vecNormSq V := by
  simp [blockQuadratic, vecNormSq]
end

end

section
open scoped BigOperators
section
variable {d : ℕ}

/-- Scalar representation of the covariance quadratic form. -/
theorem qform_eq_scalar (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    qform lam h s y V =
      (covarianceVV lam h s * vecDot y y -
        2 * covarianceXV lam h s * vecDot y V +
        covarianceXX lam h s * vecDot V V) / covarianceDet lam h s := by
  unfold qform
  rw [gramian_inv_blocks lam hh]
  simp
  ring

/-- Scalar representation of the velocity component of inverse covariance. -/
theorem pform_eq_scalar (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    pform lam h s y V =
      (-covarianceXV lam h s / covarianceDet lam h s) • y +
        (covarianceXX lam h s / covarianceDet lam h s) • V := by
  unfold pform
  rw [gramian_inv_blocks lam hh]
  simp

/-- Bilinearity of the explicit native Euclidean dot product under scalar multiplication. -/
theorem vecDot_smul_smul (a b : ℝ) (y V : Vec d) :
    vecDot (a • y) (b • V) = a * b * vecDot y V := by
  unfold vecDot
  simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Squared Euclidean norm of the inverse velocity component. -/
theorem vecNormSq_pform (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    vecNormSq (pform lam h s y V) =
      (covarianceXV lam h s ^ 2 * vecDot y y -
        2 * covarianceXV lam h s * covarianceXX lam h s * vecDot y V +
        covarianceXX lam h s ^ 2 * vecDot V V) / covarianceDet lam h s ^ 2 := by
  rw [pform_eq_scalar lam hh, vecNormSq_add_expand,
    vecNormSq_smul, vecNormSq_smul, vecDot_smul_smul]
  unfold vecNormSq
  ring

/-- Derivative of a native dot product along a position line. -/
theorem hasDerivAt_vecDot_line (y V W : Vec d) (r : ℝ) :
    HasDerivAt (fun t => vecDot (y + t • V) W) (vecDot V W) r := by
  have hp := HasDerivAt.sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    (((hasDerivAt_id r).mul_const (V i)).const_add (y i)).mul_const (W i))
  convert hp using 1
  · funext t
    simp [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [vecDot]

/-- Derivative of the squared native norm along a position line. -/
theorem hasDerivAt_vecDot_line_self (y V : Vec d) (r : ℝ) :
    HasDerivAt (fun t => vecDot (y + t • V) (y + t • V))
      (2 * vecDot V (y + r • V)) r := by
  have hp := HasDerivAt.sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    ((((hasDerivAt_id r).mul_const (V i)).const_add (y i)).pow 2))
  convert hp using 1
  · funext t
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.pow_apply, id_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [vecDot, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Time derivative of the physical covariance quadratic form. -/
theorem hasDerivAt_qform_time {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s) (y V : Vec d) :
    HasDerivAt (fun t => qform lam h t y V)
      (((lam * vecDot y y - 2 * covarianceVV lam h s * vecDot y V +
          2 * covarianceXV lam h s * vecDot V V) * covarianceDet lam h s -
        (covarianceVV lam h s * vecDot y y -
          2 * covarianceXV lam h s * vecDot y V +
          covarianceXX lam h s * vecDot V V) * (lam * covarianceXX lam h s)) /
        covarianceDet lam h s ^ 2) s := by
  have hn := (((hasDerivAt_covarianceVV lam h s).mul_const (vecDot y y)).sub
    ((hasDerivAt_covarianceXV lam h s).const_mul (2 * vecDot y V))).add
    ((hasDerivAt_covarianceXX lam h s).mul_const (vecDot V V))
  have hp := hn.div (hasDerivAt_covarianceDet lam h s) (covarianceDet_pos hlam hh hs).ne'
  convert hp using 1
  · funext t
    rw [qform_eq_scalar lam hh]
    congr 1
    simp
    ring
  · simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- Position transport derivative of the covariance quadratic form. -/
theorem hasDerivAt_qform_transport (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ) (y V : Vec d) :
    HasDerivAt (fun (r : ℝ) => qform lam h s (y + r • V) V)
      ((2 * covarianceVV lam h s * vecDot V y -
        2 * covarianceXV lam h s * vecDot V V) / covarianceDet lam h s) 0 := by
  have hp := (((hasDerivAt_vecDot_line_self y V 0).const_mul
    (covarianceVV lam h s)).sub ((hasDerivAt_vecDot_line y V V 0).const_mul
    (2 * covarianceXV lam h s))).add (hasDerivAt_const 0
      (covarianceXX lam h s * vecDot V V))
  have hd := hp.div_const (covarianceDet lam h s)
  convert hd using 1
  · funext r
    rw [qform_eq_scalar lam hh]
    congr 1
  · simp only [zero_smul, add_zero]
    ring

/-- The time and transport terms cancel, leaving exactly the velocity diffusion square. -/
theorem quadratic_transport_identity
    (lam h sigma : ℝ) (hlam : 0 < lam) (hh : 0 < h)
    (hsigma : -(h / 128) < sigma) (y V : Vec d) :
    deriv (fun s => qform lam h s y V) sigma +
      deriv (fun (r : ℝ) => qform lam h sigma (y + r • V) V) 0 =
        -lam * vecNormSq (pform lam h sigma y V) := by
  rw [(hasDerivAt_qform_time hlam hh hsigma.le y V).deriv,
    (hasDerivAt_qform_transport lam hh sigma y V).deriv, vecNormSq_pform lam hh]
  rw [vecDot_comm V y]
  have hd := (covarianceDet_pos hlam hh hsigma.le).ne'
  field_simp
  unfold covarianceDet
  ring
end

end

/-- A source-compatible cutoff, zero through `-1/128` and one from zero onward. -/
def barrierCutoff (theta : ℝ) : ℝ := Real.smoothTransition (128 * theta + 1)

/-- The internally chosen barrier cutoff is infinitely differentiable. -/
theorem contDiff_barrierCutoff : ContDiff ℝ (⊤ : ℕ∞) barrierCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)

/-- The barrier cutoff has values in the closed unit interval. -/
theorem barrierCutoff_bounds (theta : ℝ) : 0 ≤ barrierCutoff theta ∧ barrierCutoff theta ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The barrier cutoff vanishes throughout the left cutoff region. -/
theorem barrierCutoff_zero {theta : ℝ} (htheta : theta ≤ -(1 / 128 : ℝ)) :
    barrierCutoff theta = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [htheta])

/-- The barrier cutoff is exactly one on all nonnegative times. -/
theorem barrierCutoff_one {theta : ℝ} (htheta : 0 ≤ theta) : barrierCutoff theta = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [htheta])

/-- The source damping coefficient, fixed before the block and amplitude. -/
def Xi (d : ℕ) (lam Lam H h : ℝ) : ℝ :=
  2 * Lam * (128 * (d : ℝ) / lam) / h + 2 * H ^ 2 / (3 * lam)

/-- The raw quadratic form is smooth at every point of the positive-definite strip. -/
theorem contDiffAt_qform_raw {d : ℕ} {lam h s : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s) (y V : Vec d) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun Q : ℝ × (Vec d × Vec d) => qform lam h Q.1 Q.2.1 Q.2.2)
      (s, (y, V)) := by
  have heq : (fun Q : ℝ × (Vec d × Vec d) =>
      qform lam h Q.1 Q.2.1 Q.2.2) =
      (fun Q => (covarianceVV lam h Q.1 * vecDot Q.2.1 Q.2.1 -
        2 * covarianceXV lam h Q.1 * vecDot Q.2.1 Q.2.2 +
        covarianceXX lam h Q.1 * vecDot Q.2.2 Q.2.2) / covarianceDet lam h Q.1) := by
    funext Q
    exact qform_eq_scalar lam hh _ _ _
  rw [heq]
  apply ContDiffAt.div
  · unfold covarianceVV covarianceXV covarianceXX vecDot
    fun_prop
  · unfold covarianceDet covarianceVV covarianceXV covarianceXX
    fun_prop
  · exact (covarianceDet_pos hlam hh hs).ne'

section
open Matrix
open scoped MatrixOrder
/-- The physical dilation inverse is the literal reciprocal diagonal. -/
theorem covarianceDilation_inv {h : ℝ} (hh : 0 < h) :
    (covarianceDilation h)⁻¹ =
      !![(h ^ (3 / 2 : ℝ))⁻¹, 0; 0, (h ^ (1 / 2 : ℝ))⁻¹] := by
  have h3 := (Real.rpow_pos_of_pos hh (3 / 2 : ℝ)).ne'
  have h1 := (Real.rpow_pos_of_pos hh ((2 : ℝ)⁻¹)).ne'
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.smul_apply, h3]
  field_simp [h1]

/-- The source quadratic is exactly the dimensionless inverse quadratic at scaled coordinates. -/
theorem qform_eq_dimensionless {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (sigma : ℝ) (y V : Vec d) :
    qform lam h sigma y V = blockQuadratic (ghat lam (sigma / h))⁻¹
      ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V) := by
  unfold qform gramian
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, covarianceDilation_inv hh]
  unfold blockQuadratic
  rw [vecDot_smul_smul, vecDot_smul_smul, vecDot_smul_smul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Scalar multiplication of a definite block inverse has the expected reciprocal factor. -/
theorem covariance_inv_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let u := Units.mk0 c hc.ne'
  have hu : (u : ℝ) = c := rfl
  have h := Matrix.inv_smul' M u (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  simpa only [Units.smul_def, hu, Units.val_inv_eq_inv_val] using h

/-- Multiplying the inverse of a positive scalar identity cancels that scalar. -/
theorem covariance_scalar_one_inv {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa only [inv_one] using covariance_inv_smul Matrix.PosDef.one hc

section
variable {d : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c)
include hM hc

/-- A positive scalar covariance upper bound gives the exact inverse quadratic lower bound. -/
theorem blockQuadratic_inv_lower
    (hu : M ≤ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (y V : Vec d) :
    vecNormSq y + vecNormSq V ≤ c * blockQuadratic M⁻¹ y V := by
  have hscalar : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hi := covariance_inv_antitone hM hscalar hu
  have he := blockQuadratic_mono (hscalar.inv.isHermitian.isSymm)
    (hM.inv.isHermitian.isSymm) hi y V
  rw [covariance_scalar_one_inv hc, blockQuadratic_smul, blockQuadratic_one] at he
  have hm := mul_le_mul_of_nonneg_left he hc.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using hm

/-- A positive scalar covariance lower bound gives the exact inverse quadratic upper bound. -/
theorem blockQuadratic_inv_upper
    (hl : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M) (y V : Vec d) :
    blockQuadratic M⁻¹ y V ≤ c⁻¹ * (vecNormSq y + vecNormSq V) := by
  have hscalar : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hi := covariance_inv_antitone hscalar hM hl
  have he := blockQuadratic_mono hM.inv.isHermitian.isSymm hscalar.inv.isHermitian.isSymm hi y V
  rw [covariance_scalar_one_inv hc, blockQuadratic_smul, blockQuadratic_one] at he
  exact he

end

section
variable {d : ℕ}

/-- The upper covariance bound controls the native squared size of scaled position and velocity. -/
theorem qform_scaled_normSq_le {lam h sigma : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ sigma) (ht : |sigma / h| ≤ 1)
    (y V : Vec d) :
    vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
      vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ 2 * lam * qform lam h sigma y V := by
  have hstrip : -(1 / 128 : ℝ) ≤ sigma / h := by
    apply (le_div_iff₀ hh).mpr
    linarith only [hs]
  rw [qform_eq_dimensionless lam hh]
  exact blockQuadratic_inv_lower (posDef_ghat hlam hstrip) (mul_pos (by norm_num) hlam)
    (ghat_upper hlam ht) _ _

/-- The endpoint covariance lower bound has the exact source constant sixteen. -/
theorem qform_endpoint_upper {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (y V : Vec d) :
    qform lam h h y V ≤ (16 / lam) *
      (vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
        vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V)) := by
  rw [qform_eq_dimensionless lam hh, div_self hh.ne']
  have he := blockQuadratic_inv_upper (posDef_ghat hlam (show -(1 / 128 : ℝ) ≤ 1 by norm_num))
    (show 0 < lam / 16 by positivity) (ghat_one_lower hlam)
    ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V)
  convert he using 1
  field_simp

/-- The source covariance overlap gives the same quadratic contraction in physical coordinates. -/
theorem qform_overlap {lam h sigma : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs0 : -(h / 128) ≤ sigma) (hs1 : sigma ≤ 0) (y V : Vec d) :
    qform lam h (sigma + h) y V ≤ (13 / 50 : ℝ) * qform lam h sigma y V := by
  have ht0 : -(1 / 128 : ℝ) ≤ sigma / h := by
    apply (le_div_iff₀ hh).mpr
    linarith only [hs0]
  have ht1 := div_nonpos_of_nonpos_of_nonneg hs1 hh.le
  have hn : -(1 / 128 : ℝ) ≤ sigma / h + 1 := by linarith only [ht0]
  have hM := posDef_ghat hlam ht0
  have hN := posDef_ghat hlam hn
  have hc : (0 : ℝ) < 13 / 50 := by norm_num
  have hscaled := hN.smul hc
  have hi := covariance_inv_antitone hM hscaled (ghat_overlap hlam ht0 ht1)
  have he := blockQuadratic_mono hscaled.inv.isHermitian.isSymm hM.inv.isHermitian.isSymm hi
    ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V)
  rw [covariance_inv_smul hN hc, blockQuadratic_smul] at he
  have hm := mul_le_mul_of_nonneg_left he hc.le
  simp only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hm
  rw [qform_eq_dimensionless lam hh, qform_eq_dimensionless lam hh]
  have ht : (sigma + h) / h = sigma / h + 1 := by field_simp
  rw [ht]
  exact hm
end

end

/-- Cancelling a positive spatial scale preserves the Euclidean endpoint allowance. -/
theorem endpoint_scaled_norm_le {d : ℕ} {a C : ℝ} (ha : 0 < a)
    (y : Vec d) (hy : vecEuclideanNorm y ≤ C * a) :
    vecEuclideanNorm (a⁻¹ • y) ≤ C := by
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)]
  have he := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)
  have heq : a⁻¹ * (C * a) = C := by field_simp
  exact he.trans_eq heq

/-- The source one-eighth endpoint allowance gives q_h at most L squared over two. -/
theorem qform_endpoint_half {d : ℕ} {lam h L : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hL : 0 ≤ L) (y V : Vec d)
    (hy : vecEuclideanNorm y ≤ (L * Real.sqrt lam / 8) * h ^ (3 / 2 : ℝ))
    (hV : vecEuclideanNorm V ≤ (L * Real.sqrt lam / 8) * Real.sqrt h) :
    qform lam h h y V ≤ L ^ 2 / 2 := by
  let C := L * Real.sqrt lam / 8
  have hC : 0 ≤ C := by positivity
  have hy' := endpoint_scaled_norm_le (Real.rpow_pos_of_pos hh (3 / 2 : ℝ)) y hy
  have hV' := endpoint_scaled_norm_le (Real.sqrt_pos.mpr hh) V hV
  rw [Real.sqrt_eq_rpow] at hV'
  have hysq := (sq_le_sq₀ (vecEuclideanNorm_nonneg _) hC).mpr hy'
  have hVsq := (sq_le_sq₀ (vecEuclideanNorm_nonneg _) hC).mpr hV'
  rw [vecEuclideanNorm_sq] at hysq hVsq
  have he := qform_endpoint_upper hlam hh y V
  have hn : vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
      vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ 2 * C ^ 2 := by
    linarith
  apply he.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
  have hl := hlam.ne'
  field_simp
  nlinarith

section
open HypoellipticAleksandrov.Parabolic
open scoped BigOperators
section
variable {d : ℕ}

/-- Explicit classical gradient of a scalar Euclidean quadratic with a linear term. -/
theorem classicalGradient_velocity_quadratic (C b c : ℝ) (y W : Vec d) :
    classicalGradient (fun V => C + 2 * b * vecDot y V + c * vecDot V V) W =
      (2 * b) • y + (2 * c) • W := by
  have hl := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i W).const_mul (y i))
  have hq := HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i W).pow 2)
  have hp := ((hasFDerivAt_const C W).add (hl.const_mul (2 * b))).add (hq.const_mul c)
  have heq : (fun V => C + 2 * b * vecDot y V + c * vecDot V V) =
      (fun V => C + 2 * b * (∑ i, y i * V i) + c * (∑ i, (V i) ^ 2)) := by
    funext V
    unfold vecDot
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  ext i
  unfold classicalGradient
  change HasFDerivAt (fun V : Vec d =>
    C + 2 * b * (∑ j, y j * V j) + c * (∑ j, (V j) ^ 2)) _ W at hp
  rw [hp.fderiv]
  simp [basisVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The velocity gradient is twice the velocity component of inverse covariance. -/
theorem kineticVelocityGradient_qform (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (sigma : ℝ) (y V : Vec d) :
    kineticVelocityGradient
      (fun P : KineticPoint d => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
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
  simp [Pi.smul_apply, smul_eq_mul]
  ring

/-- The velocity Hessian is twice the velocity block of inverse covariance. -/
theorem kineticVelocityHessian_qform (lam : ℝ) {h : ℝ}
    (sigma : ℝ) (y V : Vec d) :
    kineticVelocityHessian
      (fun P : KineticPoint d => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
      (2 * (gramian lam h sigma)⁻¹ 1 1) • (1 : Mat d) := by
  have hg : (fun W => classicalGradient (fun U => qform lam h sigma y U) W) =
      (fun W => (2 * (gramian lam h sigma)⁻¹ 0 1) • y +
        (2 * (gramian lam h sigma)⁻¹ 1 1) • W) := by
    funext W
    exact classicalGradient_velocity_quadratic
      ((gramian lam h sigma)⁻¹ 0 0 * vecDot y y)
      ((gramian lam h sigma)⁻¹ 0 1) ((gramian lam h sigma)⁻¹ 1 1) y W
  unfold kineticVelocityHessian
  rw [hg]
  have hp := (hasFDerivAt_id (𝕜 := ℝ) V).const_smul
    (2 * (gramian lam h sigma)⁻¹ 1 1)
  have hd := hp.const_add ((2 * (gramian lam h sigma)⁻¹ 0 1) • y)
  have hder : fderiv ℝ (fun W => (2 * (gramian lam h sigma)⁻¹ 0 1) • y +
      (2 * (gramian lam h sigma)⁻¹ 1 1) • W) V =
      (2 * (gramian lam h sigma)⁻¹ 1 1) • ContinuousLinearMap.id ℝ (Vec d) := by
    simpa using hd.fderiv
  rw [hder]
  ext i j
  simp [basisVec_apply, Matrix.one_apply, Matrix.smul_apply, eq_comm]
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
