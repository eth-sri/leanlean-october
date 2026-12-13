module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.TimeVelocityCorollary
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
public import HypoellipticAleksandrov.Parabolic.MovingLensSign
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Separation.Regular

/-! # The fixed interior cap in the nearly-full growth argument -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Set

section
variable (d : ℕ)

/-- The cap with the manuscript's Euclidean radii and time interval. -/
def cap : Set (KineticPoint d) :=
  {P | -(1 / 4 : ℝ) < P.time ∧ P.time < -(1 / 8 : ℝ) ∧
    P.position ∈ PDE.euclideanBall 0 ((8 : ℝ)⁻¹ ^ 3) ∧
    P.velocity ∈ PDE.euclideanBall 0 (1 / 8)}

/-- Closed rectangular envelope of the source cap. -/
def closedCap : Set (KineticPoint d) :=
  (KineticPoint.equivProd d) ⁻¹'
    (Icc (-(1 / 4 : ℝ)) (-(1 / 8 : ℝ)) ×ˢ
      (PDE.euclideanClosedBall (0 : PDE.Vec d) ((8 : ℝ)⁻¹ ^ 3) ×ˢ
        PDE.euclideanClosedBall (0 : PDE.Vec d) (1 / 8)))

/-- The closed cap envelope is compact in the physical coordinate topology. -/
theorem isCompact_closedCap : IsCompact (closedCap d) := by
  apply (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
  exact isCompact_Icc.prod
    ((PDE.isCompact_euclideanClosedBall (0 : PDE.Vec d)
      (show 0 ≤ (8 : ℝ)⁻¹ ^ 3 by norm_num)).prod
      (PDE.isCompact_euclideanClosedBall 0
        (show 0 ≤ (1 / 8 : ℝ) by norm_num)))

/-- The cap is contained in its closed envelope. -/
theorem cap_subset_closedCap : cap d ⊆ closedCap d := by
  intro P hP
  rcases hP with ⟨ht, ht', hx, hv⟩
  exact ⟨⟨ht.le, ht'.le⟩, PDE.euclideanBall_subset_euclideanClosedBall 0 _ hx,
    PDE.euclideanBall_subset_euclideanClosedBall 0 _ hv⟩

/-- Every limit point of the cap remains in its compact closed envelope. -/
theorem closure_cap_subset_closedCap : closure (cap d) ⊆ closedCap d :=
  closure_minimal (cap_subset_closedCap d) (isCompact_closedCap d).isClosed

/-- The cap closure is compact. -/
theorem isCompact_closure_cap : IsCompact (closure (cap d)) :=
  (isCompact_closedCap d).of_isClosed_subset isClosed_closure
    (closure_cap_subset_closedCap d)

/-- The closed envelope lies strictly inside the unit backward cylinder. -/
theorem closedCap_subset_unitCylinder :
    closedCap d ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 := by
  intro P hP
  change P.time ∈ Icc (-(1 / 4)) (-(1 / 8)) ∧
    P.position ∈ PDE.euclideanClosedBall 0 ((8 : ℝ)⁻¹ ^ 3) ∧
    P.velocity ∈ PDE.euclideanClosedBall 0 (1 / 8) at hP
  rcases hP with ⟨⟨ht, ht'⟩, hx, hv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at *
    linarith
  · norm_num at *
    linarith
  · exact PDE.euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hv
  · simpa [relativePosition] using
      PDE.euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx

/-- The source cap is compactly contained in the unit backward cylinder. -/
theorem cap_compact_inside :
    IsCompact (closure (cap d)) ∧
      closure (cap d) ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 :=
  ⟨isCompact_closure_cap d,
    (closure_cap_subset_closedCap d).trans (closedCap_subset_unitCylinder d)⟩

end

open MeasureTheory

/-! # Restriction and elementary consequences of source admissibility -/

/-- Smooth-near functions are continuous on the indicated set. -/
theorem IsSmoothNear.continuousOn {d} {psi : KineticPoint d → ℝ}
    {E} (h : IsSmoothNear psi E) : ContinuousOn psi E := by
  obtain ⟨U, _, hEU, hpsi⟩ := h
  exact ((hpsi.continuousOn.comp
    (KineticPoint.homeomorphProd d).continuous.continuousOn
    (fun P ↦ mem_image_of_mem _)).mono hEU).congr (fun P _ =>
    congrArg psi ((KineticPoint.equivProd d).symm_apply_apply P))

section
variable {d : ℕ} {A : FullKineticCoefficient d}

/-- Increasing the comparison constant preserves the source inequality. -/
theorem IsAdmissibleSupersolution.mono_constant
    {O} {p C_A C_B} {u}
    (hu : IsAdmissibleSupersolution A O p C_A u) (hAB : C_A ≤ C_B) :
    IsAdmissibleSupersolution A O p C_B u := by
  refine ⟨hu.1, fun P R hR hQ psi hpsi => (hu.2 P R hR hQ psi hpsi).trans ?_⟩
  apply add_le_add le_rfl
  gcongr

/-- The source norm may use a nonnegative majorant even for signed comparison data. -/
theorem IsAdmissibleSupersolution.nonnegative_constant {O} {p C_A}
    {u} (hu : IsAdmissibleSupersolution A O p C_A u) :
    IsAdmissibleSupersolution A O p (max C_A 0) u :=
  hu.mono_constant (le_max_left _ _)

end

open Parabolic

/-! # Smooth source tests and affine backward-operator identities -/

/-! # Positive affine invariance of source comparison -/

/-- Positive affine transformations preserve precisely the same Aleksandrov data. -/
theorem admissible_pos_affine {d} {A : FullKineticCoefficient d}
    {O} {p C_A} {u}
    (hu : IsAdmissibleSupersolution A O p C_A u) a b (ha : 0 < a) :
    IsAdmissibleSupersolution A O p C_A (fun P => a * u P + b) := by
  refine ⟨continuousOn_const.mul hu.1 |>.add continuousOn_const, ?_⟩
  intro P₀ R hR hQ psi hpsi
  let phi := fun P => a⁻¹ * psi P + -b/a
  have hphi : IsSmoothNear phi (closure (backwardCylinder P₀ R)) := by
    obtain ⟨U, hU, hEU, hpsi⟩ := hpsi
    exact ⟨U, hU, hEU, contDiffOn_const.mul hpsi |>.add contDiffOn_const⟩
  have heq : psi = fun P => a * phi P + b := by
    funext P
    dsimp [phi]
    field_simp
    ring
  have hd : (fun P => psi P - (a*u P+b)) = fun P => a*(phi P-u P) := by
    funext P
    rw [heq]
    ring
  have hm : (fun P => max (psi P-(a*u P+b)) 0) =
      fun P => a * max (phi P-u P) 0 := by
    funext P
    rw [show psi P-(a*u P+b) = a*(phi P-u P) from congrFun hd P]
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  have hcompact := isCompact_closure_backwardCylinder P₀ R hR
  have hcont := hphi.continuousOn.sub (hu.1.mono hQ)
  have hB : kineticBoundary P₀ R ⊆ closure (backwardCylinder P₀ R) := fun _ h => h.1
  have habB := (hcompact.bddAbove_image (hcont.sup (continuousOn_const (c := (0 : ℝ))))).mono
    (image_mono hB)
  have hs : sSup ((fun P => psi P-(a*u P+b)) '' closure (backwardCylinder P₀ R)) =
      a * sSup ((fun P => phi P-u P) '' closure (backwardCylinder P₀ R)) := by
    rw [hd]
    simpa using sup_values_pos_affine
      ((HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P₀ hR).mono subset_closure) (hcompact.bddAbove_image hcont) a 0 ha
  have hsB : sSup ((fun P => max (psi P-(a*u P+b)) 0) '' kineticBoundary P₀ R) =
      a * sSup ((fun P => max (phi P-u P) 0) '' kineticBoundary P₀ R) := by
    rw [hm]
    simpa using sup_values_pos_affine (kineticBoundary_nonempty P₀ hR) habB a 0 ha
  have hsource : localizedSource A psi (a*u ·+b) =ᵐ[
      volume.restrict (backwardCylinder P₀ R)] a • localizedSource A phi u := by
    filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet] with P hP
    have hop : backwardOperator A (a * phi · + b) P = a * backwardOperator A phi P := by
      obtain ⟨ht, hx, hv⟩ :
        ContDiffAt ℝ (⊤ : ℕ∞) (phi ⟨·, P.position, P.velocity⟩) P.time ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (phi ⟨P.time, ·, P.velocity⟩) P.position ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (phi ⟨P.time, P.position, ·⟩) P.velocity := by
        obtain ⟨U, hU, hEU, hphi⟩ := hphi
        have hg := hphi.contDiffAt (((KineticPoint.homeomorphProd d).isOpenMap _ hU).mem_nhds (mem_image_of_mem _ (hEU (subset_closure hP))))
        exact ⟨(hg.comp P.time (contDiff_id.prodMk contDiff_const).contDiffAt),
          (hg.comp P.position (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffAt),
          (hg.comp P.velocity (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt)⟩
      have htd := ht.differentiableAt (by simp)
      have hxd := hx.differentiableAt (by simp)
      have hv2 := hv.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      have hf := comparison_const_formulas b P
      rw [backwardOperator_apply]
      rw [comparison_time_add (htd.const_mul a) (differentiableAt_const b),
        show kineticTimeDerivative (a * phi ·) P =
          a * kineticTimeDerivative phi P from deriv_const_mul a htd, hf.1]
      rw [show kineticPositionGradient (a * phi · + b) P =
          a • kineticPositionGradient phi P + 0 by
        rw [show kineticPositionGradient (a * phi · + b) P =
            kineticPositionGradient (a * phi ·) P +
              kineticPositionGradient (fun _ => b) P from
          classicalGradient_add ((differentiableAt_const a).mul hxd) (differentiableAt_const b)]
        rw [show kineticPositionGradient (a * phi ·) P =
          a • kineticPositionGradient phi P from classicalGradient_const_mul a hxd, hf.2.1]]
      rw [comparison_hessian_add (contDiffAt_const.mul hv2) contDiffAt_const,
        hf.2.2.2, kineticVelocityHessian_eq_sliceHessian,
        sliceHessian_const_mul a hv2]
      simp only [add_zero, matrixContraction_smul_right, backwardOperator_apply,
        kineticVelocityHessian_eq_sliceHessian]
      unfold PDE.vecDot
      simp
      simp_rw [mul_left_comm (P.velocity _) a]
      rw [← Finset.mul_sum]
      ring
    rw [← heq] at hop
    have hlt : a*u P+b < psi P ↔ u P < phi P := by simp [*]
    simp only [localizedSource, indicator_apply, mem_ofPred_eq, hlt, hop, Pi.smul_apply,
      smul_eq_mul]
    split_ifs
    · rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    simp
  have hn : (eLpNorm (localizedSource A psi (a*u ·+b)) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R))).toReal =
      a * (eLpNorm (localizedSource A phi u) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [Real.norm_eq_abs, abs_of_pos ha]
  rw [hs, hsB, hn]
  have h := mul_le_mul_of_nonneg_left (hu.2 P₀ R hR hQ phi hphi) ha.le
  convert h using 1
  ring

open scoped MatrixOrder

/-!
# Smooth interior cutoff for the nearly full superlevel estimate

The cutoff is constructed in the existing product coordinates. Its compact support
lies in the literal kinetic cylinder, and it equals one on the closed source cap.
-/

/-- The four coefficient conditions of the full kinetic Hölder theorem. -/
abbrev FullElliptic {d : ℕ} (lam Lam : ℝ) (A : FullKineticCoefficient d) : Prop :=
  Measurable (fullKineticCoefficientAt A) ∧
  (∀ P, (fullKineticCoefficientAt A P).IsSymm) ∧
  (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
    lam • (1 : PDE.Mat d) ≤ fullKineticCoefficientAt A P) ∧
  (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
    fullKineticCoefficientAt A P ≤ Lam • (1 : PDE.Mat d))

/-! # Affine transport and boundary values of the source interior cutoff -/

section
variable {d : ℕ}

/-- The product-coordinate inverse of the source affine map is smooth for every radius. -/
theorem contDiff_kineticAffineInverse_prod P₀ R :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      KineticPoint.equivProd d
        (kineticAffineInverse P₀ R ((KineticPoint.equivProd d).symm z))) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (PDE.Vec d × PDE.Vec d) => z.1) := contDiff_fst
  exact ((ht.sub contDiff_const).div_const (R ^ 2)).prodMk
      (((contDiff_const (c := ((R ^ 3)⁻¹ : ℝ))).smul
        (((contDiff_fst.comp contDiff_snd).sub contDiff_const).sub
          ((ht.sub contDiff_const).smul (contDiff_const)))).prodMk
        ((contDiff_const (c := (R⁻¹ : ℝ))).smul ((contDiff_snd.comp contDiff_snd).sub contDiff_const)))

/-- The source cutoff scaled to a physical cylinder and level. -/
def scaledUnitCutoff (f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ)
    (P₀ : KineticPoint d) (R ell : ℝ) (P : KineticPoint d) : ℝ :=
  ell * f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))

/-- The scaled plateau has exactly the prescribed level on the source affine cap. -/
theorem scaledUnitCutoff_eq_level
    {f}
    (hf : ∀ P ∈ closure (cap d), f (KineticPoint.equivProd d P) = 1)
    P₀ {R} (hR : 0 < R) ell
    {P} (hP : P ∈ kineticAffine P₀ R '' cap d) :
    scaledUnitCutoff f P₀ R ell P = ell := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  unfold scaledUnitCutoff
  rw [kineticAffineInverse_apply P₀ hR.ne' Q, hf Q (subset_closure hQ), mul_one]

/-- The source kinetic boundary is disjoint from the open backward cylinder. -/
theorem kineticBoundary_not_mem_backwardCylinder {P₀ P : KineticPoint d}
    {R} (hP : P ∈ kineticBoundary P₀ R) : P ∉ backwardCylinder P₀ R := by
  intro hQ
  rw [mem_kineticBoundary_iff] at hP
  obtain ⟨_, ht | hv | hx⟩ := hP
  · exact (ne_of_gt hQ.1) ht
  · exact (ne_of_lt hQ.2.2.1) hv
  · exact (ne_of_lt hQ.2.2.2) hx.1

end

/-! # Finite cylinder volume and the density defect in the near-full argument -/

/-- Positive-radius backward cylinders have finite native volume. -/
theorem volume_backwardCylinder_lt_top {d : ℕ} (P₀ : KineticPoint d)
    {R} (hR : 0 < R) : volume (backwardCylinder P₀ R) < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (by
      let K := closure (backwardCylinder P₀ R)
      let e := KineticPoint.homeomorphProd d
      have hc := (isCompact_closure_backwardCylinder P₀ R hR).image e.continuous
      have heq := (KineticPoint.measurePreserving_equivProd d).measure_preimage
        hc.measurableSet.nullMeasurableSet
      have hpre : KineticPoint.equivProd d ⁻¹' (e '' K) = K := by
        ext P
        exact (KineticPoint.equivProd d).injective.mem_set_image
      rw [hpre] at heq
      rw [heq]
      exact hc.measure_lt_top)

open Scaling

/-! # Directional transport derivative of the source kinetic cutoff -/

section
variable {d : ℕ} {u : KineticPoint d → ℝ} {P : KineticPoint d}
  (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P))
include hu

/-- The position slice derivative is the corresponding raw coordinate direction. -/
theorem fderiv_positionSlice (w : PDE.Vec d) :
    fderiv ℝ (fun x => u ⟨P.time, x, P.velocity⟩) P.position w =
      fderiv ℝ (rawLift u) (rawPoint P) (0, (w, 0)) := by
  change (fderiv ℝ (rawLift u ∘ fun x => (P.time, (x, P.velocity))) P.position) w = _
  rw [(hu.hasFDerivAt.comp P.position ((hasFDerivAt_const P.time P.position).prodMk
    ((hasFDerivAt_id P.position).prodMk (hasFDerivAt_const P.velocity P.position)))).fderiv]
  rfl

/-- The source time-plus-transport operator is the literal raw directional derivative. -/
theorem kinetic_transport_eq_fderiv :
    kineticTimeDerivative u P + PDE.vecDot P.velocity (kineticPositionGradient u P) =
      fderiv ℝ (rawLift u) (rawPoint P) (1, (P.velocity, 0)) := by
  rw [kineticTimeDerivative_eq_fderiv hu, PDE.vecDot_comm]
  change _ + PDE.vecDot
    (PDE.classicalGradient (u ⟨P.time, ·, P.velocity⟩) P.position) P.velocity = _
  rw [← PDE.fderiv_apply_eq_vecDot_classicalGradient, fderiv_positionSlice hu]
  rw [← map_add]
  congr 1
  simp

end

/-- The unit free-transport direction under the inverse physical affine coordinates. -/
theorem hasDerivAt_inverse_transport {d} (P₀ P : KineticPoint d)
    R :
    HasDerivAt (fun t => KineticPoint.equivProd d
      (kineticAffineInverse P₀ R ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩))
      ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => P.time + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add P.time
  have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  have ht' := (ht.sub_const P₀.time).div_const (R ^ 2)
  have hx' := ((hx.sub_const P₀.position).sub
    ((ht.sub_const P₀.time).smul_const P₀.velocity)).const_smul ((R ^ 3)⁻¹)
  have hv' := hasDerivAt_const (0 : ℝ) (R⁻¹ • (P.velocity - P₀.velocity))
  change HasDerivAt (fun t =>
    ((P.time + t - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • (P.position + t • P.velocity - P₀.position -
        (P.time + t - P₀.time) • P₀.velocity), R⁻¹ • (P.velocity - P₀.velocity))))
    ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0
  simpa only [one_div, Pi.sub_apply, Pi.smul_apply, one_smul] using
    ht'.prodMk (hx'.prodMk hv')

/-! # Exact transport and velocity-Hessian scaling of the interior cutoff -/

/-- The physical free-transport curve differentiates to the source transport operator. -/
theorem hasDerivAt_kinetic_transport {d : ℕ} {u}
    {P : KineticPoint d} (hu : DifferentiableAt ℝ (rawLift u) (rawPoint P)) :
    HasDerivAt (fun t => u ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩)
      (kineticTimeDerivative u P + PDE.vecDot P.velocity (kineticPositionGradient u P))
      0 := by
  have ht : HasDerivAt (fun t : ℝ => P.time + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add P.time
  have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
  have hc := ht.prodMk (hx.prodMk (hasDerivAt_const (0 : ℝ) P.velocity))
  have heq : (P.time + 0, (P.position + (0 : ℝ) • P.velocity, P.velocity)) =
      rawPoint P := by simp [rawPoint]
  have hu' := hu
  rw [← heq] at hu'
  rw [kinetic_transport_eq_fderiv hu]
  simpa only [heq, rawLift, Function.comp_def] using
    hu'.hasFDerivAt.comp_hasDerivAt 0 hc

/-! # Literal moving coordinates along a kinetic skeleton -/

section
variable {d : ℕ}

/-- Source moving-frame coordinates, without any change of velocity normalization. -/
def movingCoordinates (tminus : ℝ) (x v : ℝ → PDE.Vec d)
    (P : KineticPoint d) : ℝ × (PDE.Vec d × PDE.Vec d) :=
  (P.time - tminus, (P.position - x (P.time - tminus),
    P.velocity - v (P.time - tminus)))

/-- The literal scalar function in moving coordinates. -/
def movingLift (f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ)
    (tminus : ℝ) (x v : ℝ → PDE.Vec d) (P : KineticPoint d) : ℝ :=
  f (movingCoordinates tminus x v P)

end

open Matrix

/-! # Physical covariance positivity and scalar evolution equations -/

/-- Position block of the physical polynomial covariance. -/
def covarianceXX (lam h s : ℝ) : ℝ :=
  lam * h ^ 3 / 64 + lam * h * s ^ 2 / 64 + lam * s ^ 3 / 3

/-- Mixed block of the physical polynomial covariance. -/
def covarianceXV (lam h s : ℝ) : ℝ := lam * h * s / 64 + lam * s ^ 2 / 2

/-- Velocity block of the physical polynomial covariance. -/
def covarianceVV (lam h s : ℝ) : ℝ := lam * h / 64 + lam * s

/-- Scalar determinant of the physical polynomial covariance. -/
def covarianceDet (lam h s : ℝ) : ℝ :=
  covarianceXX lam h s * covarianceVV lam h s - covarianceXV lam h s ^ 2

/-- Physical scalar blocks agree with the rescaled covariance. -/
theorem gramian_eq_blocks lam {h} (hh : 0 < h) s :
    gramian lam h s =
      !![covarianceXX lam h s, covarianceXV lam h s;
        covarianceXV lam h s, covarianceVV lam h s] :=
  gramian_eq_polynomial lam hh s

section
variable {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s)
include hlam hh hs

/-- Positive definiteness of the physical covariance on its actual cutoff domain. -/
theorem posDef_gramian : (gramian lam h s).PosDef := by
  have hstrip : -(1 / 128 : ℝ) ≤ s / h := by
    apply (le_div_iff₀ hh).mpr
    linarith
  have hD : (covarianceDilation h)ᴴ = covarianceDilation h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.conjTranspose]
  have hdet : (covarianceDilation h).det ≠ 0 := by simp [covarianceDilation, ne_of_gt (Real.rpow_pos_of_pos hh _)]
  simpa only [hD, gramian] using (posDef_ghat hlam hstrip).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_det_ne_zero hdet)

/-- The physical scalar determinant is strictly positive on the cutoff domain. -/
theorem covarianceDet_pos : 0 < covarianceDet lam h s := by
  have hp := (posDef_gramian hlam hh hs).det_pos
  rw [gramian_eq_blocks lam hh, Matrix.det_fin_two] at hp
  simpa [covarianceDet, pow_two] using hp

end

/-- Exact inverse covariance, including the off-diagonal symmetry. -/
theorem gramian_inv_blocks lam {h} (hh : 0 < h) s :
    (gramian lam h s)⁻¹ =
      !![covarianceVV lam h s / covarianceDet lam h s,
        -covarianceXV lam h s / covarianceDet lam h s;
        -covarianceXV lam h s / covarianceDet lam h s,
        covarianceXX lam h s / covarianceDet lam h s] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, gramian_eq_blocks lam hh]
  rw [Matrix.det_fin_two, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covarianceDet, pow_two, Matrix.smul_apply, div_eq_mul_inv, mul_comm]

section
variable (lam h s : ℝ)

/-- Position covariance evolves by twice the mixed covariance. -/
theorem hasDerivAt_covarianceXX :
    HasDerivAt (covarianceXX lam h) (2 * covarianceXV lam h s) s := by
  have hp := ((hasDerivAt_const s (lam * h ^ 3 / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam * h / 64))).add
    (((hasDerivAt_id s).pow 3).const_mul (lam / 3))
  convert hp using 1
  · funext t
    simp only [covarianceXX, Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · dsimp [covarianceXV]
    ring

/-- Mixed covariance evolves by the velocity covariance. -/
theorem hasDerivAt_covarianceXV :
    HasDerivAt (covarianceXV lam h) (covarianceVV lam h s) s := by
  have hp := ((hasDerivAt_id s).const_mul (lam * h / 64)).add
    (((hasDerivAt_id s).pow 2).const_mul (lam / 2))
  convert hp using 1
  · funext t
    simp only [covarianceXV, Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  · dsimp [covarianceVV]
    ring

/-- Velocity covariance evolves at the diffusion rate. -/
theorem hasDerivAt_covarianceVV :
    HasDerivAt (covarianceVV lam h) lam s := by
  convert ((hasDerivAt_id s).const_mul lam).const_add (lam * h / 64) using 1
  · rfl
  simp

/-- Determinant evolution; the transport contributions cancel. -/
theorem hasDerivAt_covarianceDet :
    HasDerivAt (covarianceDet lam h) (lam * covarianceXX lam h s) s := by
  have hp := ((hasDerivAt_covarianceXX lam h s).mul
    (hasDerivAt_covarianceVV lam h s)).sub ((hasDerivAt_covarianceXV lam h s).pow 2)
  convert hp using 1
  · rfl
  · norm_num
    ring

end

open scoped BigOperators

/-! # Scalar differentiation and transport cancellation for the covariance quadratic form -/

section
variable {d : ℕ}

section
variable (lam : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) (y V : PDE.Vec d)
include hh

/-- Scalar representation of the covariance quadratic form. -/
theorem qform_eq_scalar :
    qform lam h s y V =
      (covarianceVV lam h s * PDE.vecDot y y -
        2 * covarianceXV lam h s * PDE.vecDot y V +
        covarianceXX lam h s * PDE.vecDot V V) / covarianceDet lam h s := by
  unfold qform
  rw [gramian_inv_blocks lam hh]
  simp
  ring

/-- Scalar representation of the velocity component of inverse covariance. -/
theorem pform_eq_scalar :
    pform lam h s y V =
      (-covarianceXV lam h s / covarianceDet lam h s) • y +
        (covarianceXX lam h s / covarianceDet lam h s) • V := by
  unfold pform
  rw [gramian_inv_blocks lam hh]
  simp

end

/-- Bilinearity of the explicit native Euclidean dot product under scalar multiplication. -/
theorem vecDot_smul_smul a b (y V : PDE.Vec d) :
    PDE.vecDot (a • y) (b • V) = a * b * PDE.vecDot y V := by
  unfold PDE.vecDot
  simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Squared Euclidean norm of the inverse velocity component. -/
theorem vecNormSq_pform lam {h} (hh : 0 < h)
    s (y V : PDE.Vec d) :
    PDE.vecNormSq (pform lam h s y V) =
      (covarianceXV lam h s ^ 2 * PDE.vecDot y y -
        2 * covarianceXV lam h s * covarianceXX lam h s * PDE.vecDot y V +
        covarianceXX lam h s ^ 2 * PDE.vecDot V V) / covarianceDet lam h s ^ 2 := by
  rw [pform_eq_scalar lam hh, PDE.vecNormSq_add_expand,
    PDE.vecNormSq_smul, PDE.vecNormSq_smul, vecDot_smul_smul]
  unfold PDE.vecNormSq
  ring

/-- Derivative of a native dot product along a position line. -/
theorem hasDerivAt_vecDot_line (y V W : PDE.Vec d) (r : ℝ) :
    HasDerivAt (fun t => PDE.vecDot (y + t • V) W) (PDE.vecDot V W) r := by
  have hp := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (((hasDerivAt_id r).mul_const (V i)).const_add (y i)).mul_const (W i))
  convert hp using 1
  · funext t
    simp [PDE.vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [PDE.vecDot]

/-- Derivative of the squared native norm along a position line. -/
theorem hasDerivAt_vecDot_line_self (y V : PDE.Vec d) (r : ℝ) :
    HasDerivAt (fun t => PDE.vecDot (y + t • V) (y + t • V))
      (2 * PDE.vecDot V (y + r • V)) r := by
  have hp := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (((hasDerivAt_id r).mul_const (V i)).const_add (y i)).pow 2)
  convert hp using 1
  · funext t
    simp only [PDE.vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.pow_apply, id_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [PDE.vecDot, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Time derivative of the physical covariance quadratic form. -/
theorem hasDerivAt_qform_time {lam h s}
    (hlam : 0 < lam) (hh : 0 < h) (hs : -(h / 128) ≤ s) (y V : PDE.Vec d) :
    HasDerivAt (fun t => qform lam h t y V)
      (((lam * PDE.vecDot y y - 2 * covarianceVV lam h s * PDE.vecDot y V +
          2 * covarianceXV lam h s * PDE.vecDot V V) * covarianceDet lam h s -
        (covarianceVV lam h s * PDE.vecDot y y -
          2 * covarianceXV lam h s * PDE.vecDot y V +
          covarianceXX lam h s * PDE.vecDot V V) * (lam * covarianceXX lam h s)) /
        covarianceDet lam h s ^ 2) s := by
  have hn := (((hasDerivAt_covarianceVV lam h s).mul_const (PDE.vecDot y y)).sub
    ((hasDerivAt_covarianceXV lam h s).const_mul (2 * PDE.vecDot y V))).add
    ((hasDerivAt_covarianceXX lam h s).mul_const (PDE.vecDot V V))
  have hp := hn.div (hasDerivAt_covarianceDet lam h s) (covarianceDet_pos hlam hh hs).ne'
  convert hp using 1
  · funext t
    rw [qform_eq_scalar lam hh]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · simp
    ring

/-- Position transport derivative of the covariance quadratic form. -/
theorem hasDerivAt_qform_transport lam {h} (hh : 0 < h)
    s (y V : PDE.Vec d) :
    HasDerivAt (fun (r : ℝ) => qform lam h s (y + r • V) V)
      ((2 * covarianceVV lam h s * PDE.vecDot V y -
        2 * covarianceXV lam h s * PDE.vecDot V V) / covarianceDet lam h s) 0 := by
  have hp := (((hasDerivAt_vecDot_line_self y V 0).const_mul
    (covarianceVV lam h s)).sub ((hasDerivAt_vecDot_line y V V 0).const_mul
    (2 * covarianceXV lam h s))).add (hasDerivAt_const 0
      (covarianceXX lam h s * PDE.vecDot V V))
  have hd := hp.div_const (covarianceDet lam h s)
  convert hd using 1
  · funext r
    rw [qform_eq_scalar lam hh]
    congr 1
  · simp
    ring

end

/-! # Velocity block trace bound in native dimension -/

/-- Native velocity block trace bound, with the original dimension and physical scale. -/
theorem gramian_velocity_trace_le d {lam h s}
    (hlam : 0 < lam) (hh : 0 < h) (hs0 : 0 ≤ s) (hs1 : s ≤ h) :
    Matrix.trace (((gramian lam h s)⁻¹ 1 1) • (1 : PDE.Mat d)) ≤
      (128 * d / lam) / h := by
  rw [show (gramian lam h s)⁻¹ 1 1 = (ghat lam (s / h))⁻¹ 1 1 / h from by
      have hscale : covarianceDet lam h s = h ^ 4 * (ghat lam (s / h)).det := by
        rw [det_ghat]
        unfold covarianceDet covarianceXX covarianceVV covarianceXV
        field_simp
        ring
      have ha : covarianceXX lam h s =
          h ^ 3 * (lam / 64 * (1 + (s / h) ^ 2) + lam * (s / h) ^ 3 / 3) := by
        unfold covarianceXX
        field_simp
      rw [gramian_inv_blocks lam hh, ghat_inv_velocity]
      simp
      rw [hscale, ha]
      field_simp, Matrix.trace_smul, Matrix.trace_one]
  simp
  have hm := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ghat_inv_velocity_le hlam (div_nonneg hs0 hh.le) ((div_le_one hh).mpr hs1)) hh.le) (Nat.cast_nonneg d)
  convert hm using 1
  ring

/-! # Native matrix contractions and ellipticity bounds for the Gaussian sign -/

/-- The exact Gaussian Hessian contraction in native Euclidean coordinates. -/
theorem matrixContraction_gaussian {d : ℕ} A p a R :
    matrixContraction A (fun i j => a * (4 * p i * p j - 2 * R * (1 : PDE.Mat d) i j)) =
      a * (4 * PDE.vecDot p (A.mulVec p) - 2 * R * A.trace) := by
  let K : PDE.Mat d := fun i j => p i * p j
  have hm : (fun i j => a * (4 * p i * p j - 2 * R * (1 : PDE.Mat d) i j)) =
      a • ((4 : ℝ) • K + (-2 * R) • (1 : PDE.Mat d)) := by
    ext i j
    change _ =
      a * (4 * (p i * p j) + -2 * R * (1 : PDE.Mat d) i j)
    ring
  rw [hm, matrixContraction_smul_right, matrixContraction_add_right,
    matrixContraction_smul_right, matrixContraction_smul_right,
    show matrixContraction A (fun i j => p i * p j) = PDE.vecDot p (A.mulVec p) from by
        unfold matrixContraction PDE.vecDot Matrix.mulVec dotProduct
        simp [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring, HypoellipticAleksandrov.Parabolic.movingLens_matrixContraction_one_eq_trace]
  ring

open HypoellipticAleksandrov.Parabolic

/-! # Velocity gradient and Hessian of the kinetic covariance quadratic form -/

section
variable {d : ℕ}

/-- Explicit classical gradient of a scalar Euclidean quadratic with a linear term. -/
theorem classicalGradient_velocity_quadratic C b c (y W : PDE.Vec d) :
    PDE.classicalGradient (fun V => C + 2 * b * PDE.vecDot y V + c * PDE.vecDot V V) W =
      (2 * b) • y + (2 * c) • W := by
  have hp := ((hasFDerivAt_const C W).add ((HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i W).const_mul (y i))).const_mul (2 * b))).add ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i W).pow 2)).const_mul c)
  have heq : (fun V => C + 2 * b * PDE.vecDot y V + c * PDE.vecDot V V) =
      (fun V => C + 2 * b * (∑ i, y i * V i) + c * (∑ i, V i ^ 2)) := by
    funext V
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  ext i
  unfold PDE.classicalGradient
  change HasFDerivAt (fun V =>
    C + 2 * b * (∑ j, y j * V j) + c * (∑ j, V j ^ 2)) _ W at hp
  rw [hp.fderiv]
  simp [PDE.basisVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The velocity gradient is twice the velocity component of inverse covariance. -/
theorem kineticVelocityGradient_qform lam {h} (hh : 0 < h)
    sigma y V :
    kineticVelocityGradient
      (fun P : KineticPoint d => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
      2 • pform lam h sigma y V := by
  have heq : (qform lam h sigma y) =
      (fun W => (gramian lam h sigma)⁻¹ 0 0 * PDE.vecDot y y +
        2 * (gramian lam h sigma)⁻¹ 0 1 * PDE.vecDot y W +
        (gramian lam h sigma)⁻¹ 1 1 * PDE.vecDot W W) := rfl
  change PDE.classicalGradient (qform lam h sigma y) V = _
  rw [heq, classicalGradient_velocity_quadratic]
  unfold pform
  rw [gramian_inv_blocks lam hh]
  ext i
  simp
  ring

/-- The velocity Hessian is twice the velocity block of inverse covariance. -/
theorem kineticVelocityHessian_qform lam {h}
    sigma y V :
    kineticVelocityHessian
      (fun P => qform lam h sigma P.position P.velocity) ⟨0, y, V⟩ =
      (2 * (gramian lam h sigma)⁻¹ 1 1) • (1 : PDE.Mat d) := by
  have hg : (PDE.classicalGradient (qform lam h sigma y)) =
      (fun W => (2 * (gramian lam h sigma)⁻¹ 0 1) • y +
        (2 * (gramian lam h sigma)⁻¹ 1 1) • W) := by
    funext W
    exact classicalGradient_velocity_quadratic
      ((gramian lam h sigma)⁻¹ 0 0 * PDE.vecDot y y)
      ((gramian lam h sigma)⁻¹ 0 1) ((gramian lam h sigma)⁻¹ 1 1) y W
  change (fun i j => (fderiv ℝ
    (PDE.classicalGradient (qform lam h sigma y)) V)
    (PDE.basisVec i) j) = _
  rw [hg]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) V).const_smul
    (2 * (gramian lam h sigma)⁻¹ 1 1)).const_add ((2 * (gramian lam h sigma)⁻¹ 0 1) • y)
  have hder := by
    simpa only [Pi.smul_apply, id_eq] using hd.fderiv
  rw [hder]
  ext i j
  simp [PDE.basisVec_apply, Matrix.one_apply, Matrix.smul_apply, eq_comm]

end

/-! # Native velocity derivatives of an exponential quadratic -/

/-- Differentiating a negative exponential gives its native classical gradient. -/
theorem classicalGradient_exp_neg {d} {g} {W : PDE.Vec d}
    (hg : DifferentiableAt ℝ g W) :
    PDE.classicalGradient (fun V => Real.exp (-g V)) W =
      (-Real.exp (-g W)) • PDE.classicalGradient g W := by
  ext i
  unfold PDE.classicalGradient
  have he := (hg.hasFDerivAt.neg.exp).fderiv
  simp only [Pi.neg_apply] at he
  rw [he]
  simp

/-- The exponential Hessian includes both the gradient square and the quadratic Hessian. -/
theorem sliceHessian_exp_neg {d} {g}
    (hg : ContDiff ℝ 2 g) W (i j : Fin d) :
    sliceHessian (fun V => Real.exp (-g V)) W i j = Real.exp (-g W) *
      (PDE.classicalGradient g W i * PDE.classicalGradient g W j - sliceHessian g W i j) := by
  have hgrad := by
    funext V
    exact classicalGradient_exp_neg (hg.differentiable (by norm_num) V)
  have hd := hg.differentiable (by norm_num) W
  have hfd :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) W
  have hgj : HasFDerivAt (fun V => PDE.classicalGradient g V j)
      (fderiv ℝ (fun V => PDE.classicalGradient g V j) W) W :=
    (hfd.clm_apply (differentiableAt_const (PDE.basisVec j))).hasFDerivAt
  have heq : (fun V => ((-Real.exp (-g V)) • PDE.classicalGradient g V) j) =
      (fun V => (-Real.exp (-g V)) * PDE.classicalGradient g V j) := by
    funext V
    rfl
  unfold sliceHessian
  rw [hgrad]
  have hgjval : fderiv ℝ (fun V => PDE.classicalGradient g V j) W (PDE.basisVec i) =
      (fderiv ℝ (fun V => PDE.classicalGradient g V) W (PDE.basisVec i)) j :=
        congrArg (· (PDE.basisVec i))
          ((hasFDerivAt_apply (𝕜 := ℝ) j (PDE.classicalGradient g W)).comp W
            (show DifferentiableAt ℝ (PDE.classicalGradient g) W from by
              exact differentiableAt_pi.mpr (fun k =>
                hfd.clm_apply (differentiableAt_const (PDE.basisVec k)))).hasFDerivAt).fderiv
  have hG : DifferentiableAt ℝ (fun V => (-Real.exp (-g V)) • PDE.classicalGradient g V) W :=
    (hd.neg.exp.neg).smul (differentiableAt_pi.mpr (fun k =>
      hfd.clm_apply (differentiableAt_const (PDE.basisVec k))))
  have hproj : (fderiv ℝ (fun V => (-Real.exp (-g V)) • PDE.classicalGradient g V) W
      (PDE.basisVec i)) j =
      fderiv ℝ (fun V => ((-Real.exp (-g V)) • PDE.classicalGradient g V) j) W
        (PDE.basisVec i) := by
    have hder := ((hasFDerivAt_apply (𝕜 := ℝ) j
      ((-Real.exp (-g W)) • PDE.classicalGradient g W)).comp W hG.hasFDerivAt).fderiv
    simp only [Function.comp_def] at hder
    rw [hder]
    rfl
  have hpder := ((hd.hasFDerivAt.neg.exp.neg).mul hgj).fderiv
  change fderiv ℝ (fun V => -Real.exp (-g V) * PDE.classicalGradient g V j) W = _
    at hpder
  simp only [Pi.neg_apply] at hpder
  rw [hproj, heq, hpder]
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, smul_eq_mul]
  rw [hgjval]
  simp only [PDE.classicalGradient]
  ring

end HypoellipticAleksandrov.KineticAleksandrov.Holder
