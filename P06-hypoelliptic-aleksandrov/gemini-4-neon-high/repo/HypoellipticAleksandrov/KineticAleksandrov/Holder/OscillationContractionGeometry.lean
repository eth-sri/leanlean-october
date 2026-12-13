module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Cap
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
public import Mathlib.Analysis.Matrix.MeasurableSpace
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import Mathlib.Topology.Order.Lattice
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

variable {d : ℕ}

section
open Set MeasureTheory
/-- Smooth-near functions are continuous on the indicated set. -/
theorem IsSmoothNear.continuousOn {psi : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (h : IsSmoothNear psi E) : ContinuousOn psi E := by
  obtain ⟨U, _, hEU, hpsi⟩ := h
  have hc := hpsi.continuousOn.comp
    (KineticPoint.homeomorphProd d).continuous.continuousOn
    (fun P hP => mem_image_of_mem _ hP)
  exact (hc.mono hEU).congr (fun P _ =>
    congrArg psi ((KineticPoint.equivProd d).symm_apply_apply P))

section
variable {A : FullKineticCoefficient d}

/-- Restriction preserves source admissibility without changing the constants. -/
theorem IsAdmissibleSupersolution.mono
    {O U : Set (KineticPoint d)} {p C_A : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (hUO : U ⊆ O) :
    IsAdmissibleSupersolution A U p C_A u :=
  ⟨hu.1.mono hUO, fun P R hR hQU psi hpsi =>
    hu.2 P R hR (hQU.trans hUO) psi hpsi⟩

/-- Increasing the comparison constant preserves the source inequality. -/
theorem IsAdmissibleSupersolution.mono_constant
    {O : Set (KineticPoint d)} {p C_A C_B : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (hAB : C_A ≤ C_B) :
    IsAdmissibleSupersolution A O p C_B u := by
  refine ⟨hu.1, fun P R hR hQ psi hpsi => (hu.2 P R hR hQ psi hpsi).trans ?_⟩
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (rpow_nonneg hR.le _)) ENNReal.toReal_nonneg

/-- The source norm may use a nonnegative majorant even for signed comparison data. -/
theorem IsAdmissibleSupersolution.nonnegative_constant {O : Set (KineticPoint d)} {p C_A : ℝ}
    {u : KineticPoint d → ℝ} (hu : IsAdmissibleSupersolution A O p C_A u) :
    IsAdmissibleSupersolution A O p (max C_A 0) u :=
  hu.mono_constant (le_max_left _ _)
end

end

section
open Set Parabolic
section
variable {psi : KineticPoint d → ℝ} {E : Set (KineticPoint d)} (h : IsSmoothNear psi E)
include h

/-- Positive rescaling and constant shifting preserve source-near smoothness. -/
theorem IsSmoothNear.affine (a b : ℝ) :
    IsSmoothNear (fun P => a * psi P + b) E := by
  obtain ⟨U, hU, hEU, hpsi⟩ := h
  exact ⟨U, hU, hEU, contDiffOn_const.mul hpsi |>.add contDiffOn_const⟩

/-- Near smoothness gives smoothness of each physical coordinate slice. -/
theorem IsSmoothNear.slices {P : KineticPoint d}
    (hP : P ∈ E) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => psi ⟨t, P.position, P.velocity⟩) P.time ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => psi ⟨P.time, x, P.velocity⟩) P.position ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => psi ⟨P.time, P.position, v⟩) P.velocity := by
  obtain ⟨U, hU, hEU, hpsi⟩ := h
  have ho :=
    (KineticPoint.homeomorphProd d).isOpenMap _ hU
  have hg := hpsi.contDiffAt (ho.mem_nhds (mem_image_of_mem _ (hEU hP)))
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (t, (P.position, P.velocity))) :=
    contDiff_id.prodMk contDiff_const
  have hx : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec d => (P.time, (x, P.velocity))) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hv : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : Vec d => (P.time, (P.position, v))) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have htime := hg.comp P.time ht.contDiffAt
  have hposition := hg.comp P.position hx.contDiffAt
  have hvelocity := hg.comp P.velocity hv.contDiffAt
  exact ⟨htime, hposition, hvelocity⟩

end

/-- The source backward operator is affine-linear on every smooth-near test. -/
theorem backwardOperator_affine (A : FullKineticCoefficient d)
    {psi : KineticPoint d → ℝ} {E : Set (KineticPoint d)}
    (hpsi : IsSmoothNear psi E) {P : KineticPoint d} (hP : P ∈ E) (a b : ℝ) :
    backwardOperator A (fun Q => a * psi Q + b) P = a * backwardOperator A psi P := by
  obtain ⟨ht, hx, hv⟩ := hpsi.slices hP
  have htd := ht.differentiableAt (by simp)
  have hxd := hx.differentiableAt (by simp)
  have hv2 := hv.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hf := comparison_const_formulas b P
  rw [backwardOperator_apply]
  rw [comparison_time_add (htd.const_mul a) (differentiableAt_const b),
    show kineticTimeDerivative (fun Q => a * psi Q) P =
      a * kineticTimeDerivative psi P from deriv_const_mul a htd, hf.1]
  rw [show kineticPositionGradient (fun Q => a * psi Q + b) P =
      a • kineticPositionGradient psi P + 0 by
    rw [show kineticPositionGradient (fun Q => a * psi Q + b) P =
        kineticPositionGradient (fun Q => a * psi Q) P +
          kineticPositionGradient (fun _ => b) P from
      classicalGradient_add ((differentiableAt_const a).mul hxd) (differentiableAt_const b)]
    rw [show kineticPositionGradient (fun Q => a * psi Q) P =
      a • kineticPositionGradient psi P from classicalGradient_const_mul a hxd, hf.2.1]]
  rw [comparison_hessian_add (contDiffAt_const.mul hv2) contDiffAt_const,
    hf.2.2.2, kineticVelocityHessian_eq_sliceHessian,
    sliceHessian_const_mul a hv2]
  simp only [add_zero, matrixContraction_smul_right, backwardOperator_apply,
    kineticVelocityHessian_eq_sliceHessian]
  unfold vecDot
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (P.velocity _) a]
  rw [← Finset.mul_sum]
  ring
end

section
open Set
section
variable (P₀ : KineticPoint d)

/-- Backward-cylinder closures are compact in physical coordinates. -/
theorem isCompact_closure_backwardCylinder (R : ℝ) (hR : 0 < R) :
    IsCompact (closure (backwardCylinder P₀ R)) := by
  have h := (isCompact_closure_forwardCylinder (kineticReflection P₀) R hR).image
    (continuous_kineticReflection d)
  rw [kineticReflection_image_closure, kineticReflection_image_forwardCylinder,
    kineticReflection_involutive P₀] at h
  exact h

/-- Every positive-radius source cylinder is nonempty. -/
theorem backwardCylinder_nonempty
    {R : ℝ} (hR : 0 < R) : (backwardCylinder P₀ R).Nonempty := by
  refine ⟨⟨P₀.time - R ^ 2 / 2, P₀.position - (R ^ 2 / 2) • P₀.velocity,
    P₀.velocity⟩, ?_⟩
  refine ⟨?_, ?_, center_mem_euclideanBall _ hR, ?_⟩
  · nlinarith [sq_pos_of_pos hR]
  · nlinarith [sq_pos_of_pos hR]
  · have heq : relativePosition P₀
        ⟨P₀.time - R ^ 2 / 2, P₀.position - (R ^ 2 / 2) • P₀.velocity,
          P₀.velocity⟩ = 0 := by
      ext i
      simp [relativePosition]
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hR 3)

/-- The bottom centre belongs to the source kinetic boundary. -/
theorem bottom_mem_kineticBoundary
    {R : ℝ} (hR : 0 < R) :
    (⟨P₀.time-R^2, P₀.position-R^2 • P₀.velocity, P₀.velocity⟩ : KineticPoint d) ∈
      kineticBoundary P₀ R := by
  let f : ℝ → KineticPoint d := fun t =>
    ⟨t, P₀.position + (t-P₀.time) • P₀.velocity, P₀.velocity⟩
  have hf : Continuous f := KineticPoint.continuous_mk continuous_id
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    continuous_const
  have hsub : f '' Ioo (P₀.time-R^2) P₀.time ⊆ backwardCylinder P₀ R := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨ht.1, ht.2, center_mem_euclideanBall _ hR, ?_⟩
    have heq : relativePosition P₀ (f t) = 0 := by
      ext i
      simp [relativePosition, f]
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hR 3)
  have ht : P₀.time-R^2 ∈ closure (Ioo (P₀.time-R^2) P₀.time) := by
    rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hR)).ne]
    exact ⟨le_rfl, sub_le_self _ (sq_nonneg R)⟩
  have hm := closure_mono hsub (hf.continuousOn.image_closure
    (mem_image_of_mem f ht))
  have heq : f (P₀.time-R^2) =
      ⟨P₀.time-R^2, P₀.position-R^2 • P₀.velocity, P₀.velocity⟩ := by
    ext i
    all_goals simp [f]
    all_goals ring
  rw [heq] at hm
  exact ⟨hm, Or.inl (Or.inl rfl)⟩

/-- Comparison boundaries are nonempty for every positive radius. -/
theorem kineticBoundary_nonempty
    {R : ℝ} (hR : 0 < R) : (kineticBoundary P₀ R).Nonempty :=
  ⟨_, bottom_mem_kineticBoundary P₀ hR⟩
end

end

section
open Set MeasureTheory
/-- Positive affine transformations preserve precisely the same Aleksandrov data. -/
theorem admissible_pos_affine {A : FullKineticCoefficient d}
    {O : Set (KineticPoint d)} {p C_A : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (a b : ℝ) (ha : 0 < a) :
    IsAdmissibleSupersolution A O p C_A (fun P => a * u P + b) := by
  refine ⟨continuousOn_const.mul hu.1 |>.add continuousOn_const, ?_⟩
  intro P₀ R hR hQ psi hpsi
  let phi : KineticPoint d → ℝ := fun P => a⁻¹ * psi P + (-b/a)
  have hphi : IsSmoothNear phi (closure (backwardCylinder P₀ R)) :=
    hpsi.affine _ _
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
    rw [congrFun hd P]
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  have hcompact := isCompact_closure_backwardCylinder P₀ R hR
  have hcont := hphi.continuousOn.sub (hu.1.mono hQ)
  have hab := hcompact.bddAbove_image hcont
  have hB : kineticBoundary P₀ R ⊆ closure (backwardCylinder P₀ R) := fun _ h => h.1
  have habB := (hcompact.bddAbove_image (hcont.sup (continuousOn_const (c := (0 : ℝ))))).mono
    (image_mono hB)
  have hne := (backwardCylinder_nonempty P₀ hR).mono subset_closure
  have hneB := kineticBoundary_nonempty P₀ hR
  have hs : sSup ((fun P => psi P-(a*u P+b)) '' closure (backwardCylinder P₀ R)) =
      a * sSup ((fun P => phi P-u P) '' closure (backwardCylinder P₀ R)) := by
    rw [hd]
    simpa only [add_zero, Pi.sub_apply] using sup_values_pos_affine hne hab a 0 ha
  have hsB : sSup ((fun P => max (psi P-(a*u P+b)) 0) '' kineticBoundary P₀ R) =
      a * sSup ((fun P => max (phi P-u P) 0) '' kineticBoundary P₀ R) := by
    rw [hm]
    simpa only [add_zero, Pi.sub_apply] using sup_values_pos_affine hneB habB a 0 ha
  have hsource : localizedSource A psi (fun P => a*u P+b) =ᵐ[
      volume.restrict (backwardCylinder P₀ R)] a • localizedSource A phi u := by
    filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet] with P hP
    have hop : backwardOperator A psi P = a * backwardOperator A phi P := by
      rw [heq]
      exact backwardOperator_affine A hphi (subset_closure hP) a b
    have hlt : a*u P+b < psi P ↔ u P < phi P := by
      rw [heq]
      exact (add_lt_add_iff_right b).trans (mul_lt_mul_iff_right₀ ha)
    simp only [localizedSource, indicator_apply, mem_ofPred_eq, hlt, hop, Pi.smul_apply,
      smul_eq_mul]
    split_ifs
    · rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    · simp only [mul_zero]
  have hn : (eLpNorm (localizedSource A psi (fun P => a*u P+b)) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R))).toReal =
      a * (eLpNorm (localizedSource A phi u) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [norm_eq_abs, abs_of_pos ha]
  rw [hs, hsB, hn]
  have h := mul_le_mul_of_nonneg_left (hu.2 P₀ R hR hQ phi hphi) ha.le
  convert h using 1
  ring
end

section
open Set MeasureTheory
open scoped MatrixOrder
/-- The four coefficient conditions of the full kinetic Hölder theorem. -/
abbrev FullElliptic {d : ℕ} (lam Lam : ℝ) (A : FullKineticCoefficient d) : Prop :=
  Measurable (fullKineticCoefficientAt A) ∧
  (∀ P, (fullKineticCoefficientAt A P).IsSymm) ∧
  (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
    lam • (1 : Mat d) ≤ fullKineticCoefficientAt A P) ∧
  (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
    fullKineticCoefficientAt A P ≤ Lam • (1 : Mat d))

/-- A smooth compactly supported product-coordinate cutoff for the source cap. -/
theorem exists_unit_cutoff (d : ℕ) :
    ∃ f : ℝ × (Vec d × Vec d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ P ∈ closure (cap d), f (KineticPoint.equivProd d P) = 1) ∧
      HasCompactSupport f ∧
      tsupport f ⊆ (KineticPoint.equivProd d) ''
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  let e := KineticPoint.homeomorphProd d
  have hK := (isCompact_closure_cap d).image e.continuous
  have hQ : IsOpen (e '' backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) :=
    e.isOpen_image.mpr (isOpen_backwardCylinder _ _ (by norm_num))
  have hKQ := image_mono (f := e) (cap_compact_inside d).2
  obtain ⟨U, hU, hKU, hUQ, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK hQ hKQ
  obtain ⟨f, hf, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hK.isClosed hKU
  refine ⟨f, hf, fun z => hrange (mem_range_self z), ?_, ?_, ?_⟩
  · intro P hP
    exact (hone _).mp (mem_image_of_mem e hP)
  · change IsCompact (closure (Function.support f))
    rwa [hsupport]
  · change closure (Function.support f) ⊆ _
    rwa [hsupport]
end

section
open Matrix
open scoped BigOperators MatrixOrder
section
variable (A : Mat d)

/-- Native rank-one contraction is the corresponding Euclidean quadratic form. -/
theorem matrixContraction_rankOne (p : Vec d) :
    matrixContraction A (fun i j => p i * p j) = vecDot p (A.mulVec p) := by
  unfold matrixContraction vecDot mulVec dotProduct
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Contraction against the identity is exactly the native matrix trace. -/
theorem matrixContraction_identity :
    matrixContraction A (1 : Mat d) = A.trace := by
  simp [matrixContraction, trace, diag, one_apply]

/-- The exact Gaussian Hessian contraction in native Euclidean coordinates. -/
theorem matrixContraction_gaussian (p : Vec d) (a R : ℝ) :
    matrixContraction A (fun i j => a * (4 * p i * p j - 2 * R * (1 : Mat d) i j)) =
      a * (4 * vecDot p (A.mulVec p) - 2 * R * A.trace) := by
  let K : Mat d := fun i j => p i * p j
  have hm : (fun i j => a * (4 * p i * p j - 2 * R * (1 : Mat d) i j)) =
      a • ((4 : ℝ) • K + (-2 * R) • (1 : Mat d)) := by
    ext i j
    change a * (4 * p i * p j - 2 * R * (1 : Mat d) i j) =
      a * ((4 : ℝ) * (p i * p j) + (-2 * R) * (1 : Mat d) i j)
    ring
  rw [hm, matrixContraction_smul_right, matrixContraction_add_right,
    matrixContraction_smul_right, matrixContraction_smul_right,
    matrixContraction_rankOne, matrixContraction_identity]
  ring

end

/-- Lower Loewner ellipticity yields the literal native quadratic lower bound. -/
theorem loewner_quadratic_lower {A : Mat d} {lam : ℝ}
    (hl : lam • (1 : Mat d) ≤ A) (p : Vec d) :
    lam * vecNormSq p ≤ vecDot p (A.mulVec p) := by
  have hp := (le_iff.mp hl).dotProduct_mulVec_nonneg p
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  change 0 ≤ vecDot p (A.mulVec p) - lam * vecNormSq p at hp
  linarith only [hp]

/-- Upper Loewner ellipticity bounds the coefficient trace by `d Lam`. -/
theorem loewner_trace_upper {A : Mat d} {Lam : ℝ}
    (hu : A ≤ Lam • (1 : Mat d)) : A.trace ≤ (d : ℝ) * Lam := by
  have hp := (le_iff.mp hu).trace_nonneg
  rw [trace_sub, trace_smul, trace_one] at hp
  simp at hp
  linarith only [hp]

/-- The inverse velocity covariance scalar is nonnegative on the definite strip. -/
theorem gramian_inv_velocity_nonneg {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ s) : 0 ≤ (gramian lam h s)⁻¹ 1 1 :=
  (posDef_gramian hlam hh hs).inv.posSemidef.diag_nonneg
end

section
open Set
/-- The product-coordinate inverse of the source affine map is smooth for every radius. -/
theorem contDiff_kineticAffineInverse_prod (P₀ : KineticPoint d) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Vec d × Vec d) =>
      KineticPoint.equivProd d
        (kineticAffineInverse P₀ R ((KineticPoint.equivProd d).symm z))) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Vec d × Vec d) =>
    ((z.1 - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • (z.2.1 - P₀.position - (z.1 - P₀.time) • P₀.velocity),
        R⁻¹ • (z.2.2 - P₀.velocity))))
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Vec d × Vec d) => z.1) := contDiff_fst
  have hx : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Vec d × Vec d) => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Vec d × Vec d) => z.2.2) :=
    contDiff_snd.comp contDiff_snd
  simpa only [Pi.smul_apply', Pi.sub_apply] using
    ((ht.sub contDiff_const).div_const (R ^ 2)).prodMk
      (((contDiff_const (c := ((R ^ 3)⁻¹ : ℝ))).smul
        ((hx.sub contDiff_const).sub
          ((ht.sub contDiff_const).smul (contDiff_const (c := P₀.velocity))))).prodMk
        ((contDiff_const (c := (R⁻¹ : ℝ))).smul (hv.sub contDiff_const)))

/-- The source cutoff scaled to a physical cylinder and level. -/
def scaledUnitCutoff (f : ℝ × (Vec d × Vec d) → ℝ)
    (P₀ : KineticPoint d) (R ell : ℝ) (P : KineticPoint d) : ℝ :=
  ell * f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))

section
variable {f : ℝ × (Vec d × Vec d) → ℝ}

/-- Smooth unit cutoffs give source-smooth tests near every set after affine transport. -/
theorem scaledUnitCutoff_isSmoothNear
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P₀ : KineticPoint d) (R ell : ℝ)
    (E : Set (KineticPoint d)) : IsSmoothNear (scaledUnitCutoff f P₀ R ell) E := by
  refine ⟨univ, isOpen_univ, subset_univ E, ?_⟩
  exact (contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))).contDiffOn

/-- The scaled cutoff stays between zero and its nonnegative level. -/
theorem scaledUnitCutoff_bounds
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (P₀ : KineticPoint d) (R ell : ℝ)
    (hell : 0 ≤ ell) (P : KineticPoint d) :
    0 ≤ scaledUnitCutoff f P₀ R ell P ∧ scaledUnitCutoff f P₀ R ell P ≤ ell := by
  obtain ⟨h0, h1⟩ := hf (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
  exact ⟨mul_nonneg hell h0, (mul_le_mul_of_nonneg_left h1 hell).trans_eq (mul_one ell)⟩

/-- The scaled plateau has exactly the prescribed level on the source affine cap. -/
theorem scaledUnitCutoff_eq_level
    (hf : ∀ P ∈ closure (cap d), f (KineticPoint.equivProd d P) = 1)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) (ell : ℝ)
    {P : KineticPoint d} (hP : P ∈ kineticAffine P₀ R '' cap d) :
    scaledUnitCutoff f P₀ R ell P = ell := by
  obtain ⟨Q, hQ, rfl⟩ := hP
  unfold scaledUnitCutoff
  rw [kineticAffineInverse_apply P₀ hR.ne' Q, hf Q (subset_closure hQ), mul_one]

/-- A unit cutoff supported inside the cylinder vanishes outside its affine image. -/
theorem scaledUnitCutoff_eq_zero_of_not_mem
    (hf : tsupport f ⊆ KineticPoint.equivProd d ''
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) (ell : ℝ)
    {P : KineticPoint d} (hP : P ∉ backwardCylinder P₀ R) :
    scaledUnitCutoff f P₀ R ell P = 0 := by
  have hz : f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P)) = 0 := by
    by_contra hn
    have hm := hf (subset_closure (show KineticPoint.equivProd d
      (kineticAffineInverse P₀ R P) ∈ Function.support f from hn))
    obtain ⟨Q, hQ, hEq⟩ := hm
    have hQP :=
      (KineticPoint.equivProd d).injective hEq
    rw [hQP] at hQ
    have ha := (kineticAffine_mem_cylinder P₀ _ hR).mpr hQ
    rw [kineticAffine_apply_inverse P₀ hR.ne' P] at ha
    exact hP ha
  simp only [scaledUnitCutoff, hz, mul_zero]

end

/-- The source kinetic boundary is disjoint from the open backward cylinder. -/
theorem kineticBoundary_not_mem_backwardCylinder {P₀ P : KineticPoint d}
    {R : ℝ} (hP : P ∈ kineticBoundary P₀ R) : P ∉ backwardCylinder P₀ R := by
  intro hQ
  rw [mem_kineticBoundary_iff] at hP
  obtain ⟨_, ht | hv | hx⟩ := hP
  · exact (ne_of_gt hQ.1) ht
  · exact (ne_of_lt hQ.2.2.1) hv
  · exact (ne_of_lt hQ.2.2.2) hx.1

/-- The cutoff has zero value on every source comparison boundary point. -/
theorem scaledUnitCutoff_boundary_eq_zero
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : tsupport f ⊆ KineticPoint.equivProd d ''
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) (ell : ℝ)
    {P : KineticPoint d} (hP : P ∈ kineticBoundary P₀ R) :
    scaledUnitCutoff f P₀ R ell P = 0 :=
  scaledUnitCutoff_eq_zero_of_not_mem hf P₀ hR ell
    (kineticBoundary_not_mem_backwardCylinder hP)
end

section
open Set MeasureTheory
/-- Every compact set in physical kinetic coordinates has finite native volume. -/
theorem kinetic_volume_compact_lt_top {K : Set (KineticPoint d)}
    (hK : IsCompact K) : volume K < ⊤ := by
  let e := KineticPoint.homeomorphProd d
  have hc := hK.image e.continuous
  have heq := (KineticPoint.measurePreserving_equivProd d).measure_preimage
    hc.measurableSet.nullMeasurableSet
  have hpre : (KineticPoint.equivProd d) ⁻¹' (e '' K) = K := by
    ext P
    exact (KineticPoint.equivProd d).injective.mem_set_image
  rw [hpre] at heq
  rw [heq]
  exact hc.measure_lt_top

/-- Positive-radius backward cylinders have finite native volume. -/
theorem volume_backwardCylinder_lt_top (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) : volume (backwardCylinder P₀ R) < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (kinetic_volume_compact_lt_top (isCompact_closure_backwardCylinder P₀ R hR))

/-- The density hypothesis bounds the volume of the strict sublevel set. -/
theorem near_full_sublevel_volume {O : Set (KineticPoint d)}
    (hO : IsOpen O) {u : KineticPoint d → ℝ} (hu : ContinuousOn u O)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (hQO : backwardCylinder P₀ R ⊆ O) (ell eta : ℝ)
    (hdensity : (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
      (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal) :
    (volume ({P | u P < ell} ∩ backwardCylinder P₀ R)).toReal ≤
      eta * (volume (backwardCylinder P₀ R)).toReal := by
  let Q := backwardCylinder P₀ R
  let E := {P | u P < ell} ∩ Q
  have hE : MeasurableSet E := by
    have ho : IsOpen ((O ∩ u ⁻¹' Iio ell) ∩ Q) :=
      (hu.isOpen_inter_preimage hO isOpen_Iio).inter
      (isOpen_backwardCylinder P₀ R hR)
    have heq : E = (O ∩ u ⁻¹' Iio ell) ∩ Q := by
      ext P
      change (u P < ell ∧ P ∈ Q) ↔ ((P ∈ O ∧ u P < ell) ∧ P ∈ Q)
      exact ⟨fun h => ⟨⟨hQO h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [heq]
    exact ho.measurableSet
  have hdiff : Q \ E = {P | ell ≤ u P} ∩ Q := by
    ext P
    simp only [E, mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hP, h⟩
      exact ⟨le_of_not_gt (fun ht => h ⟨ht, hP⟩), hP⟩
    · rintro ⟨huP, hP⟩
      exact ⟨hP, fun h => (not_lt_of_ge huP) h.1⟩
  have hsum := measureReal_inter_add_sdiff (μ := volume) (s := Q) hE
    (volume_backwardCylinder_lt_top P₀ hR).ne
  have hQE : Q ∩ E = E := inter_eq_right.mpr inter_subset_right
  rw [hQE, hdiff] at hsum
  change (volume E).toReal ≤ eta * (volume Q).toReal
  change (volume E).toReal + (volume ({P | ell ≤ u P} ∩ Q)).toReal =
    (volume Q).toReal at hsum
  linarith
end

section
open MeasureTheory
/-- Physical cylinder volume has the exact homogeneous coordinate dimension. -/
theorem volume_backwardCylinder_toReal (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) :
    (volume (backwardCylinder P₀ R)).toReal =
      R ^ (4 * d + 2) *
        (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal := by
  rw [← kineticAffine_image_unitCylinder P₀ hR, volume_kineticAffine_image P₀ hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hR _).le]

/-- The comparison radius, cutoff inverse-square factor and source volume powers cancel. -/
theorem near_full_radius_cancellation (d : ℕ) {R : ℝ} (hR : 0 < R) (p : ℝ) :
    R ^ (2 - (4 * (d : ℝ) + 2) / p) * (R ^ 2)⁻¹ *
      (R ^ (4 * d + 2)) ^ (1 / p : ℝ) = 1 := by
  rw [← rpow_natCast R 2, ← rpow_neg hR.le,
    ← rpow_natCast R (4 * d + 2), ← rpow_mul hR.le,
    ← rpow_add hR, ← rpow_add hR]
  have heq : (2 - (4 * (d : ℝ) + 2) / p) + -(2 : ℝ) +
      ((4 * d + 2 : ℕ) : ℝ) * (1 / p) = 0 := by
    push_cast
    ring
  norm_num only [Nat.cast_ofNat]
  rw [heq, rpow_zero]
end

section
open Set MeasureTheory
/-- Increasing a positive radius enlarges the literal Euclidean kinetic cylinder. -/
theorem backwardCylinder_radius_mono (P0 : KineticPoint d) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) : backwardCylinder P0 r ⊆ backwardCylinder P0 R := by
  have hR := hr.trans_le hrR
  have hsq := pow_le_pow_left₀ hr.le hrR 2
  have hcube := pow_le_pow_left₀ hr.le hrR 3
  intro P hP
  refine ⟨by linarith only [hP.1, hsq], hP.2.1, ?_, ?_⟩
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hP.2.2.1).trans_le hrR
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp
      hP.2.2.2).trans_le hcube

/-- At least one side of a real value threshold occupies half a finite sampling region. -/
theorem half_density_alternative (u : KineticPoint d → ℝ)
    (E : Set (KineticPoint d)) (b : ℝ) :
    (1 / 2 : ℝ) * (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal ∨
      (1 / 2 : ℝ) * (volume E).toReal ≤ (volume ({P | b ≤ u P} ∩ E)).toReal := by
  have heq : ({P | u P ≤ b} ∩ E) ∪ ({P | b ≤ u P} ∩ E) = E := by
    ext P
    simp
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases le_total (u P) b with hb | hb
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
  have hb := measureReal_union_le (μ := volume) ({P | u P ≤ b} ∩ E) ({P | b ≤ u P} ∩ E)
  rw [heq] at hb
  change (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal +
    (volume ({P | b ≤ u P} ∩ E)).toReal at hb
  by_cases h : (1 / 2 : ℝ) * (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal
  · exact Or.inl h
  · exact Or.inr (by linarith only [hb, h])
end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
