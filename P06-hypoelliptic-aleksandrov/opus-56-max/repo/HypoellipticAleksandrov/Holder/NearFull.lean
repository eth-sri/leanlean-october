module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.GaussianBarrierOverlapCompare
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.IsSmoothNearSlices
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import HypoellipticAleksandrov.Holder.StackRelativePath
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal MatrixOrder BigOperators Convolution

namespace KineticAleksandrovChallenge

/-- Positive affine transformations transport a finite real supremum exactly. -/
theorem sup_values_pos_affine {d : ℕ} {u : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (hne : E.Nonempty) (hab : BddAbove (u '' E))
    (a b : ℝ) (ha : 0 < a) :
    sSup ((fun P => a * u P + b) '' E) = a * sSup (u '' E) + b := by
  simpa [OrderIso.addRight_apply,
    image_image] using (((OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)).map_csSup'
    (hne.image u) hab).symm

/-- Positive affine transformations preserve precisely the same Aleksandrov data. -/
theorem admissible_pos_affine {d : ℕ} {A : FullKineticCoefficient d}
    {O : Set (KineticPoint d)} {p C_A : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (a b : ℝ) (ha : 0 < a) :
    IsAdmissibleSupersolution A O p C_A (fun P => a * u P + b) := by
  refine ⟨continuousOn_const.mul hu.1 |>.add continuousOn_const, ?_⟩
  intro P₀ R hR hQ psi hpsi
  let phi := fun P => a⁻¹ * psi P + (-b/a)
  have hphi : IsSmoothNear phi (closure (backwardCylinder P₀ R)) :=
    hpsi.affine _ _
  have heq : psi = fun P => a * phi P + b := by
    grind
  have hd : (fun P => psi P - (a*u P+b)) = fun P => a*(phi P-u P) := by
    grind
  have hm : (fun P => max (psi P-(a*u P+b)) 0) =
      fun P => a * max (phi P-u P) 0 := by
    funext P
    rw [congrFun hd P]
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  have hcompact := isCompact_closure_backwardCylinder P₀ R hR
  have hcont := hphi.continuousOn.sub (hu.1.mono hQ)
  have hB : kineticBoundary P₀ R ⊆ closure (backwardCylinder P₀ R) := fun _ h => h.1
  have habB := (hcompact.bddAbove_image (hcont.sup (continuousOn_const (c := (0 : ℝ))))).mono
    (image_mono hB)
  have hs : sSup ((fun P => psi P-(a*u P+b)) '' closure (backwardCylinder P₀ R)) =
      a * sSup ((fun P => phi P-u P) '' closure (backwardCylinder P₀ R)) := by
    rw [hd]
    simpa using sup_values_pos_affine ((backwardCylinder_nonempty P₀ hR).mono subset_closure) (hcompact.bddAbove_image hcont) a 0 ha
  have hsB : sSup ((fun P => max (psi P-(a*u P+b)) 0) '' kineticBoundary P₀ R) =
      a * sSup ((fun P => max (phi P-u P) 0) '' kineticBoundary P₀ R) := by
    rw [hm]
    simpa using sup_values_pos_affine (kineticBoundary_nonempty P₀ hR) habB a 0 ha
  have hsource : localizedSource A psi (fun P => a*u P+b) =ᵐ[
      volume.restrict (backwardCylinder P₀ R)] a • localizedSource A phi u := by
    filter_upwards [ae_restrict_mem (isOpen_backwardCylinder P₀ R hR).measurableSet] with P hP
    have hop : backwardOperator A psi P = a * backwardOperator A phi P := by
      rw [heq]
      -- The source backward operator is affine-linear on every smooth-near test.
      obtain ⟨ht, hx, hv⟩ := hphi.slices (subset_closure hP)
      have htd := ht.differentiableAt (by simp)
      have hxd := hx.differentiableAt (by simp)
      have hv2 := hv.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      have hf := comparison_const_formulas b P
      rw [backwardOperator_apply]
      rw [comparison_time_add (htd.const_mul a) (differentiableAt_const b),
        show kineticTimeDerivative (fun Q => a * phi Q) P =
          a * kineticTimeDerivative phi P from deriv_const_mul a htd, hf.1]
      rw [show kineticPositionGradient (fun Q => a * phi Q + b) P =
          a • kineticPositionGradient phi P + 0 by
        rw [show kineticPositionGradient (fun Q => a * phi Q + b) P =
            kineticPositionGradient (fun Q => a * phi Q) P +
              kineticPositionGradient (fun _ => b) P from
          classicalGradient_add ((differentiableAt_const a).mul hxd) (differentiableAt_const b)]
        rw [show kineticPositionGradient (fun Q => a * phi Q) P =
          a • kineticPositionGradient phi P from classicalGradient_const_mul a hxd, hf.2.1]]
      rw [comparison_hessian_add (contDiffAt_const.mul hv2) contDiffAt_const,
        hf.2.2.2, kineticVelocityHessian_eq_sliceHessian,
        sliceHessian_const_mul a hv2]
      simp [backwardOperator_apply,
        kineticVelocityHessian_eq_sliceHessian]
      unfold vecDot
      simp
      simp_rw [mul_left_comm (P.velocity _) a]
      rw [← Finset.mul_sum]
      ring
    have hlt : a*u P+b < psi P ↔ u P < phi P := by
      rw [heq]
      exact (add_lt_add_iff_right b).trans (mul_lt_mul_iff_right₀ ha)
    simp only [localizedSource, indicator_apply, mem_ofPred_eq, hlt, hop, Pi.smul_apply,
      smul_eq_mul]
    split_ifs
    · rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    · simp
  have hn : (eLpNorm (localizedSource A psi (fun P => a*u P+b)) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R))).toReal =
      a * (eLpNorm (localizedSource A phi u) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [Real.norm_eq_abs, abs_of_pos ha]
  rw [hsB, hn]
  have h := mul_le_mul_of_nonneg_left (hu.2 P₀ R hR hQ phi hphi) ha.le
  linarith

/-- A smooth test with zero localized source and controlled kinetic boundary lies below u. -/
theorem IsAdmissibleSupersolution.isComparable {d : ℕ} {A : FullKineticCoefficient d}
    {O : Set (KineticPoint d)} {p C_A : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) : IsComparable A O u := by
  refine ⟨hu.1, fun P₀ R hR hQO psi hpsi hboundary hsource => ?_⟩
  have hnorm : eLpNorm (localizedSource A psi u) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R)) = 0 := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_zero]
  have hsup : sSup ((fun P => max (psi P - u P) 0) '' kineticBoundary P₀ R) ≤ 0 := by
    apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
    rintro _ ⟨P, hP, rfl⟩
    exact max_le (sub_nonpos.mpr (hboundary P hP)) le_rfl
  have hbounded := (isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.continuousOn.sub (hu.1.mono hQO))
  intro P hP
  have hpoint := (le_csSup hbounded (mem_image_of_mem (fun T => psi T - u T) hP)).trans
    (hu.2 P₀ R hR hQO psi hpsi)
  rw [hnorm, ENNReal.toReal_zero, mul_zero, add_zero] at hpoint
  exact sub_nonpos.mp (hpoint.trans hsup)

/-- The closed cap envelope is compact in the physical coordinate topology. -/
theorem isCompact_closedCap (d : ℕ) : IsCompact (closedCap d) := (KineticPoint.homeomorphProd d).isCompact_preimage.mpr (isCompact_Icc.prod
    ((isCompact_euclideanClosedBall 0
      (by norm_num)).prod
      (isCompact_euclideanClosedBall 0
        (by norm_num))))

/-- Every limit point of the cap remains in its compact closed envelope. -/
theorem closure_cap_subset_closedCap (d : ℕ) : closure (cap d) ⊆ closedCap d :=
  closure_minimal (cap_subset_closedCap d) (isCompact_closedCap d).isClosed

/-- The cap closure is compact. -/
theorem isCompact_closure_cap (d : ℕ) : IsCompact (closure (cap d)) :=
  (isCompact_closedCap d).of_isClosed_subset isClosed_closure
    (closure_cap_subset_closedCap d)

/-- The source cap is compactly contained in the unit backward cylinder. -/
theorem cap_compact_inside (d : ℕ) :
    closure (cap d) ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 :=
  (closure_cap_subset_closedCap d).trans (closedCap_subset_unitCylinder d)

/-- A smooth compactly supported product-coordinate cutoff for the source cap. -/
theorem exists_unit_cutoff (d : ℕ) :
    ∃ f : ℝ × (Vec d × Vec d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ P ∈ closure (cap d), f (KineticPoint.equivProd d P) = 1) ∧
      tsupport f ⊆ (KineticPoint.equivProd d) ''
        backwardCylinder ⟨0, 0, 0⟩ 1 := by
  let e := KineticPoint.homeomorphProd d
  have hK := (isCompact_closure_cap d).image e.continuous
  obtain ⟨U, hU, hKU, hUQ, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK (e.isOpen_image.mpr (isOpen_backwardCylinder _ _ (by norm_num))) (image_mono (cap_compact_inside d))
  obtain ⟨f, hf, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hU hK.isClosed hKU
  refine ⟨f, hf, fun z => hrange (mem_range_self z), ?_, ?_⟩
  · intro P hP
    exact (hone _).mp (mem_image_of_mem e hP)
  · change closure (Function.support f) ⊆ _
    rw [hsupport]
    exact hUQ

/-- The source cutoff scaled to a physical cylinder and level. -/
def scaledUnitCutoff {d : ℕ} (f : ℝ × (Vec d × Vec d) → ℝ)
    (P₀ : KineticPoint d) (R ell : ℝ) (P : KineticPoint d) : ℝ :=
  ell * f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))

/-- Positive-radius backward cylinders have finite native volume. -/
theorem volume_backwardCylinder_lt_top {d : ℕ} (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) : volume (backwardCylinder P₀ R) < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (by
        let e := KineticPoint.homeomorphProd d
        have hc := (isCompact_closure_backwardCylinder P₀ R hR).image e.continuous
        have heq := (KineticPoint.measurePreserving_equivProd d).measure_preimage
          hc.measurableSet.nullMeasurableSet
        have hpre : (KineticPoint.equivProd d) ⁻¹' (e '' (closure (backwardCylinder P₀ R))) = (closure (backwardCylinder P₀ R)) := by
          ext P
          exact (KineticPoint.equivProd d).injective.mem_set_image
        rw [hpre] at heq
        rw [heq]
        exact hc.measure_lt_top)

/-- Increasing the comparison constant preserves the source inequality. -/
theorem IsAdmissibleSupersolution.mono_constant {d : ℕ} {A : FullKineticCoefficient d}
    {O : Set (KineticPoint d)} {p C_A C_B : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (hAB : C_A ≤ C_B) :
    IsAdmissibleSupersolution A O p C_B u := by
  refine ⟨hu.1, fun P R hR hQ psi hpsi => (hu.2 P R hR hQ psi hpsi).trans ?_⟩
  gcongr

/-- The source norm may use a nonnegative majorant even for signed comparison data. -/
theorem IsAdmissibleSupersolution.nonnegative_constant {d : ℕ}
    {A : FullKineticCoefficient d} {O : Set (KineticPoint d)} {p C_A : ℝ}
    {u : KineticPoint d → ℝ} (hu : IsAdmissibleSupersolution A O p C_A u) :
    IsAdmissibleSupersolution A O p (max C_A 0) u :=
  hu.mono_constant (le_max_left _ _)

/-- The product-coordinate inverse of the source affine map is smooth for every radius. -/
theorem contDiff_kineticAffineInverse_prod {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      KineticPoint.equivProd d
        (kineticAffineInverse P₀ R ((KineticPoint.equivProd d).symm z))) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Vec d × Vec d) =>
    ((z.1 - P₀.time) / R ^ 2,
      ((R ^ 3)⁻¹ • (z.2.1 - P₀.position - (z.1 - P₀.time) • P₀.velocity),
        R⁻¹ • (z.2.2 - P₀.velocity))))
  fun_prop

/-- A unit cutoff supported inside the cylinder vanishes outside its affine image. -/
theorem scaledUnitCutoff_eq_zero_of_not_mem {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : tsupport f ⊆ KineticPoint.equivProd d ''
      backwardCylinder ⟨0, 0, 0⟩ 1)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) (ell : ℝ)
    {P : KineticPoint d} (hP : P ∉ backwardCylinder P₀ R) :
    scaledUnitCutoff f P₀ R ell P = 0 := by
  have hz : f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P)) = 0 := by
    by_contra hn
    obtain ⟨Q, hQ, hEq⟩ := (hf (subset_closure (hn)))
    rw [(KineticPoint.equivProd d).injective hEq] at hQ
    have ha := (kineticAffine_mem_cylinder P₀ _ hR).mpr hQ
    rw [kineticAffine_apply_inverse P₀ hR.ne' P] at ha
    exact hP ha
  simp [scaledUnitCutoff, hz]

/-- A positive lower Loewner bound and a scalar upper Loewner bound control
every matrix entry by the upper scalar. -/
theorem abs_apply_le_of_loewner
    {d : ℕ} {lam Lam : ℝ} {A : Mat d}
    (hlam : 0 < lam)
    (hlower : lam • 1 ≤ A)
    (hupper : A ≤ Lam • 1)
    (i j : Fin d) :
    |A i j| ≤ Lam := by
  classical
  have hA := (posDef_of_loewner_lower hlam hlower).posSemidef
  have hgap := Matrix.le_iff.mp hupper
  have hsymm : A i j = A j i := by
    simpa using (hA.isHermitian.apply i j).symm
  have hii_nonneg : 0 ≤ A i i := hA.diag_nonneg
  have hii_upper : A i i ≤ Lam := by
    have := hgap.diag_nonneg (i := i)
    simpa using this
  have hjj_upper : A j j ≤ Lam := by
    have := hgap.diag_nonneg (i := j)
    simpa using this
  by_cases hij : i = j
  · grind
  · have hplus := hA.dotProduct_mulVec_nonneg
        (Pi.single i 1 + Pi.single j 1)
    have hminus := hA.dotProduct_mulVec_nonneg
        (Pi.single i 1 - Pi.single j 1)
    have hplus' : 0 ≤ A i i + A i j + A j i + A j j := by
      have h : 0 ≤ A i i + A i j + (A j i + A j j) := by
        simpa [Matrix.mulVec, mul_add] using hplus
      linarith
    have hminus' : 0 ≤ A i i - A i j - A j i + A j j := by
      have h : A j i ≤ A i i - A i j + A j j := by
        simpa [Matrix.mulVec] using hminus
      linarith
    rw [hsymm] at hplus' hminus'
    rw [abs_le]
    constructor <;> linarith

/-- The velocity slice of the unit product cutoff. -/
def unitCutoffVelocitySlice {d : ℕ}
    (f : ℝ × (Vec d × Vec d) → ℝ) (Q : KineticPoint d) : Vec d → ℝ :=
  fun w => f (Q.time, (Q.position, w))

/-- The time-plus-transport jet scales by the exact inverse-square radius. -/
theorem scaledUnitCutoff_transport {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P₀ P : KineticPoint d) (R ell : ℝ) :
    kineticTimeDerivative (scaledUnitCutoff f P₀ R ell) P +
      vecDot P.velocity (kineticPositionGradient (scaledUnitCutoff f P₀ R ell) P) =
      ell * (R ^ 2)⁻¹ *
        fderiv ℝ f (KineticPoint.equivProd d (kineticAffineInverse P₀ R P))
          (1, ((kineticAffineInverse P₀ R P).velocity, 0)) := by
  let Q := kineticAffineInverse P₀ R P
  have hq : KineticPoint.equivProd d
      (kineticAffineInverse P₀ R
        ⟨P.time + 0, P.position + (0 : ℝ) • P.velocity, P.velocity⟩) =
      KineticPoint.equivProd d Q := by aesop
  have hd := (hf.differentiable (by simp)).differentiableAt
    (x := KineticPoint.equivProd d Q)
  rw [← hq] at hd
  -- The unit free-transport direction under the inverse physical affine coordinates.
  have hasDerivAt_inverse_transport : HasDerivAt (fun t => KineticPoint.equivProd d
        (kineticAffineInverse P₀ R ⟨P.time + t, P.position + t • P.velocity, P.velocity⟩))
        ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0 := by
    have ht :=
      (hasDerivAt_id 0).const_add P.time
    have hx : HasDerivAt (fun t : ℝ => P.position + t • P.velocity) P.velocity 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const P.velocity).const_add P.position
    change HasDerivAt (fun t =>
      ((P.time + t - P₀.time) / R ^ 2,
        ((R ^ 3)⁻¹ • (P.position + t • P.velocity - P₀.position -
          (P.time + t - P₀.time) • P₀.velocity), R⁻¹ • (P.velocity - P₀.velocity))))
      ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) 0
    simpa using
      ((ht.sub_const P₀.time).div_const (R ^ 2)).prodMk ((((hx.sub_const P₀.position).sub
      ((ht.sub_const P₀.time).smul_const P₀.velocity)).const_smul ((R ^ 3)⁻¹)).prodMk (hasDerivAt_const 0 (R⁻¹ • (P.velocity - P₀.velocity))))
  have hc := (hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_inverse_transport)).const_mul ell
  have hsame : kineticTimeDerivative (scaledUnitCutoff f P₀ R ell) P +
      vecDot P.velocity (kineticPositionGradient (scaledUnitCutoff f P₀ R ell) P) =
      ell * fderiv ℝ f (KineticPoint.equivProd d Q)
        ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) := by
    -- Smoothness of a scaled cutoff in the existing raw product coordinates.
    apply (hasDerivAt_kinetic_transport
    ((contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))).differentiable (by simp)).differentiableAt
      ).unique
    aesop
  have hv : ((R ^ 2)⁻¹, ((R ^ 3)⁻¹ • (P.velocity - P₀.velocity), 0)) =
      (R ^ 2)⁻¹ • ((1, (Q.velocity, 0)) : ℝ × (Vec d × Vec d)) := by
    ext i
    all_goals simp [Q, kineticAffineInverse, relativeVelocity]
    all_goals ring
  rw [hsame, hv, map_smul]
  simp
  ring

/-- The physical velocity Hessian scales by level times inverse-square radius. -/
theorem scaledUnitCutoff_velocityHessian {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P₀ P : KineticPoint d) (R ell : ℝ) :
    kineticVelocityHessian (scaledUnitCutoff f P₀ R ell) P =
      (ell * (R ^ 2)⁻¹) • sliceHessian
        (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
        (kineticAffineInverse P₀ R P).velocity := by
  let Q := kineticAffineInverse P₀ R P
  let g := unitCutoffVelocitySlice f Q
  let w₀ := -(R⁻¹ • P₀.velocity)
  -- A source-smooth product cutoff has smooth velocity slices.
  have hg : ContDiff ℝ 2 g :=
    (hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le (by simp)
  have heq : (fun w => scaledUnitCutoff f P₀ R ell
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
    simp_all
  have hbase : w₀ + R⁻¹ • P.velocity = Q.velocity := by
    ext i
    simp [w₀, Q, kineticAffineInverse, relativeVelocity]
    ring
  have hgmap : ContDiff ℝ 2 (fun w => g (w₀ + R⁻¹ • w)) := by
    fun_prop
  rw [kineticVelocityHessian_eq_sliceHessian, heq,
    sliceHessian_const_mul ell hgmap.contDiffAt,
    sliceHessian_affine hg.contDiffAt, hbase]
  simp [smul_smul, inv_pow]
  rfl

/-- The physical backward operator is the exact inverse-square unit jet expression. -/
theorem scaledUnitCutoff_backwardOperator {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (A : FullKineticCoefficient d)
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

/-- Derivative of `x ↦ c x w` in the direction `v`, for a differentiable `c`. -/
theorem fderiv_clm_apply_const_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → E →L[ℝ] F} {x : E}
    (hc : DifferentiableAt ℝ c x) (w v : E) :
    fderiv ℝ (fun y => c y w) x v = fderiv ℝ c x v w := by
  have := (hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  simp_all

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
  have hfd : ∀ w, fderiv ℝ (fun z => f (ι z)) w = (fderiv ℝ f (ι w)).comp J :=
    fun w => (((hf.differentiable (by norm_num)) (ι w)).hasFDerivAt.comp w (hι w)).fderiv
  rw [← fderiv_clm_apply_const_eval ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) (basisVec j) (basisVec i)]
  have hfun : (fun w => fderiv ℝ (fun z => f (ι z)) w (basisVec j)) =
      fun w => fderiv ℝ f (ι w) (J (basisVec j)) := by
    grind
  rw [hfun]
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x)
  rw [show (fun w => fderiv ℝ f (ι w) (J (basisVec j))) =
    (fun z => fderiv ℝ f z (J (basisVec j))) ∘ ι from rfl, ((hdf.clm_apply (differentiableAt_const (J (basisVec j)))).hasFDerivAt.comp x (hι x)).fderiv]
  simp
  rw [fderiv_clm_apply_const_eval hdf]

/-- The unit velocity Hessian depends continuously on the physical point. -/
theorem continuous_unitCutoffVelocityHessian {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun Q =>
      sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  -- Unit velocity-Hessian entries are the corresponding ambient coordinate derivatives.
  exact ((((((hf.of_le (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous.comp (KineticPoint.homeomorphProd d).continuous).clm_apply
    (continuous_const )).clm_apply (continuous_const
    )).congr (fun Q => ((by
        change sliceHessian (fun w => f (Q.time, (Q.position, w))) Q.velocity i j =
          fderiv ℝ (fderiv ℝ f) (Q.time, (Q.position, Q.velocity))
            (0, (0, basisVec i)) (0, (0, basisVec j))
        simpa
          using sliceHessian_comp_affine_embedding (hf.of_le (by simp))
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)) (fun w => (hasFDerivAt_const Q.time w).prodMk
            ((hasFDerivAt_const Q.position w).prodMk (hasFDerivAt_id w))) Q.velocity i j : sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity i j =
            fderiv ℝ (fderiv ℝ f) (KineticPoint.equivProd d Q)
              (0, (0, basisVec i)) (0, (0, basisVec j)))).symm)

/-- The unit transport derivative depends continuously on the physical point. -/
theorem continuous_unitCutoffTransport {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun Q =>
      fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0))) := (((hf.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).fderiv_right
    (m := 1) (by norm_num)).continuous.comp (KineticPoint.homeomorphProd d).continuous).clm_apply
    (continuous_const.prodMk (continuous_velocity.prodMk continuous_const))

/-- The full Borel coefficient and smooth jets give a measurable cutoff operator. -/
theorem measurable_scaledUnitCutoff_backwardOperator {d : ℕ}
    {f : ℝ × (Vec d × Vec d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {A : FullKineticCoefficient d}
    (hA : Measurable (fullKineticCoefficientAt A))
    (P₀ : KineticPoint d) (R ell : ℝ) :
    Measurable (backwardOperator A (scaledUnitCutoff f P₀ R ell)) := by
  have hH := ((continuous_unitCutoffVelocityHessian hf).comp
    (continuous_kineticAffineInverse P₀ R)).measurable
  have hC : Measurable (fun P => matrixContraction (fullKineticCoefficientAt A P)
      (sliceHessian (unitCutoffVelocitySlice f (kineticAffineInverse P₀ R P))
        (kineticAffineInverse P₀ R P).velocity)) := by
    apply Finset.measurable_sum
    intro i _
    fun_prop
  convert ((measurable_const ).mul (((continuous_unitCutoffTransport hf).comp
    (continuous_kineticAffineInverse P₀ R)).measurable.sub hC)) using 1
  funext P
  exact scaledUnitCutoff_backwardOperator hf A P₀ P R ell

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
    simpa [E, Set.preimage, mem_Iio, inter_comm] using
      (hu.isOpen_inter_preimage hQ (isOpen_Iio )).measurableSet
  have hbound : ∀ᵐ P ∂(volume.restrict Q),
      ‖localizedSource A psi u P‖ ≤ ‖E.indicator (fun _ => B) P‖ := by
    filter_upwards [ae_restrict_mem hQ.measurableSet, hop] with P hP hb
    by_cases hs : u P < psi P
    · have hPE : P ∈ E := ⟨hs.trans_le (hlevel P hP), hP⟩
      rw [indicator_of_mem hPE]
      simp only [localizedSource, indicator, Real.norm_eq_abs]
      grind
    · simp only [localizedSource, indicator, mem_ofPred_eq, hs, ite_false, norm_zero]
      exact norm_nonneg _
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  -- Smooth tests with a measurable operator have measurable localized sources on open sets.
  have hnorm := eLpNorm_mono_ae (p := ENNReal.ofReal p) (by
      have hE : MeasurableSet (Q ∩ {P | u P < psi P}) := by
        simpa [Set.preimage, sub_pos] using
          ((hpsi.sub hu).isOpen_inter_preimage hQ (isOpen_Ioi (a := 0))).measurableSet
      have hm : AEStronglyMeasurable
          ((Q ∩ {P | u P < psi P}).indicator
            (fun P => max (backwardOperator A psi P) 0)) volume :=
        ((hopm.max measurable_const).aestronglyMeasurable).indicator hE
      apply hm.restrict.congr
      filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
      simp [localizedSource, indicator, hP]) hbound
  rw [eLpNorm_indicator_const hE.nullMeasurableSet
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at hnorm
  have hmeasure : (volume.restrict Q) E = volume E := by
    rw [Measure.restrict_apply hE, inter_eq_left.mpr inter_subset_right]
  rw [hmeasure, ENNReal.toReal_ofReal hp0.le] at hnorm
  simpa [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB,
    ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg
      (one_div_nonneg.mpr hp0.le) (measure_ne_top_of_subset inter_subset_right hQfinite))) hnorm

/-- The source near-full estimate, with the nonnegative constant needed by its threshold. -/
theorem near_full_with_nonneg_constant (d : ℕ) (Lam p C_A : ℝ) (hp : 1 ≤ p) :
    ∃ C₁ , ∀ lam , 0 < lam → lam ≤ Lam →
      ∀ A , FullElliptic lam Lam A →
      ∀ P₀ R ell eta,
        0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
      ∀ O , IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u , (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
  obtain ⟨f, hf, hrange, hcap, hsupport⟩ := exists_unit_cutoff d
  -- Ellipticity and exact affine jets yield the source cutoff bound with uniform constants.
  obtain ⟨C₀, hC₀, hop⟩ : ∃ C₀ , 0 ≤ C₀ ∧ ∀ lam , 0 < lam →
        ∀ A , FullElliptic lam Lam A →
        ∀ P₀ R ell, 0 < R → 0 ≤ ell →
        ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          |backwardOperator A (scaledUnitCutoff f P₀ R ell) P| ≤ C₀ * ell * (R ^ 2)⁻¹ := by
    -- Compact unit geometry gives a matrix-entry-uniform bound on the cutoff jet.
    obtain ⟨C₀, hC₀, hbound⟩ : ∃ C₀ , 0 ≤ C₀ ∧ ∀ Q ∈ closure
          (backwardCylinder ⟨0, 0, 0⟩ 1),
          ∀ B , (∀ i j, |B i j| ≤ |Lam|) →
            |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
              matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ C₀ := by
      let K := closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
      let S : Set (Mat d) := {B | ∀ i j, B i j ∈ Icc (-|Lam|) |Lam|}
      have hK : IsCompact K := isCompact_closure_backwardCylinder _ 1 (by norm_num)
      have hS : IsCompact S :=
        isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
      -- The unit jet expression is jointly continuous in point and matrix entries.
      have continuous_unitCutoffJet : Continuous (fun z : KineticPoint d × Mat d =>
            fderiv ℝ f (KineticPoint.equivProd d z.1) (1, (z.1.velocity, 0)) -
              matrixContraction z.2 (sliceHessian (unitCutoffVelocitySlice f z.1) z.1.velocity)) := by
        apply ((continuous_unitCutoffTransport hf).comp continuous_fst).sub
        have hH : Continuous (fun z : KineticPoint d × Mat d =>
            sliceHessian (unitCutoffVelocitySlice f z.1) z.1.velocity) :=
          (continuous_unitCutoffVelocityHessian hf).comp continuous_fst
        apply continuous_finsetSum
        intro i _
        fun_prop
      obtain ⟨M, hM⟩ := (hK.prod hS).exists_bound_of_continuousOn
        (continuous_unitCutoffJet).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun Q hQ B hB => ?_⟩
      have hBS := fun i j => abs_le.mp (hB i j)
      exact (show |fderiv ℝ f (KineticPoint.equivProd d Q) (1, (Q.velocity, 0)) -
        matrixContraction B (sliceHessian (unitCutoffVelocitySlice f Q) Q.velocity)| ≤ M by
          simpa using hM (Q, B) ⟨hQ, hBS⟩).trans (le_max_left _ _)
    refine ⟨C₀, hC₀, fun lam hlam A hA P₀ R ell hR hell => ?_⟩
    have hQ := isOpen_backwardCylinder P₀ R hR
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae hA.2.2.1, ae_restrict_of_ae hA.2.2.2] with P hP hl hu
    have hunit : kineticAffineInverse P₀ R P ∈
        backwardCylinder ⟨0, 0, 0⟩ 1 := by
      apply (kineticAffine_mem_cylinder P₀ _ hR).mp
      simpa only [kineticAffine_apply_inverse P₀ hR.ne' P] using hP
    have hB :=
      fun i j =>
        (abs_apply_le_of_loewner hlam hl hu i j).trans (le_abs_self Lam)
    have hb := hbound _ (subset_closure hunit) _ hB
    rw [scaledUnitCutoff_backwardOperator hf, abs_mul,
      abs_of_nonneg (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))]
    calc
      _ ≤ ell * (R ^ 2)⁻¹ * C₀ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hell (inv_nonneg.mpr (sq_nonneg R)))
      _ = C₀ * ell * (R ^ 2)⁻¹ := by ring
  let V := (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal
  let C₁ := max C_A 0 * C₀ * V ^ (1 / p)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hCA : 0 ≤ max C_A 0 := le_max_right _ _
  refine ⟨C₁, ?_⟩
  intro lam hlam hLam A hA P₀ R ell eta hR hell heta heta1 O hO hQO u hu0 hu hdensity P hP
  let Q := backwardCylinder P₀ R
  let psi := scaledUnitCutoff f P₀ R ell
  have hQU := subset_closure.trans hQO
  have hEll : 0 < lam ∧ lam ≤ Lam := ⟨hlam, hLam⟩
  have hEta : eta ∈ Ioo (0 : ℝ) 1 := ⟨heta, heta1⟩
  have hB :=
    mul_nonneg (mul_nonneg hC₀ hell) (inv_nonneg.mpr (sq_nonneg R))
  have hopQ := hop lam hEll.1 A hA P₀ R ell hR hell
  -- Smooth unit cutoffs give source-smooth tests near every set after affine transport.
  have scaledUnitCutoff_isSmoothNear : IsSmoothNear (scaledUnitCutoff f P₀ R ell) (closure Q) := ⟨univ, isOpen_univ, subset_univ (closure Q), (contDiff_const.mul (hf.comp (contDiff_kineticAffineInverse_prod P₀ R))).contDiffOn⟩
  have hsmooth := scaledUnitCutoff_isSmoothNear
  have hpsi := hsmooth.continuousOn
  have huQ := hu.1.mono hQU
  -- The scaled cutoff stays between zero and its nonnegative level.
  have hnorm := localizedSource_norm_le_sublevel_volume A
    (isOpen_backwardCylinder P₀ R hR) (volume_backwardCylinder_lt_top P₀ hR).ne
    (hpsi.mono subset_closure) huQ
    (measurable_scaledUnitCutoff_backwardOperator hf hA.1 P₀ R ell)
    ell (C₀ * ell * (R ^ 2)⁻¹) p hB hp
    (fun T _ => ((by
        obtain ⟨h0, h1⟩ := hrange (KineticPoint.equivProd d (kineticAffineInverse P₀ R T))
        exact ⟨mul_nonneg hell h0, (mul_le_mul_of_nonneg_left h1 hell).trans_eq (mul_one ell)⟩ : 0 ≤ scaledUnitCutoff f P₀ R ell T ∧ scaledUnitCutoff f P₀ R ell T ≤ ell)).2) hopQ
  -- The density hypothesis bounds the volume of the strict sublevel set.
  have near_full_sublevel_volume : (volume ({P | u P < ell} ∩ backwardCylinder P₀ R)).toReal ≤
        eta * (volume (backwardCylinder P₀ R)).toReal := by
    let Q := backwardCylinder P₀ R
    let E := {P | u P < ell} ∩ Q
    have hE : MeasurableSet E := by
      have heq : E = (O ∩ u ⁻¹' Iio ell) ∩ Q := by
        aesop
      rw [heq]
      exact ((hu.1.isOpen_inter_preimage hO isOpen_Iio).inter
        (isOpen_backwardCylinder P₀ R hR)).measurableSet
    have hdiff : Q \ E = {P | ell ≤ u P} ∩ Q := by
      aesop
    have hsum := measureReal_inter_add_sdiff hE
      (volume_backwardCylinder_lt_top P₀ hR).ne
    rw [inter_eq_right.mpr inter_subset_right, hdiff] at hsum
    change (volume E).toReal + (volume ({P | ell ≤ u P} ∩ Q)).toReal =
      (volume Q).toReal at hsum
    linarith
  have hdens := near_full_sublevel_volume
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hdens
    (one_div_nonneg.mpr hp0.le)
  have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left hrpow hB)
  -- Physical cylinder volume has the exact homogeneous coordinate dimension.
  have volume_backwardCylinder_toReal : (volume (backwardCylinder P₀ R)).toReal =
        R ^ (4 * d + 2) *
          (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal := by
    rw [← kineticAffine_image_unitCylinder P₀ hR, volume_kineticAffine_image P₀ hR,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hR _).le]
  rw [volume_backwardCylinder_toReal,
    Real.mul_rpow hEta.1.le (mul_nonneg (pow_pos hR _).le hV),
    Real.mul_rpow (pow_pos hR _).le hV] at hnorm'
  -- The comparison radius, cutoff inverse-square factor and source volume powers cancel.
  have near_full_radius_cancellation : R ^ (2 - (4 * (d : ℝ) + 2) / p) * (R ^ 2)⁻¹ *
        (R ^ (4 * d + 2)) ^ (1 / p : ℝ) = 1 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_neg hR.le,
      ← Real.rpow_natCast R (4 * d + 2), ← Real.rpow_mul hR.le,
      ← Real.rpow_add hR, ← Real.rpow_add hR]
    have heq : (2 - (4 * (d : ℝ) + 2) / p) + -(2 : ℝ) +
        ((4 * d + 2 : ℕ) : ℝ) * (1 / p) = 0 := by
      push_cast
      ring
    norm_num only [Nat.cast_ofNat]
    rw [heq, Real.rpow_zero]
  have hscale := near_full_radius_cancellation
  have hmul : max C_A 0 * R ^ (2 - (4 * d + 2) / p) *
      (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p) (volume.restrict Q)).toReal ≤
        C₁ * eta ^ (1 / p) * ell := by
    calc
      _ ≤ max C_A 0 * R ^ (2 - (4 * d + 2) / p) *
          (C₀ * ell * (R ^ 2)⁻¹ *
            (eta ^ (1 / p) * ((R ^ (4 * d + 2)) ^ (1 / p) * V ^ (1 / p)))) :=
        mul_le_mul_of_nonneg_left hnorm' (mul_nonneg hCA (Real.rpow_nonneg hR.le _))
      _ = C₁ * eta ^ (1 / p) * ell := by
        calc
          _ = (max C_A 0 * C₀ * V ^ (1 / p)) * eta ^ (1 / p) * ell *
              (R ^ (2 - (4 * d + 2) / p) * (R ^ 2)⁻¹ *
                (R ^ (4 * d + 2)) ^ (1 / p)) := by ring
          _ = _ := by rw [hscale, mul_one]
  have hboundary : sSup ((fun T => max (psi T - u T) 0) '' kineticBoundary P₀ R) ≤ 0 := by
    apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
    rintro _ ⟨T, hT, rfl⟩
    -- The cutoff has zero value on every source comparison boundary point.
    have scaledUnitCutoff_boundary_eq_zero : scaledUnitCutoff f P₀ R ell T = 0 := scaledUnitCutoff_eq_zero_of_not_mem hsupport P₀ hR ell
        (by
            intro hQ
            rw [mem_kineticBoundary_iff] at hT
            obtain ⟨_, ht | hv | hx⟩ := hT
            · simp_all
            · exact (ne_of_lt hQ.2.2.1) hv
            · exact (ne_of_lt hQ.2.2.2) hx.1)
    have hz := scaledUnitCutoff_boundary_eq_zero
    have hn := hu0 T (hQO hT.1)
    change max (scaledUnitCutoff f P₀ R ell T - u T) 0 ≤ 0
    rw [hz, zero_sub]
    exact max_le (neg_nonpos.mpr hn) le_rfl
  have hPunit : P ∈ Q := by
    obtain ⟨T, hT, rfl⟩ := hP
    exact (kineticAffine_mem_cylinder P₀ T hR).mpr
      ((cap_compact_inside d) (subset_closure hT))
  have hbounded := (isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.sub (hu.1.mono hQO))
  have hpoint := (le_csSup hbounded (mem_image_of_mem (fun T => psi T - u T)
    (subset_closure hPunit))).trans (hu.nonnegative_constant.2 P₀ R hR hQO psi hsmooth)
  -- The scaled plateau has exactly the prescribed level on the source affine cap.
  have scaledUnitCutoff_eq_level : scaledUnitCutoff f P₀ R ell P = ell := by
    obtain ⟨Q, hQ, rfl⟩ := hP
    unfold scaledUnitCutoff
    rw [kineticAffineInverse_apply P₀ hR.ne' Q, hcap Q (subset_closure hQ), mul_one]
  have hplateau : psi P = ell := scaledUnitCutoff_eq_level
  rw [hplateau] at hpoint
  have hlast := hpoint.trans (add_le_add hboundary hmul)
  simp only [zero_add] at hlast
  linarith only [hlast]

/-- The exact source near-full conditions, with its constant fixed before ellipticity data. -/
theorem near_full (d : ℕ) (hd : 1 ≤ d) (Lam p C_A : ℝ) (hp : 1 ≤ p) :
    ∃ C₁ , ∀ lam , 0 < lam → lam ≤ Lam →
      ∀ A , FullElliptic lam Lam A →
      ∀ P₀ R ell eta,
        0 < R → 0 ≤ ell → 0 < eta → eta < 1 →
      ∀ O , IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u , (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (1 - C₁ * eta ^ (1 / p)) * ell ≤ u P := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨C₁, hC₁⟩ := near_full_with_nonneg_constant (n + 1) Lam p C_A hp
    tauto

end KineticAleksandrovChallenge
