module

public import HypoellipticAleksandrov.Parabolic.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Time--velocity derivatives

This module supplies velocity-only coordinate derivatives of scalar functions
on the product carrier `TimeVelocity d`, together with the coordinate bridge
for determinants of continuous linear endomorphisms of that carrier.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter Matrix
open scoped BigOperators Topology

theorem deriv_deriv_nonpos_of_isLocalMax_local
    {f} {a c : ℝ}
    (hmax : IsLocalMax f a)
    (hsecond : HasDerivAt (deriv f) c a)
    (hcont : ContinuousAt f a) :
    c ≤ 0 := by
  by_contra hc
  have hcpos := lt_of_not_ge hc
  have heq : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hmax, isLocalMin_of_deriv_deriv_pos
      (by simpa [hsecond.deriv] using hcpos)
      hmax.deriv_eq_zero hcont] with y hymax hymin
    exact le_antisymm hymax hymin
  have hderivEq : deriv f =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [heq.deriv] with y hy
    rw [hy]
    simp
  have : c = 0 := by
    calc
      c = deriv (deriv f) a := hsecond.deriv.symm
      _ = deriv (fun _ => 0) a := hderivEq.deriv_eq
      _ = 0 := deriv_const _ _
  exact hcpos.ne' this

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_affine_line_of_continuous
    (x q : E) s :
    HasDerivAt (fun r : ℝ => x + r • q) q s := by
  simpa using
    ((hasDerivAt_id' s).smul_const q).const_add x

section
variable {g : E → ℝ}

private theorem hasDerivAt_fderiv_restrict_affine_line {x q}
    {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hsecond : HasFDerivAt (fderiv ℝ g) H x) :
    HasDerivAt
      (fun r : ℝ => fderiv ℝ g (x + r • q) q)
      (H q q) 0 := by
  have hline :=
    hasDerivAt_affine_line_of_continuous x q 0
  have hsecond' : HasFDerivAt (fderiv ℝ g) H (x + (0 : ℝ) • q) := by
    simpa using hsecond
  have hgrad := hsecond'.comp_hasDerivAt 0 hline
  simpa using
    hgrad.clm_apply (hasDerivAt_const (x := 0) (c := q))

private theorem hasDerivAt_deriv_restrict_affine_line (hg : ContDiff ℝ 2 g) x q :
    HasDerivAt (deriv (fun r : ℝ => g (x + r • q)))
      (fderiv ℝ (fderiv ℝ g) x q q) 0 := by
  apply (hasDerivAt_fderiv_restrict_affine_line ((hg.fderiv_right (m := 1) (by norm_num)).differentiable_one x).hasFDerivAt).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun r =>
    by
      exact ((hg.differentiable (by norm_num)) (x + r • q)).hasFDerivAt.comp_hasDerivAt
        r (hasDerivAt_affine_line_of_continuous x q r) |>.deriv

end

end

section
variable {d : ℕ}

/-- The derivative of `u` in the unit time direction at `z`. -/
def timeDerivative (u : TimeVelocity d → ℝ) (z : TimeVelocity d) : ℝ :=
  fderiv ℝ u z (1, 0)

/-- The velocity gradient of `u` at `z`, evaluated in the standard velocity directions. -/
def velocityGradient (u : TimeVelocity d → ℝ) (z : TimeVelocity d) : PDE.Vec d :=
  fun i ↦ fderiv ℝ u z (0, Pi.single i 1)

/-- The velocity Hessian of `u` at `z`, with both derivatives in velocity directions. -/
def velocityHessian (u : TimeVelocity d → ℝ) (z : TimeVelocity d) : PDE.Mat d :=
  fun i j ↦
    fderiv ℝ (fderiv ℝ u) z (0, Pi.single i 1) (0, Pi.single j 1)

section
variable {u : TimeVelocity d → ℝ} (hu : ContDiff ℝ 2 u)
include hu

/-- A globally `C²` scalar function has a `C¹` velocity gradient. -/
theorem contDiff_velocityGradient : ContDiff ℝ 1 (velocityGradient u) := by
  rw [contDiff_pi]
  intro i
  exact (hu.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

/-- A globally `C²` scalar function has a differentiable velocity gradient. -/
theorem differentiable_velocityGradient : Differentiable ℝ (velocityGradient u) :=
  (contDiff_velocityGradient hu).differentiable (by norm_num)

/-- The velocity Hessian of a globally `C²` scalar function is symmetric. -/
theorem velocityHessian_isSymm (z : TimeVelocity d) : (velocityHessian u z).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  exact (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
      (0, Pi.single j 1) (0, Pi.single i 1)

end

private theorem sum_velocity_directions q :
    (∑ i : Fin d, q i •
      ((0, (Pi.single i 1 : PDE.Vec d)) : TimeVelocity d)) = (0, q) := by
  apply Prod.ext
  · simp [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
  · simp [Prod.snd_sum, Prod.smul_snd, show (∑ i : Fin d, q i • Pi.single i (1 : ℝ)) = q from by
        ext j
        simp [Pi.single_apply]]

/-- The coordinate velocity Hessian represents the second Fréchet derivative on pure
velocity directions. -/
theorem velocityHessian_quadratic_eq {u : TimeVelocity d → ℝ} z (q : PDE.Vec d) :
    dotProduct q ((velocityHessian u z).mulVec q) =
      fderiv ℝ (fderiv ℝ u) z (0, q) (0, q) := by
  let H := fderiv ℝ (fderiv ℝ u) z
  calc
    (∑ i : Fin d, q i * ∑ j : Fin d,
        H (0, Pi.single i 1) (0, Pi.single j 1) * q j) =
        ∑ i : Fin d, q i * H (0, Pi.single i 1)
          (∑ j : Fin d, q j •
            (0, (Pi.single j 1))) := by
      apply Finset.sum_congr rfl
      intro i _hi
      congr 1
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = ∑ i : Fin d, q i * H (0, Pi.single i 1) (0, q) := by
      rw [sum_velocity_directions]
    _ = H (∑ i : Fin d, q i •
        (0, (Pi.single i 1))) (0, q) := by
      rw [map_sum, _root_.sum_apply]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    _ = H (0, q) (0, q) := by rw [sum_velocity_directions]

private theorem affine_contact_contDiff h p z :
    ContDiff ℝ 2 (fun v : PDE.Vec d => h + PDE.vecDot p (v - z)) := by
  unfold PDE.vecDot
  fun_prop

private theorem affine_contact_second_fderiv_zero h p z q :
    fderiv ℝ (fderiv ℝ (fun v : PDE.Vec d => h + PDE.vecDot p (v - z))) z q q = 0 := by
  let affine := fun v => h + PDE.vecDot p (v - z)
  have hsecond := (hasDerivAt_deriv_restrict_affine_line (affine_contact_contDiff h p z) z q).deriv
  have hlineEq : (fun r : ℝ => affine (z + r • q)) =
      fun r => h + r * PDE.vecDot p q := by
    funext r
    simp only [affine, PDE.vecDot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, add_sub_cancel_left, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hderivEq : deriv (h + · * PDE.vecDot p q) =
      fun _ => PDE.vecDot p q := by simp
  rw [hlineEq, hderivEq] at hsecond
  exact hsecond.symm.trans (deriv_const 0 (PDE.vecDot p q))

end

private theorem fderiv_fderiv_fun_sub_apply
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    x q :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x q q =
      fderiv ℝ (fderiv ℝ f) x q q - fderiv ℝ (fderiv ℝ g) x q q := by
  have hgradEq : fderiv ℝ (fun y => f y - g y) =
      fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact fderiv_fun_sub ((hf.differentiable (by norm_num)) y) ((hg.differentiable (by norm_num)) y)
  rw [hgradEq]
  rw [fderiv_fun_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiable_one x) ((hg.fderiv_right (m := 1) (by norm_num)).differentiable_one x)]
  rfl

/-- At a spatial local maximum against an affine velocity contact function, the negative
velocity Hessian is positive semidefinite. -/
theorem neg_velocityHessian_posSemidef_of_spatial_localMax_affineContact
    {d} {u : TimeVelocity d → ℝ} {z}
    {h} {p}
    (hu : ContDiff ℝ 2 u)
    (hcontact : IsLocalMax
      (fun v => u (z.1, v) -
        (h + PDE.vecDot p (v - z.2))) z.2) :
    (-velocityHessian u z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (show (velocityHessian u z).IsHermitian from by
        apply Matrix.IsHermitian.ext
        intro i j
        exact hu.contDiffAt.isSymmSndFDerivAt (by norm_num)
          (0, Pi.single j 1) (0, Pi.single i 1)).neg
  · intro q
    let g := fun v =>
      u (z.1, v) - (h + PDE.vecDot p (v - z.2))
    have huSpatial : ContDiff ℝ 2 (fun v => u (z.1, v)) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hgNonpos : fderiv ℝ (fderiv ℝ g) z.2 q q ≤ 0 := by
      have hg := huSpatial.sub (affine_contact_contDiff h p z.2)
      let line : ℝ → PDE.Vec d := fun r => z.2 + r • q
      have hlineCont :=
        (hasDerivAt_affine_line_of_continuous z.2 q 0).continuousAt
      have hmax' : IsLocalMax g (line 0) := by
        simpa [line] using hcontact
      refine deriv_deriv_nonpos_of_isLocalMax_local (hmax'.comp_continuous hlineCont)
        (hasDerivAt_deriv_restrict_affine_line hg z.2 q) ?_
      have hgcont : ContinuousAt g (line 0) := by
        simpa [line] using ((hg.differentiable (by norm_num)) z.2).continuousAt
      exact hgcont.comp' hlineCont
    have hsub :=
              fderiv_fderiv_fun_sub_apply huSpatial
                (affine_contact_contDiff h p z.2) z.2 q
    have hHnonpos : fderiv ℝ (fderiv ℝ u) z (0, q) (0, q) ≤ 0 := by
      rw [hsub, affine_contact_second_fderiv_zero h p z.2 q, sub_zero, show fderiv ℝ (fderiv ℝ (fun v => u (z.1, v))) z.2 q q = fderiv ℝ (fderiv ℝ u) z (0, q) (0, q) from by
          have huSpatial : ContDiff ℝ 2 (fun v => u (z.1, v)) :=
            hu.comp (contDiff_const.prodMk contDiff_id)
          have hSpatialLine :=
            (hasDerivAt_deriv_restrict_affine_line huSpatial z.2 q).deriv
          have hlines :
              (fun r : ℝ => u (z.1, z.2 + r • q)) =
                fun r : ℝ => u (z + r • ((0, q) : TimeVelocity d)) := by
            funext r
            congr 1
            apply Prod.ext <;> simp
          rw [hlines] at hSpatialLine
          exact hSpatialLine.symm.trans (hasDerivAt_deriv_restrict_affine_line hu z (0, q)).deriv] at hgNonpos
      exact hgNonpos
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg, velocityHessian_quadratic_eq] using neg_nonneg.mpr hHnonpos

/-- A continuous linear equivalence from time--velocity points to `Fin (d + 1)` coordinates. -/
def timeVelocityCoordinates (d : ℕ) :
    TimeVelocity d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (PDE.Vec d))).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin d)
      (fun _ ↦ ℝ)).symm).trans
    ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (1 + d) ↦ ℝ)
        finSumFinEquiv).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) ↦ ℝ)
        (finAddFlip (m := 1) (n := d))))

section
variable {d : ℕ}

/-- Conjugates a time--velocity endomorphism into the standard finite-function coordinates. -/
def coordinateConjugate (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  (timeVelocityCoordinates d).toContinuousLinearMap.comp
    (L.comp (timeVelocityCoordinates d).symm.toContinuousLinearMap)

/-- The standard Pi-basis matrix of a coordinate-conjugated time--velocity endomorphism. -/
def coordinateMatrix (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  LinearMap.toMatrix' (coordinateConjugate L).toLinearMap

section
variable (L : TimeVelocity d →L[ℝ] TimeVelocity d)

/-- The coordinate matrix has the determinant of its time--velocity endomorphism. -/
theorem det_coordinateMatrix :
    (coordinateMatrix L).det = L.det := by
  calc
    (coordinateMatrix L).det = (coordinateConjugate L).det := by
      simp [coordinateMatrix]
    _ = L.det := LinearMap.det_conj L.toLinearMap (timeVelocityCoordinates d).toLinearEquiv

end

end

open Filter Matrix
open scoped BigOperators Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {x q : E}
  (hg : ContDiffAt ℝ 2 g x)
include hg

theorem hasDerivAt_deriv_restrict_affine_line_local :
    HasDerivAt (deriv (fun r : ℝ => g (x + r • q)))
      (fderiv ℝ (fderiv ℝ g) x q q) 0 := by
  have hline : HasDerivAt (fun r : ℝ => x + r • q) q 0 := by
    simpa using
      ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const q).const_add x
  apply (hasDerivAt_fderiv_restrict_affine_line
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt)).congr_of_eventuallyEq
  have hTendsto' : Filter.Tendsto (fun r : ℝ => x + r • q) (𝓝 0)
      (𝓝 (x + (0 : ℝ) • q)) := hline.continuousAt
  have hTendsto := by
    simpa using hTendsto'
  filter_upwards [(hTendsto.eventually (hg.eventually (by norm_num)))] with r hgr
  exact ((hgr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
    (by simpa using
      ((hasDerivAt_id' r).smul_const q).const_add x)).deriv

end

private theorem affine_contact_contDiffAt_local
    {d} h p z :
    ContDiffAt ℝ 2 (fun v : PDE.Vec d => h + PDE.vecDot p (v - z)) z := by
  unfold PDE.vecDot
  fun_prop

/-- At a spatial local maximum against an affine velocity contact function, the negative
velocity Hessian is positive semidefinite under a local `C²` hypothesis at the contact point. -/
theorem neg_velocityHessian_posSemidef_of_spatial_localMax_affineContact_of_contDiffAt {d : ℕ} {u : TimeVelocity d → ℝ} {z : TimeVelocity d}
    {h} {p}
    (hu : ContDiffAt ℝ 2 u z)
    (hcontact : IsLocalMax
      (fun v => u (z.1, v) -
        (h + PDE.vecDot p (v - z.2))) z.2) :
    (-velocityHessian u z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (show (velocityHessian u z).IsHermitian from by
        apply Matrix.IsHermitian.ext
        intro i j
        exact hu.isSymmSndFDerivAt (by norm_num)
          (0, Pi.single j 1) (0, Pi.single i 1)).neg
  · intro q
    let g := fun v =>
      u (z.1, v) - (h + PDE.vecDot p (v - z.2))
    have huSpatial : ContDiffAt ℝ 2 (fun v => u (z.1, v)) z.2 := by fun_prop
    have hgNonpos : fderiv ℝ (fderiv ℝ g) z.2 q q ≤ 0 := by
      let hg := huSpatial.sub (affine_contact_contDiffAt_local h p z.2)
      let line : ℝ → PDE.Vec d := fun r => z.2 + r • q
      have hlineDeriv : HasDerivAt line q 0 := by
        simpa [line] using
          ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const q).const_add z.2
      have hlineCont := hlineDeriv.continuousAt
      have hmax' : IsLocalMax g (line 0) := by
        simpa [line] using hcontact
      refine deriv_deriv_nonpos_of_isLocalMax_local (hmax'.comp_continuous hlineCont)
        (hasDerivAt_deriv_restrict_affine_line_local hg) ?_
      have hgcont : ContinuousAt g (line 0) := by
        simpa [line] using hg.continuousAt
      exact hgcont.comp' hlineCont
    have hsub : fderiv ℝ (fderiv ℝ g) z.2 q q =
        fderiv ℝ (fderiv ℝ (fun v => u (z.1, v))) z.2 q q -
          fderiv ℝ (fderiv ℝ
            (fun v => h + PDE.vecDot p (v - z.2))) z.2 q q := by
      rw [((((huSpatial.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.sub (((affine_contact_contDiffAt_local h p z.2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [(huSpatial.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num),
          ((affine_contact_contDiffAt_local h p z.2).eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)] with y hfy hgy
        exact fderiv_fun_sub hfy hgy)).fderiv]
      rfl
    have hHnonpos : fderiv ℝ (fderiv ℝ u) z (0, q) (0, q) ≤ 0 := by
      rw [hsub, affine_contact_second_fderiv_zero h p z.2 q, sub_zero, show fderiv ℝ (fderiv ℝ (fun v => u (z.1, v))) z.2 q q = fderiv ℝ (fderiv ℝ u) z (0, q) (0, q) from by
          have huSpatial : ContDiffAt ℝ 2 (fun v => u (z.1, v)) z.2 := by fun_prop
          have hSpatialLine :=
            (hasDerivAt_deriv_restrict_affine_line_local (q := q) huSpatial).deriv
          have hlines :
              (fun r : ℝ => u (z.1, z.2 + r • q)) =
                fun r : ℝ => u (z + r • ((0, q) : TimeVelocity d)) := by
            funext r
            congr 1
            apply Prod.ext <;> simp
          rw [hlines] at hSpatialLine
          exact hSpatialLine.symm.trans (hasDerivAt_deriv_restrict_affine_line_local hu (q := (0, q))).deriv] at hgNonpos
      exact hgNonpos
    simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg, velocityHessian_quadratic_eq] using neg_nonneg.mpr hHnonpos

end HypoellipticAleksandrov.Parabolic
