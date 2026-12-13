module

public import HypoellipticAleksandrov.Parabolic.ABP
public import HypoellipticAleksandrov.Parabolic.ForwardPropagationGeometry
public import HypoellipticAleksandrov.Parabolic.JacobianLocal
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Moving-lens chart geometry

This module records the time-preserving chart which normalizes a moving lens
to the unit parabolic cylinder.  It is purely set-theoretic Euclidean geometry.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- The time-preserving chart which normalizes moving-lens velocity displacement. -/
def movingLensChart (xi eps : Real) (y : PDE.Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z => (z.1,
    (Real.sqrt (movingLensDenominator xi eps z.1))⁻¹ •
      movingLensDisplacement y z)

/-- The inverse time-preserving chart from the normalized velocity coordinate. -/
def movingLensChartInv (xi eps : Real) (y : PDE.Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z => (z.1,
    z.1 • y + Real.sqrt (movingLensDenominator xi eps z.1) • z.2)

private theorem movingLensDisplacement_chartInv xi eps
    y (z : TimeVelocity d) :
    movingLensDisplacement y (movingLensChartInv xi eps y z) =
      Real.sqrt (movingLensDenominator xi eps z.1) • z.2 := by
  ext i
  simp only [movingLensDisplacement, movingLensChartInv,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

section
variable {xi eps : Real} {y : PDE.Vec d} {z : TimeVelocity d} (hxi : 0 ≤ xi) (heps : 0 < eps)
  (hz : 0 ≤ z.1)
include hxi heps hz

private theorem movingLensChart_velocity_sq :
    PDE.vecNormSq (movingLensChart xi eps y z).2 =
      PDE.vecNormSq (movingLensDisplacement y z) /
        movingLensDenominator xi eps z.1 := by
  change PDE.vecNormSq
      ((Real.sqrt (movingLensDenominator xi eps z.1))⁻¹ •
        movingLensDisplacement y z) =
    _
  rw [PDE.vecNormSq_smul, inv_pow, Real.sq_sqrt (movingLensDenominator_pos hxi heps hz).le, div_eq_mul_inv]
  ring

private theorem movingLensChartInv_displacement_sq :
    PDE.vecNormSq (movingLensDisplacement y (movingLensChartInv xi eps y z)) =
      movingLensDenominator xi eps z.1 * PDE.vecNormSq z.2 := by
  rw [movingLensDisplacement_chartInv, PDE.vecNormSq_smul, Real.sq_sqrt
    (movingLensDenominator_pos hxi heps hz).le]

/-- Applying the inverse chart after the moving-lens chart recovers a nonnegative-time
point. -/
@[simp] theorem movingLensChartInv_apply_movingLensChart :
    movingLensChartInv xi eps y (movingLensChart xi eps y z) = z := by
  apply Prod.ext
  · rfl
  · ext i
    change (z.1 • y + Real.sqrt (movingLensDenominator xi eps z.1) •
        ((Real.sqrt (movingLensDenominator xi eps z.1))⁻¹ •
          (z.2 - z.1 • y))) i = z.2 i
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (movingLensDenominator_pos hxi heps hz)).ne', one_smul]
    simp

end

/-- The chart maps the closed moving lens exactly onto the closed unit cylinder. -/
theorem movingLensChart_image_closed {xi eps tau} {y}
    (hxi : 0 ≤ xi) (heps : 0 < eps) :
    movingLensChart xi eps y '' movingLensClosed xi eps tau y =
      closedParabolicCylinder tau (0 : PDE.Vec d) := by
  apply Set.Subset.antisymm
  · rintro q ⟨z, hz, rfl⟩
    rw [mem_closedParabolicCylinder_iff]
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hvelocity := (div_le_one₀ (movingLensDenominator_pos hxi heps hz.1)).mpr hz.2.2
    rw [← movingLensChart_velocity_sq hxi heps hz.1] at hvelocity
    simpa [PDE.euclideanClosedBall, PDE.euclideanSqDist] using hvelocity
  · intro q hq
    rw [mem_closedParabolicCylinder_iff] at hq
    refine ⟨movingLensChartInv xi eps y q, ?_, ?_⟩
    · refine ⟨hq.1, hq.2.1, ?_⟩
      have hvelocity := by
        simpa [PDE.euclideanClosedBall, PDE.euclideanSqDist] using hq.2.2
      change PDE.vecNormSq (movingLensDisplacement y (movingLensChartInv xi eps y q)) ≤
        movingLensDenominator xi eps q.1
      rw [movingLensChartInv_displacement_sq hxi heps hq.1]
      simpa using mul_le_mul_of_nonneg_left hvelocity (movingLensDenominator_pos hxi heps hq.1).le
    · apply Prod.ext
      · rfl
      · ext i
        change ((Real.sqrt (movingLensDenominator xi eps q.1))⁻¹ •
            movingLensDisplacement y (movingLensChartInv xi eps y q)) i = q.2 i
        rw [movingLensDisplacement_chartInv, smul_smul, inv_mul_cancel₀
          (Real.sqrt_pos.2 (movingLensDenominator_pos hxi heps hq.1)).ne', one_smul]

end

end HypoellipticAleksandrov.Parabolic

/-!
# Physical moving-lens first contact

This file records the direct, physical-coordinate first-contact coverage used
by the supplied-source moving-lens ABP argument.  The moving-lens chart is
used only to produce continuous paths inside the lens; no PDE quantity is
pulled back through it.
-/

namespace HypoellipticAleksandrov.Parabolic

open Filter Set
open scoped Topology

/-- Concrete physical contact/area API for supplied-source lower-bound proof: sign set. -/
def movingLensSourceSignSet {d : ℕ} (xi eps tau : ℝ) (y : PDE.Vec d)
    (u : TimeVelocity d → ℝ) : Set (TimeVelocity d) :=
  {z | 0 < z.1 ∧ z.1 < tau ∧
    PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1 ∧
    0 < u z ∧ 0 ≤ timeDerivative u z ∧ (-velocityHessian u z).PosSemidef}

/-- Concrete physical contact/area API for supplied-source lower-bound proof: velocity footprint. -/
def movingLensVelocityFootprint (d : ℕ) (kappa : ℝ) : ℝ :=
  kappa + Real.sqrt d * kappa ^ (-3 : ℤ)

/-- Concrete physical contact/area API for supplied-source lower-bound proof: its wedge. -/
def movingLensSlopeInterceptWedge (d : ℕ) (R M : ℝ) : Set (TimeVelocity d) :=
  Set.Ioo (M / 2) (3 * M / 4) ×ˢ
    PDE.euclideanBall (0 : PDE.Vec d) (M / (4 * R))

theorem movingLensSignXi_nonneg {kappa} (hkappa : 0 < kappa) :
    0 ≤ movingLensSignXi kappa := by
  unfold movingLensSignXi
  positivity

section
variable {d : ℕ}

private theorem vecEuclideanNorm_le_of_sq_le {v : PDE.Vec d} {R}
    (hR : 0 ≤ R) (h : PDE.vecNormSq v ≤ R ^ 2) :
    PDE.vecEuclideanNorm v ≤ R := by
  have hsq : PDE.vecEuclideanNorm v ^ 2 ≤ R ^ 2 := by
    simpa [PDE.vecEuclideanNorm_sq] using h
  nlinarith

private theorem movingLensClosed_velocity_norm_lt_footprint {kappa tau eps} {y}
    (hkappa : 0 < kappa) (htau_kappa : tau ≤ kappa⁻¹)
    (heps_small : 2 * eps ^ 2 < kappa ^ 2)
    (hy : PDE.vecNormSq y ≤ d * kappa ^ (-4 : ℤ))
    {z : TimeVelocity d}
    (hz : z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y) :
    PDE.vecEuclideanNorm z.2 < movingLensVelocityFootprint d kappa := by
  rcases hz with ⟨hz0, hztau, hzspatial⟩
  have hdisp : PDE.vecEuclideanNorm (movingLensDisplacement y z) < kappa := by
    have hnonneg := PDE.vecEuclideanNorm_nonneg (movingLensDisplacement y z)
    have hsq : PDE.vecEuclideanNorm (movingLensDisplacement y z) ^ 2 < kappa ^ 2 := by
      simpa [PDE.vecEuclideanNorm_sq] using
        hzspatial.trans_lt (movingLensDenominator_lt_kappa_sq hkappa heps_small hztau htau_kappa)
    nlinarith
  have hybound : PDE.vecEuclideanNorm y ≤ Real.sqrt d * kappa ^ (-2 : ℤ) := by
    apply vecEuclideanNorm_le_of_sq_le
    · positivity
    · have hsquare : (Real.sqrt d * kappa ^ (-2 : ℤ)) ^ 2 =
          d * kappa ^ (-4 : ℤ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        have hpow : (kappa ^ (-2 : ℤ)) ^ 2 = kappa ^ (-4 : ℤ) := by
          calc
            (kappa ^ (-2 : ℤ)) ^ 2 = kappa ^ ((-2) * 2) :=
              (zpow_mul kappa (-2) 2).symm
            _ = kappa ^ (-4 : ℤ) := by norm_num
        rw [hpow]
      rw [hsquare]
      exact hy
  have htime_norm : PDE.vecEuclideanNorm (z.1 • y) ≤
      Real.sqrt d * kappa ^ (-3 : ℤ) := by
    rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg hz0]
    have hfirst :=
      mul_le_mul_of_nonneg_left hybound hz0
    calc
      z.1 * PDE.vecEuclideanNorm y ≤ z.1 * (Real.sqrt d * kappa ^ (-2 : ℤ)) := hfirst
      _ ≤ kappa⁻¹ * (Real.sqrt d * kappa ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_right (hztau.trans htau_kappa) (by positivity)
      _ = Real.sqrt d * kappa ^ (-3 : ℤ) := by
        field_simp [hkappa.ne']
  have hsplit : z.2 = movingLensDisplacement y z + z.1 • y := (sub_add_cancel _ _).symm
  rw [hsplit]
  calc
    PDE.vecEuclideanNorm (movingLensDisplacement y z + z.1 • y) ≤
        PDE.vecEuclideanNorm (movingLensDisplacement y z) +
          PDE.vecEuclideanNorm (z.1 • y) :=
      PDE.vecEuclideanNorm_add_le _ _
    _ < kappa + Real.sqrt d * kappa ^ (-3 : ℤ) :=
      add_lt_add_of_lt_of_le hdisp htime_norm

section
variable {kappa tau eps M h : ℝ} {y p : PDE.Vec d} (hkappa : 0 < kappa)
  (htau_kappa : tau ≤ kappa⁻¹) (heps_small : 2 * eps ^ 2 < kappa ^ 2)
  (hy : PDE.vecNormSq y ≤ (d : ℝ) * kappa ^ (-4 : ℤ)) (hM : 0 < M)
include hkappa htau_kappa heps_small hy hM

private theorem affineVelocity_pos_on_movingLens (hh : M / 2 < h)
    (hp : p ∈ PDE.euclideanBall (0 : PDE.Vec d)
      (M / (4 * movingLensVelocityFootprint d kappa)))
    {z}
    (hz : z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y) :
    0 < affineVelocity 0 h p z.2 := by
  have hR : 0 < movingLensVelocityFootprint d kappa := by
    unfold movingLensVelocityFootprint
    positivity
  have hpNorm := by
    simpa using (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (x₀ := 0) (x := p)
      (R := M / (4 * movingLensVelocityFootprint d kappa)) (by positivity)).mp hp
  have hzNorm :=
    movingLensClosed_velocity_norm_lt_footprint hkappa htau_kappa heps_small hy hz
  have hprod : PDE.vecEuclideanNorm p * PDE.vecEuclideanNorm z.2 < M / 4 := by
    calc
      PDE.vecEuclideanNorm p * PDE.vecEuclideanNorm z.2 ≤
          PDE.vecEuclideanNorm p * movingLensVelocityFootprint d kappa :=
        mul_le_mul_of_nonneg_left hzNorm.le (PDE.vecEuclideanNorm_nonneg p)
      _ < M / (4 * movingLensVelocityFootprint d kappa) *
          movingLensVelocityFootprint d kappa :=
        mul_lt_mul_of_pos_right hpNorm hR
      _ = M / 4 := by field_simp [hR.ne']
  have hdot : -(M / 4) < PDE.vecDot p z.2 := by
    nlinarith [neg_abs_le (PDE.vecDot p z.2),
      (PDE.abs_vecDot_le_vecEuclideanNorm_mul p z.2).trans_lt hprod]
  rw [affineVelocity_apply]
  simp [sub_zero]
  linarith

private theorem affineVelocity_lt_on_movingLens (hh : h < 3 * M / 4)
    (hp : p ∈ PDE.euclideanBall (0 : PDE.Vec d)
      (M / (4 * movingLensVelocityFootprint d kappa)))
    {z}
    (hz : z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y) :
    affineVelocity 0 h p z.2 < M := by
  have hR : 0 < movingLensVelocityFootprint d kappa := by
    unfold movingLensVelocityFootprint
    positivity
  have hpNorm := by
    simpa using (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (x₀ := 0) (x := p)
      (R := M / (4 * movingLensVelocityFootprint d kappa)) (by positivity)).mp hp
  have hzNorm :=
    movingLensClosed_velocity_norm_lt_footprint hkappa htau_kappa heps_small hy hz
  have hdot :=
    lt_of_le_of_lt (le_abs_self _) ((PDE.abs_vecDot_le_vecEuclideanNorm_mul p z.2).trans_lt (by
      calc
        PDE.vecEuclideanNorm p * PDE.vecEuclideanNorm z.2 ≤
            PDE.vecEuclideanNorm p * movingLensVelocityFootprint d kappa :=
          mul_le_mul_of_nonneg_left hzNorm.le (PDE.vecEuclideanNorm_nonneg p)
        _ < M / (4 * movingLensVelocityFootprint d kappa) *
            movingLensVelocityFootprint d kappa :=
          mul_lt_mul_of_pos_right hpNorm hR
        _ = M / 4 := by field_simp [hR.ne']))
  rw [affineVelocity_apply]
  simp [sub_zero]
  linarith

end

private theorem affineVelocity_line_deriv_at_zero h (p v : PDE.Vec d) i :
    HasDerivAt
      (fun r : ℝ => affineVelocity 0 h p
        (v + r • (Pi.single i (1 : ℝ))))
      (p i) 0 := by
  let e : PDE.Vec d := Pi.single i 1
  have hfun :
      (fun r : ℝ => affineVelocity 0 h p (v + r • e)) =
        fun r => affineVelocity 0 h p v + r * p i := by
    classical
    funext r
    have hsingle : (∑ x : Fin d, p x * r * e x) = r * p i := by
      dsimp [e]
      rw [Fintype.sum_eq_single i]
      · simp
        ring
      · intro x hxi
        simp [hxi]
    unfold affineVelocity PDE.vecDot
    simp
    have hsplit := by
      calc
        h + (∑ x, p x * (v x + r * e x)) =
            h + (∑ x, (p x * v x + p x * r * e x)) := by
              congr 1
              apply Finset.sum_congr rfl
              intro x hx
              ring
        _ = h + (∑ x, p x * v x) + (∑ x, p x * r * e x) := by
              rw [Finset.sum_add_distrib]
              ring
    rw [hsplit, hsingle]
  rw [hfun]
  simpa using
    ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const (p i)).const_add
      (affineVelocity 0 h p v)

section
variable {xi eps tau : ℝ} {y : PDE.Vec d} {z : TimeVelocity d} (hxi : 0 ≤ xi) (heps : 0 < eps)
  (hz : z ∈ movingLensClosed xi eps tau y)
include hxi heps hz

private theorem movingLensChart_path_mem_closed {s}
    (hs : s ∈ Set.Icc 0 z.1) :
    movingLensChartInv xi eps y (s, (movingLensChart xi eps y z).2) ∈
      movingLensClosed xi eps tau y := by
  have hzTrunc : z ∈ movingLensClosed xi eps z.1 y := ⟨hz.1, le_rfl, hz.2.2⟩
  have hzChart : movingLensChart xi eps y z ∈
      closedParabolicCylinder z.1 0 := by
    rw [← movingLensChart_image_closed hxi heps]
    exact ⟨z, hzTrunc, rfl⟩
  rw [mem_closedParabolicCylinder_iff] at hzChart
  have hpathTrunc : movingLensChartInv xi eps y
      (s, (movingLensChart xi eps y z).2) ∈ movingLensClosed xi eps z.1 y := by
    suffices hq : (s, (movingLensChart xi eps y z).2) ∈ closedParabolicCylinder z.1 0 by
      let q := (s, (movingLensChart xi eps y z).2)
      have hqImage : q ∈ movingLensChart xi eps y '' movingLensClosed xi eps z.1 y := by
        rw [movingLensChart_image_closed hxi heps]
        exact hq
      rcases hqImage with ⟨z, hz, hzq⟩
      have hEq : movingLensChartInv xi eps y q = z := by
        rw [← hzq]
        exact movingLensChartInv_apply_movingLensChart hxi heps hz.1
      rwa [hEq]
    simp_all
  exact ⟨hpathTrunc.1, hpathTrunc.2.1.trans hz.2.1, hpathTrunc.2.2⟩

private theorem movingLensChart_path_initial_mem_causalBoundary :
    movingLensChartInv xi eps y (0, (movingLensChart xi eps y z).2) ∈
      movingLensClosed xi eps tau y \ movingLensActive xi eps tau y := by
  refine ⟨movingLensChart_path_mem_closed hxi heps hz ⟨le_rfl, hz.1⟩, ?_⟩
  intro hactive
  exact (ne_of_gt hactive.1) rfl

end

end

open Filter Set
open scoped Topology

private theorem zero_between_of_continuousOn_of_neg_pos_local
    {a b} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfa : f a < 0) (hfb : 0 < f b) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  rcases intermediate_value_Icc hab.le hf ⟨hfa.le, hfb.le⟩ with ⟨c, hc, hfc⟩
  refine ⟨c, ?_, hfc⟩
  constructor
  · grind
  · grind

section
variable {d : ℕ} {u : TimeVelocity d → ℝ} {z : TimeVelocity d} (hu : ContDiffAt ℝ 2 u z)
include hu

private theorem time_slice_hasDerivAt_of_contDiffAt_local :
    HasDerivAt (fun t => u (t, z.2)) (timeDerivative u z) z.1 := by
  exact hu.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt z.1
    (HasDerivAt.prodMk (hasDerivAt_id' z.1)
      (hasDerivAt_const (x := z.1) (c := z.2)))

private theorem velocity_slice_hasDerivAt_of_contDiffAt_local i :
    HasDerivAt
      (fun r : ℝ => u (z.1,
        z.2 + r • (Pi.single i (1 : ℝ))))
      (velocityGradient u z i) 0 := by
  let e : PDE.Vec d := Pi.single i 1
  have hline :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := z.1)).prodMk (by
      simpa only [one_smul] using
        ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const e).const_add z.2)
  have huAt : HasFDerivAt u (fderiv ℝ u z)
      (z.1, z.2 + (0 : ℝ) • e) := by
    simpa using
      (hu.differentiableAt (by norm_num)).hasFDerivAt
  exact huAt.comp_hasDerivAt 0 hline

end

/-- Concrete physical contact/area API for supplied-source lower-bound proof: local coverage. -/
theorem movingLensSlopeInterceptWedge_subset_image_signSet_local
    (d : ℕ) (hd : 0 < d) kappa tau eps y
    (hkappa : 0 < kappa) (hkappa_one : kappa ≤ 1)
    (htau : 0 < tau) (htau_kappa : tau ≤ kappa⁻¹)
    (heps : 0 < eps) (heps_small : 2 * eps ^ 2 < kappa ^ 2)
    (hy : PDE.vecNormSq y ≤ d * kappa ^ (-4 : ℤ))
    u
    (hucont : ContinuousOn u
      (movingLensClosed (movingLensSignXi kappa) eps tau y))
    (hulocal : ∀ z ∈ movingLensActive (movingLensSignXi kappa) eps tau y,
      ContDiffAt ℝ 2 u z)
    (hboundary : ∀ z ∈ movingLensClosed (movingLensSignXi kappa) eps tau y \
      movingLensActive (movingLensSignXi kappa) eps tau y, u z ≤ 0)
    M (hM : 0 < M) (hMvalue : M = u (tau, tau • y)) :
    movingLensSlopeInterceptWedge d (movingLensVelocityFootprint d kappa) M ⊆
      parabolicNormalMap u 0 ''
        movingLensSourceSignSet (movingLensSignXi kappa) eps tau y u := by
  rintro ⟨h, p⟩ hpWedge
  rcases hpWedge with ⟨⟨hhLower, hhUpper⟩, hp⟩
  let xi := movingLensSignXi kappa
  let ell := affineVelocity 0 h p
  let g := fun z => u z - ell z.2
  have hxi : 0 ≤ xi := by
    dsimp only [xi]
    exact movingLensSignXi_nonneg hkappa
  have hclosedCenter : (tau, tau • y) ∈ movingLensClosed xi eps tau y := by
    refine ⟨htau.le, le_rfl, ?_⟩
    rw [movingLensDisplacement, sub_self]
    simp only [PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
    exact (movingLensDenominator_pos hxi heps htau.le).le
  have hellPos : ∀ z ∈ movingLensClosed xi eps tau y, 0 < ell z.2 := by
    intro z hz
    exact affineVelocity_pos_on_movingLens hkappa htau_kappa heps_small hy hM hhLower hp hz
  have hellLt : ∀ z ∈ movingLensClosed xi eps tau y, ell z.2 < M := by
    intro z hz
    exact affineVelocity_lt_on_movingLens hkappa htau_kappa heps_small hy hM hhUpper hp hz
  have hgCenter : 0 < g (tau, tau • y) := by
    change 0 < u (tau, tau • y) - ell (tau • y)
    rw [← hMvalue]
    exact sub_pos.mpr (hellLt _ hclosedCenter)
  have hgCont : ContinuousOn g (movingLensClosed xi eps tau y) := by
    have hellCont : Continuous (fun z : TimeVelocity d => ell z.2) := by
      unfold ell affineVelocity PDE.vecDot
      fun_prop
    exact hucont.sub hellCont.continuousOn
  let S :=
    movingLensClosed xi eps tau y ∩ {z | 0 ≤ g z}
  have hSCompact : IsCompact S := by
    have hLensCompact : IsCompact (movingLensClosed xi eps tau y) :=
      isCompact_movingLensClosed hxi heps htau.le
    have hSClosed : IsClosed S := hgCont.preimage_isClosed_of_isClosed hLensCompact.isClosed isClosed_Ici
    exact hLensCompact.of_isClosed_subset hSClosed inter_subset_left
  rcases hSCompact.exists_isMinOn ⟨(tau, tau • y), ⟨hclosedCenter, hgCenter.le⟩⟩
      continuous_fst.continuousOn with ⟨zc, hzcS, hzcMin⟩
  have hzcClosed := hzcS.1
  have hzcNonneg : 0 ≤ g zc := hzcS.2
  have htcPos : 0 < zc.1 := by
    by_contra hnot
    have hzero := le_antisymm (not_lt.mp hnot) hzcClosed.1
    let path := fun s =>
      movingLensChartInv xi eps y (s, (movingLensChart xi eps y zc).2)
    have hpathZero : path 0 ∈ movingLensClosed xi eps tau y \
        movingLensActive xi eps tau y := by
      dsimp only [path]
      exact movingLensChart_path_initial_mem_causalBoundary hxi heps hzcClosed
    have hpathEq : path 0 = zc := by
      dsimp only [path]
      have hEq : (0, (movingLensChart xi eps y zc).2) =
          movingLensChart xi eps y zc := by
        apply Prod.ext
        · exact hzero.symm
        · rfl
      rw [hEq]
      exact movingLensChartInv_apply_movingLensChart hxi heps hzcClosed.1
    have hneg : g (path 0) < 0 := by
      have hbd := hboundary _ hpathZero
      have hpz := hellPos _ (hpathZero.1)
      linarith
    rw [hpathEq] at hneg
    linarith
  have hgcZero : g zc = 0 := by
    apply le_antisymm ?_ hzcNonneg
    by_contra hnot
    let path := fun s =>
      movingLensChartInv xi eps y (s, (movingLensChart xi eps y zc).2)
    have hpathCont : Continuous path := by
      dsimp only [path, movingLensChartInv]
      unfold movingLensDenominator
      fun_prop
    have hpathZero : path 0 ∈ movingLensClosed xi eps tau y \
        movingLensActive xi eps tau y := by
      dsimp only [path]
      exact movingLensChart_path_initial_mem_causalBoundary hxi heps hzcClosed
    have hgZero : g (path 0) < 0 := by
      have hbd := hboundary _ hpathZero
      have hpz := hellPos _ hpathZero.1
      linarith
    have hpathEnd : path zc.1 = zc := by
      dsimp only [path]
      exact movingLensChartInv_apply_movingLensChart hxi heps hzcClosed.1
    let f := fun s => g (path s)
    rcases zero_between_of_continuousOn_of_neg_pos_local htcPos (by
      have hcomp := hgCont.comp hpathCont.continuousOn (fun s ↦ movingLensChart_path_mem_closed hxi heps hzcClosed)
      exact hcomp)
        hgZero (by simpa [f, hpathEnd] using lt_of_not_ge hnot) with
      ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      · exact movingLensChart_path_mem_closed hxi heps hzcClosed ⟨hs.1.le, hs.2.le⟩
      · exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact (not_lt_of_ge hmin) hs.2
  have hspatialNonpos : ∀ v : PDE.Vec d,
      (zc.1, v) ∈ movingLensClosed xi eps tau y → g (zc.1, v) ≤ 0 := by
    intro v hv
    by_contra hnot
    let zv := (zc.1, v)
    let path := fun s =>
      movingLensChartInv xi eps y (s, (movingLensChart xi eps y zv).2)
    have hpathCont : Continuous path := by
      dsimp only [path, movingLensChartInv]
      unfold movingLensDenominator
      fun_prop
    have hpathZero : path 0 ∈ movingLensClosed xi eps tau y \
        movingLensActive xi eps tau y := by
      dsimp only [path]
      exact movingLensChart_path_initial_mem_causalBoundary hxi heps hv
    have hgZero : g (path 0) < 0 := by
      have hbd := hboundary _ hpathZero
      have hpz := hellPos _ hpathZero.1
      linarith
    have hpathEnd : path zc.1 = zv := by
      dsimp only [path, zv]
      exact movingLensChartInv_apply_movingLensChart hxi heps hv.1
    let f := fun s => g (path s)
    rcases zero_between_of_continuousOn_of_neg_pos_local htcPos (by
      have hcomp := hgCont.comp hpathCont.continuousOn (fun s ↦ movingLensChart_path_mem_closed hxi heps hv)
      exact hcomp)
        hgZero (by simpa [f, hpathEnd, zv] using lt_of_not_ge hnot) with
      ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      · exact movingLensChart_path_mem_closed hxi heps hv ⟨hs.1.le, hs.2.le⟩
      · exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact (not_lt_of_ge hmin) hs.2
  have hzcSpatial : PDE.vecNormSq (movingLensDisplacement y zc) <
      movingLensDenominator xi eps zc.1 := by
    by_contra hnot
    have hbd := hboundary zc (by
      rw [mem_movingLensClosed_diff_active_iff]
      exact Or.inr ⟨hzcClosed.1, hzcClosed.2.1, le_antisymm hzcClosed.2.2 (not_lt.mp hnot)⟩)
    have hpz := hellPos zc hzcClosed
    change u zc - ell zc.2 = 0 at hgcZero
    linarith
  have hzcActive : zc ∈ movingLensActive xi eps tau y :=
    ⟨htcPos, hzcClosed.2.1, hzcSpatial⟩
  have huz := hulocal zc hzcActive
  have huzcPos : 0 < u zc := by
    have hpz := hellPos zc hzcClosed
    change u zc - ell zc.2 = 0 at hgcZero
    linarith
  have hspatialLocalMax : IsLocalMax
      (fun v => u (zc.1, v) - ell v) zc.2 := by
    rw [IsLocalMax]
    filter_upwards [(isOpen_movingLensSpatialStrict xi eps y).preimage
      (continuous_const.prodMk continuous_id) |>.mem_nhds hzcSpatial] with v hv
    change g (zc.1, v) ≤ g zc
    rw [hgcZero]
    exact hspatialNonpos v ⟨htcPos.le, hzcClosed.2.1, hv.le⟩
  have hgrad : velocityGradient u zc = p := by
    ext i
    let q : PDE.Vec d := Pi.single i 1
    let line : ℝ → PDE.Vec d := fun r => zc.2 + r • q
    have hmaxLine := by
      have hmaxAtLine : IsLocalMax
          (fun v => u (zc.1, v) - ell v) (line 0) := by
        simpa [line, q] using hspatialLocalMax
      exact hmaxAtLine.comp_continuous
        (((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const q).const_add zc.2).continuousAt
    have hderiv :=
      (velocity_slice_hasDerivAt_of_contDiffAt_local huz i).sub
        (affineVelocity_line_deriv_at_zero h p zc.2 i)
    have hzero := hmaxLine.hasDerivAt_eq_zero hderiv
    exact sub_eq_zero.mp hzero
  have hhess :=
    neg_velocityHessian_posSemidef_of_spatial_localMax_affineContact_of_contDiffAt huz (by
      have hrewrite :
          (fun v => u (zc.1, v) - ell v) =
            fun v => u (zc.1, v) -
              (u zc + PDE.vecDot p (v - zc.2)) := by
        funext v
        dsimp only [ell]
        simp only [affineVelocity_apply, sub_zero]
        have hgcZero' := hgcZero
        dsimp only [g, ell] at hgcZero'
        change u zc - affineVelocity 0 h p zc.2 = 0 at hgcZero'
        simp only [affineVelocity_apply, sub_zero] at hgcZero'
        unfold PDE.vecDot at hgcZero' ⊢
        have hsum : (∑ x, p x * v x) =
            (∑ x, p x * zc.2 x) + ∑ x, p x * (v - zc.2) x := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Pi.sub_apply]
          ring
        rw [hsum]
        linarith
      rw [← hrewrite]
      exact hspatialLocalMax)
  have htimeMax : IsLocalMaxOn
      (fun t => u (t, zc.2) - ell zc.2) (Set.Iic zc.1) zc.1 := by
    rw [IsLocalMaxOn]
    have hlineTendsto : Tendsto (fun t => (t, zc.2))
        (𝓝[Set.Iic zc.1] zc.1) (𝓝[Set.Iic zc.1 ×ˢ Set.univ] zc) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.prodMk continuous_const).continuousAt.tendsto, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact ⟨ht, mem_univ _⟩
    filter_upwards [hlineTendsto.eventually
      (show movingLensActive xi eps tau y ∈ 𝓝[Iic zc.1 ×ˢ Set.univ] zc from by
          rcases hzcActive with ⟨hpos, htau, hspatial⟩
          let neighborhood :=
            {q | 0 < q.1 ∧
              PDE.vecNormSq (movingLensDisplacement y q) < movingLensDenominator xi eps q.1}
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨neighborhood, (isOpen_movingLensPositiveSpatialStrict xi eps y).mem_nhds ⟨hpos, hspatial⟩, ?_⟩
          rintro q ⟨hq, hpast⟩
          exact ⟨hq.1, hpast.1.trans htau, hq.2⟩), eventually_mem_nhdsWithin] with t ht hle
    change u (t, zc.2) - ell zc.2 ≤ u zc - ell zc.2
    change g (t, zc.2) ≤ g zc
    rw [hgcZero]
    by_contra hnot
    have hmin := hzcMin
      ⟨movingLensActive_subset_movingLensClosed xi eps tau y ht, (lt_of_not_ge hnot).le⟩
    change zc.1 ≤ t at hmin
    exact (not_lt_of_ge hle) (lt_of_le_of_ne hmin (by
      intro heq
      subst t
      linarith [hgcZero]))
  have htimeDeriv :=
    (time_slice_hasDerivAt_of_contDiffAt_local huz).sub_const (ell zc.2)
  have hminusOne : (-1) ∈ posTangentConeAt (Set.Iic zc.1) zc.1 := by
    have hsegment : segment ℝ zc.1 (zc.1 - 1) ⊆ Set.Iic zc.1 := by
      intro s hs
      rw [segment_symm] at hs
      exact (segment_subset_Icc (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)) hs).2
    simpa using sub_mem_posTangentConeAt_of_segment_subset hsegment
  have htimeNonneg : 0 ≤ timeDerivative u zc := by
    have hneg : -timeDerivative u zc ≤ 0 := by simpa using
      (htimeMax.hasFDerivWithinAt_nonpos htimeDeriv.hasDerivWithinAt hminusOne)
    linarith
  refine ⟨zc, ?_, ?_⟩
  · refine ⟨htcPos, ?_, hzcSpatial, huzcPos, htimeNonneg, hhess⟩
    let zT := (tau, tau • y)
    let path := fun s =>
      movingLensChartInv xi eps y (s, (movingLensChart xi eps y zT).2)
    have hpathCont : Continuous path := by
      dsimp only [path, movingLensChartInv]
      unfold movingLensDenominator
      fun_prop
    have hpathZero : path 0 ∈ movingLensClosed xi eps tau y \
        movingLensActive xi eps tau y := by
      dsimp only [path, zT]
      exact movingLensChart_path_initial_mem_causalBoundary hxi heps hclosedCenter
    have hgZero : g (path 0) < 0 := by
      have hbd := hboundary _ hpathZero
      have hpz := hellPos _ hpathZero.1
      change u (path 0) - ell (path 0).2 < 0
      linarith
    have hpathEnd : path tau = zT := by
      dsimp only [path]
      exact movingLensChartInv_apply_movingLensChart hxi heps hclosedCenter.1
    let f := fun s => g (path s)
    rcases zero_between_of_continuousOn_of_neg_pos_local htau (by
      have hcomp := hgCont.comp hpathCont.continuousOn (fun s ↦ movingLensChart_path_mem_closed hxi heps hclosedCenter)
      exact hcomp)
        hgZero (by simpa [f, hpathEnd, zT] using hgCenter) with
      ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      · exact movingLensChart_path_mem_closed hxi heps hclosedCenter ⟨hs.1.le, hs.2.le⟩
      · exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact hmin.trans_lt hs.2
  · rw [parabolicNormalMap_apply]
    apply Prod.ext
    · simp only [sub_zero]
      rw [hgrad]
      dsimp only [g, ell] at hgcZero
      change u zc - affineVelocity 0 h p zc.2 = 0 at hgcZero
      simp only [affineVelocity_apply, sub_zero] at hgcZero
      linarith
    · exact hgrad

section
variable {d : ℕ}

private theorem movingLensSourceSignSet_areaFormulaData_of_localC2 {xi eps tau} {y : PDE.Vec d}
    {u}
    (hlocal : ∀ z ∈ movingLensActive xi eps tau y, ContDiffAt Real 2 u z) :
    MeasurableSet (movingLensSourceSignSet xi eps tau y u) /\
      ∀ z ∈ movingLensSourceSignSet xi eps tau y u,
        HasFDerivWithinAt (parabolicNormalMap u 0)
          (parabolicNormalMapDerivative u 0 z)
          (movingLensSourceSignSet xi eps tau y u) z := by
  let O := {z | 0 < z.1 /\ z.1 < tau /\
    PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1}
  have hO : IsOpen O := by
    rw [show O = {z | 0 < z.1 /\
        PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1} ∩
          {z | z.1 < tau} by
      aesop]
    exact (isOpen_movingLensPositiveSpatialStrict xi eps y).inter
      (isOpen_Iio.preimage continuous_fst)
  have hO_active : O ⊆ movingLensActive xi eps tau y := by
    rintro z ⟨hzpos, hzlt, hzspatial⟩
    exact ⟨hzpos, hzlt.le, hzspatial⟩
  have huO : ContDiffOn Real 2 u O := fun z hz =>
    (hlocal z (hO_active hz)).contDiffWithinAt
  have hDu : ContDiffOn Real 1 (fderiv Real u) O :=
    huO.fderiv_of_isOpen hO (by norm_num)
  have hD2u : ContDiffOn Real 0 (fderiv Real (fderiv Real u)) O :=
    hDu.fderiv_of_isOpen hO (by norm_num)
  have htime : ContinuousOn (timeDerivative u) O := by
    unfold timeDerivative
    simpa using hDu.continuousOn.clm_apply continuousOn_const
  have hhess : ContinuousOn (velocityHessian u) O := by
    unfold velocityHessian
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simpa using hD2u.continuousOn.clm_apply continuousOn_const |>.clm_apply continuousOn_const
  have hpsdclosed : IsClosed {H : PDE.Mat d | H.PosSemidef} := by
    have hhermitian : IsClosed {H : PDE.Mat d | H.IsHermitian} := by
      have hset :
          {H : PDE.Mat d | H.IsHermitian} =
            ⋂ i : Fin d, ⋂ j : Fin d, {H : PDE.Mat d | H j i = H i j} := by
        ext H
        simp
        constructor
        · intro h i j
          exact h.apply i j
        · intro h
          apply Matrix.IsHermitian.ext
          intro i j
          exact h i j
      rw [hset]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)
    have hset :
        {H : PDE.Mat d | H.PosSemidef} =
          {H : PDE.Mat d | H.IsHermitian} ∩
            ⋂ q : PDE.Vec d, {H : PDE.Mat d | 0 ≤ dotProduct q (H.mulVec q)} := by
      ext H
      simp
      exact Matrix.posSemidef_iff_dotProduct_mulVec
    rw [hset]
    refine hhermitian.inter (isClosed_iInter fun q => ?_)
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  have hmeas : MeasurableSet (movingLensSourceSignSet xi eps tau y u) := by
    rw [show movingLensSourceSignSet xi eps tau y u =
        (O ∩ {z | 0 < u z}) ∩ (O ∩ {z | 0 ≤ timeDerivative u z}) ∩
          (O ∩ {z | (-velocityHessian u z).PosSemidef}) by
      ext z
      constructor
      · rintro ⟨ht0, httau, hspatial, hpositivez, htimez, hpsdz⟩
        exact ⟨⟨⟨⟨ht0, httau, hspatial⟩, hpositivez⟩,
          ⟨⟨ht0, httau, hspatial⟩, htimez⟩⟩,
          ⟨⟨ht0, httau, hspatial⟩, hpsdz⟩⟩
      · rintro ⟨⟨⟨hOpositive, hpositivez⟩, ⟨hOtime, htimez⟩⟩, ⟨hOpsd, hpsdz⟩⟩
        exact ⟨hOpositive.1, hOpositive.2.1, hOpositive.2.2,
          hpositivez, htimez, hpsdz⟩]
    refine ((((huO.continuousOn).isOpen_inter_preimage hO isOpen_Ioi).measurableSet).inter ?_).inter (by
      rw [show O ∩ {z | (-velocityHessian u z).PosSemidef} = O \ (O ∩
          (-velocityHessian u ·) ⁻¹' {H : PDE.Mat d | H.PosSemidef}ᶜ) by
        aesop]
      exact hO.measurableSet.diff
        ((hhess.neg).isOpen_inter_preimage hO hpsdclosed.isOpen_compl).measurableSet)
    rw [show O ∩ {z | 0 ≤ timeDerivative u z} =
        O \ (O ∩ timeDerivative u ⁻¹' Set.Iio 0) by
      ext z
      constructor
      · rintro ⟨hz, htimez⟩
        simp_all
      · rintro ⟨hz, hnotnegative⟩
        exact ⟨hz, le_of_not_gt fun hnegative => hnotnegative ⟨hz, hnegative⟩⟩]
    exact hO.measurableSet.diff
      (htime.isOpen_inter_preimage hO isOpen_Iio).measurableSet
  refine ⟨hmeas, ?_⟩
  intro z hz
  exact (parabolicNormalMap_hasFDerivAt_of_contDiffAt (hlocal z (hO_active ⟨hz.1, hz.2.1, hz.2.2.1⟩))).hasFDerivWithinAt

/-- Concrete physical contact/area API for supplied-source lower-bound proof: wedge-volume bound. -/
theorem movingLensSlopeInterceptWedge_volume_le_lintegral_abs_det_fderiv {xi eps tau M R} {y}
    {u}
    (hlocal : ∀ z ∈ movingLensActive xi eps tau y, ContDiffAt Real 2 u z)
    (hcoverage :
      movingLensSlopeInterceptWedge d R M ⊆
        parabolicNormalMap u 0 '' movingLensSourceSignSet xi eps tau y u) :
    MeasureTheory.MeasureSpace.volume (movingLensSlopeInterceptWedge d R M) ≤
      ∫⁻ z in movingLensSourceSignSet xi eps tau y u,
        ENNReal.ofReal |((fderiv Real (parabolicNormalMap u 0) z).det)|
          ∂MeasureTheory.MeasureSpace.volume := by
  calc
    MeasureTheory.MeasureSpace.volume (movingLensSlopeInterceptWedge d R M) ≤
        MeasureTheory.MeasureSpace.volume
          (parabolicNormalMap u 0 '' movingLensSourceSignSet xi eps tau y u) :=
      MeasureTheory.measure_mono hcoverage
    _ ≤ ∫⁻ z in movingLensSourceSignSet xi eps tau y u,
        ENNReal.ofReal |(fderiv Real (parabolicNormalMap u 0) z).det|
          ∂MeasureTheory.MeasureSpace.volume :=
      MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv
        MeasureTheory.MeasureSpace.volume
        (movingLensSourceSignSet_areaFormulaData_of_localC2 hlocal).1
        (by
          intro z hz
          have hderiv := parabolicNormalMap_hasFDerivAt_of_contDiffAt (y₀ := 0)
            (hlocal z ⟨hz.1, hz.2.1.le, hz.2.2.1⟩)
          rw [hderiv.fderiv]
          exact hderiv.hasFDerivWithinAt)

/-- Concrete physical contact/area API for supplied-source lower-bound proof: wedge volume. -/
theorem volume_movingLensSlopeInterceptWedge {R M} (hR : 0 < R) (hM : 0 < M) :
    MeasureTheory.MeasureSpace.volume (movingLensSlopeInterceptWedge d R M) =
      ENNReal.ofReal (M / 4) *
        (ENNReal.ofReal ((M / (4 * R)) ^ d) *
          MeasureTheory.MeasureSpace.volume
            (PDE.euclideanBall (0 : PDE.Vec d) 1)) := by
  unfold movingLensSlopeInterceptWedge
  have hinterval : 3 * M / 4 - M / 2 = M / 4 := by ring
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ioo, hinterval,
    PDE.volume_euclideanBall_eq_unit_mul_of_pos (0 : PDE.Vec d) (div_pos hM (mul_pos (by norm_num) hR))]

end

end HypoellipticAleksandrov.Parabolic
