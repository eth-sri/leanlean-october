module

public import HypoellipticAleksandrov.LinearAlgebra.DeterminantTrace
public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Parabolic contact-map data

This module defines the affine velocity functions, slope--intercept wedge,
parabolic normal map, and measurable-sign-set candidate used in the smooth
parabolic ABP argument.  Coverage and Jacobian results belong to later modules.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Matrix

/-- The affine velocity function with intercept `h`, slope `p`, and center `y₀`. -/
def affineVelocity {d : ℕ} (y₀ : PDE.Vec d) (h : ℝ) (p : PDE.Vec d)
    (v : PDE.Vec d) : ℝ :=
  h + PDE.vecDot p (v - y₀)

/-- Evaluation of an affine velocity function. -/
@[simp] theorem affineVelocity_apply {d} y₀ h
    (p v : PDE.Vec d) :
    affineVelocity y₀ h p v = h + PDE.vecDot p (v - y₀) :=
  rfl

/-- The open slope--intercept wedge associated with a height `M`. -/
def slopeInterceptWedge (d : ℕ) (M : ℝ) : Set (TimeVelocity d) :=
  Set.Ioo (M / 2) (3 * M / 4) ×ˢ PDE.euclideanBall (0 : PDE.Vec d) (M / 4)

section
variable {d : ℕ}

/-- Membership in the slope--intercept wedge. -/
@[simp] theorem mem_slopeInterceptWedge_iff {M h} {p} :
    (h, p) ∈ slopeInterceptWedge d M ↔
      M / 2 < h ∧ h < 3 * M / 4 ∧ p ∈ PDE.euclideanBall 0 (M / 4) := by
  constructor
  · rintro ⟨⟨hlower, hupper⟩, hp⟩
    exact ⟨hlower, hupper, hp⟩
  · rintro ⟨hlower, hupper, hp⟩
    exact ⟨⟨hlower, hupper⟩, hp⟩

/-- The parabolic normal map built from the velocity gradient of `u`. -/
def parabolicNormalMap (u : TimeVelocity d → ℝ) (y₀ : PDE.Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z ↦
    (u z - PDE.vecDot (velocityGradient u z) (z.2 - y₀), velocityGradient u z)

/-- Evaluation of the parabolic normal map. -/
@[simp] theorem parabolicNormalMap_apply u
    y₀ (z : TimeVelocity d) :
    parabolicNormalMap u y₀ z =
      (u z - PDE.vecDot (velocityGradient u z) (z.2 - y₀), velocityGradient u z) :=
  rfl

/-- The interior sign set on which the parabolic Jacobian has the required sign. -/
def parabolicSignSet (T : ℝ) (y₀ : PDE.Vec d) (u : TimeVelocity d → ℝ) :
    Set (TimeVelocity d) :=
  {z | z ∈ parabolicInterior T y₀ ∧ 0 < u z ∧
    0 ≤ timeDerivative u z ∧ (-velocityHessian u z).PosSemidef}

end

private theorem isClosed_isHermitian d :
    IsClosed {H : PDE.Mat d | H.IsHermitian} := by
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

theorem isClosed_posSemidef d :
    IsClosed {H : PDE.Mat d | H.PosSemidef} := by
  have hset :
      {H : PDE.Mat d | H.PosSemidef} =
        {H : PDE.Mat d | H.IsHermitian} ∩
          ⋂ q : PDE.Vec d, {H : PDE.Mat d | 0 ≤ q ⬝ᵥ (H *ᵥ q)} := by
    ext H
    simp
    exact Matrix.posSemidef_iff_dotProduct_mulVec
  rw [hset]
  refine (isClosed_isHermitian d).inter (isClosed_iInter fun q => ?_)
  exact isClosed_le continuous_const
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

section
variable {d : ℕ} {u : TimeVelocity d → ℝ} (hu : ContDiff ℝ 2 u)
include hu

/-- A globally `C²` scalar function has continuous time derivative. -/
theorem continuous_timeDerivative : Continuous (timeDerivative u) :=
      ((hu.contDiff_fderiv_apply (m := 0) (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)).continuous

/-- A globally `C²` scalar function has continuous velocity Hessian. -/
theorem continuous_velocityHessian : Continuous (velocityHessian u) := by
  apply continuous_matrix
  intro i j
  exact ((((hu.fderiv_right (m := 1) (by norm_num)).contDiff_fderiv_apply (m := 0) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const).continuous

/-- The parabolic sign set of a globally `C²` scalar function is measurable. -/
theorem measurableSet_parabolicSignSet T (y₀ : PDE.Vec d) :
    MeasurableSet (parabolicSignSet T y₀ u) := by
  have htime := continuous_timeDerivative hu
  have hpsd :=
    ((isClosed_posSemidef d).preimage (continuous_velocityHessian hu).neg).measurableSet
  rw [show parabolicSignSet T y₀ u =
      parabolicInterior T y₀ ∩ {z | 0 < u z} ∩ {z | 0 ≤ timeDerivative u z} ∩
        {z | (-velocityHessian u z).PosSemidef} by
    ext z
    constructor
    · rintro ⟨hinterior, hpositive, htime, hpsd⟩
      exact ⟨⟨⟨hinterior, hpositive⟩, htime⟩, hpsd⟩
    · rintro ⟨⟨⟨hinterior, hpositive⟩, htime⟩, hpsd⟩
      exact ⟨hinterior, hpositive, htime, hpsd⟩]
  exact (((measurableSet_parabolicInterior T y₀).inter
    (isOpen_lt continuous_const hu.continuous).measurableSet).inter
      (isClosed_le continuous_const htime).measurableSet).inter hpsd

end

open Filter Set
open scoped Topology

/-!
# First-contact coverage for the parabolic normal map

This module proves wedge coverage for the parabolic normal map by choosing
the least time in a compact nonnegative affine-comparison superlevel set.  No
global maximizer of the solution is assumed.  All velocity balls are the
project's explicit Euclidean balls.
-/

private theorem zero_between_of_continuous_of_neg_pos
    {a b} {f : ℝ → ℝ} (hab : a < b) (hf : Continuous f)
    (hfa : f a < 0) (hfb : 0 < f b) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  rcases intermediate_value_Icc hab.le hf.continuousOn ⟨hfa.le, hfb.le⟩ with ⟨c, hc, hfc⟩
  refine ⟨c, ?_, hfc⟩
  refine ⟨?_, ?_⟩
  · grind
  · grind

section
variable {d : ℕ}

section
variable {M h : ℝ} {y₀ p v : PDE.Vec d} (hM : 0 < M)
include hM

private theorem affineVelocity_pos_on_closedBall (hh : M / 2 < h)
    (hp : p ∈ PDE.euclideanBall (0 : PDE.Vec d) (M / 4))
    (hv : v ∈ PDE.euclideanClosedBall y₀ 1) :
    0 < affineVelocity y₀ h p v := by
  have hpNorm := by
    simpa using
      (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := 0)
        (x := p) (R := M / 4) (by linarith)).mp hp
  have hvNorm :=
    (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      (x₀ := y₀) (x := v) (R := 1) (by norm_num)).mp hv
  have hdotAbs :=
    (PDE.abs_vecDot_le_vecEuclideanNorm_mul p (v - y₀)).trans_lt (by
      calc
        PDE.vecEuclideanNorm p * PDE.vecEuclideanNorm (v - y₀) ≤
            PDE.vecEuclideanNorm p * 1 :=
          mul_le_mul_of_nonneg_left hvNorm (PDE.vecEuclideanNorm_nonneg p)
        _ < M / 4 := by simpa using hpNorm)
  have hdot : -(M / 4) < PDE.vecDot p (v - y₀) := by
    nlinarith [neg_abs_le (PDE.vecDot p (v - y₀))]
  rw [affineVelocity_apply]
  linarith

private theorem affineVelocity_lt_of_wedge_at_closedBall (hh : h < 3 * M / 4)
    (hp : p ∈ PDE.euclideanBall (0 : PDE.Vec d) (M / 4))
    (hv : v ∈ PDE.euclideanClosedBall y₀ 1) :
    affineVelocity y₀ h p v < M := by
  have hpNorm := by
    simpa using
      (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := 0)
        (x := p) (R := M / 4) (by linarith)).mp hp
  have hvNorm :=
    (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      (x₀ := y₀) (x := v) (R := 1) (by norm_num)).mp hv
  have hdot :=
    lt_of_le_of_lt (le_abs_self _)
      ((PDE.abs_vecDot_le_vecEuclideanNorm_mul p (v - y₀)).trans_lt (by
        calc
          PDE.vecEuclideanNorm p * PDE.vecEuclideanNorm (v - y₀) ≤
              PDE.vecEuclideanNorm p * 1 :=
            mul_le_mul_of_nonneg_left hvNorm (PDE.vecEuclideanNorm_nonneg p)
          _ < M / 4 := by simpa using hpNorm))
  rw [affineVelocity_apply]
  linarith

end

private theorem affineVelocity_line_deriv y₀ h (p v : PDE.Vec d) i :
    HasDerivAt
      (fun r : ℝ => affineVelocity y₀ h p
        (v + r • (Pi.single i (1 : ℝ))))
      (p i) 0 := by
  let e : PDE.Vec d := Pi.single i 1
  change HasDerivAt (fun r => affineVelocity y₀ h p (v + r • e)) (p i) 0
  have hfun :
      (fun r : ℝ => affineVelocity y₀ h p (v + r • e)) =
        fun r => affineVelocity y₀ h p v + r * p i := by
    classical
    funext r
    have hsingle : (∑ x : Fin d,
        p x * r * e x) = r * p i := by
      dsimp [e]
      rw [Fintype.sum_eq_single i]
      · simp
        ring
      · intro x hxi
        simp [hxi]
    unfold affineVelocity PDE.vecDot
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hsplit := by
      calc
        h + (∑ x, p x * (v x + r * e x - y₀ x)) =
            h + (∑ x, (p x * (v x - y₀ x) + p x * r * e x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = h + (∑ x, p x * (v x - y₀ x)) + (∑ x, p x * r * e x) := by
          rw [Finset.sum_add_distrib]
          ring
    rw [hsplit, hsingle]
  rw [hfun]
  simpa using
    ((hasDerivAt_id' (𝕜 := ℝ) 0).mul_const (p i)).const_add
      (affineVelocity y₀ h p v)

theorem time_slice_hasDerivAt {u : TimeVelocity d → ℝ} (hu : ContDiff ℝ 2 u)
    z :
    HasDerivAt (fun t => u (t, z.2)) (timeDerivative u z) z.1 := by
  exact ((hu.differentiable (by norm_num)) z).hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk
    (hasDerivAt_const (x := z.1) (c := z.2)))

/-- Every wedge parameter is attained by the parabolic normal map at a genuine
first-contact point in the parabolic sign set. -/
theorem slopeInterceptWedge_subset_image_parabolicSignSet {T} {y₀} {u}
    (hu : ContDiff ℝ 2 u) (hT : 0 < T)
    (hboundary : ∀ z ∈ forwardParabolicBoundary T y₀, u z ≤ 0)
    {zStar}
    (hzStar : zStar ∈ closedParabolicCylinder T y₀)
    (hzPositive : 0 < u zStar) :
    slopeInterceptWedge d (u zStar) ⊆
      parabolicNormalMap u y₀ '' parabolicSignSet T y₀ u := by
  rintro ⟨h, p⟩ hpWedge
  rcases mem_slopeInterceptWedge_iff.mp hpWedge with ⟨hhLower, hhUpper, hp⟩
  let M : ℝ := u zStar
  have hM : 0 < M := hzPositive
  have hhUpper' : h < 3 * M / 4 := hhUpper
  have hp' := hp
  let ell : PDE.Vec d → ℝ := affineVelocity y₀ h p
  let g : TimeVelocity d → ℝ := fun z => u z - ell z.2
  have hellPos : ∀ v ∈ PDE.euclideanClosedBall y₀ 1, 0 < ell v := by
    intro v hv
    exact affineVelocity_pos_on_closedBall hM hhLower hp' hv
  have hzStarClosed :=
    (mem_closedParabolicCylinder_iff.mp hzStar).2.2
  have hgStar : 0 < g zStar := by
    have hellLt : ell zStar.2 < M :=
      affineVelocity_lt_of_wedge_at_closedBall hM hhUpper' hp' hzStarClosed
    change 0 < u zStar - ell zStar.2
    dsimp [M] at hellLt
    linarith
  have hgCont : Continuous g := by
    have hellDiff : ContDiff ℝ 2 (fun z : TimeVelocity d => ell z.2) := by
      unfold ell affineVelocity PDE.vecDot
      fun_prop
    exact hu.continuous.sub hellDiff.continuous
  let S :=
    closedParabolicCylinder zStar.1 y₀ ∩ {z | 0 ≤ g z}
  rcases ((isCompact_closedParabolicCylinder zStar.1 y₀).inter_right
    (isClosed_Ici.preimage hgCont)).exists_isMinOn ⟨zStar, (by
    refine ⟨?_, hgStar.le⟩
    rw [mem_closedParabolicCylinder_iff]
    exact ⟨(mem_closedParabolicCylinder_iff.mp hzStar).1,
      le_rfl, hzStarClosed⟩)⟩ continuous_fst.continuousOn with
      ⟨zc, hzcS, hzcMin⟩
  have hzcClosed := hzcS.1
  have hzcNonneg : 0 ≤ g zc := hzcS.2
  have hzcVelClosed :=
    (mem_closedParabolicCylinder_iff.mp hzcClosed).2.2
  have hgAtZero : g (0, zc.2) < 0 := by
    have hell : 0 < ell zc.2 := hellPos zc.2 hzcVelClosed
    have hbd := hboundary (0, zc.2) (Or.inl ⟨rfl, hzcVelClosed⟩)
    change u (0, zc.2) - ell zc.2 < 0
    linarith
  have htcPos : 0 < zc.1 := by
    have htcNonneg : 0 ≤ zc.1 := (mem_closedParabolicCylinder_iff.mp hzcClosed).1
    by_contra hnot
    have hzero : zc.1 = 0 := le_antisymm (not_lt.mp hnot) htcNonneg
    have hzcEq : zc = (0, zc.2) := Prod.ext hzero rfl
    rw [hzcEq] at hzcNonneg
    linarith
  have hgcZero : g zc = 0 := by
    apply le_antisymm ?_ hzcNonneg
    by_contra hneg
    have hgcPos := lt_of_not_ge hneg
    let f : ℝ → ℝ := fun t => g (t, zc.2)
    have hfCont : Continuous f := hgCont.comp (continuous_id.prodMk continuous_const)
    rcases zero_between_of_continuous_of_neg_pos htcPos hfCont (hgAtZero)
      (hgcPos) with ⟨s, hs, hfs⟩
    have := hzcMin (by
      refine ⟨?_, ?_⟩
      rw [mem_closedParabolicCylinder_iff]
      exact ⟨hs.1.le,
        hs.2.le.trans (mem_closedParabolicCylinder_iff.mp hzcClosed).2.1,
        hzcVelClosed⟩
      exact hfs.ge)
    change zc.1 ≤ s at this
    exact (not_lt_of_ge this) hs.2
  have htcLtStar : zc.1 < zStar.1 := by
    let f : ℝ → ℝ := fun t => g (t, zStar.2)
    rcases zero_between_of_continuous_of_neg_pos (by
      rcases mem_closedParabolicCylinder_iff.mp hzStar with ⟨ht0, htT, hv⟩
      by_contra hnot
      have htzero := le_antisymm (not_lt.mp hnot) ht0
      have hbd := hboundary zStar (Or.inl ⟨htzero, hv⟩)
      linarith)
      (hgCont.comp (continuous_id.prodMk continuous_const)) (by
      have hell := hellPos zStar.2 hzStarClosed
      have hbd := hboundary (0, zStar.2) (Or.inl ⟨rfl, hzStarClosed⟩)
      change u (0, zStar.2) - ell zStar.2 < 0
      linarith)
      (hgStar) with ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      rw [mem_closedParabolicCylinder_iff]
      exact ⟨hs.1.le, hs.2.le, hzStarClosed⟩
      exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact lt_of_le_of_lt hmin hs.2
  have hspatialNonpos : ∀ v ∈ PDE.euclideanClosedBall y₀ 1, g (zc.1, v) ≤ 0 := by
    intro v hv
    by_contra hnot
    have hpos := lt_of_not_ge hnot
    let f : ℝ → ℝ := fun t => g (t, v)
    rcases zero_between_of_continuous_of_neg_pos htcPos
      (hgCont.comp (continuous_id.prodMk continuous_const)) (by
      have hell := hellPos v hv
      have hbd := hboundary (0, v) (Or.inl ⟨rfl, hv⟩)
      change u (0, v) - ell v < 0
      linarith)
      (hpos) with ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      rw [mem_closedParabolicCylinder_iff]
      exact ⟨hs.1.le,
        hs.2.le.trans (mem_closedParabolicCylinder_iff.mp hzcClosed).2.1, hv⟩
      exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact (not_lt_of_ge hmin) hs.2
  have hzStarTimeUpper : zStar.1 ≤ T :=
    (mem_closedParabolicCylinder_iff.mp hzStar).2.1
  have hzcTimeUpper : zc.1 ≤ T := by
    nlinarith [((mem_closedParabolicCylinder_iff.mp hzcClosed).2.1), hzStarTimeUpper, hT.le]
  have hzcVelOpen : zc.2 ∈ PDE.euclideanBall y₀ 1 := by
    by_contra hnot
    have hbd := hboundary zc (by
      rw [mem_forwardParabolicBoundary_iff]
      refine Or.inr ⟨htcPos.le, hzcTimeUpper, ?_⟩
      change PDE.euclideanSqDist zc.2 y₀ = 1 ^ 2
      change PDE.euclideanSqDist zc.2 y₀ ≤ 1 ^ 2 at hzcVelClosed
      exact le_antisymm hzcVelClosed (not_lt.mp (hnot)))
    have hell := hellPos zc.2 hzcVelClosed
    change u zc - ell zc.2 = 0 at hgcZero
    linarith
  have hzcInterior : zc ∈ parabolicInterior T y₀ := by
    rw [mem_parabolicInterior_iff]
    exact ⟨htcPos, htcLtStar.trans_le hzStarTimeUpper,
      hzcVelOpen⟩
  have huzcPos : 0 < u zc := by
    have hell := hellPos zc.2 hzcVelClosed
    change u zc - ell zc.2 = 0 at hgcZero
    linarith
  have hspatialLocalMax : IsLocalMax
      (fun v : PDE.Vec d => u (zc.1, v) - ell v) zc.2 := by
    rw [IsLocalMax]
    filter_upwards [(PDE.isOpen_euclideanBall y₀ 1 |>.mem_nhds hzcVelOpen)] with v hv
    change g (zc.1, v) ≤ g zc
    rw [hgcZero]
    exact hspatialNonpos v (PDE.euclideanBall_subset_euclideanClosedBall y₀ 1 hv)
  have hgrad : velocityGradient u zc = p := by
    ext i
    let q : PDE.Vec d := Pi.single i 1
    let line : ℝ → PDE.Vec d := fun r => zc.2 + r • q
    have hmaxLine : IsLocalMax
        (fun r : ℝ => u (zc.1, line r) - ell (line r)) 0 := by
      have hmaxAtLine : IsLocalMax
          (fun v : PDE.Vec d => u (zc.1, v) - ell v) (line 0) := by
        simpa [line, q] using hspatialLocalMax
      exact hmaxAtLine.comp_continuous (by fun_prop)
    have huLine :
      HasDerivAt
      (fun r : ℝ => u (zc.1,
        zc.2 + r • (Pi.single i (1 : ℝ))))
      (velocityGradient u zc i) 0 := by
      have hvline : HasDerivAt
          (fun r : ℝ => zc.2 + r • ((Pi.single i (1 : ℝ)) : PDE.Vec d))
          ((Pi.single i (1 : ℝ)) : PDE.Vec d) 0 := by
        simpa using
          ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const
            ((Pi.single i (1 : ℝ)) : PDE.Vec d)).const_add zc.2
      have hcomp := (((hu.differentiable (by norm_num)) (zc.1,
        zc.2 + (0 : ℝ) • ((Pi.single i (1 : ℝ)) : PDE.Vec d))).hasFDerivAt).comp_hasDerivAt 0 ((hasDerivAt_const (x := (0 : ℝ)) (c := zc.1)).prodMk hvline)
      simpa [velocityGradient, Function.comp_def] using hcomp
    have hellLine := affineVelocity_line_deriv y₀ h p zc.2 i
    have hderiv := by
      exact huLine.sub hellLine
    have hzero := hmaxLine.hasDerivAt_eq_zero (hderiv)
    exact sub_eq_zero.mp (by simpa using hzero)
  have hhess :=
    neg_velocityHessian_posSemidef_of_spatial_localMax_affineContact hu (by
      have hrewrite :
          (fun v : PDE.Vec d => u (zc.1, v) - ell v) =
            fun v : PDE.Vec d => u (zc.1, v) -
              (u zc + PDE.vecDot p (v - zc.2)) := by
        funext v
        change u (zc.1, v) - (h + PDE.vecDot p (v - y₀)) =
          u (zc.1, v) - (u zc + PDE.vecDot p (v - zc.2))
        have hgcZero' := hgcZero
        change u zc - (h + PDE.vecDot p (zc.2 - y₀)) = 0 at hgcZero'
        unfold PDE.vecDot at hgcZero' ⊢
        have hsum : (∑ x, p x * (v - y₀) x) =
            (∑ x, p x * (zc.2 - y₀) x) + ∑ x, p x * (v - zc.2) x := by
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
      (fun t : ℝ => u (t, zc.2) - ell zc.2) (Set.Iic zc.1) zc.1 := by
    rw [IsLocalMaxOn]
    filter_upwards [(eventually_gt_nhds htcPos).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht htIic
    change u (t, zc.2) - ell zc.2 ≤ u zc - ell zc.2
    change g (t, zc.2) ≤ g zc
    rw [hgcZero]
    by_contra hnot
    have hpos := lt_of_not_ge hnot
    let f := fun s => g (s, zc.2)
    rcases zero_between_of_continuous_of_neg_pos ht
      (hgCont.comp (continuous_id.prodMk continuous_const)) hgAtZero
      (hpos) with ⟨s, hs, hfs⟩
    have hmin := hzcMin (by
      refine ⟨?_, ?_⟩
      rw [mem_closedParabolicCylinder_iff]
      exact ⟨hs.1.le,
        hs.2.le.trans (htIic.trans
          (mem_closedParabolicCylinder_iff.mp hzcClosed).2.1),
        hzcVelClosed⟩
      exact hfs.ge)
    change zc.1 ≤ s at hmin
    exact (lt_irrefl zc.1) (hmin.trans_lt (hs.2.trans_le htIic))
  have htimeDeriv :=
    (time_slice_hasDerivAt hu zc).sub_const (ell zc.2)
  have hminusOne : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic zc.1) zc.1 := by
    have hsegment : segment ℝ zc.1 (zc.1 - 1) ⊆ Set.Iic zc.1 := by
      intro s hs
      rw [segment_symm] at hs
      exact (segment_subset_Icc (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)) hs).2
    simpa using sub_mem_posTangentConeAt_of_segment_subset hsegment
  have htimeNonneg : 0 ≤ timeDerivative u zc := by
    have hnonpos := htimeMax.hasFDerivWithinAt_nonpos htimeDeriv.hasDerivWithinAt hminusOne
    have hneg : -timeDerivative u zc ≤ 0 := by simpa using hnonpos
    linarith
  refine ⟨zc, ⟨hzcInterior, huzcPos, htimeNonneg, hhess⟩, ?_⟩
  rw [parabolicNormalMap_apply]
  apply Prod.ext
  · change u zc - PDE.vecDot (velocityGradient u zc) (zc.2 - y₀) = h
    rw [hgrad]
    change u zc - ell zc.2 = 0 at hgcZero
    change u zc - (h + PDE.vecDot p (zc.2 - y₀)) = 0 at hgcZero
    linarith
  · exact hgrad

end

open scoped BigOperators MatrixOrder

/-!
# Parabolic normal-map Jacobian

This module differentiates the parabolic normal map in the product carrier
`TimeVelocity d`.  The `timeVelocityCoordinates` orders time last,
whereas the block calculation here uses a private time-first coordinate display.
Their determinant relation is proved through conjugation, not asserted by
definitional equality.  The raw velocity Jacobian keeps the mixed derivatives
in their genuine order until an explicit `C²` Schwarz bridge replaces it with
`velocityHessian`.

The resulting determinant identity needs only pointwise nonnegativity of the
time derivative and positive semidefiniteness of the negative velocity Hessian;
it has no contact-set premise.  The module also proves the exact pointwise
source bound used by the parabolic ABP argument.  The determinant calculation
uses a determinant-one row operation and therefore requires no Hessian inverse,
also when `d = 0`.
-/

/-! ## The actual Fréchet derivative -/

section
variable {d : ℕ}

/-- The derivative candidate for the parabolic normal map. -/
def parabolicNormalMapDerivative (u : TimeVelocity d → ℝ) (y₀ : PDE.Vec d)
    (z : TimeVelocity d) : TimeVelocity d →L[ℝ] TimeVelocity d :=
  let Du := fderiv ℝ u z
  let Dg := fderiv ℝ (velocityGradient u) z
  let velocityCoordinate : Fin d → TimeVelocity d →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (PDE.Vec d))
  (Du - ∑ i, ((velocityGradient u z i) • velocityCoordinate i +
      (z.2 i - y₀ i) • ((ContinuousLinearMap.proj i).comp Dg))).prod Dg

section
variable {u : TimeVelocity d → ℝ} (hu : ContDiff ℝ 2 u) (y₀ : PDE.Vec d) (z : TimeVelocity d)
include hu

/-- A globally `C²` scalar function has the displayed Fréchet derivative of
the parabolic normal map. -/
theorem parabolicNormalMap_hasFDerivAt :
    HasFDerivAt (parabolicNormalMap u y₀)
      (parabolicNormalMapDerivative u y₀ z) z := by
  have hu' :=
    (hu.differentiable (by norm_num) z).hasFDerivAt
  have hg' :=
    (differentiable_velocityGradient hu z).hasFDerivAt
  refine (hu'.sub ?_).prodMk hg'
  refine HasFDerivAt.fun_sum fun i _hi ↦ ?_
  exact ((ContinuousLinearMap.proj i).hasFDerivAt.comp z hg').fun_mul (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ ℝ (PDE.Vec d))).hasFDerivAt.sub_const (y₀ i))

/-- The corresponding Fréchet derivative formula for the parabolic normal map. -/
theorem parabolicNormalMap_fderiv :
    fderiv ℝ (parabolicNormalMap u y₀) z = parabolicNormalMapDerivative u y₀ z :=
  (parabolicNormalMap_hasFDerivAt hu y₀ z).fderiv

end

end

/-! ## Private time-first coordinate calculation -/

/-- Product coordinates before the final `finAddFlip`: time is first. -/
private def timeFirstCoordinates (d : ℕ) :
    TimeVelocity d ≃L[ℝ] ((Fin 1 ⊕ Fin d) → ℝ) :=
  ((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (PDE.Vec d))).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin d)
      (fun _ ↦ ℝ)).symm

section
variable {d : ℕ}

/-- The time-first conjugate of a time--velocity endomorphism. -/
private def timeFirstCoordinateConjugate (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    ((Fin 1 ⊕ Fin d) → ℝ) →L[ℝ] ((Fin 1 ⊕ Fin d) → ℝ) :=
  (timeFirstCoordinates d).toContinuousLinearMap.comp
    (L.comp (timeFirstCoordinates d).symm.toContinuousLinearMap)

/-- The Pi-basis matrix of the private time-first conjugate. -/
private def timeFirstCoordinateMatrix (L : TimeVelocity d →L[ℝ] TimeVelocity d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  LinearMap.toMatrix' (timeFirstCoordinateConjugate L).toLinearMap

section
variable (L : TimeVelocity d →L[ℝ] TimeVelocity d)

private theorem det_timeFirstCoordinateMatrix :
    (timeFirstCoordinateMatrix L).det = L.det := by
  calc
    (timeFirstCoordinateMatrix L).det = (timeFirstCoordinateConjugate L).det := by
      simp [timeFirstCoordinateMatrix]
    _ = L.det :=
      LinearMap.det_conj L.toLinearMap (timeFirstCoordinates d).toLinearEquiv

/-- The time-first and time-last matrices have equal determinants.
This determinant bridge is deliberately not a definitional equality of matrices. -/
private theorem det_timeFirstCoordinateMatrix_eq_det_coordinateMatrix :
    (timeFirstCoordinateMatrix L).det = (coordinateMatrix L).det := by
  rw [det_timeFirstCoordinateMatrix, det_coordinateMatrix]

end

end

/-! ## Private determinant-one row operation -/

private def scalarBlock (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ a

section
variable {d : ℕ}

private def rowBlock (r : PDE.Vec d) :
    Matrix (Fin 1) (Fin d) ℝ := fun _ i ↦ r i

private def colBlock (q : PDE.Vec d) :
    Matrix (Fin d) (Fin 1) ℝ := fun i _ ↦ q i

/-- The raw velocity Jacobian keeps input and output derivative coordinates in
their genuine order until the explicit Schwarz step below. -/
private def rawVelocityJacobian (u : TimeVelocity d → ℝ) (z : TimeVelocity d) :
    PDE.Mat d :=
  fun i j ↦
    fderiv ℝ (velocityGradient u) z (0, Pi.single j 1) i

private def rowMulMatrix (r : PDE.Vec d) (H : PDE.Mat d) :
    Matrix (Fin 1) (Fin d) ℝ :=
  fun _ j ↦ ∑ i, r i * H i j

private def normalBlock (a : ℝ) (q r : PDE.Vec d) (H : PDE.Mat d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (scalarBlock (a - PDE.vecDot r q)) (-(rowMulMatrix r H))
    (colBlock q) H

/-- Add `rᵀ` times the lower block row to the top block row. -/
private def normalRowOperation (r : PDE.Vec d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (rowBlock r) 0 1

private theorem det_normalBlock a q r (H : PDE.Mat d) :
    (normalBlock a q r H).det = a * H.det := by
  calc
    (normalBlock a q r H).det =
        (normalRowOperation r * normalBlock a q r H).det := by
      rw [Matrix.det_mul, show (normalRowOperation r).det = 1 from by
          simp [normalRowOperation]]
      ring
    _ = (Matrix.fromBlocks (scalarBlock a) 0 (colBlock q) H).det := by
      rw [(show normalRowOperation r * normalBlock a q r H = Matrix.fromBlocks (scalarBlock a) 0 (colBlock q) H from by
          simp only [normalRowOperation, normalBlock, Matrix.fromBlocks_multiply,
            Matrix.one_mul, Matrix.zero_mul, zero_add]
          congr 1
          · ext ⟨⟩ ⟨⟩
            simp [scalarBlock, rowBlock, colBlock, Matrix.mul_apply, PDE.vecDot]
          · ext ⟨⟩ j
            simp [rowBlock, rowMulMatrix, Matrix.mul_apply])]
    _ = a * H.det := by
      simp [scalarBlock]

end

/-! ## Private coordinate bridge for the actual derivative -/

section
variable {d : ℕ}

private theorem timeFirstCoordinates_apply_time x :
    timeFirstCoordinates d x (Sum.inl 0) = x.1 := rfl

private theorem timeFirstCoordinates_apply_velocity x i :
    timeFirstCoordinates d x (Sum.inr i) = x.2 i := rfl

private theorem timeFirstCoordinates_symm_time :
    (timeFirstCoordinates d).symm (Pi.single (Sum.inl 0) 1) = (1, 0) := rfl

private theorem timeFirstCoordinates_symm_velocity j :
    (timeFirstCoordinates d).symm (Pi.single (Sum.inr j) 1) =
      (0, Pi.single j 1) := by
  apply (timeFirstCoordinates d).injective
  rw [(timeFirstCoordinates d).apply_symm_apply]
  ext i
  rcases i with i | i
  · rfl
  · simp [timeFirstCoordinates_apply_velocity, Pi.single_apply]

private theorem timeFirstCoordinateMatrix_apply L
    i j :
    timeFirstCoordinateMatrix L i j =
      timeFirstCoordinates d (L ((timeFirstCoordinates d).symm (Pi.single j 1))) i := rfl

section
variable {u : TimeVelocity d → ℝ}

section
variable (hu : ContDiff ℝ 2 u) (z : TimeVelocity d)
include hu

private theorem rawVelocityJacobian_eq_velocityHessian :
    rawVelocityJacobian u z = velocityHessian u z := by
  ext i j
  calc
    rawVelocityJacobian u z i j =
        fderiv ℝ (fderiv ℝ u) z (0, Pi.single j 1) (0, Pi.single i 1) :=
      (by
        let ei : TimeVelocity d := (0, Pi.single i 1)
        have hDu :=
          (hu.fderiv_right (m := 1) (by norm_num)).differentiable_one z
        have hcomponent := by
          simpa using (hDu.hasFDerivAt.clm_apply (hasFDerivAt_const ei z)).fderiv
        have hcomponents : ∀ k,
            DifferentiableAt ℝ (fderiv ℝ u · (0, Pi.single k 1)) z := by
          intro k
          exact ((hu.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
            (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) z
        change
          (fderiv ℝ (fun x ↦ fun k ↦
            fderiv ℝ u x (0, Pi.single k 1)) z) (0, Pi.single j 1) i = _
        rw [fderiv_pi hcomponents]
        simp [ContinuousLinearMap.pi_apply]
        rw [show fderiv ℝ (fderiv ℝ u · (0, Pi.single i 1)) z =
            (fderiv ℝ (fderiv ℝ u) z).flip (0, Pi.single i 1) by exact hcomponent]
        rfl)
    _ = fderiv ℝ (fderiv ℝ u) z (0, Pi.single i 1) (0, Pi.single j 1) :=
      (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
        (0, Pi.single j 1) (0, Pi.single i 1)
    _ = velocityHessian u z i j := rfl

end

private theorem timeFirstCoordinateMatrix_parabolicNormalMapDerivative_raw y₀ (z : TimeVelocity d) :
    timeFirstCoordinateMatrix (parabolicNormalMapDerivative u y₀ z) =
      normalBlock (timeDerivative u z)
        (fun i ↦ fderiv ℝ (velocityGradient u) z (1, 0) i)
        (z.2 - y₀) (rawVelocityJacobian u z) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i
    fin_cases j
    simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_time,
      timeFirstCoordinates_apply_time, parabolicNormalMapDerivative,
      normalBlock, scalarBlock, PDE.vecDot, timeDerivative]
  · fin_cases i
    simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_velocity,
      timeFirstCoordinates_apply_time, parabolicNormalMapDerivative,
      normalBlock, rowMulMatrix, rawVelocityJacobian, velocityGradient]
    rw [Finset.sum_add_distrib]
    have hsingle :
        (∑ x : Fin d, (fderiv ℝ u z) (0, Pi.single x 1) *
          (Pi.single j 1 : PDE.Vec d) x) =
          (fderiv ℝ u z) (0, Pi.single j 1) := by
      simp [Pi.single_apply]
    rw [hsingle]
    ring
  · fin_cases j
    rfl
  · simp [timeFirstCoordinateMatrix_apply, timeFirstCoordinates_symm_velocity,
      timeFirstCoordinates_apply_velocity, parabolicNormalMapDerivative,
      normalBlock, rawVelocityJacobian]

end

end

/-! ## Absolute determinant identity -/

/-! ## Determinant-weighted pointwise source bound -/

section
variable {d : ℕ}

/-- A positive-definite matrix paired with a positive-semidefinite matrix has
nonnegative product trace, without assuming the two matrices commute. -/
theorem trace_mul_nonneg_of_posDef_posSemidef (A H : PDE.Mat d) (hA : A.PosDef) (hH : H.PosSemidef) :
    0 ≤ (A * H).trace := by
  let B := CFC.sqrt A * H * CFC.sqrt A
  have hB : B.PosSemidef := by
    have hsqrt : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
    simpa only [B, hsqrt] using hH.conjTranspose_mul_mul_same (CFC.sqrt A)
  have htrace : B.trace = (A * H).trace := by
    calc
      B.trace = (H * CFC.sqrt A * CFC.sqrt A).trace := (Matrix.trace_mul_cycle H (CFC.sqrt A) (CFC.sqrt A)).symm
      _ = (H * (CFC.sqrt A * CFC.sqrt A)).trace := by
        rw [Matrix.mul_assoc]
      _ = (H * A).trace := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      _ = (A * H).trace := Matrix.trace_mul_comm _ _
  rw [← htrace]
  exact hB.trace_nonneg

/-- At a point of the parabolic sign set, the normal-map Jacobian is bounded
by the positive source part with the exact determinant weight. -/
theorem abs_det_fderiv_parabolicNormalMap_le_source {A} {f u : TimeVelocity d → ℝ}
    (hu : ContDiff ℝ 2 u) {T} {y₀} {z}
    (hz : z ∈ parabolicSignSet T y₀ u)
    (hA : (coefficientAt A z).PosDef)
    (hsub : parabolicOperator A u z ≤ f z) :
    |((fderiv ℝ (parabolicNormalMap u y₀) z).det)| ≤
      (max (f z) 0) ^ (d + 1) /
        (((d + 1) ^ (d + 1)) * (coefficientAt A z).det) := by
  rcases hz with ⟨_, _, htime, hH⟩
  have hsource := hsub
  rw [show parabolicOperator A u z = timeDerivative u z + (coefficientAt A z * (-velocityHessian u z)).trace from by
      calc
        parabolicOperator A u z =
            timeDerivative u z - matrixContraction (coefficientAt A z) (velocityHessian u z) :=
          rfl
        _ = timeDerivative u z +
            matrixContraction (coefficientAt A z) (-velocityHessian u z) := by
          rw [matrixContraction_neg_right]
          ring
        _ = timeDerivative u z +
            (coefficientAt A z * (-velocityHessian u z)).trace := by
          rw [matrixContraction_eq_trace_mul_of_isSymm _ _ (velocityHessian_isSymm hu z).neg]] at hsource
  have hsum_nonneg :=
    add_nonneg htime (trace_mul_nonneg_of_posDef_posSemidef _ _ hA hH)
  have hdet_pos := hA.det_pos
  have hmean := HypoellipticAleksandrov.det_mul_time_det_le_arith_mean_pow d
    (coefficientAt A z) (-velocityHessian u z) (timeDerivative u z) hA hH htime
  have hmatrix_div :
      timeDerivative u z * (-velocityHessian u z).det ≤
        ((timeDerivative u z +
            (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
            (d + 1) / (coefficientAt A z).det := by
    rw [le_div_iff₀ hdet_pos]
    calc
      timeDerivative u z * (-velocityHessian u z).det * (coefficientAt A z).det =
          (coefficientAt A z).det * timeDerivative u z * (-velocityHessian u z).det := by
        ring
      _ ≤ ((timeDerivative u z +
          (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
          (d + 1) := hmean
  have hden_pos : 0 < (d : ℝ) + 1 := by positivity
  have hpow :=
    pow_le_pow_left₀ (div_nonneg hsum_nonneg hden_pos.le)
      ((div_le_div_iff_of_pos_right hden_pos).mpr hsource) (d + 1)
  calc
    |(fderiv ℝ (parabolicNormalMap u y₀) z).det| =
        timeDerivative u z * (-velocityHessian u z).det :=
      (by
        rw [parabolicNormalMap_fderiv hu]
        rw [← det_coordinateMatrix]
        rw [← det_timeFirstCoordinateMatrix_eq_det_coordinateMatrix]
        rw [show timeFirstCoordinateMatrix (parabolicNormalMapDerivative u y₀ z) = normalBlock (timeDerivative u z) (fderiv ℝ (velocityGradient u) z (1, 0)) (z.2 - y₀) (velocityHessian u z) from by
            rw [timeFirstCoordinateMatrix_parabolicNormalMapDerivative_raw,
              rawVelocityJacobian_eq_velocityHessian hu]]
        let H := velocityHessian u z
        have hdet := Matrix.PosSemidef.det_nonneg hH
        have habs : |H.det| = (-H).det := by
          calc
            |H.det| = |(-H).det| := by rw [Matrix.det_neg, abs_mul]; simp
            _ = (-H).det := abs_of_nonneg hdet
        rw [det_normalBlock, abs_mul, abs_of_nonneg htime, habs])
    _ ≤ ((timeDerivative u z +
          (coefficientAt A z * (-velocityHessian u z)).trace) / ((d : ℝ) + 1)) ^
          (d + 1) / (coefficientAt A z).det := hmatrix_div
    _ ≤ (f z / ((d : ℝ) + 1)) ^ (d + 1) / (coefficientAt A z).det :=
      div_le_div_of_nonneg_right hpow hdet_pos.le
    _ = f z ^ (d + 1) /
        (((d : ℝ) + 1) ^ (d + 1) * (coefficientAt A z).det) := by
      rw [div_pow, div_div]
    _ = max (f z) 0 ^ (d + 1) /
        (((d : ℝ) + 1) ^ (d + 1) * (coefficientAt A z).det) := by
      rw [max_eq_left (hsum_nonneg.trans hsource)]

end

end HypoellipticAleksandrov.Parabolic
