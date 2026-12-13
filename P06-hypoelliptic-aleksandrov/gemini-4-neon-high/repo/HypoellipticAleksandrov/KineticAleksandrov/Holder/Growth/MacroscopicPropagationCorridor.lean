module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometryBasic
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Cap
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.InkSpots.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometryAffine
import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.LeakageVolume
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Real

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
open PDE

section
open Set
section
variable {d : ℕ}

/-- The free-transport center at the bottom time belongs to the cylinder closure. -/
theorem bottom_mem_closure_cylinder (P : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    (⟨P.time - r ^ 2, P.position + (-r ^ 2) • P.velocity, P.velocity⟩ : KineticPoint d) ∈
      closure (backwardCylinder P r) := by
  let f : ℝ → KineticPoint d := fun t =>
    ⟨t, P.position + (t - P.time) • P.velocity, P.velocity⟩
  have hf : Continuous f := KineticPoint.continuous_mk continuous_id
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    continuous_const
  have hsub : f '' Ioo (P.time - r ^ 2) P.time ⊆ backwardCylinder P r := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨ht.1, ht.2, center_mem_euclideanBall _ hr, ?_⟩
    have heq : relativePosition P (f t) = 0 := by
      ext i
      simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul]
      ring
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)
  have ht : P.time - r ^ 2 ∈ closure (Ioo (P.time - r ^ 2) P.time) := by
    rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
    exact ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩
  have h := closure_mono hsub
    (hf.continuousOn.image_closure (mem_image_of_mem f ht))
  simpa only [f, sub_sub_cancel_left] using h

/-- Subcylinders have radius at most one and centers in the bounded sampling closure. -/
theorem sampling_subcylinder_bounds (m : ℕ) (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ samplingCylinder d m) :
    r ≤ 1 ∧ -((m : ℝ) + 3) ≤ P.time ∧ P.time ≤ -((m : ℝ) + 2) ∧
      vecEuclideanNorm P.position ≤ 1 ∧ vecEuclideanNorm P.velocity ≤ 1 := by
  have hc := closure_mono hsub
    (Covering.top_mem_closure_cylinder P hr (center_mem_euclideanBall _ hr))
  have hb := sampling_closure_bounds d m P hc
  have hbottom := (sampling_closure_bounds d m _
    (closure_mono hsub (bottom_mem_closure_cylinder P hr))).1
  have hr2 : r ^ 2 ≤ 1 := by linarith only [hbottom, hb.2.1]
  exact ⟨by nlinarith only [hr2, hr], hb⟩

/-- The reference endpoint estimates use the Euclidean triangle inequality for differences. -/
theorem reference_norm_sub_le (x y : Vec d) :
    vecEuclideanNorm (x - y) ≤ vecEuclideanNorm x + vecEuclideanNorm y := by
  rw [sub_eq_add_neg]
  simpa only [vecEuclideanNorm_neg] using vecEuclideanNorm_add_le x (-y)

end

/-- A fixed finite spatial reference bound, chosen before the physical scale. -/
def referenceBound (m : ℕ) : ℝ := 16 * stackPathBound m + (m : ℝ) + 20

section
variable {d : ℕ} (m : ℕ)

/-- Reference endpoints give the source travel-time and Hermite displacement bounds. -/
theorem reference_endpoint_bounds (S P : KineticPoint d)
    (hS : S ∈ closure (samplingCylinder d m))
    (hP : P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) :
    (m : ℝ) + 1 ≤ P.time - S.time ∧ P.time - S.time ≤ (m : ℝ) + 3 ∧
      vecEuclideanNorm (P.position - S.position - (P.time - S.time) • S.velocity) ≤
        (m : ℝ) + 5 ∧ vecEuclideanNorm (P.velocity - S.velocity) ≤ 2 := by
  obtain ⟨hstlo, hstup, hsx, hsv⟩ := sampling_closure_bounds d m S hS
  have hpv := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1)).mp hP.2.2.1
  have hpx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1 ^ 3)).mp hP.2.2.2
  simp only [relativePosition, sub_zero, smul_zero, one_pow] at hpx hpv
  have hptlo : -1 < P.time := by simpa only [one_pow, zero_sub] using hP.1
  have hptup := hP.2.1
  have hTlo : (m : ℝ) + 1 ≤ P.time - S.time := by linarith only [hptlo, hstup]
  have hThi : P.time - S.time ≤ (m : ℝ) + 3 := by linarith only [hptup, hstlo]
  have hT : 0 ≤ P.time - S.time := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith only [hTlo, hm]
  refine ⟨hTlo, hThi, ?_, ?_⟩
  · apply (reference_norm_sub_le _ _).trans
    rw [vecEuclideanNorm_smul, abs_of_nonneg hT]
    have hx := reference_norm_sub_le P.position S.position
    have hv := mul_le_mul_of_nonneg_left hsv hT
    linarith
  · have hv := reference_norm_sub_le P.velocity S.velocity
    linarith

/-- The reference Hermite acceleration has exactly the source upper bound. -/
theorem reference_hermite_acceleration {T : ℝ}
    (hTlo : (m : ℝ) + 1 ≤ T) (x0 v0 x1 v1 : Vec d)
    (hx : vecEuclideanNorm (x1 - x0 - T • v0) ≤ (m : ℝ) + 5)
    (hv : vecEuclideanNorm (v1 - v0) ≤ 2) :
    6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
      4 * vecEuclideanNorm (v1 - v0) / T ≤ 6 * ((m : ℝ) + 5) + 8 := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hT : 1 ≤ T := by linarith only [hTlo, hm]
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hT2 : 1 ≤ T ^ 2 := by nlinarith only [hT]
  have hx0 := vecEuclideanNorm_nonneg (x1 - x0 - T • v0)
  have hv0 := vecEuclideanNorm_nonneg (v1 - v0)
  have he1 : 6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 ≤
      6 * ((m : ℝ) + 5) := by
    apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
    have he := mul_le_mul_of_nonneg_left hT2
      (show 0 ≤ 6 * ((m : ℝ) + 5) by positivity)
    nlinarith
  have he2 : 4 * vecEuclideanNorm (v1 - v0) / T ≤ 8 := by
    apply (div_le_iff₀ hT0).mpr
    nlinarith
  exact add_le_add he1 he2

/-- All subcylinder comparison boxes share the same reference region. -/
theorem sampling_comparison_image_subset (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ samplingCylinder d m) :
    kineticAffine P r '' stackComparisonRegion d m ⊆ referenceRegion d m (referenceBound m) := by
  obtain ⟨hr1, htlo, htup, hx, hv⟩ := sampling_subcylinder_bounds m P hr hsub
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1]
  have hr3 : r ^ 3 ≤ 1 := by
    have he := mul_le_mul hr2 hr1 hr.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [he]
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨hytlo, hytup, hyx, hyv⟩ := hY
  have hytime : |Y.time| ≤ (m : ℝ) + 3 := by
    exact abs_le.mpr ⟨by linarith only [hytlo, hm], by linarith only [hytup]⟩
  have htxlo := mul_lt_mul_of_pos_left hytlo (sq_pos_of_pos hr)
  have htxup := mul_le_mul_of_nonneg_left hytup.le (sq_nonneg r)
  have htm := mul_le_mul_of_nonneg_right hr2 (show 0 ≤ (m : ℝ) + 1 by positivity)
  have hyxscaled : r ^ 3 * vecEuclideanNorm Y.position ≤ stackPathBound m + 1 := by
    have he := mul_le_mul hr3 hyx.le (vecEuclideanNorm_nonneg _) (by norm_num)
    simpa only [one_mul] using he
  have hyvscaled : r * vecEuclideanNorm Y.velocity ≤ stackPathBound m + 1 := by
    have he := mul_le_mul hr1 hyv.le (vecEuclideanNorm_nonneg _) (by norm_num)
    simpa only [one_mul] using he
  have htimescaled : r ^ 2 * |Y.time| ≤ (m : ℝ) + 3 := by
    have he := mul_le_mul hr2 hytime (abs_nonneg _) (by norm_num)
    simpa only [one_mul] using he
  have htransport : vecEuclideanNorm ((r ^ 2 * Y.time) • P.velocity) ≤ (m : ℝ) + 3 := by
    rw [vecEuclideanNorm_smul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have he := mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg r) (abs_nonneg Y.time))
    simpa only [mul_one] using he.trans (by simpa only [mul_one] using htimescaled)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -((m : ℝ) + 5) < P.time + r ^ 2 * Y.time
    linarith only [htxlo, hr2, htlo]
  · change P.time + r ^ 2 * Y.time < 0
    linarith only [htup, htxup, htm]
  · change vecEuclideanNorm
        (P.position + r ^ 3 • Y.position + (r ^ 2 * Y.time) • P.velocity) < referenceBound m
    have he := vecEuclideanNorm_add_le
      (P.position + r ^ 3 • Y.position) ((r ^ 2 * Y.time) • P.velocity)
    have he' := vecEuclideanNorm_add_le P.position (r ^ 3 • Y.position)
    rw [vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3)] at he'
    dsimp only [referenceBound]
    linarith only [he, he', hx, hyxscaled, htransport, hB]
  · change vecEuclideanNorm (P.velocity + r • Y.velocity) < referenceBound m
    have he := vecEuclideanNorm_add_le P.velocity (r • Y.velocity)
    rw [vecEuclideanNorm_smul, abs_of_pos hr] at he
    dsimp only [referenceBound]
    linarith only [he, hv, hyvscaled, hB, hm]

/-- Every reference endpoint has an actual source Hermite/tangent path in the buffered box. -/
theorem exists_reference_corridor (S P : KineticPoint d)
    (hS : S ∈ closure (samplingCylinder d m))
    (hP : P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) :
    ∃ x v : ℝ → Vec d,
      IsSkeleton x v (6 * ((m : ℝ) + 5) + 8) (-1) (P.time - S.time) ∧
      x 0 = S.position ∧ v 0 = S.velocity ∧
      x (P.time - S.time) = P.position ∧ v (P.time - S.time) = P.velocity ∧
      (∀ s ≤ 0, x s = S.position + s • S.velocity ∧ v s = S.velocity) ∧
      Continuous v ∧ (∀ s, HasDerivAt x (v s) s) ∧
      (∀ s t, vecEuclideanNorm (v s - v t) ≤
        (6 * ((m : ℝ) + 5) + 8) * |s - t|) ∧
      corridor S.time (-1) (P.time - S.time) 1 1 x v ⊆
        referenceRegion d m (referenceBound m) := by
  obtain ⟨hTlo, hThi, hx, hv⟩ := reference_endpoint_bounds m S P hS hP
  obtain ⟨hstlo, _, hsx, hsv⟩ := sampling_closure_bounds d m S hS
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let T := P.time - S.time
  have hT : 0 < T := by dsimp only [T]; linarith only [hTlo, hm]
  let xh := hermitePosition T S.position S.velocity P.position P.velocity
  let vh := hermiteVelocity T S.position S.velocity P.position P.velocity
  let H := 6 * vecEuclideanNorm (P.position - S.position - T • S.velocity) / T ^ 2 +
    4 * vecEuclideanNorm (P.velocity - S.velocity) / T
  have hH : 0 ≤ H := by
    have hx0 := vecEuclideanNorm_nonneg (P.position - S.position - T • S.velocity)
    have hv0 := vecEuclideanNorm_nonneg (P.velocity - S.velocity)
    dsimp only [H]
    positivity
  have hsk : IsSkeleton xh vh H 0 T := hermite_isSkeleton hT _ _ _ _
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft (s : ℝ) (hs : s ≤ 0) : x s = S.position + s • S.velocity ∧
      v s = S.velocity := by
    constructor
    · dsimp only [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp only [xh, vh, hermitePosition_zero, hermiteVelocity_zero, sub_zero]
    · dsimp only [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  have hbounds : ∀ s ∈ Icc (-1) T,
      vecEuclideanNorm (x s) ≤ (m : ℝ) + 4 + 8 * stackPathBound m ∧
        vecEuclideanNorm (v s) ≤ 1 + 2 * stackPathBound m := by
    intro s hs
    by_cases h : s ≤ 0
    · rw [(hleft s h).1, (hleft s h).2]
      have habs : |s| ≤ 1 := by rw [abs_of_nonpos h]; linarith only [hs.1]
      have hvbound := mul_le_mul habs hsv (vecEuclideanNorm_nonneg _) (by norm_num)
      have hb := vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [vecEuclideanNorm_smul] at hb
      constructor <;> linarith only [hb, hvbound, hsx, hsv, hm, hB]
    · have hs' : s ∈ Icc 0 T := ⟨(lt_of_not_ge h).le, hs.2⟩
      have hb := stack_hermite_bounds (by norm_num : (0 : ℝ) < 2) m
        (by norm_num; linarith only [hTlo, hm] : (2 : ℝ) ^ 2 / 8 ≤ T)
        (by norm_num; linarith only [hThi, hm] : T ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ 2)
        S.position S.velocity P.position P.velocity
        (by norm_num; linarith only [hx, hm]) (by exact hv) hs'
      norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num] at hb
      have hxs : x s = xh s := extendPosition_eq hT.le hsk hs'
      have hvs : v s = vh s := extendVelocity_eq vh hT.le hs'
      rw [hxs, hvs]
      have heq : xh s = S.position + s • S.velocity +
          (xh s - S.position - s • S.velocity) := by abel
      have hvq : vh s = S.velocity + (vh s - S.velocity) := by abel
      have hsbound := hs.2.trans hThi
      have hvnorm := mul_le_mul_of_nonneg_left hsv hs'.1
      have hxp := vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [vecEuclideanNorm_smul, abs_of_nonneg hs'.1] at hxp
      constructor
      · rw [heq]
        have he := vecEuclideanNorm_add_le (S.position + s • S.velocity)
          (xh s - S.position - s • S.velocity)
        linarith only [he, hxp, hvnorm, hsx, hsbound, hb.1]
      · rw [hvq]
        have he := vecEuclideanNorm_add_le S.velocity (vh s - S.velocity)
        linarith only [he, hsv, hb.2]
  refine ⟨x, v, skeleton_mono_bound
    (extendPosition_isSkeleton hT.le hH hsk _ _)
    (reference_hermite_acceleration m hTlo _ _ _ _ hx hv),
    (by simpa only [zero_smul, add_zero] using (hleft 0 le_rfl).1),
    (hleft 0 le_rfl).2, ?_, ?_, hleft,
    continuous_extendVelocity hT.le hsk.1,
    hasDerivAt_extendPosition hT.le hsk, ?_, ?_⟩
  · dsimp only [x]
    rw [extendPosition_eq hT.le hsk (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  · dsimp only [v]
    rw [extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  · intro s t
    exact (extendVelocity_lipschitz hT.le hH hsk s t).trans
      (mul_le_mul_of_nonneg_right
        (reference_hermite_acceleration m hTlo _ _ _ _ hx hv) (abs_nonneg _))
  · intro Q hQ
    have hb := hbounds (Q.time - S.time) hQ.1
    have hpt := hP.2.1
    have hxq : Q.position = (Q.position - x (Q.time - S.time)) +
        x (Q.time - S.time) := by abel
    have hvq : Q.velocity = (Q.velocity - v (Q.time - S.time)) +
        v (Q.time - S.time) := by abel
    refine ⟨by linarith only [hQ.1.1, hstlo],
      by linarith only [hQ.1.2, hpt], ?_, ?_⟩
    · rw [hxq]
      apply (vecEuclideanNorm_add_le _ _).trans_lt
      dsimp only [referenceBound]
      linarith only [hQ.2.1, hb.1, hB]
    · rw [hvq]
      apply (vecEuclideanNorm_add_le _ _).trans_lt
      dsimp only [referenceBound]
      linarith only [hQ.2.2, hb.2, hB, hm]

end

/-- The reference bound strictly exceeds one. -/
theorem referenceBound_large (m : ℕ) : 1 < referenceBound m := by
  have hb : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  unfold referenceBound
  linarith only [hb, hm]

/-- The target unit cylinder lies in the same reference region as the sampling closure. -/
theorem unitCylinder_subset_reference (d m : ℕ) :
    backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ⊆
      referenceRegion d m (referenceBound m) := by
  intro P hP
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL := referenceBound_large m
  have hpv := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1)).mp hP.2.2.1
  have hpx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1 ^ 3)).mp hP.2.2.2
  simp only [relativePosition, sub_zero, smul_zero, one_pow] at hpx hpv
  have htlo : -1 < P.time := by simpa only [one_pow, zero_sub] using hP.1
  exact ⟨by linarith only [htlo, hm], hP.2.1, hpx.trans hL, hpv.trans hL⟩

/-- One smaller reference scale preserves all positivity and admissibility data. -/
theorem exists_reference_geometry (d m : ℕ) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      IsOpen (referenceRegion d m (referenceBound m)) ∧
      Bornology.IsBounded (referenceRegion d m (referenceBound m)) ∧
      closure (samplingCylinder d m) ⊆ referenceRegion d m (referenceBound m) ∧
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ⊆
        referenceRegion d m (referenceBound m) ∧
      kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps ''
        referenceRegion d m (referenceBound m) ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      closure (kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' samplingCylinder d m) ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  have hL := referenceBound_large m
  obtain ⟨eps, heps, heps1, himage⟩ := exists_buffered_reference_scale d m
    (lt_trans (by norm_num) hL)
  have hsigma := sampling_closure_subset_reference d m hL
  refine ⟨eps, heps, heps1, isOpen_referenceRegion d m _,
    isBounded_referenceRegion d m (le_of_lt (lt_trans (by norm_num) hL)), hsigma,
    unitCylinder_subset_reference d m, himage, ?_⟩
  let e := kineticAffineHomeomorph (⟨0, 0, 0⟩ : KineticPoint d) eps heps.ne'
  change closure (e '' samplingCylinder d m) ⊆ _
  rw [← e.image_closure]
  exact (image_mono hsigma).trans himage
end

section
open Set MeasureTheory
section
variable {d : ℕ}

/-- Relative superlevels are measurable without assuming global measurability of u. -/
theorem measurableSet_superlevel_inter {O E : Set (KineticPoint d)}
    (hO : IsOpen O) (hE : MeasurableSet E) (hEO : E ⊆ O)
    {u : KineticPoint d → ℝ} (hu : ContinuousOn u O) (ell : ℝ) :
    MeasurableSet ({P | ell ≤ u P} ∩ E) := by
  classical
  let f := O.piecewise u (fun _ => 0)
  have hf : Measurable f := hu.measurable_piecewise continuous_const.continuousOn
    hO.measurableSet
  have heq : {P | ell ≤ u P} ∩ E = {P | ell ≤ f P} ∩ E := by
    ext P
    by_cases hp : P ∈ E
    · have hpo := hEO hp
      simp only [mem_inter_iff, mem_ofPred_eq, hp, and_true, f,
        piecewise_eq_of_mem O u (fun _ => 0) hpo]
    · simp only [mem_inter_iff, hp, and_false]
  rw [heq]
  exact (measurableSet_le measurable_const hf).inter hE

/-- All source level intersections are bounded by their comparison region. -/
theorem superlevel_inter_isBounded {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) (u : KineticPoint d → ℝ) (ell : ℝ) :
    Bornology.IsBounded ({P | ell ≤ u P} ∩ E) :=
  hE.subset inter_subset_right

/-- Exact source volume scaling also holds after conversion to real volume. -/
theorem volume_affine_image_toReal (P0 : KineticPoint d) {R : ℝ}
    (hR : 0 < R) (E : Set (KineticPoint d)) :
    (volume (kineticAffine P0 R '' E)).toReal = R ^ (4 * d + 2) * (volume E).toReal := by
  rw [volume_kineticAffine_image P0 hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hR _).le]

/-- Every bounded kinetic set has a compact coordinate envelope. -/
theorem bounded_kinetic_compact_envelope {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) : ∃ K : Set (KineticPoint d), IsCompact K ∧ E ⊆ K := by
  let e := KineticPoint.isometryEquivProd d
  have hb := e.isometry.lipschitzWith.isBounded_image hE
  refine ⟨(KineticPoint.homeomorphProd d).symm '' closure (e '' E),
    hb.isCompact_closure.image (KineticPoint.homeomorphProd d).symm.continuous, ?_⟩
  intro P hP
  exact ⟨e P, subset_closure ⟨P, hP, rfl⟩, e.symm_apply_apply P⟩

/-- A nonzero affine preimage of a bounded kinetic set remains bounded. -/
theorem isBounded_kineticAffine_preimage (P0 : KineticPoint d) {R : ℝ}
    (hR : R ≠ 0) {E : Set (KineticPoint d)} (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (kineticAffine P0 R ⁻¹' E) := by
  obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
  exact ((kineticAffineHomeomorph P0 R hR).isCompact_preimage.mpr hK).isBounded.subset
    (preimage_mono hEK)

/-- Affine images of bounded kinetic sets have compact coordinate envelopes. -/
theorem isBounded_kineticAffine_image (P0 : KineticPoint d) (R : ℝ)
    {E : Set (KineticPoint d)} (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (kineticAffine P0 R '' E) := by
  obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
  exact (hK.image (continuous_kineticAffine P0 R)).isBounded.subset (image_mono hEK)

/-- Affine pullbacks of measurable levels are measurable in the same Lebesgue space. -/
theorem measurableSet_kineticAffine_preimage (P0 : KineticPoint d) (R : ℝ)
    {E : Set (KineticPoint d)} (hE : MeasurableSet E) :
    MeasurableSet (kineticAffine P0 R ⁻¹' E) :=
  hE.preimage (continuous_kineticAffine P0 R).measurable

end

/-- The proved ink-spots constants work uniformly after any kinetic affine change of scale. -/
theorem exists_affine_ink_spots_constants (d : ℕ) (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ m : ℕ, 0 < m →
      ∀ eta r0 : ℝ, 0 < eta → eta < 1 → 0 < r0 → r0 < 1 →
      ∀ (P0 : KineticPoint d) (R : ℝ), 0 < R →
      ∀ E F : Set (KineticPoint d),
        Bornology.IsBounded E → Bornology.IsBounded F →
        MeasurableSet E → MeasurableSet F → E ⊆ F ∩ backwardCylinder P0 R →
        (∀ (P : KineticPoint d) (r : ℝ), 0 < r →
          backwardCylinder P r ⊆ backwardCylinder P0 R →
          (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
            (volume (E ∩ backwardCylinder P r)).toReal →
          r < r0 * R ∧ forwardStack P r m ⊆ F) →
        (volume E).toReal ≤ (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta) *
          ((volume (F ∩ backwardCylinder P0 R)).toReal +
            R ^ (4 * d + 2) * C * (m : ℝ) * r0 ^ 2) := by
  obtain ⟨c, C, hc, hc1, hC, hink⟩ := kinetic_crawling_ink_spots_aux d hd
  refine ⟨c, C, hc, hc1, hC, ?_⟩
  intro m hm eta r0 heta heta1 hr0 hr01 P0 R hR E F hEb hFb hE hF hEF hstack
  let phi := kineticAffine P0 R
  let Ep := phi ⁻¹' E
  let Fp := phi ⁻¹' F
  let Q := backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1
  have hEp := measurableSet_kineticAffine_preimage P0 R hE
  have hFp := measurableSet_kineticAffine_preimage P0 R hF
  have hEpF : Ep ⊆ Fp ∩ Q := by
    intro P hP
    have hh := hEF hP
    exact ⟨hh.1, (kineticAffine_mem_cylinder P0 P hR).mp hh.2⟩
  have hfactor : 0 < R ^ (4 * d + 2) := pow_pos hR _
  have hphiInj : Function.Injective phi :=
    (kineticAffineHomeomorph P0 R hR.ne').injective
  have hphiF : phi '' Fp = F :=
    (kineticAffineHomeomorph P0 R hR.ne').toEquiv.image_preimage F
  have hphiQ : phi '' Q = backwardCylinder P0 R :=
    kineticAffine_image_unitCylinder P0 hR
  have hphiE : phi '' Ep = E := (kineticAffineHomeomorph P0 R hR.ne').toEquiv.image_preimage E
  have hphiFQ : phi '' (Fp ∩ Q) = F ∩ backwardCylinder P0 R := by
    rw [image_inter hphiInj, hphiF, hphiQ]
  have hlocal (P : KineticPoint d) (r : ℝ) (hr : 0 < r)
      (hsub : backwardCylinder P r ⊆ Q)
      (hdense : (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
        (volume (Ep ∩ backwardCylinder P r)).toReal) :
      r < r0 ∧ forwardStack P r m ⊆ Fp := by
    have himage := kineticAffine_image_cylinder P0 P R r hR hr
    have hsubp : backwardCylinder (phi P) (R * r) ⊆ backwardCylinder P0 R := by
      rw [← himage, ← kineticAffine_image_unitCylinder P0 hR]
      exact image_mono hsub
    have hinter : phi '' (Ep ∩ backwardCylinder P r) =
        E ∩ backwardCylinder (phi P) (R * r) := by
      rw [image_inter hphiInj, hphiE, himage]
    have hdensep : (1 - eta) *
        (volume (backwardCylinder (phi P) (R * r))).toReal ≤
          (volume (E ∩ backwardCylinder (phi P) (R * r))).toReal := by
      rw [← hinter, ← himage, volume_affine_image_toReal P0 hR,
        volume_affine_image_toReal P0 hR]
      nlinarith
    obtain ⟨hsmall, hforward⟩ := hstack (phi P) (R * r) (mul_pos hR hr) hsubp hdensep
    refine ⟨?_, ?_⟩
    · nlinarith only [hsmall, hR]
    · intro Z hZ
      apply hforward
      rw [← kineticAffine_image_stack P0 P R r hR hr m]
      exact ⟨Z, hZ, rfl⟩
  have hbound := hink m hm eta r0 heta heta1 hr0 hr01 Ep Fp
    (isBounded_kineticAffine_preimage P0 hR.ne' hEb)
    (isBounded_kineticAffine_preimage P0 hR.ne' hFb)
    hEp.nullMeasurableSet hFp.nullMeasurableSet hEpF hlocal
  have hvolE := volume_affine_image_toReal P0 hR Ep
  have hvolF := volume_affine_image_toReal P0 hR (Fp ∩ Q)
  rw [hphiE] at hvolE
  rw [hphiFQ] at hvolF
  rw [hvolE, hvolF]
  nlinarith
end

section
variable {d : ℕ} (P0 : KineticPoint d)

/-- Position path in physical affine coordinates, parameterized from its own start time. -/
def physicalPathPosition (scale start : ℝ)
    (x : ℝ → Vec d) (s : ℝ) : Vec d :=
  P0.position + scale ^ 3 • x (s / scale ^ 2) +
    (scale ^ 2 * start + s) • P0.velocity

/-- Velocity of the physically transported position path. -/
def physicalPathVelocity (scale : ℝ)
    (v : ℝ → Vec d) (s : ℝ) : Vec d :=
  P0.velocity + scale • v (s / scale ^ 2)

/-- Physical transport preserves position-velocity derivative compatibility. -/
theorem physicalPath_derivative {scale : ℝ}
    (_hscale : scale ≠ 0) (start : ℝ) {x v : ℝ → Vec d}
    (hkin : ∀ s, HasDerivAt x (v s) s) (s : ℝ) :
    HasDerivAt (physicalPathPosition P0 scale start x)
      (physicalPathVelocity P0 scale v s) s := by
  apply hasDerivAt_pi.mpr
  intro i
  have hin := (hasDerivAt_id s).div_const (scale ^ 2)
  have hx := ((hasDerivAt_pi.mp (hkin (s / scale ^ 2))) i).comp s hin
  have hfirst := (hx.const_mul (scale ^ 3)).const_add (P0.position i)
  have hlast := ((hasDerivAt_const s (scale ^ 2 * start)).add
    (hasDerivAt_id s)).mul_const (P0.velocity i)
  have h := hfirst.add hlast
  have hd : scale ^ 3 * (v (s / scale ^ 2) i * (1 / scale ^ 2)) +
      (0 + 1 : ℝ) * P0.velocity i = physicalPathVelocity P0 scale v s i := by
    simp only [physicalPathVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    field_simp
    ring
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t => by
    simp only [physicalPathPosition, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_def, id_eq])

/-- Physical transport divides the Euclidean acceleration bound by the length scale. -/
theorem physicalPath_velocity_lipschitz {scale H : ℝ}
    (hscale : 0 < scale) {v : ℝ → Vec d}
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (s t : ℝ) :
    vecEuclideanNorm (physicalPathVelocity P0 scale v s -
      physicalPathVelocity P0 scale v t) ≤ (H / scale) * |s - t| := by
  have heq : physicalPathVelocity P0 scale v s - physicalPathVelocity P0 scale v t =
      scale • (v (s / scale ^ 2) - v (t / scale ^ 2)) := by
    simp only [physicalPathVelocity, smul_sub]
    abel
  rw [heq, vecEuclideanNorm_smul, abs_of_pos hscale]
  have he := mul_le_mul_of_nonneg_left (hLip (s / scale ^ 2) (t / scale ^ 2)) hscale.le
  apply he.trans_eq
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hscale 2)]
  field_simp

/-- The physically transported velocity is continuous. -/
theorem physicalPath_velocity_continuous (scale : ℝ)
    {v : ℝ → Vec d} (hv : Continuous v) :
    Continuous (physicalPathVelocity P0 scale v) := by
  have ht : Continuous (fun s : ℝ => s / scale ^ 2) := continuous_id.div_const _
  have hc :=
    (continuous_const (y := P0.velocity)).add ((hv.comp ht).const_smul scale)
  exact hc

/-- The transported path is a source skeleton on any required closed interval. -/
theorem physicalPath_isSkeleton {scale H : ℝ}
    (hscale : 0 < scale) (start a b : ℝ) {x v : ℝ → Vec d} (hv : Continuous v)
    (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    IsSkeleton (physicalPathPosition P0 scale start x) (physicalPathVelocity P0 scale v)
      (H / scale) a b :=
  ⟨(physicalPath_velocity_continuous P0 scale hv).continuousOn,
    fun s _ => (physicalPath_derivative P0 hscale.ne' start hkin s).hasDerivWithinAt,
    fun s _ t _ => physicalPath_velocity_lipschitz P0 hscale hLip s t⟩

end

section
open Set
/-- A transported unit-width corridor lies in the transported reference region. -/
theorem physical_corridor_subset_image {d : ℕ} (P0 : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (start T : ℝ) (x v : ℝ → Vec d)
    (G : Set (KineticPoint d)) (hcorr : corridor start (-1) T 1 1 x v ⊆ G) :
    corridor (P0.time + scale ^ 2 * start) (-(scale ^ 2)) (scale ^ 2 * T)
      (scale ^ 3) scale (physicalPathPosition P0 scale start x)
      (physicalPathVelocity P0 scale v) ⊆ kineticAffine P0 scale '' G := by
  intro Q hQ
  let s := Q.time - (P0.time + scale ^ 2 * start)
  let Z := kineticAffineInverse P0 scale Q
  have hs : Z.time - start = s / scale ^ 2 := by
    dsimp only [Z, s, kineticAffineInverse]
    field_simp
    ring
  have hx : Z.position - x (Z.time - start) =
      (scale ^ 3)⁻¹ • (Q.position - physicalPathPosition P0 scale start x s) := by
    rw [hs]
    ext i
    simp only [Z, kineticAffineInverse, physicalPathPosition, relativePosition,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [s]
    field_simp
    ring
  have hv : Z.velocity - v (Z.time - start) =
      scale⁻¹ • (Q.velocity - physicalPathVelocity P0 scale v s) := by
    rw [hs]
    ext i
    simp only [Z, kineticAffineInverse, physicalPathVelocity, relativeVelocity,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  apply (mem_kineticAffine_image_iff P0 Q hscale.ne' G).mpr
  apply hcorr
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    constructor
    · apply (le_div_iff₀ (pow_pos hscale 2)).mpr
      simpa only [neg_one_mul] using hQ.1.1
    · exact (div_le_iff₀ (pow_pos hscale 2)).mpr
        (hQ.1.2.trans_eq (mul_comm (scale ^ 2) T))
  · rw [hx, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hscale 3))]
    have he := mul_le_mul_of_nonneg_left hQ.2.1
      (inv_nonneg.mpr (pow_nonneg hscale.le 3))
    exact he.trans_eq (inv_mul_cancel₀ (pow_ne_zero 3 hscale.ne'))
  · rw [hv, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hscale)]
    have he := mul_le_mul_of_nonneg_left hQ.2.2 (inv_nonneg.mpr hscale.le)
    exact he.trans_eq (inv_mul_cancel₀ hscale.ne')

/-- Smaller closed intervals and Euclidean widths preserve corridor inclusion. -/
theorem corridor_mono {d : ℕ} (tminus : ℝ) {a a' b b' kx kx' kv kv' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hx : kx' ≤ kx) (hv : kv' ≤ kv)
    (x v : ℝ → Vec d) :
    corridor tminus a' b' kx' kv' x v ⊆ corridor tminus a b kx kv x v := by
  intro P hP
  exact ⟨⟨ha.trans hP.1.1, hP.1.2.trans hb⟩, hP.2.1.trans hx, hP.2.2.trans hv⟩
end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
