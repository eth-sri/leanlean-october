module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Cap
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.LeakageVolume
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real
open LocalA
open Set

/-- A positive affine map takes the closed unit cylinder onto the physical cylinder closure. -/
theorem kineticAffine_image_closedUnitCylinder {d : ℕ} (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) :
    kineticAffine P r '' closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) =
      closure (backwardCylinder P r) := by
  have hc := (kineticAffineHomeomorph P r hr.ne').image_closure
    (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
  change kineticAffine P r '' closure _ = closure (kineticAffine P r '' _) at hc
  rw [kineticAffine_image_unitCylinder P hr] at hc
  exact hc

/-- The affine cylinder map is jointly continuous in its center and reference point. -/
theorem continuous_kineticAffine_pair (d : ℕ) (r : ℝ) :
    Continuous (fun z : KineticPoint d × KineticPoint d => kineticAffine z.1 r z.2) := by
  have ht1 := (continuous_time (d := d)).comp
    (continuous_fst (X := KineticPoint d) (Y := KineticPoint d))
  have ht2 := (continuous_time (d := d)).comp
    (continuous_snd (X := KineticPoint d) (Y := KineticPoint d))
  have hx1 := (continuous_position (d := d)).comp
    (continuous_fst (X := KineticPoint d) (Y := KineticPoint d))
  have hx2 := (continuous_position (d := d)).comp
    (continuous_snd (X := KineticPoint d) (Y := KineticPoint d))
  have hv1 := (continuous_velocity (d := d)).comp
    (continuous_fst (X := KineticPoint d) (Y := KineticPoint d))
  have hv2 := (continuous_velocity (d := d)).comp
    (continuous_snd (X := KineticPoint d) (Y := KineticPoint d))
  exact KineticPoint.continuous_mk
    (ht1.add (ht2.const_mul (r ^ 2)))
    ((hx1.add (hx2.const_smul (r ^ 3))).add ((ht2.const_mul (r ^ 2)).smul hv1))
    (hv1.add (hv2.const_smul r))

section
variable {d : ℕ}

/-- Compact centers and one compact model cylinder give the exact compact neighbourhood closure. -/
theorem holder_neighbourhood_compact
    (K : Set (KineticPoint d)) (hK : IsCompact K) (R0 : ℝ) (hR0 : 0 < R0) :
    closure (holderNeighbourhood R0 K) =
        ⋃ P ∈ K, closure (backwardCylinder P (2 * R0)) ∧
      IsCompact (closure (holderNeighbourhood R0 K)) := by
  let r := 2 * R0
  have hr : 0 < r := by dsimp only [r]; positivity
  let B := closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
  let U := ⋃ P ∈ K, closure (backwardCylinder P r)
  have himage : (fun z : KineticPoint d × KineticPoint d => kineticAffine z.1 r z.2) ''
      (K ×ˢ B) = U := by
    ext Z
    simp only [mem_image, mem_prod, mem_iUnion, U]
    constructor
    · rintro ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
      exact ⟨P, hP, kineticAffine_image_closedUnitCylinder P hr ▸ ⟨Q, hQ, rfl⟩⟩
    · rintro ⟨P, hP, hZ⟩
      rw [← kineticAffine_image_closedUnitCylinder P hr] at hZ
      obtain ⟨Q, hQ, heq⟩ := hZ
      exact ⟨(P, Q), ⟨hP, hQ⟩, heq⟩
  have hUc : IsCompact U := by
    rw [← himage]
    exact (hK.prod (isCompact_closure_backwardCylinder _ 1 zero_lt_one)).image
      (continuous_kineticAffine_pair d r)
  have hNsub : holderNeighbourhood R0 K ⊆ U := by
    intro Z hZ
    simp only [holderNeighbourhood, mem_iUnion] at hZ
    obtain ⟨P, hP, hZ⟩ := hZ
    exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, subset_closure hZ⟩⟩
  have hclosed : closure (holderNeighbourhood R0 K) = U := by
    apply Subset.antisymm (closure_minimal hNsub hUc.isClosed)
    intro Z hZ
    simp only [U, mem_iUnion] at hZ
    obtain ⟨P, hP, hZ⟩ := hZ
    have hs : backwardCylinder P r ⊆ holderNeighbourhood R0 K := by
      intro Y hY
      exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hY⟩⟩
    exact closure_mono hs hZ
  exact ⟨hclosed, hclosed ▸ hUc⟩

/-- Every point satisfying the weak unit bounds is an explicit limit of interior points. -/
theorem mem_closure_unitCylinder_of_bounds (P : KineticPoint d)
    (htlo : -1 ≤ P.time) (hthi : P.time ≤ 0)
    (hx : vecEuclideanNorm P.position ≤ 1)
    (hv : vecEuclideanNorm P.velocity ≤ 1) :
    P ∈ closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) := by
  let f : ℝ → KineticPoint d := fun e =>
    ⟨(1 - e) * P.time - e / 2, (1 - e) • P.position, (1 - e) • P.velocity⟩
  have hf : Continuous f := KineticPoint.continuous_mk
    ((continuous_const.sub continuous_id).mul continuous_const |>.sub
      (continuous_id.div_const 2))
    ((continuous_const.sub continuous_id).smul continuous_const)
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hsub : f '' Ioo 0 1 ⊆ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
    rintro Z ⟨e, he, rfl⟩
    have he1 := sub_pos.mpr he.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 - (1 : ℝ) ^ 2 < (1 - e) * P.time - e / 2
      norm_num only [one_pow, zero_sub]
      nlinarith only [mul_le_mul_of_nonneg_left htlo he1.le, he.1]
    · change (1 - e) * P.time - e / 2 < 0
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos he1.le hthi, he.1]
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mpr
      change vecEuclideanNorm ((1 - e) • P.velocity - 0) < 1
      rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos he1]
      nlinarith only [mul_le_mul_of_nonneg_left hv he1.le, he.1]
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt
        (by norm_num : (0 : ℝ) < (1 : ℝ) ^ 3)).mpr
      change vecEuclideanNorm ((1 - e) • P.position - 0 -
        ((1 - e) * P.time - e / 2 - 0) • 0 - 0) < 1 ^ 3
      rw [smul_zero, sub_zero, sub_zero, sub_zero, vecEuclideanNorm_smul,
        abs_of_pos he1]
      norm_num only [one_pow]
      nlinarith only [mul_le_mul_of_nonneg_left hx he1.le, he.1]
  have hz : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hp := closure_mono hsub
    (hf.continuousOn.image_closure (mem_image_of_mem f hz))
  simpa only [f, sub_zero, mul_one, one_mul, zero_div, one_smul] using hp

/-- Weak physical time, position and velocity bounds imply cylinder-closure membership. -/
theorem mem_closure_backwardCylinder_of_bounds (P0 P : KineticPoint d)
    {r : ℝ} (hr : 0 < r) (htlo : -(r ^ 2) ≤ P.time - P0.time)
    (hthi : P.time - P0.time ≤ 0)
    (hx : vecEuclideanNorm (relativePosition P0 P) ≤ r ^ 3)
    (hv : vecEuclideanNorm (relativeVelocity P0 P) ≤ r) :
    P ∈ closure (backwardCylinder P0 r) := by
  have hi : kineticAffineInverse P0 r P ∈
      closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) := by
    apply mem_closure_unitCylinder_of_bounds
    · change -1 ≤ (P.time - P0.time) / r ^ 2
      exact (le_div_iff₀ (pow_pos hr 2)).mpr (by simpa only [neg_one_mul] using htlo)
    · change (P.time - P0.time) / r ^ 2 ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg hthi (sq_nonneg r)
    · change vecEuclideanNorm ((r ^ 3)⁻¹ • relativePosition P0 P) ≤ 1
      rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (pow_nonneg hr.le 3))).trans_eq
        (inv_mul_cancel₀ (pow_ne_zero 3 hr.ne'))
    · change vecEuclideanNorm (r⁻¹ • relativeVelocity P0 P) ≤ 1
      rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
  have hc := (kineticAffineHomeomorph P0 r hr.ne').image_closure
    (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
  change kineticAffine P0 r '' closure _ = closure (kineticAffine P0 r '' _) at hc
  rw [kineticAffine_image_unitCylinder P0 hr] at hc
  rw [← hc]
  exact ⟨kineticAffineInverse P0 r P, hi, kineticAffine_apply_inverse P0 hr.ne' P⟩

/-- The source quasi-distance controls each literal time, velocity and transport component. -/
theorem quasiDistance_component_bounds (P Q : KineticPoint d) :
    |P.time - Q.time| ≤ quasiDistance P Q ^ 2 ∧
      vecEuclideanNorm (relativeVelocity Q P) ≤ quasiDistance P Q ∧
      vecEuclideanNorm (relativePosition Q P) ≤ quasiDistance P Q ^ 3 := by
  let A := max (vecEuclideanNorm (relativePosition P Q))
    (vecEuclideanNorm (relativePosition Q P))
  have hA : 0 ≤ A := (vecEuclideanNorm_nonneg _).trans (le_max_left _ _)
  have hs := sqrt_nonneg |P.time - Q.time|
  have hv := vecEuclideanNorm_nonneg (relativeVelocity Q P)
  have hk := rpow_nonneg hA (1 / 3 : ℝ)
  have hdef : quasiDistance P Q = sqrt |P.time - Q.time| +
      vecEuclideanNorm (relativeVelocity Q P) + A ^ (1 / 3 : ℝ) := rfl
  have hsD : sqrt |P.time - Q.time| ≤ quasiDistance P Q := by
    rw [hdef]; linarith only [hv, hk]
  have hvD : vecEuclideanNorm (relativeVelocity Q P) ≤ quasiDistance P Q := by
    rw [hdef]; linarith only [hs, hk]
  have hkD : A ^ (1 / 3 : ℝ) ≤ quasiDistance P Q := by
    rw [hdef]; linarith only [hs, hv]
  have hAeq : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    rw [← rpow_natCast, ← rpow_mul hA]
    norm_num
  refine ⟨?_, hvD, ?_⟩
  · have he := pow_le_pow_left₀ hs hsD 2
    rw [sq_sqrt (abs_nonneg _)] at he
    exact he
  · have he := pow_le_pow_left₀ hk hkD 3
    rw [hAeq] at he
    exact (le_max_right _ _).trans he

/-- Time-ordered distinct points belong to the closed cylinder at their later endpoint. -/
theorem pair_mem_closed_later_cylinder
    (P P' : KineticPoint d) (ht : P.time ≤ P'.time)
    (hpos : 0 < quasiDistance P P') :
    P ∈ closure (backwardCylinder P' (quasiDistance P P')) ∧
      P' ∈ closure (backwardCylinder P' (quasiDistance P P')) := by
  obtain ⟨htime, hv, hx⟩ := quasiDistance_component_bounds P P'
  refine ⟨mem_closure_backwardCylinder_of_bounds P' P hpos ?_
    (sub_nonpos.mpr ht) hx hv, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at htime
    linarith only [htime]
  · exact Covering.top_mem_closure_cylinder P' hpos
      (center_mem_euclideanBall _ hpos)

/-- The centered local increment is continuous in both endpoints. -/
theorem continuous_kineticIncrement_pair (P0 : KineticPoint d) :
    Continuous (fun z : KineticPoint d × KineticPoint d => kineticIncrement P0 z.1 z.2) := by
  have hf : Continuous (Prod.fst : KineticPoint d × KineticPoint d → KineticPoint d) :=
    continuous_fst
  have hs : Continuous (Prod.snd : KineticPoint d × KineticPoint d → KineticPoint d) :=
    continuous_snd
  have ht := (continuous_time.comp hf).sub
    (continuous_time.comp hs)
  have hv := (continuous_velocity.comp hf).sub
    (continuous_velocity.comp hs)
  have hx := ((continuous_position.comp hf).sub
    (continuous_position.comp hs)).sub (ht.smul (continuous_const (y := P0.velocity)))
  exact ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp ht.abs).add
    (continuous_vecEuclideanNorm.comp hv) |>.add
    ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
      (continuous_vecEuclideanNorm.comp hx))

/-- At the later endpoint, the local increment is bounded by the symmetric distance. -/
theorem kineticIncrement_later_le_distance (P Q : KineticPoint d) :
    kineticIncrement Q P Q ≤ quasiDistance P Q := by
  unfold kineticIncrement quasiDistance
  rw [← sqrt_eq_rpow]
  have hr := rpow_le_rpow
    (vecEuclideanNorm_nonneg
      (P.position - Q.position - (P.time - Q.time) • Q.velocity))
    (le_max_right
      (vecEuclideanNorm (Q.position - P.position - (Q.time - P.time) • P.velocity))
      (vecEuclideanNorm (P.position - Q.position - (P.time - Q.time) • Q.velocity)))
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact add_le_add_right hr _

/-- A continuous local estimate extends to both closed inner-cylinder endpoints. -/
theorem local_estimate_on_closure (P0 : KineticPoint d) {R C a : ℝ}
    (ha : 0 ≤ a) (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (backwardCylinder P0 (R / 2))))
    (hlocal : ∀ P ∈ backwardCylinder P0 (R / 2),
      ∀ Q ∈ backwardCylinder P0 (R / 2),
        |u P - u Q| ≤ C * (kineticIncrement P0 P Q / R) ^ a)
    {P Q : KineticPoint d}
    (hP : P ∈ closure (backwardCylinder P0 (R / 2)))
    (hQ : Q ∈ closure (backwardCylinder P0 (R / 2))) :
    |u P - u Q| ≤ C * (kineticIncrement P0 P Q / R) ^ a := by
  let B := backwardCylinder P0 (R / 2)
  have huc : ContinuousOn (fun z : KineticPoint d × KineticPoint d => |u z.1 - u z.2|)
      (closure (B ×ˢ B)) := by
    rw [closure_prod_eq]
    exact ((hu.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
      (hu.comp continuous_snd.continuousOn (fun _ h => h.2))).abs
  have hrc : Continuous
      (fun z : KineticPoint d × KineticPoint d => C * (kineticIncrement P0 z.1 z.2 / R) ^ a) :=
    continuous_const.mul ((continuous_rpow_const ha).comp
      ((continuous_kineticIncrement_pair P0).div_const R))
  have hpq : (P, Q) ∈ closure (B ×ˢ B) := by
    rw [closure_prod_eq]
    exact ⟨hP, hQ⟩
  exact le_on_closure
    (f := fun z : KineticPoint d × KineticPoint d => |u z.1 - u z.2|)
    (g := fun z => C * (kineticIncrement P0 z.1 z.2 / R) ^ a)
    (s := B ×ˢ B) (fun z hz => hlocal z.1 hz.1 z.2 hz.2)
    huc hrc.continuousOn hpq

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
