module

public import HypoellipticAleksandrov.KineticAleksandrov.Geometry
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.LinearAlgebra.Determinant
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

section
open Set
section
variable {d : ℕ}

/-- The literal inverse in free-transport coordinates, for nonzero radius. -/
def kineticAffineInverse (P₀ : KineticPoint d) (R : ℝ) :
    KineticPoint d → KineticPoint d := fun P =>
  ⟨(P.time - P₀.time) / R ^ 2,
    (R ^ 3)⁻¹ • relativePosition P₀ P, R⁻¹ • relativeVelocity P₀ P⟩

/-- Kinetic dilation and Galilean translation compose in the source order. -/
theorem kineticAffine_comp (P₀ P : KineticPoint d) (R r : ℝ) :
    kineticAffine P₀ R ∘ kineticAffine P r =
      kineticAffine (kineticAffine P₀ R P) (R * r) := by
  funext Q
  ext i <;> simp [kineticAffine] <;> ring

/-- The literal inverse cancels the affine map. -/
theorem kineticAffineInverse_apply (P₀ : KineticPoint d) {R : ℝ}
    (hR : R ≠ 0) (P : KineticPoint d) :
    kineticAffineInverse P₀ R (kineticAffine P₀ R P) = P := by
  ext i
  all_goals simp [kineticAffineInverse, kineticAffine, relativePosition, relativeVelocity]
  all_goals field_simp
  all_goals ring

/-- The affine map cancels its literal inverse. -/
theorem kineticAffine_apply_inverse (P₀ : KineticPoint d) {R : ℝ}
    (hR : R ≠ 0) (P : KineticPoint d) :
    kineticAffine P₀ R (kineticAffineInverse P₀ R P) = P := by
  ext i <;>
    simp [kineticAffineInverse, kineticAffine, relativePosition, relativeVelocity] <;>
    field_simp <;> ring

/-- The affine coordinate map is continuous in the existing topology. -/
theorem continuous_kineticAffine (P₀ : KineticPoint d) (R : ℝ) :
    Continuous (kineticAffine P₀ R) := by
  have ht : Continuous (fun P : KineticPoint d => P.time) := continuous_time
  have hx : Continuous (fun P : KineticPoint d => P.position) := continuous_position
  have hv : Continuous (fun P : KineticPoint d => P.velocity) := continuous_velocity
  apply KineticPoint.continuous_mk
  · exact continuous_const.add (ht.const_mul (R ^ 2))
  · exact (continuous_const.add ((continuous_const (y := (R ^ 3 : ℝ))).smul hx)).add
      ((ht.const_mul (R ^ 2)).smul continuous_const)
  · exact continuous_const.add ((continuous_const (y := (R : ℝ))).smul hv)

/-- The inverse coordinate map is continuous in the existing topology. -/
theorem continuous_kineticAffineInverse (P₀ : KineticPoint d) (R : ℝ) :
    Continuous (kineticAffineInverse P₀ R) := by
  have ht : Continuous (fun P : KineticPoint d => P.time) := continuous_time
  have hx : Continuous (fun P : KineticPoint d => P.position) := continuous_position
  have hv : Continuous (fun P : KineticPoint d => P.velocity) := continuous_velocity
  apply KineticPoint.continuous_mk
  · exact (ht.sub continuous_const).div_const _
  · exact (continuous_const (y := ((R ^ 3)⁻¹ : ℝ))).smul ((hx.sub continuous_const).sub
      ((ht.sub continuous_const).smul continuous_const))
  · exact (continuous_const (y := (R⁻¹ : ℝ))).smul (hv.sub continuous_const)

/-- Nonzero kinetic affine maps are homeomorphisms. -/
def kineticAffineHomeomorph (P₀ : KineticPoint d) (R : ℝ) (hR : R ≠ 0) :
    KineticPoint d ≃ₜ KineticPoint d where
  toFun := kineticAffine P₀ R
  invFun := kineticAffineInverse P₀ R
  left_inv := kineticAffineInverse_apply P₀ hR
  right_inv := kineticAffine_apply_inverse P₀ hR
  continuous_toFun := continuous_kineticAffine P₀ R
  continuous_invFun := continuous_kineticAffineInverse P₀ R

/-- Membership in a source cylinder is transported from the unit cylinder. -/
theorem kineticAffine_mem_cylinder (P₀ P : KineticPoint d) {R : ℝ}
    (hR : 0 < R) :
    kineticAffine P₀ R P ∈ backwardCylinder P₀ R ↔
      P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  have hv := affine_mem_euclideanBall_iff_of_pos P₀.velocity P.velocity hR
  have hx := affine_mem_euclideanBall_iff_of_pos (0 : Vec d)
    P.position (pow_pos hR 3)
  simp only [mem_backwardCylinder_iff, kineticAffine_time, kineticAffine_velocity,
    relativePosition_kineticAffine, one_pow]
  simp only [relativePosition, sub_zero, smul_zero]
  rw [add_comm P₀.velocity, hv]
  simp only [add_zero] at hx
  rw [hx]
  have hR2 := sq_pos_of_pos hR
  constructor
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith

/-- The kinetic affine image of the unit cylinder is the exact source cylinder. -/
theorem kineticAffine_image_unitCylinder (P₀ : KineticPoint d) {R : ℝ}
    (hR : 0 < R) :
    kineticAffine P₀ R '' backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 =
      backwardCylinder P₀ R := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (kineticAffine_mem_cylinder P₀ Q hR).mpr hQ
  · intro hP
    refine ⟨kineticAffineInverse P₀ R P, ?_, kineticAffine_apply_inverse P₀ hR.ne' P⟩
    apply (kineticAffine_mem_cylinder P₀ _ hR).mp
    simpa only [kineticAffine_apply_inverse P₀ hR.ne' P] using hP
end

end

section
variable {d : ℕ} (P Q : KineticPoint d)

/-- The source kinetic quasi-distance is nonnegative. -/
theorem quasiDistance_nonneg : 0 ≤ quasiDistance P Q := by
  unfold quasiDistance
  exact add_nonneg (add_nonneg (sqrt_nonneg _)
    (vecEuclideanNorm_nonneg _))
    (rpow_nonneg (le_max_of_le_left (vecEuclideanNorm_nonneg _)) _)

/-- The source maximum of the two transported displacements makes the distance symmetric. -/
theorem quasiDistance_symm :
    quasiDistance P Q = quasiDistance Q P := by
  unfold quasiDistance
  rw [abs_sub_comm P.time Q.time, vecEuclideanNorm_sub_comm P.velocity Q.velocity,
    max_comm]

/-- The source quasi-distance separates points, including in dimension zero. -/
theorem quasiDistance_eq_zero_iff :
    quasiDistance P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    let B := max
      (vecEuclideanNorm (Q.position - P.position - (Q.time - P.time) • P.velocity))
      (vecEuclideanNorm (P.position - Q.position - (P.time - Q.time) • Q.velocity))
    have hB : 0 ≤ B := le_max_of_le_left (vecEuclideanNorm_nonneg _)
    have hroot := sqrt_nonneg |P.time - Q.time|
    have hvel := vecEuclideanNorm_nonneg (P.velocity - Q.velocity)
    have hrpow := rpow_nonneg hB (1 / 3 : ℝ)
    change 0 ≤ rpow B (1 / 3 : ℝ) at hrpow
    change sqrt |P.time - Q.time| +
      vecEuclideanNorm (P.velocity - Q.velocity) + rpow B (1 / 3 : ℝ) = 0 at h
    have ht0 : sqrt |P.time - Q.time| = 0 := by linarith only [h, hroot, hvel, hrpow]
    have hv0 : vecEuclideanNorm (P.velocity - Q.velocity) = 0 := by
      linarith only [h, hroot, hvel, hrpow]
    have hb0 : rpow B (1 / 3 : ℝ) = 0 := by linarith only [h, hroot, hvel, hrpow]
    have ht : P.time = Q.time := by
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (sqrt_eq_zero'.mp ht0))
    have hv :=
      sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hv0)
    have hB0 : B = 0 := (rpow_eq_zero hB (by norm_num : (1 / 3 : ℝ) ≠ 0)).mp hb0
    have hxle := le_max_left
      (vecEuclideanNorm (Q.position - P.position - (Q.time - P.time) • P.velocity))
      (vecEuclideanNorm (P.position - Q.position - (P.time - Q.time) • Q.velocity))
    change _ ≤ B at hxle
    rw [hB0, ht, sub_self, zero_smul, sub_zero] at hxle
    have hx :=
      (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
        (le_antisymm hxle (vecEuclideanNorm_nonneg _)))).symm
    exact KineticPoint.ext ht hx hv
  · rintro rfl
    have hz : vecEuclideanNorm (0 : Vec d) = 0 :=
      vecEuclideanNorm_eq_zero_iff.mpr rfl
    simp [quasiDistance, hz]

end

section
open MeasureTheory Set
open scoped ENNReal
section
variable (d : ℕ) (R : ℝ)

/-- Coordinate dilation with the kinetic exponents two, three, and one. -/
def kineticCoordinateDilation :
    (ℝ × (Vec d × Vec d)) →ₗ[ℝ] (ℝ × (Vec d × Vec d)) :=
  LinearMap.prodMap ((R ^ 2) • LinearMap.id)
    (LinearMap.prodMap ((R ^ 3) • LinearMap.id) (R • LinearMap.id))

/-- The exact homogeneous dimension is four times the spatial dimension plus two. -/
theorem kineticCoordinateDilation_det :
    LinearMap.det (kineticCoordinateDilation d R) = R ^ (4 * d + 2) := by
  simp only [kineticCoordinateDilation, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, mul_one, CommSemiring.finrank_self, Module.finrank_pi,
    Fintype.card_fin, pow_one]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

end

section
variable {d : ℕ}

/-- Galilean transport in coordinate space preserves unnormalised product volume. -/
theorem measurePreserving_kineticShear (v₀ : Vec d) :
    MeasurePreserving
      (fun z : ℝ × (Vec d × Vec d) =>
        (z.1, (z.2.1 + z.1 • v₀, z.2.2))) volume volume := by
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun t (z : Vec d × Vec d) => z + (t • v₀, 0))
    (by fun_prop) (Filter.Eventually.of_forall fun t =>
      map_add_right_eq_self (volume : Measure (Vec d × Vec d)) (t • v₀, 0))
  simpa only [Prod.add_def, add_zero, id_eq, Measure.volume_eq_prod] using h

/-- Coordinate formula for the source affine map. -/
def kineticCoordinateAffine (P₀ : KineticPoint d) (R : ℝ)
    (z : ℝ × (Vec d × Vec d)) : ℝ × (Vec d × Vec d) :=
  (P₀.time + R ^ 2 * z.1,
    (P₀.position + R ^ 3 • z.2.1 + (R ^ 2 * z.1) • P₀.velocity,
      P₀.velocity + R • z.2.2))

/-- Pushforward volume under kinetic affine scaling has inverse homogeneous factor. -/
theorem map_volume_kineticCoordinateAffine (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) :
    Measure.map (kineticCoordinateAffine P₀ R) volume =
      ENNReal.ofReal ((R ^ (4 * d + 2))⁻¹) • volume := by
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (ℝ × (Vec d × Vec d))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let L := kineticCoordinateDilation d R
  let S := fun z : ℝ × (Vec d × Vec d) =>
    (z.1, (z.2.1 + z.1 • P₀.velocity, z.2.2))
  let q :=
    (P₀.time, (P₀.position, P₀.velocity))
  have hL := L.continuous_of_finiteDimensional.measurable
  have hS := (measurePreserving_kineticShear P₀.velocity).measurable
  have hT : Measurable (fun z => q + z) := by fun_prop
  have heq : kineticCoordinateAffine P₀ R = (fun z => q + z) ∘ S ∘ L := by
    funext z
    ext i
    all_goals simp [kineticCoordinateAffine, S, L, q, kineticCoordinateDilation]
    all_goals ring
  rw [heq, ← Measure.map_map hT (hS.comp hL), ← Measure.map_map hS hL]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show LinearMap.det L ≠ 0 by
      rw [kineticCoordinateDilation_det]; exact (pow_pos hR _).ne')]
  rw [kineticCoordinateDilation_det, abs_inv, abs_of_pos (pow_pos hR _),
    Measure.map_smul _ hS.aemeasurable,
    (measurePreserving_kineticShear P₀.velocity).map_eq,
    Measure.map_smul _ hT.aemeasurable, map_add_left_eq_self]

/-- Pushforward kinetic volume uses exactly the coordinate homogeneous factor. -/
theorem map_volume_kineticAffine (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) :
    Measure.map (kineticAffine P₀ R) volume =
      ENNReal.ofReal ((R ^ (4 * d + 2))⁻¹) • volume := by
  let e := (KineticPoint.homeomorphProd d).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := KineticPoint.measurePreserving_equivProd d
  have hf : Measurable (kineticCoordinateAffine P₀ R) := by
    unfold kineticCoordinateAffine
    fun_prop
  have heq : kineticAffine P₀ R = e.symm ∘ kineticCoordinateAffine P₀ R ∘ e := rfl
  rw [heq, ← Measure.map_map e.symm.measurable (hf.comp e.measurable),
    ← Measure.map_map hf e.measurable, he.map_eq, map_volume_kineticCoordinateAffine P₀ hR,
    Measure.map_smul _ e.symm.measurable.aemeasurable, (he.symm e).map_eq]

/-- Images under kinetic scaling have the direct homogeneous volume factor. -/
theorem volume_kineticAffine_image (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) (E : Set (KineticPoint d)) :
    volume (kineticAffine P₀ R '' E) =
      ENNReal.ofReal (R ^ (4 * d + 2)) * volume E := by
  let e := (kineticAffineHomeomorph P₀ R hR.ne').toMeasurableEquiv
  have h := e.measurableEmbedding.map_apply (μ := volume) (e '' E)
  rw [e.injective.preimage_image] at h
  change (Measure.map (kineticAffine P₀ R) volume) (kineticAffine P₀ R '' E) =
    volume E at h
  rw [map_volume_kineticAffine P₀ hR, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (pow_pos hR _)] at h
  have hc : ENNReal.ofReal (R ^ (4 * d + 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hR _)).ne'
  calc
    volume (kineticAffine P₀ R '' E) =
        ENNReal.ofReal (R ^ (4 * d + 2)) *
          ((ENNReal.ofReal (R ^ (4 * d + 2)))⁻¹ *
            volume (kineticAffine P₀ R '' E)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h]
end

end

/-- Membership in a forward stack is transported from the source unit stack. -/
theorem kineticAffine_mem_forwardStack {d : ℕ} (P₀ P : KineticPoint d)
    {R : ℝ} (hR : 0 < R) (m : ℕ) :
    kineticAffine P₀ R P ∈ forwardStack P₀ R m ↔
      P ∈ forwardStack (⟨0, 0, 0⟩ : KineticPoint d) 1 m := by
  have hv := affine_mem_euclideanBall_iff_of_pos P₀.velocity P.velocity hR
  have hx : R ^ 3 • P.position ∈
      euclideanBall (0 : Vec d) (((m + 2 : ℕ) : ℝ) * R ^ 3) ↔
      P.position ∈ euclideanBall (0 : Vec d) ((m + 2 : ℕ) : ℝ) := by
    have hm : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hm (pow_pos hR 3)),
      mem_euclideanBall_iff_vecEuclideanNorm_lt hm]
    simp only [sub_zero, vecEuclideanNorm_smul, abs_of_pos (pow_pos hR 3)]
    rw [mul_comm ((m + 2 : ℕ) : ℝ), mul_lt_mul_iff_right₀ (pow_pos hR 3)]
  simp only [mem_forwardStack_iff, kineticAffine_time, kineticAffine_velocity,
    relativePosition_kineticAffine, one_pow]
  simp only [relativePosition, sub_zero, smul_zero, mul_one]
  rw [add_comm P₀.velocity, hv]
  rw [hx]
  have hR2 := sq_pos_of_pos hR
  constructor
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith

/-- The affine image of the unit forward stack is the exact source stack. -/
theorem kineticAffine_image_forwardStack {d : ℕ} (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) (m : ℕ) :
    kineticAffine P₀ R '' forwardStack (⟨0, 0, 0⟩ : KineticPoint d) 1 m =
      forwardStack P₀ R m := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (kineticAffine_mem_forwardStack P₀ Q hR m).mpr hQ
  · intro hP
    refine ⟨kineticAffineInverse P₀ R P, ?_, kineticAffine_apply_inverse P₀ hR.ne' P⟩
    apply (kineticAffine_mem_forwardStack P₀ _ hR m).mp
    simpa only [kineticAffine_apply_inverse P₀ hR.ne' P] using hP

section
open Set
section
variable (d : ℕ)

/-- The cap with the manuscript's Euclidean radii and time interval. -/
def cap : Set (KineticPoint d) :=
  {P | -(1 / 4 : ℝ) < P.time ∧ P.time < -(1 / 8 : ℝ) ∧
    P.position ∈ euclideanBall 0 ((8 : ℝ)⁻¹ ^ 3) ∧
    P.velocity ∈ euclideanBall 0 (1 / 8)}

/-- Closed rectangular envelope of the source cap. -/
def closedCap : Set (KineticPoint d) :=
  (KineticPoint.equivProd d) ⁻¹'
    (Icc (-(1 / 4 : ℝ)) (-(1 / 8 : ℝ)) ×ˢ
      (euclideanClosedBall (0 : Vec d) ((8 : ℝ)⁻¹ ^ 3) ×ˢ
        euclideanClosedBall (0 : Vec d) (1 / 8)))

/-- The closed cap envelope is compact in the physical coordinate topology. -/
theorem isCompact_closedCap : IsCompact (closedCap d) := by
  apply (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
  exact (isCompact_Icc.prod
    ((isCompact_euclideanClosedBall (0 : Vec d)
      (show 0 ≤ (8 : ℝ)⁻¹ ^ 3 by norm_num)).prod
      (isCompact_euclideanClosedBall (0 : Vec d)
        (show 0 ≤ (1 / 8 : ℝ) by norm_num))))

/-- The cap is contained in its closed envelope. -/
theorem cap_subset_closedCap : cap d ⊆ closedCap d := by
  intro P hP
  rcases hP with ⟨ht, ht', hx, hv⟩
  exact ⟨⟨ht.le, ht'.le⟩, euclideanBall_subset_euclideanClosedBall 0 _ hx,
    euclideanBall_subset_euclideanClosedBall 0 _ hv⟩

/-- Every limit point of the cap remains in its compact closed envelope. -/
theorem closure_cap_subset_closedCap : closure (cap d) ⊆ closedCap d :=
  closure_minimal (cap_subset_closedCap d) (isCompact_closedCap d).isClosed

/-- The cap closure is compact. -/
theorem isCompact_closure_cap : IsCompact (closure (cap d)) :=
  (isCompact_closedCap d).of_isClosed_subset isClosed_closure
    (closure_cap_subset_closedCap d)

/-- The closed envelope lies strictly inside the unit backward cylinder. -/
theorem closedCap_subset_unitCylinder :
    closedCap d ⊆ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  intro P hP
  change P.time ∈ Icc (-(1 / 4 : ℝ)) (-(1 / 8 : ℝ)) ∧
    P.position ∈ euclideanClosedBall 0 ((8 : ℝ)⁻¹ ^ 3) ∧
    P.velocity ∈ euclideanClosedBall 0 (1 / 8) at hP
  rcases hP with ⟨⟨ht, ht'⟩, hx, hv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at *
    linarith
  · norm_num at *
    linarith
  · exact euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hv
  · simpa only [relativePosition, sub_zero, smul_zero, one_pow] using
      euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx

/-- The source cap is compactly contained in the unit backward cylinder. -/
theorem cap_compact_inside :
    IsCompact (closure (cap d)) ∧
      closure (cap d) ⊆ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 :=
  ⟨isCompact_closure_cap d,
    (closure_cap_subset_closedCap d).trans (closedCap_subset_unitCylinder d)⟩
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
