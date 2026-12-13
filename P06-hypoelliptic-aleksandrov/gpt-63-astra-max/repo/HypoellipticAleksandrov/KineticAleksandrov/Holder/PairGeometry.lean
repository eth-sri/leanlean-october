module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.LeakageGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.InnerCylinderReflectedRetraction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Real

/-! # Inverse and composition of the source kinetic affine map -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Set

section
variable {d : ℕ}

/-- The literal inverse in free-transport coordinates, for nonzero radius. -/
def kineticAffineInverse (P₀ : KineticPoint d) (R : ℝ) :
    KineticPoint d → KineticPoint d := fun P =>
  ⟨(P.time - P₀.time) / R ^ 2,
    (R ^ 3)⁻¹ • relativePosition P₀ P, R⁻¹ • relativeVelocity P₀ P⟩

/-- Kinetic dilation and Galilean translation compose in the source order. -/
theorem kineticAffine_comp (P₀ P : KineticPoint d) R r :
    kineticAffine P₀ R ∘ kineticAffine P r =
      kineticAffine (kineticAffine P₀ R P) (R * r) := by
  funext Q
  ext i <;> simp [kineticAffine] <;> ring

section
variable (P₀ : KineticPoint d)

section
variable {R : ℝ} (hR : R ≠ 0) (P : KineticPoint d)
include hR

/-- The literal inverse cancels the affine map. -/
theorem kineticAffineInverse_apply :
    kineticAffineInverse P₀ R (kineticAffine P₀ R P) = P := by
  ext i
  all_goals simp [kineticAffineInverse, kineticAffine, relativePosition, relativeVelocity]
  all_goals field_simp
  all_goals ring

/-- The affine map cancels its literal inverse. -/
theorem kineticAffine_apply_inverse :
    kineticAffine P₀ R (kineticAffineInverse P₀ R P) = P := by
  ext i <;>
    simp [kineticAffineInverse, kineticAffine, relativePosition, relativeVelocity] <;>
    field_simp <;> ring

end

/-- The affine coordinate map is continuous in the existing topology. -/
theorem continuous_kineticAffine R :
    Continuous (kineticAffine P₀ R) := by
  have ht : Continuous (fun P : KineticPoint d => P.time) := continuous_time
  have hx : Continuous (fun P : KineticPoint d => P.position) := continuous_position
  have hv : Continuous (fun P : KineticPoint d => P.velocity) := continuous_velocity
  apply KineticPoint.continuous_mk
  · fun_prop
  · fun_prop
  · fun_prop

/-- The inverse coordinate map is continuous in the existing topology. -/
theorem continuous_kineticAffineInverse R :
    Continuous (kineticAffineInverse P₀ R) := by
  have ht : Continuous (fun P : KineticPoint d => P.time) := continuous_time
  apply KineticPoint.continuous_mk
  · fun_prop
  · exact (continuous_const (y := ((R ^ 3)⁻¹ : ℝ))).smul ((continuous_position.sub continuous_const).sub
      ((ht.sub continuous_const).smul continuous_const))
  · exact (continuous_const (y := (R⁻¹ : ℝ))).smul (continuous_velocity.sub continuous_const)

end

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
theorem kineticAffine_mem_cylinder P₀ P {R}
    (hR : 0 < R) :
    kineticAffine P₀ R P ∈ backwardCylinder P₀ R ↔
      P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  have hx := PDE.affine_mem_euclideanBall_iff_of_pos 0
    P.position (pow_pos hR 3)
  simp only [mem_backwardCylinder_iff, kineticAffine_time, kineticAffine_velocity,
    relativePosition_kineticAffine, one_pow]
  simp only [relativePosition, sub_zero, smul_zero]
  rw [add_comm P₀.velocity, PDE.affine_mem_euclideanBall_iff_of_pos P₀.velocity P.velocity hR]
  simp only [add_zero] at hx
  rw [hx]
  have hR2 := sq_pos_of_pos hR
  constructor
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith

/-- The kinetic affine image of the unit cylinder is the exact source cylinder. -/
theorem kineticAffine_image_unitCylinder P₀ {R}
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

/-! # Exact affine scaling of the source forward stack -/

/-- Membership in a forward stack is transported from the source unit stack. -/
theorem kineticAffine_mem_forwardStack {d} P₀ P
    {R} (hR : 0 < R) m :
    kineticAffine P₀ R P ∈ forwardStack P₀ R m ↔
      P ∈ forwardStack (⟨0, 0, 0⟩ : KineticPoint d) 1 m := by
  have hx : R ^ 3 • P.position ∈
      PDE.euclideanBall 0 ((m + 2 : ℕ) * R ^ 3) ↔
      P.position ∈ PDE.euclideanBall 0 (m + 2 : ℕ) := by
    have hm : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hm (pow_pos hR 3)),
      PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hm]
    simp only [sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos hR 3)]
    rw [mul_comm ((m + 2 : ℕ) : ℝ), mul_lt_mul_iff_right₀ (pow_pos hR 3)]
  simp only [mem_forwardStack_iff, kineticAffine_time, kineticAffine_velocity,
    relativePosition_kineticAffine, one_pow]
  simp only [relativePosition, sub_zero, smul_zero, mul_one]
  rw [add_comm P₀.velocity, PDE.affine_mem_euclideanBall_iff_of_pos P₀.velocity P.velocity hR]
  rw [hx]
  have hR2 := sq_pos_of_pos hR
  constructor
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith
  · rintro ⟨ha, hb, hv', hx'⟩
    refine ⟨?_, ?_, hv', hx'⟩ <;> nlinarith

/-- The affine image of the unit forward stack is the exact source stack. -/
theorem kineticAffine_image_forwardStack {d} P₀
    {R} (hR : 0 < R) m :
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

open MeasureTheory
open scoped ENNReal

/-! # The homogeneous volume factor of kinetic affine scaling -/

/-- Coordinate dilation with the kinetic exponents two, three, and one. -/
def kineticCoordinateDilation (d : ℕ) (R : ℝ) :
    (ℝ × (PDE.Vec d × PDE.Vec d)) →ₗ[ℝ] (ℝ × (PDE.Vec d × PDE.Vec d)) :=
  LinearMap.prodMap ((R ^ 2) • LinearMap.id)
    (LinearMap.prodMap ((R ^ 3) • LinearMap.id) (R • LinearMap.id))

/-- The exact homogeneous dimension is four times the spatial dimension plus two. -/
theorem kineticCoordinateDilation_det d R :
    LinearMap.det (kineticCoordinateDilation d R) = R ^ (4 * d + 2) := by
  simp only [kineticCoordinateDilation, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, mul_one, CommSemiring.finrank_self, Module.finrank_pi,
    Fintype.card_fin, pow_one]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

section
variable {d : ℕ}

/-- Galilean transport in coordinate space preserves unnormalised product volume. -/
theorem measurePreserving_kineticShear v₀ :
    MeasurePreserving
      (fun z : ℝ × (PDE.Vec d × PDE.Vec d) =>
        (z.1, (z.2.1 + z.1 • v₀, z.2.2))) volume volume := by
  have : (volume : Measure (PDE.Vec d × PDE.Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun t (z : PDE.Vec d × PDE.Vec d) => z + (t • v₀, 0))
    (by fun_prop) (Filter.Eventually.of_forall fun t =>
      map_add_right_eq_self volume (t • v₀, 0))
  simpa [Prod.add_def, add_zero, id_eq, Measure.volume_eq_prod] using h

/-- Coordinate formula for the source affine map. -/
def kineticCoordinateAffine (P₀ : KineticPoint d) (R : ℝ)
    (z : ℝ × (PDE.Vec d × PDE.Vec d)) : ℝ × (PDE.Vec d × PDE.Vec d) :=
  (P₀.time + R ^ 2 * z.1,
    (P₀.position + R ^ 3 • z.2.1 + (R ^ 2 * z.1) • P₀.velocity,
      P₀.velocity + R • z.2.2))

section
variable (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
include hR

/-- Pushforward volume under kinetic affine scaling has inverse homogeneous factor. -/
theorem map_volume_kineticCoordinateAffine :
    Measure.map (kineticCoordinateAffine P₀ R) volume =
      ENNReal.ofReal ((R ^ (4 * d + 2))⁻¹) • volume := by
  have : (volume : Measure (PDE.Vec d × PDE.Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (ℝ × (PDE.Vec d × PDE.Vec d))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let L := kineticCoordinateDilation d R
  let S := fun z : ℝ × (PDE.Vec d × PDE.Vec d) =>
    (z.1, (z.2.1 + z.1 • P₀.velocity, z.2.2))
  let q :=
    (P₀.time, (P₀.position, P₀.velocity))
  have hL := L.continuous_of_finiteDimensional.measurable
  have hS := (measurePreserving_kineticShear P₀.velocity).measurable
  have hT : Measurable (q + ·) := by fun_prop
  have heq : kineticCoordinateAffine P₀ R = (q + ·) ∘ S ∘ L := by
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
theorem map_volume_kineticAffine :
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
theorem volume_kineticAffine_image E :
    volume (kineticAffine P₀ R '' E) =
      ENNReal.ofReal (R ^ (4 * d + 2)) * volume E := by
  let e := (kineticAffineHomeomorph P₀ R hR.ne').toMeasurableEquiv
  have h := e.measurableEmbedding.map_apply (μ := volume) (e '' E)
  rw [e.injective.preimage_image] at h
  change (Measure.map (kineticAffine P₀ R) volume) (kineticAffine P₀ R '' E) =
    volume E at h
  rw [map_volume_kineticAffine P₀ hR, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (pow_pos hR _)] at h
  calc
    volume (kineticAffine P₀ R '' E) =
        ENNReal.ofReal (R ^ (4 * d + 2)) *
          ((ENNReal.ofReal (R ^ (4 * d + 2)))⁻¹ *
            volume (kineticAffine P₀ R '' E)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hR _)).ne' ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h]

end

end

/-! # Compact closures and nonempty source comparison boundaries -/

section
variable {d : ℕ} (P₀ : KineticPoint d)

/-- Backward-cylinder closures are compact in physical coordinates. -/
theorem isCompact_closure_backwardCylinder R (hR : 0 < R) :
    IsCompact (closure (backwardCylinder P₀ R)) := by
  have h := (isCompact_closure_forwardCylinder (kineticReflection P₀) R hR).image
    (continuous_kineticReflection d)
  rw [kineticReflection_image_closure, kineticReflection_image_forwardCylinder,
    kineticReflection_involutive] at h
  exact h

section
variable {R : ℝ} (hR : 0 < R)
include hR

/-- Comparison boundaries are nonempty for every positive radius. -/
theorem kineticBoundary_nonempty : (kineticBoundary P₀ R).Nonempty :=
  ⟨_, by
    let f : ℝ → KineticPoint d := fun t =>
      ⟨t, P₀.position + (t-P₀.time) • P₀.velocity, P₀.velocity⟩
    have hsub : f '' Ioo (P₀.time-R^2) P₀.time ⊆ backwardCylinder P₀ R := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨ht.1, ht.2, PDE.center_mem_euclideanBall _ hR, ?_⟩
      have heq : relativePosition P₀ (f t) = 0 := by
        ext i
        simp [relativePosition, f]
      rw [heq]
      exact PDE.center_mem_euclideanBall 0 (pow_pos hR 3)
    have hm := closure_mono hsub ((KineticPoint.continuous_mk continuous_id
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
      continuous_const).continuousOn.image_closure
      (mem_image_of_mem f (by
        rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hR)).ne]
        exact ⟨le_rfl, sub_le_self _ (sq_nonneg R)⟩)))
    have heq : f (P₀.time-R^2) =
        ⟨P₀.time-R^2, P₀.position-R^2 • P₀.velocity, P₀.velocity⟩ := by
      ext i
      all_goals simp [f]
      all_goals ring
    rw [heq] at hm
    exact ⟨hm, Or.inl (Or.inl rfl)⟩⟩

end

end

/-! # Nested source cylinders and a finite half-density alternative -/

/-- Increasing a positive radius enlarges the literal Euclidean kinetic cylinder. -/
theorem backwardCylinder_radius_mono {d} (P0 : KineticPoint d) {r R}
    (hr : 0 < r) (hrR : r ≤ R) : backwardCylinder P0 r ⊆ backwardCylinder P0 R := by
  have hR := hr.trans_le hrR
  intro P hP
  refine ⟨by linarith only [hP.1, pow_le_pow_left₀ hr.le hrR 2], hP.2.1, ?_, ?_⟩
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    exact ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hP.2.2.1).trans_le hrR
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
    exact ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp
      hP.2.2.2).trans_le (pow_le_pow_left₀ hr.le hrR 3)

/-- At least one side of a real value threshold occupies half a finite sampling region. -/
theorem half_density_alternative {d} (u : KineticPoint d → ℝ)
    E b :
    (1 / 2) * (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal ∨
      (1 / 2) * (volume E).toReal ≤ (volume ({P | b ≤ u P} ∩ E)).toReal := by
  have heq : ({P | u P ≤ b} ∩ E) ∪ ({P | b ≤ u P} ∩ E) = E := by
    ext P
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · grind
  have hb := measureReal_union_le (μ := volume) ({P | u P ≤ b} ∩ E) ({P | b ≤ u P} ∩ E)
  rw [heq] at hb
  change (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal +
    (volume ({P | b ≤ u P} ∩ E)).toReal at hb
  by_cases h : (1 / 2) * (volume E).toReal ≤ (volume ({P | u P ≤ b} ∩ E)).toReal
  · exact Or.inl h
  · exact Or.inr (by linarith only [hb, h])

/-!
# Proposed Section 6 setting

Predicates for companion paper, Section 9.
The operator, affine map, quasi-distance and forward stack are reused from
KineticAleksandrov.Operator and Geometry with their usual meanings.
Smoothness is expressed in the existing product coordinates, not through a
new differential structure on KineticPoint.
-/

section
variable {d : ℕ}

/-- Smooth on an open neighbourhood of the specified set, in (t,x,v) coordinates. -/
def IsSmoothNear (psi : KineticPoint d → ℝ) (E : Set (KineticPoint d)) : Prop :=
  ∃ U : Set (KineticPoint d), IsOpen U ∧ E ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (psi ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' U)

/-- The local neighbourhood Ω_{R₀,𝒞} in the source Hölder estimate. -/
def holderNeighbourhood (R₀ : ℝ) (K : Set (KineticPoint d)) :
    Set (KineticPoint d) :=
  ⋃ P ∈ K, backwardCylinder P (2 * R₀)

/-- Literal oscillation: supremum of values minus infimum of values. -/
def oscillationOn (u : KineticPoint d → ℝ) (E : Set (KineticPoint d)) : ℝ :=
  sSup (u '' E) - sInf (u '' E)

/-- The localised positive source in e:amp, including its superlevel indicator. -/
def localizedSource (A : FullKineticCoefficient d)
    (psi u : KineticPoint d → ℝ) : KineticPoint d → ℝ :=
  {P | u P < psi P}.indicator (fun P => max (backwardOperator A psi P) 0)

/-- Source-defined admissible supersolution with Aleksandrov data (p,C_A).
The coefficient is an explicit parameter because the predicate contains P_A.
Under the standing bounded elliptic Borel coefficient assumptions, the local
source norm is finite for every smooth-near-closure barrier; `toReal` is then
its ordinary real Lp norm, as in the Aleksandrov estimate. -/
def IsAdmissibleSupersolution (A : FullKineticCoefficient d)
    (O : Set (KineticPoint d)) (p C_A : ℝ) (u : KineticPoint d → ℝ) : Prop :=
  ContinuousOn u O ∧
    ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
      closure (backwardCylinder P₀ R) ⊆ O →
      ∀ psi : KineticPoint d → ℝ,
        IsSmoothNear psi (closure (backwardCylinder P₀ R)) →
        sSup ((fun P => psi P - u P) '' closure (backwardCylinder P₀ R)) ≤
          sSup ((fun P => max (psi P - u P) 0) '' kineticBoundary P₀ R) +
            C_A * R ^ (2 - (4 * (d : ℝ) + 2) / p) *
              (eLpNorm (localizedSource A psi u) (ENNReal.ofReal p)
                (volume.restrict (backwardCylinder P₀ R))).toReal

/-- A source-defined admissible solution: both u and -u are admissible supersolutions. -/
def IsAdmissibleSolution (A : FullKineticCoefficient d)
    (O : Set (KineticPoint d)) (p C_A : ℝ) (u : KineticPoint d → ℝ) : Prop :=
  IsAdmissibleSupersolution A O p C_A u ∧
    IsAdmissibleSupersolution A O p C_A (fun P => -u P)

end

/-! # Compactness and the exact closed union of kinetic Holder neighbourhoods -/

/-- A positive affine map takes the closed unit cylinder onto the physical cylinder closure. -/
theorem kineticAffine_image_closedUnitCylinder {d} P {r}
    (hr : 0 < r) :
    kineticAffine P r '' closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) =
      closure (backwardCylinder P r) := by
  have hc := (kineticAffineHomeomorph P r hr.ne').image_closure
    (backwardCylinder ⟨0, 0, 0⟩ 1)
  change _ = closure (kineticAffine P r '' _) at hc
  rw [kineticAffine_image_unitCylinder P hr] at hc
  exact hc

/-- Compact centers and one compact model cylinder give the exact compact neighbourhood closure. -/
theorem holder_neighbourhood_compact {d}
    (K : Set (KineticPoint d)) (hK : IsCompact K) R0 (hR0 : 0 < R0) :
    closure (holderNeighbourhood R0 K) =
        ⋃ P ∈ K, closure (backwardCylinder P (2 * R0)) ∧
      IsCompact (closure (holderNeighbourhood R0 K)) := by
  let r := 2 * R0
  have hr : 0 < r := by positivity
  let U := ⋃ P ∈ K, closure (backwardCylinder P r)
  have himage : (fun z : KineticPoint d × KineticPoint d => kineticAffine z.1 r z.2) ''
      (K ×ˢ (closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1))) = U := by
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
      (by
        have ht1 := (continuous_time (d := d)).comp
          (continuous_fst (X := KineticPoint d) (Y := KineticPoint d))
        have ht2 := (continuous_time (d := d)).comp
          (continuous_snd (X := KineticPoint d) (Y := KineticPoint d))
        have hx1 := (continuous_position (d := d)).comp
          (continuous_fst (X := KineticPoint d) (Y := KineticPoint d))
        have hx2 := (continuous_position (d := d)).comp
          (continuous_snd (X := KineticPoint d) (Y := KineticPoint d))
        have hv1 := (continuous_velocity (d := d)).comp
          (continuous_fst (Y := KineticPoint d))
        exact KineticPoint.continuous_mk
          (ht1.add (ht2.const_mul (r ^ 2)))
          ((hx1.add (hx2.const_smul (r ^ 3))).add ((ht2.const_mul (r ^ 2)).smul hv1))
          (hv1.add (((continuous_velocity (d := d)).comp
            (continuous_snd)).const_smul r)))
  have hclosed : closure (holderNeighbourhood R0 K) = U := by
    apply Subset.antisymm (closure_minimal (by
      intro Z hZ
      simp only [holderNeighbourhood, mem_iUnion] at hZ
      obtain ⟨P, hP, hZ⟩ := hZ
      exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, subset_closure hZ⟩⟩) hUc.isClosed)
    intro Z hZ
    simp only [U, mem_iUnion] at hZ
    obtain ⟨P, hP, hZ⟩ := hZ
    refine closure_mono ?_ hZ
    intro Y hY
    exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hY⟩⟩
  exact ⟨hclosed, hclosed ▸ hUc⟩

/-! # Elementary separation properties of the literal kinetic quasi-distance -/

section
variable {d : ℕ} (P Q : KineticPoint d)

/-- The source kinetic quasi-distance is nonnegative. -/
theorem quasiDistance_nonneg : 0 ≤ quasiDistance P Q :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _)
    (PDE.vecEuclideanNorm_nonneg _))
    (Real.rpow_nonneg (le_max_of_le_left (PDE.vecEuclideanNorm_nonneg _)) _)

/-- The source maximum of the two transported displacements makes the distance symmetric. -/
theorem quasiDistance_symm :
    quasiDistance P Q = quasiDistance Q P := by
  unfold quasiDistance
  rw [abs_sub_comm, PDE.vecEuclideanNorm_sub_comm, max_comm]

/-- The source quasi-distance separates points, including in dimension zero. -/
theorem quasiDistance_eq_zero_iff :
    quasiDistance P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    let B := max
      (PDE.vecEuclideanNorm (Q.position - P.position - (Q.time - P.time) • P.velocity))
      (PDE.vecEuclideanNorm (P.position - Q.position - (P.time - Q.time) • Q.velocity))
    have hB : 0 ≤ B := le_max_of_le_left (PDE.vecEuclideanNorm_nonneg _)
    have hroot := Real.sqrt_nonneg |P.time - Q.time|
    have hvel := PDE.vecEuclideanNorm_nonneg (P.velocity - Q.velocity)
    have hrpow := Real.rpow_nonneg hB (1 / 3)
    change 0 ≤ Real.rpow B (1 / 3) at hrpow
    change Real.sqrt |P.time - Q.time| +
      PDE.vecEuclideanNorm (P.velocity - Q.velocity) + Real.rpow B (1 / 3) = 0 at h
    have hb0 : Real.rpow B (1 / 3) = 0 := by linarith
    have ht := sub_eq_zero.mp (abs_nonpos_iff.mp (Real.sqrt_eq_zero'.mp (by linarith)))
    have hxle := le_max_left
      (PDE.vecEuclideanNorm (Q.position - P.position - (Q.time - P.time) • P.velocity))
      (PDE.vecEuclideanNorm (P.position - Q.position - (P.time - Q.time) • Q.velocity))
    change _ ≤ B at hxle
    rw [(Real.rpow_eq_zero hB (by norm_num : (1 / 3 : ℝ) ≠ 0)).mp hb0, ht, sub_self, zero_smul, sub_zero] at hxle
    exact KineticPoint.ext ht (sub_eq_zero.mp (PDE.vecEuclideanNorm_eq_zero_iff.mp
      (le_antisymm hxle (PDE.vecEuclideanNorm_nonneg _)))).symm (sub_eq_zero.mp (PDE.vecEuclideanNorm_eq_zero_iff.mp (by linarith)))
  · rintro rfl
    simp [quasiDistance, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]

end

/-! # Weak Euclidean coordinate bounds characterize source-cylinder closure -/

/-- Every point satisfying the weak unit bounds is an explicit limit of interior points. -/
theorem mem_closure_unitCylinder_of_bounds {d} P
    (htlo : -1 ≤ P.time) (hthi : P.time ≤ 0)
    (hx : PDE.vecEuclideanNorm P.position ≤ 1)
    (hv : PDE.vecEuclideanNorm P.velocity ≤ 1) :
    P ∈ closure (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) := by
  let f : ℝ → KineticPoint d := fun e =>
    ⟨(1 - e) * P.time - e / 2, (1 - e) • P.position, (1 - e) • P.velocity⟩
  have hsub : f '' Ioo 0 1 ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 := by
    rintro Z ⟨e, he, rfl⟩
    have he1 := sub_pos.mpr he.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 - (1 : ℝ) ^ 2 < (1 - e) * P.time - e / 2
      norm_num only [one_pow, zero_sub]
      nlinarith only [mul_le_mul_of_nonneg_left htlo he1.le, he.1]
    · change (1 - e) * P.time - e / 2 < 0
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos he1.le hthi, he.1]
    · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mpr
      rw [sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos he1]
      nlinarith only [mul_le_mul_of_nonneg_left hv he1.le, he.1]
    · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
        (by norm_num : 0 < (1 : ℝ) ^ 3)).mpr
      change PDE.vecEuclideanNorm ((1 - e) • P.position - 0 -
        ((1 - e) * P.time - e / 2 - 0) • 0 - 0) < _
      rw [smul_zero, sub_zero, sub_zero, sub_zero, PDE.vecEuclideanNorm_smul,
        abs_of_pos he1]
      norm_num only [one_pow]
      nlinarith only [mul_le_mul_of_nonneg_left hx he1.le, he.1]
  have hp := closure_mono hsub
    ((KineticPoint.continuous_mk
      ((continuous_const.sub continuous_id).mul continuous_const |>.sub
        (continuous_id.div_const 2))
      ((continuous_const.sub continuous_id).smul continuous_const)
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn.image_closure (mem_image_of_mem f (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩)))
  simpa [f] using hp

/-- Weak physical time, position and velocity bounds imply cylinder-closure membership. -/
theorem mem_closure_backwardCylinder_of_bounds {d} (P0 P : KineticPoint d)
    {r} (hr : 0 < r) (htlo : -(r ^ 2) ≤ P.time - P0.time)
    (hthi : P.time - P0.time ≤ 0)
    (hx : PDE.vecEuclideanNorm (relativePosition P0 P) ≤ r ^ 3)
    (hv : PDE.vecEuclideanNorm (relativeVelocity P0 P) ≤ r) :
    P ∈ closure (backwardCylinder P0 r) := by
  have hc := (kineticAffineHomeomorph P0 r hr.ne').image_closure
    (backwardCylinder ⟨0, 0, 0⟩ 1)
  change _ = closure (kineticAffine P0 r '' _) at hc
  rw [kineticAffine_image_unitCylinder P0 hr] at hc
  rw [← hc]
  refine ⟨kineticAffineInverse P0 r P, ?_, kineticAffine_apply_inverse P0 hr.ne' P⟩
  apply mem_closure_unitCylinder_of_bounds
  · exact (le_div_iff₀ (pow_pos hr 2)).mpr (by simpa using htlo)
  · exact div_nonpos_of_nonpos_of_nonneg hthi (sq_nonneg r)
  · change PDE.vecEuclideanNorm ((r ^ 3)⁻¹ • relativePosition P0 P) ≤ 1
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
    bound
  · change PDE.vecEuclideanNorm (r⁻¹ • relativeVelocity P0 P) ≤ 1
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
    bound

/-! # Both endpoints lie in the closed backward cylinder at the later endpoint -/

/-- Time-ordered distinct points belong to the closed cylinder at their later endpoint. -/
theorem pair_mem_closed_later_cylinder {d}
    (P P' : KineticPoint d) (ht : P.time ≤ P'.time)
    (hpos : 0 < quasiDistance P P') :
    P ∈ closure (backwardCylinder P' (quasiDistance P P')) ∧
      P' ∈ closure (backwardCylinder P' (quasiDistance P P')) := by
  let A := max (PDE.vecEuclideanNorm (relativePosition P P'))
    (PDE.vecEuclideanNorm (relativePosition P' P))
  have hA : 0 ≤ A := (PDE.vecEuclideanNorm_nonneg _).trans (le_max_left _ _)
  have hs := Real.sqrt_nonneg |P.time - P'.time|
  have hv := PDE.vecEuclideanNorm_nonneg (relativeVelocity P' P)
  have hk := Real.rpow_nonneg hA (1 / 3)
  have hdef : quasiDistance P P' = Real.sqrt |P.time - P'.time| +
      PDE.vecEuclideanNorm (relativeVelocity P' P) + A ^ (1 / 3 : ℝ) := rfl
  have hsD : Real.sqrt |P.time - P'.time| ≤ quasiDistance P P' := by linarith
  have hkD : A ^ (1 / 3 : ℝ) ≤ quasiDistance P P' := by linarith
  have hAeq : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
    norm_num
  have htime : |P.time - P'.time| ≤ quasiDistance P P' ^ 2 := by
    have he := pow_le_pow_left₀ hs hsD 2
    rw [Real.sq_sqrt (abs_nonneg _)] at he
    exact he
  have hv : PDE.vecEuclideanNorm (relativeVelocity P' P) ≤ quasiDistance P P' := by linarith
  refine ⟨mem_closure_backwardCylinder_of_bounds P' P hpos ?_
    (sub_nonpos.mpr ht) (by
      have he := pow_le_pow_left₀ hk hkD 3
      grind) hv, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at htime
    linarith only [htime]
  · exact Covering.top_mem_closure_cylinder P' hpos
      (PDE.center_mem_euclideanBall _ hpos)

end HypoellipticAleksandrov.KineticAleksandrov.Holder
