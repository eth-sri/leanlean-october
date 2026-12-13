module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Hermite
import Mathlib.Tactic

/-! # Uniform Hermite bounds for forward-stack endpoints -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth

open Set

/-- The source acceleration coefficient depends only on the stack height. -/
def stackAcceleration (m : ℕ) : ℝ := 384*((m : ℝ)+2)+32

/-- A generous common native-coordinate bound for every stack path. -/
def stackPathBound (m : ℕ) : ℝ := 64*((m : ℝ)+2)

/-- Elementary absolute-value bounds for the four Hermite coefficients. -/
theorem hermite_unit_coefficients {z : ℝ} (hz : z ∈ Icc 0 1) :
    |3*z^2-2*z^3| ≤ 1 ∧ |z^3-z^2| ≤ 1 ∧
      |6*z-6*z^2| ≤ 6 ∧ |3*z^2-2*z| ≤ 5 := by
  have hz2 : z^2 ≤ z := by nlinarith only [hz.1, hz.2]
  have hz3 : z^3 ≤ z^2 := by nlinarith only [hz.1, hz.2, sq_nonneg z]
  have hc := pow_nonneg hz.1 3
  refine ⟨abs_le.mpr ⟨by linarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Source-relative position and velocity bounds for the unextended Hermite path. -/
theorem stack_hermite_bounds {d} {r T} (hr : 0 < r) (m : ℕ)
    (hTlo : r^2/8 ≤ T) (hThi : T ≤ ((m : ℝ)+1)*r^2)
    (x0 v0 x1 v1 : PDE.Vec d)
    (hx : PDE.vecEuclideanNorm (x1-x0-T • v0) ≤ (m+2)*r^3)
    (hv : PDE.vecEuclideanNorm (v1-v0) ≤ r) {s} (hs : s ∈ Icc 0 T) :
    PDE.vecEuclideanNorm (hermitePosition T x0 v0 x1 v1 s-x0-s • v0) ≤
      stackPathBound m*r^3 ∧
    PDE.vecEuclideanNorm (hermiteVelocity T x0 v0 x1 v1 s-v0) ≤ stackPathBound m*r := by
  have hT := (by positivity : 0 < r^2/8).trans_le hTlo
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hermite_unit_coefficients
    ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  constructor
  · rw [hermitePosition_eq hT.ne']
    have heq : x0+s • v0+(3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
        (T*((s/T)^3-(s/T)^2)) • (v1-v0)-x0-s • v0 =
        (3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
          (T*((s/T)^3-(s/T)^2)) • (v1-v0) := by abel
    rw [heq]
    have hsum := PDE.vecEuclideanNorm_add_le
      ((3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0))
      ((T*((s/T)^3-(s/T)^2)) • (v1-v0))
    rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul,
      abs_mul, abs_of_pos hT] at hsum
    unfold stackPathBound
    nlinarith only [hsum, mul_le_mul hc₁ hx (PDE.vecEuclideanNorm_nonneg _) (by norm_num), mul_le_mul_of_nonneg_left
      (mul_le_mul hc₂ hv (PDE.vecEuclideanNorm_nonneg _) (by norm_num)) hT.le, mul_le_mul_of_nonneg_right hThi hr.le, hn, pow_pos hr 3]
  · change PDE.vecEuclideanNorm
      (v0+((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0)+
        (3*(s/T)^2-2*(s/T)) • (v1-v0)-v0) ≤ _
    rw [add_assoc, add_sub_cancel_left]
    have hsum := PDE.vecEuclideanNorm_add_le
      (((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0))
      ((3*(s/T)^2-2*(s/T)) • (v1-v0))
    rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, abs_div,
      abs_of_pos hT] at hsum
    have h₁ : |6*(s/T)-6*(s/T)^2|/T*PDE.vecEuclideanNorm (x1-x0-T • v0) ≤
        (6/(r^2/8))*(((m : ℝ)+2)*r^3) := by
      apply mul_le_mul
      · bound
      · exact hx
      · exact PDE.vecEuclideanNorm_nonneg _
      · positivity
    have heq : (6/(r^2/8))*(((m : ℝ)+2)*r^3) = 48*((m : ℝ)+2)*r := by
      field_simp
      ring
    rw [heq] at h₁
    unfold stackPathBound
    nlinarith only [hsum, h₁, (mul_le_mul hc₄ hv (PDE.vecEuclideanNorm_nonneg _) (by norm_num)), hn, hr]

/-! # Source corridor coordinates and the fixed stack comparison region -/

section
variable {d : ℕ}

/-- The cap-center start time in physical coordinates. -/
def stackStartTime (P0 : KineticPoint d) (r : ℝ) : ℝ := P0.time-3*r^2/16

/-- The cap-center start position in physical coordinates. -/
def stackStartPosition (P0 : KineticPoint d) (r : ℝ) : PDE.Vec d :=
  P0.position-(3*r^2/16) • P0.velocity

/-- Travel duration from the cap-center start to a prescribed stack endpoint. -/
def stackTravelTime (P0 P : KineticPoint d) (r : ℝ) : ℝ :=
  P.time-stackStartTime P0 r

end

/-- The fixed source comparison box for a chosen stack height. -/
def stackComparisonRegion (d m : ℕ) : Set (KineticPoint d) :=
  {P | -2 < P.time ∧ P.time < (m : ℝ)+1 ∧
    PDE.vecEuclideanNorm P.position < stackPathBound m+1 ∧
    PDE.vecEuclideanNorm P.velocity < stackPathBound m+1}

section
variable {d : ℕ} (P0 Z : KineticPoint d) {r : ℝ}

/-- Affine-image membership is inverse-coordinate membership. -/
theorem mem_kineticAffine_image_iff
    (hr : r ≠ 0) S :
    Z ∈ kineticAffine P0 r '' S ↔ kineticAffineInverse P0 r Z ∈ S := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rwa [kineticAffineInverse_apply]
  · intro h
    exact ⟨kineticAffineInverse P0 r Z, h, kineticAffine_apply_inverse P0 hr Z⟩

section
variable (hr : 0 < r)
include hr

/-- Native position norm in inverse affine coordinates. -/
theorem inverse_position_norm :
    PDE.vecEuclideanNorm (kineticAffineInverse P0 r Z).position =
      PDE.vecEuclideanNorm (relativePosition P0 Z)/r^3 := by
  change PDE.vecEuclideanNorm ((r^3)⁻¹ • relativePosition P0 Z) = _
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
  ring

/-- Native velocity norm in inverse affine coordinates. -/
theorem inverse_velocity_norm :
    PDE.vecEuclideanNorm (kineticAffineInverse P0 r Z).velocity =
      PDE.vecEuclideanNorm (Z.velocity-P0.velocity)/r := by
  change PDE.vecEuclideanNorm (r⁻¹ • (Z.velocity-P0.velocity)) = _
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
  ring

end

end

/-- Travel duration and displacement mismatches supplied by a source stack endpoint. -/
theorem stack_endpoint_data {d} (P0 P : KineticPoint d) {r} (hr : 0 < r)
    m (hP : P ∈ forwardStack P0 r m) :
    r^2/8 ≤ stackTravelTime P0 P r ∧
      stackTravelTime P0 P r ≤ (m+1)*r^2 ∧
      PDE.vecEuclideanNorm (P.position-stackStartPosition P0 r-
        stackTravelTime P0 P r • P0.velocity) ≤ (m+2)*r^3 ∧
      PDE.vecEuclideanNorm (P.velocity-P0.velocity) ≤ r := by
  have hs := sq_pos_of_pos hr
  have hx := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity : 0 < (m+2 : ℕ)*r^3)).mp hP.2.2.2
  rw [sub_zero] at hx
  have heq : P.position-stackStartPosition P0 r-stackTravelTime P0 P r • P0.velocity =
      relativePosition P0 P := by
    ext i
    simp only [stackStartPosition, stackTravelTime, stackStartTime, relativePosition,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hP.2.2.1).le⟩
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.1, hs]
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.2.1, hs]
  · rw [heq]
    push_cast at hx
    exact hx.le

/-! # Tangent-extended Hermite paths with uniform stack bounds -/

section
variable {d : ℕ}

/-- Increasing the acceleration bound preserves a skeleton. -/
theorem skeleton_mono_bound {x v : ℝ → PDE.Vec d} {H K a b}
    (hx : IsSkeleton x v H a b) (hHK : H ≤ K) : IsSkeleton x v K a b :=
  ⟨hx.1, hx.2.1, fun s hs t ht => (hx.2.2 s hs t ht).trans
    (mul_le_mul_of_nonneg_right hHK (abs_nonneg _))⟩

/-- The cap-center free-transport displacement equals the path displacement. -/
theorem stack_relative_path P0 r s
    (z : PDE.Vec d) :
    z-P0.position-(stackStartTime P0 r+s-P0.time) • P0.velocity =
      z-stackStartPosition P0 r-s • P0.velocity := by
  ext i
  simp only [stackStartTime, stackStartPosition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A stack endpoint admits a tangent-extended skeleton with uniform path bounds. -/
theorem exists_stack_path P0 P {r} (hr : 0 < r)
    m (hP : P ∈ forwardStack P0 r m) :
    ∃ x v : ℝ → PDE.Vec d,
      IsSkeleton x v (stackAcceleration m/r) (-(r^2/32)) (stackTravelTime P0 P r) ∧
      x 0 = stackStartPosition P0 r ∧ v 0 = P0.velocity ∧
      x (stackTravelTime P0 P r) = P.position ∧
      v (stackTravelTime P0 P r) = P.velocity ∧
      (∀ s ≤ 0, x s = stackStartPosition P0 r+s • P0.velocity ∧ v s = P0.velocity) ∧
      (∀ s ∈ Icc (-(r^2/32)) (stackTravelTime P0 P r),
        PDE.vecEuclideanNorm (x s-stackStartPosition P0 r-s • P0.velocity) ≤
          stackPathBound m*r^3 ∧
        PDE.vecEuclideanNorm (v s-P0.velocity) ≤ stackPathBound m*r) := by
  obtain ⟨hlo, hhi, hpos, hvel⟩ := stack_endpoint_data P0 P hr m hP
  let T := stackTravelTime P0 P r
  have hT := lt_of_lt_of_le (by positivity) hlo
  let xh := hermitePosition T (stackStartPosition P0 r) P0.velocity P.position P.velocity
  let vh := hermiteVelocity T (stackStartPosition P0 r) P0.velocity P.position P.velocity
  have hsk : IsSkeleton xh vh (6*PDE.vecEuclideanNorm
    (P.position-stackStartPosition P0 r-T • P0.velocity)/T^2+
    4*PDE.vecEuclideanNorm (P.velocity-P0.velocity)/T) 0 T := hermite_isSkeleton hT _ _ _ _
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft s (hs : s ≤ 0) :
      x s = stackStartPosition P0 r+s • P0.velocity ∧ v s = P0.velocity := by
    constructor
    · dsimp [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp [xh, vh, hermitePosition_zero, hermiteVelocity_zero]
    · dsimp [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  refine ⟨x, v, skeleton_mono_bound
    (extendPosition_isSkeleton hT.le (by
      have hn₁ := PDE.vecEuclideanNorm_nonneg
        (P.position-stackStartPosition P0 r-T • P0.velocity)
      have hn₂ := PDE.vecEuclideanNorm_nonneg (P.velocity-P0.velocity)
      positivity) hsk _ _)
    (by
      have heq : 6*(((m : ℝ)+2)*r^3)/(r^2/8)^2+4*r/(r^2/8) = stackAcceleration m/r := by
        unfold stackAcceleration
        field_simp
        ring
      rw [← heq]
      refine add_le_add ?_ (by gcongr)
      gcongr),
    by simpa using (hleft 0 le_rfl).1, (hleft 0 le_rfl).2, ?_, ?_, hleft, ?_⟩
  · dsimp [x]
    rw [extendPosition_eq hT.le hsk (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  · dsimp [v]
    rw [extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  · intro s hs
    by_cases h : s ≤ 0
    · rw [(hleft s h).1, (hleft s h).2]
      simp
      rw [PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      constructor <;> dsimp [stackPathBound] <;> positivity
    · have hs' : s ∈ Icc 0 T := ⟨(not_le.mp h).le, hs.2⟩
      dsimp [x, v]
      rw [extendPosition_eq hT.le hsk hs', extendVelocity_eq vh hT.le hs']
      exact stack_hermite_bounds hr m hlo hhi _ _ _ _ hpos hvel hs'

end

/-! # Strict cap margins and uniform comparison-box containment -/

/-- The initial tangent corridor lies in the source cap with strict spatial margins. -/
theorem initial_corridor_subset_cap {d} P0 {r}
    (hr : 0 < r) x v
    (hleft : ∀ s ≤ 0, x s = stackStartPosition P0 r+s • P0.velocity ∧
      v s = P0.velocity) :
    corridor (stackStartTime P0 r) (-(r^2/32)) 0 (r^3/(2*8^3)) (r/16) x v ⊆
      kineticAffine P0 r '' cap d := by
  intro Z hZ
  apply (mem_kineticAffine_image_iff P0 Z hr.ne' _).mpr
  have hl := hleft _ hZ.1.2
  have hrel : relativePosition P0 Z = Z.position-x (Z.time-stackStartTime P0 r) := by
    rw [hl.1]
    ext i
    simp only [relativePosition, stackStartTime, stackStartPosition, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsq := pow_pos hr 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hsq).mpr
    have := hZ.1.1
    dsimp [stackStartTime] at this
    nlinarith
  · apply (div_lt_iff₀ hsq).mpr
    have := hZ.1.2
    dsimp [stackStartTime] at this
    nlinarith
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
    rw [sub_zero, inverse_position_norm P0 Z hr, hrel]
    apply (div_lt_iff₀ (pow_pos hr 3)).mpr
    have := hZ.2.1
    norm_num at *
    nlinarith
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
    rw [sub_zero, inverse_velocity_norm P0 Z hr]
    apply (div_lt_iff₀ hr).mpr
    have hv := hZ.2.2
    rw [hl.2] at hv
    linarith

/-! # Topology and reference closures of the fixed stack comparison box -/

/-- The uniform path constant exceeds the source's required minimum. -/
theorem stackPathBound_large m : m+3 ≤ stackPathBound m := by
  dsimp [stackPathBound]
  bound

section
variable (d m : ℕ)

/-- Weak endpoint inequalities hold throughout the unit-stack closure. -/
theorem closure_unitStack_bounds :
    closure (forwardStack (⟨0,0,0⟩ : KineticPoint d) 1 m) ⊆
      {P | 0 ≤ P.time ∧ P.time ≤ m ∧
        PDE.vecEuclideanNorm P.position ≤ m+2 ∧
        PDE.vecEuclideanNorm P.velocity ≤ 1} := by
  apply closure_minimal
  · intro P hP
    change 0 < P.time-0 ∧ _ at hP
    simp only [sub_zero, one_pow, mul_one] at hP
    have hx := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity : 0 < ((m+2 : ℕ) : ℝ))).mp
      hP.2.2.2
    have hv := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hP.2.2.1
    simp only [relativePosition, sub_zero, smul_zero] at hx hv
    push_cast at hx
    grind
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (PDE.continuous_vecEuclideanNorm.comp continuous_position)
          continuous_const).inter
          (isClosed_le (PDE.continuous_vecEuclideanNorm.comp continuous_velocity)
            continuous_const)))

end

/-! # Source stack corridors for the common growth-lemma witnesses

The comparison region depends only on dimension and stack height. The path is Hermite
on the travel interval and tangent before its initial time, as in the companion paper.
-/

/-- Exact source cap and comparison-region corridors for every stack endpoint. -/
theorem exists_stack_corridors {d} P0 P {r} (hr : 0 < r)
    m (hP : P ∈ forwardStack P0 r m) :
    ∃ x v,
      IsSkeleton x v ((384*(m+2)+32)/r)
        (-(r^2/32)) (P.time-stackStartTime P0 r) ∧
      x 0 = stackStartPosition P0 r ∧ v 0 = P0.velocity ∧
      x (P.time-stackStartTime P0 r) = P.position ∧
      v (P.time-stackStartTime P0 r) = P.velocity ∧
      r^2/8 ≤ P.time-stackStartTime P0 r ∧
      P.time-stackStartTime P0 r ≤ (m+1)*r^2 ∧
      corridor (stackStartTime P0 r) (-(r^2/32)) 0 (r^3/(2*8^3)) (r/16) x v ⊆
        kineticAffine P0 r '' cap d ∧
      corridor (stackStartTime P0 r) (-(r^2/32)) (P.time-stackStartTime P0 r)
        (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
  obtain ⟨hlo, hhi, -, -⟩ := stack_endpoint_data P0 P hr m hP
  obtain ⟨x, v, hsk, hx0, hv0, hxT, hvT, hleft, hb⟩ := exists_stack_path P0 P hr m hP
  have full_corridor_subset_comparison :
    corridor (stackStartTime P0 r) (-(r^2/32)) (stackTravelTime P0 P r)
    (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
    intro Z hZ
    apply (mem_kineticAffine_image_iff P0 Z hr.ne' _).mpr
    have hsq := pow_pos hr 2
    have hcube := pow_pos hr 3
    obtain ⟨hx, hv⟩ := hb _ hZ.1
    have hrel : relativePosition P0 Z =
        Z.position-x (Z.time-stackStartTime P0 r)+
          (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
            (Z.time-stackStartTime P0 r) • P0.velocity) := by
      rw [← stack_relative_path]
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hn := PDE.vecEuclideanNorm_add_le
      (Z.position-x (Z.time-stackStartTime P0 r))
      (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
        (Z.time-stackStartTime P0 r) • P0.velocity)
    rw [← hrel] at hn
    have hvn := PDE.vecEuclideanNorm_add_le
      (Z.velocity-v (Z.time-stackStartTime P0 r))
      (v (Z.time-stackStartTime P0 r)-P0.velocity)
    rw [sub_add_sub_cancel] at hvn
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (lt_div_iff₀ hsq).mpr
      have := hZ.1.1
      dsimp [stackStartTime] at this
      nlinarith
    · apply (div_lt_iff₀ hsq).mpr
      have := hZ.1.2
      dsimp [stackStartTime] at this
      nlinarith
    · rw [inverse_position_norm P0 Z hr]
      apply (div_lt_iff₀ hcube).mpr
      have := hZ.2.1
      norm_num at this
      linarith
    · rw [inverse_velocity_norm P0 Z hr]
      apply (div_lt_iff₀ hr).mpr
      have := hZ.2.2
      linarith
  exact ⟨x, v, hsk, hx0, hv0, hxT, hvT, hlo, hhi,
    initial_corridor_subset_cap P0 hr x v hleft,
    full_corridor_subset_comparison⟩

/-- The same fixed comparison region encloses both reference closures. -/
theorem stackComparisonRegion_geometry d m :
    IsOpen (stackComparisonRegion d m) ∧ Bornology.IsBounded (stackComparisonRegion d m) ∧
      closure (backwardCylinder ⟨0,0,0⟩ 1) ⊆ stackComparisonRegion d m ∧
      closure (forwardStack ⟨0,0,0⟩ 1 m) ⊆
        stackComparisonRegion d m :=
  ⟨(isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_lt (PDE.continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter
        (isOpen_lt (PDE.continuous_vecEuclideanNorm.comp continuous_velocity)
          continuous_const))), by
      let E := KineticPoint.equivProd d ⁻¹'
        (Icc (-2 : ℝ) (m+1) ×ˢ
          (PDE.euclideanClosedBall (0 : PDE.Vec d) (stackPathBound m+1) ×ˢ
            PDE.euclideanClosedBall (0 : PDE.Vec d) (stackPathBound m+1)))
      have hL : 0 ≤ stackPathBound m+1 := by dsimp [stackPathBound]; positivity
      have hc : IsCompact E := (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
        (isCompact_Icc.prod ((PDE.isCompact_euclideanClosedBall _ hL).prod
          (PDE.isCompact_euclideanClosedBall _ hL)))
      apply hc.isBounded.subset
      intro P hP
      refine ⟨⟨hP.1.le, hP.2.1.le⟩, ?_, ?_⟩
      · apply (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
        change PDE.vecEuclideanNorm (P.position-0) ≤ _
        simpa using hP.2.2.1.le
      · apply (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
        change PDE.vecEuclideanNorm (P.velocity-0) ≤ _
        simpa using hP.2.2.2.le,
    by
      intro P hP
      have hb := Covering.closure_cylinder_bounds ⟨0,0,0⟩ 1 hP
      simp only [relativePosition, sub_zero, smul_zero, one_pow, zero_sub] at hb
      have hx := PDE.vecEuclideanNorm_sq P.position
      have hv := PDE.vecEuclideanNorm_sq P.velocity
      have hxn := PDE.vecEuclideanNorm_nonneg P.position
      have hL := stackPathBound_large m
      refine ⟨by linarith [hb.1], by linarith [hb.2.1], ?_, ?_⟩ <;>
        nlinarith [hb.2.2.1, hb.2.2.2], (by
        intro P hP
        have hb := closure_unitStack_bounds d m hP
        have hL := stackPathBound_large m
        exact ⟨by linarith [hb.1], by linarith [hb.2.1],
          by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩)⟩

/-! # Additional lower-time buffer in the source reference set

The author-buffer replaces the false strict bound -(m+4) by -(m+5).
Its physical image is kept inside the original comparison cylinder by a smaller scale.
-/

/-- The author-reference box with one extra unit of lower-time buffer. -/
def referenceRegion (d m : ℕ) (L : ℝ) : Set (KineticPoint d) :=
  {P | -((m : ℝ) + 5) < P.time ∧ P.time < 0 ∧
    PDE.vecEuclideanNorm P.position < L ∧ PDE.vecEuclideanNorm P.velocity < L}

/-- A sufficiently small scale places the buffered reference set inside the unit cylinder. -/
theorem referenceRegion_scaled_subset_unit (d m : ℕ) {L eps}
    (heps : 0 < eps) (heps1 : eps ≤ 1) (ht : eps * ((m : ℝ) + 5) < 1)
    (hspace : eps * L < 1) :
    kineticAffine ⟨0, 0, 0⟩ eps '' referenceRegion d m L ⊆
      backwardCylinder ⟨0, 0, 0⟩ 1 := by
  have heps2 : eps ^ 2 ≤ eps := by nlinarith only [heps.le, heps1]
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨hlo, hhi, hx, hv⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ < 0 + eps ^ 2 * P.time
    norm_num only [one_pow, zero_sub, zero_add]
    linarith only [mul_lt_mul_of_pos_left hlo (pow_pos heps 2), (mul_le_mul_of_nonneg_right heps2 (by positivity)).trans_lt ht]
  · simpa using mul_neg_of_pos_of_neg (pow_pos heps 2) hhi
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1)).mpr
    change PDE.vecEuclideanNorm (0 + eps • P.velocity - 0) < 1
    rw [zero_add, sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos heps]
    exact (mul_lt_mul_of_pos_left hv heps).trans hspace
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by norm_num : (0 : ℝ) < 1 ^ 3)).mpr
    have hrel : relativePosition ⟨0, 0, 0⟩
        (kineticAffine ⟨0, 0, 0⟩ eps P) = eps ^ 3 • P.position := by simp
    rw [hrel, sub_zero, PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos heps 3)]
    norm_num only [one_pow]
    refine ((mul_le_mul_of_nonneg_right ?_ (PDE.vecEuclideanNorm_nonneg P.position)).trans_lt
      (mul_lt_mul_of_pos_left hx heps)).trans hspace
    nlinarith only [mul_le_mul_of_nonneg_right heps2 heps.le, heps2]

/-- Every finite positive spatial bound admits a scale preserving the unit domain. -/
theorem exists_buffered_reference_scale d m {L} (hL : 0 < L) :
    ∃ eps, 0 < eps ∧ eps < 1 ∧
      kineticAffine ⟨0, 0, 0⟩ eps '' referenceRegion d m L ⊆
        backwardCylinder ⟨0, 0, 0⟩ 1 := by
  let D := 2 * ((m : ℝ) + 5 + L + 1)
  let eps := D⁻¹
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hD : 0 < D := by linarith only [hm, hL]
  have heps := inv_pos.mpr hD
  have heq := inv_mul_cancel₀ hD.ne'
  have hD1 : 1 < D := by linarith only [hm, hL]
  have heps1 := by
    have he := mul_lt_mul_of_pos_left hD1 heps
    rw [mul_one, heq] at he
    exact he
  refine ⟨eps, heps, heps1,
    referenceRegion_scaled_subset_unit d m heps heps1.le ?_ (by
      refine (mul_lt_mul_of_pos_left ?_ heps).trans_eq heq
      linarith)⟩
  refine (mul_lt_mul_of_pos_left ?_ heps).trans_eq heq
  linarith

/-! # Literal sampling cylinder and topology of the buffered reference box -/

/-- The source's reference sampling center before its small dilation. -/
def samplingCenter (d m : ℕ) : KineticPoint d := ⟨-((m : ℝ) + 2), 0, 0⟩

/-- The source's reference sampling cylinder before its small dilation. -/
def samplingCylinder (d m : ℕ) : Set (KineticPoint d) :=
  backwardCylinder (samplingCenter d m) 1

/-- The buffered reference region is open in physical coordinates. -/
theorem isOpen_referenceRegion d m L : IsOpen (referenceRegion d m L) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_lt (PDE.continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter
        (isOpen_lt (PDE.continuous_vecEuclideanNorm.comp continuous_velocity)
          continuous_const)))

/-- A finite rectangular envelope bounds the reference region. -/
theorem isBounded_referenceRegion d m {L} (hL : 0 ≤ L) :
    Bornology.IsBounded (referenceRegion d m L) := by
  let E := KineticPoint.equivProd d ⁻¹'
    (Icc (-((m : ℝ) + 5)) 0 ×ˢ
      (PDE.euclideanClosedBall (0 : PDE.Vec d) L ×ˢ
        PDE.euclideanClosedBall (0 : PDE.Vec d) L))
  have hc : IsCompact E := (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
    (isCompact_Icc.prod ((PDE.isCompact_euclideanClosedBall _ hL).prod
      (PDE.isCompact_euclideanClosedBall _ hL)))
  apply hc.isBounded.subset
  intro P hP
  refine ⟨⟨hP.1.le, hP.2.1.le⟩, ?_, ?_⟩
  · apply (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change PDE.vecEuclideanNorm (P.position - 0) ≤ L
    simpa using hP.2.2.1.le
  · apply (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change PDE.vecEuclideanNorm (P.velocity - 0) ≤ L
    simpa using hP.2.2.2.le

/-- Sampling closure coordinates have the exact unit Euclidean bounds. -/
theorem sampling_closure_bounds d m P
    (hP : P ∈ closure (samplingCylinder d m)) :
    -(m + 3) ≤ P.time ∧ P.time ≤ -(m + 2) ∧
      PDE.vecEuclideanNorm P.position ≤ 1 ∧ PDE.vecEuclideanNorm P.velocity ≤ 1 := by
  have hb := Covering.closure_cylinder_bounds (samplingCenter d m) 1 hP
  simp only [samplingCenter, relativePosition, sub_zero, smul_zero, one_pow] at hb
  refine ⟨by linarith only [hb.1], hb.2.1, ?_, ?_⟩
  · nlinarith only [PDE.vecEuclideanNorm_nonneg P.position, PDE.vecEuclideanNorm_sq P.position, hb.2.2.2]
  · nlinarith only [PDE.vecEuclideanNorm_nonneg P.velocity, PDE.vecEuclideanNorm_sq P.velocity, hb.2.2.1]

/-- The added time buffer strictly encloses the entire sampling-cylinder closure. -/
theorem sampling_closure_subset_reference d m {L} (hL : 1 < L) :
    closure (samplingCylinder d m) ⊆ referenceRegion d m L := by
  intro P hP
  obtain ⟨htlo, htup, hx, hv⟩ := sampling_closure_bounds d m P hP
  exact ⟨by linarith only [htlo], by linarith,
    hx.trans_lt hL, hv.trans_lt hL⟩

/-! # Center and radius bounds for cylinders in the reference sampling cylinder -/

/-! # Exact source acceleration and generous uniform bounds for reference Hermite paths -/

/-- The reference endpoint estimates use the Euclidean triangle inequality for differences. -/
theorem reference_norm_sub_le {d} (x y : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - y) ≤ PDE.vecEuclideanNorm x + PDE.vecEuclideanNorm y := by
  rw [sub_eq_add_neg]
  simpa [PDE.vecEuclideanNorm_neg] using PDE.vecEuclideanNorm_add_le x (-y)

/-- A fixed finite spatial reference bound, chosen before the physical scale. -/
def referenceBound (m : ℕ) : ℝ := 16 * stackPathBound m + (m : ℝ) + 20

/-- Reference endpoints give the source travel-time and Hermite displacement bounds. -/
theorem reference_endpoint_bounds {d} m S P
    (hS : S ∈ closure (samplingCylinder d m))
    (hP : P ∈ backwardCylinder ⟨0, 0, 0⟩ 1) :
    m + 1 ≤ P.time - S.time ∧ P.time - S.time ≤ m + 3 ∧
      PDE.vecEuclideanNorm (P.position - S.position - (P.time - S.time) • S.velocity) ≤
        m + 5 ∧ PDE.vecEuclideanNorm (P.velocity - S.velocity) ≤ 2 := by
  obtain ⟨hstlo, hstup, hsx, hsv⟩ := sampling_closure_bounds d m S hS
  have hpv := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1)).mp hP.2.2.1
  have hpx := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1 ^ 3)).mp hP.2.2.2
  simp only [relativePosition, sub_zero, smul_zero, one_pow] at hpx hpv
  have hptlo := by simpa using hP.1
  have hThi : P.time - S.time ≤ (m : ℝ) + 3 := by linarith only [hP.2.1, hstlo]
  have hT : 0 ≤ P.time - S.time := by linarith
  refine ⟨(by linarith), hThi, ?_, ?_⟩
  · apply (reference_norm_sub_le _ _).trans
    rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg hT]
    linarith only [reference_norm_sub_le P.position S.position, hpx, hsx, mul_le_mul_of_nonneg_left hsv hT, hThi]
  · linarith only [reference_norm_sub_le P.velocity S.velocity, hpv, hsv]

/-- The reference Hermite acceleration has exactly the source upper bound. -/
theorem reference_hermite_acceleration {d} (m : ℕ) {T}
    (hTlo : (m : ℝ) + 1 ≤ T) (x0 v0 x1 v1 : PDE.Vec d)
    (hx : PDE.vecEuclideanNorm (x1 - x0 - T • v0) ≤ m + 5)
    (hv : PDE.vecEuclideanNorm (v1 - v0) ≤ 2) :
    6 * PDE.vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
      4 * PDE.vecEuclideanNorm (v1 - v0) / T ≤ 6 * (m + 5) + 8 := by
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hT2 : 1 ≤ T ^ 2 := by nlinarith only [hT]
  refine add_le_add ?_ (by
    apply (div_le_iff₀ hT0).mpr
    linarith)
  apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hT2
    (show 0 ≤ 6 * ((m : ℝ) + 5) by positivity), hx]

/-! # Constructed Hermite and tangent corridors in the buffered reference region -/

/-! # Every local stack comparison region lies in the same buffered reference box -/

/-- All subcylinder comparison boxes share the same reference region. -/
theorem sampling_comparison_image_subset {d} m P {r}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ samplingCylinder d m) :
    kineticAffine P r '' stackComparisonRegion d m ⊆ referenceRegion d m (referenceBound m) := by
  obtain ⟨hr1, htlo, htup, hx, hv⟩ :
    r ≤ 1 ∧ -(m + 3) ≤ P.time ∧ P.time ≤ -(m + 2) ∧
    PDE.vecEuclideanNorm P.position ≤ 1 ∧ PDE.vecEuclideanNorm P.velocity ≤ 1 := by
    have hb := sampling_closure_bounds d m P (closure_mono hsub
      (Covering.top_mem_closure_cylinder P hr (PDE.center_mem_euclideanBall _ hr)))
    have hr2 : r ^ 2 ≤ 1 := by linarith only [(sampling_closure_bounds d m _
      (closure_mono hsub (by
          let f : ℝ → KineticPoint d := fun t =>
            ⟨t, P.position + (t - P.time) • P.velocity, P.velocity⟩
          have hsub : f '' Ioo (P.time - r ^ 2) P.time ⊆ backwardCylinder P r := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨ht.1, ht.2, PDE.center_mem_euclideanBall _ hr, ?_⟩
            have heq : relativePosition P (f t) = 0 := by
              ext i
              simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
                Pi.zero_apply, smul_eq_mul]
              ring
            rw [heq]
            exact PDE.center_mem_euclideanBall 0 (pow_pos hr 3)
          have h := closure_mono hsub
            ((KineticPoint.continuous_mk continuous_id
              (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
              continuous_const).continuousOn.image_closure (mem_image_of_mem f (by
              rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
              exact ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩)))
          simpa [f] using h))).1, hb.2.1]
    exact ⟨by nlinarith only [hr2, hr], hb⟩
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr, hr1]
  have hr3 : r ^ 3 ≤ 1 := by
    bound
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨hytlo, hytup, hyx, hyv⟩ := hY
  have hytime : |Y.time| ≤ (m : ℝ) + 3 := abs_le.mpr ⟨by linarith, by linarith only [hytup]⟩
  have hyxscaled := by
    simpa using mul_le_mul hr3 hyx.le (PDE.vecEuclideanNorm_nonneg _) (by norm_num)
  have hyvscaled := by
    simpa using mul_le_mul hr1 hyv.le (PDE.vecEuclideanNorm_nonneg _) (by norm_num)
  have htimescaled := by
    simpa using mul_le_mul hr2 hytime (abs_nonneg _) (by norm_num)
  have htransport : PDE.vecEuclideanNorm ((r ^ 2 * Y.time) • P.velocity) ≤ (m : ℝ) + 3 := by
    rw [PDE.vecEuclideanNorm_smul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have he := mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg r) (abs_nonneg Y.time))
    exact he.trans (by simpa using htimescaled)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ < P.time + r ^ 2 * Y.time
    linarith only [mul_lt_mul_of_pos_left hytlo (sq_pos_of_pos hr), hr2, htlo]
  · change P.time + r ^ 2 * Y.time < 0
    linarith only [htup, mul_le_mul_of_nonneg_left hytup.le (sq_nonneg r), mul_le_mul_of_nonneg_right hr2 (show 0 ≤ (m : ℝ) + 1 by positivity)]
  · change PDE.vecEuclideanNorm
        (P.position + r ^ 3 • Y.position + (r ^ 2 * Y.time) • P.velocity) < referenceBound m
    have he' := PDE.vecEuclideanNorm_add_le P.position (r ^ 3 • Y.position)
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3)] at he'
    dsimp [referenceBound]
    linarith only [PDE.vecEuclideanNorm_add_le
      (P.position + r ^ 3 • Y.position) ((r ^ 2 * Y.time) • P.velocity), he', hx, hyxscaled, htransport, hB]
  · change PDE.vecEuclideanNorm (P.velocity + r • Y.velocity) < referenceBound m
    have he := PDE.vecEuclideanNorm_add_le P.velocity (r • Y.velocity)
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos hr] at he
    dsimp [referenceBound]
    linarith

/-! # One buffered reference region and one scale for every growth-lemma consumer -/

/-- The reference bound strictly exceeds one. -/
theorem referenceBound_large m : 1 < referenceBound m := by
  have hb : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  unfold referenceBound
  linarith

/-- The target unit cylinder lies in the same reference region as the sampling closure. -/
theorem unitCylinder_subset_reference d m :
    backwardCylinder ⟨0, 0, 0⟩ 1 ⊆
      referenceRegion d m (referenceBound m) := by
  intro P hP
  have hL := referenceBound_large m
  have hpv := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1)).mp hP.2.2.1
  have hpx := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by norm_num : (0 : ℝ) < 1 ^ 3)).mp hP.2.2.2
  simp only [relativePosition, sub_zero, smul_zero, one_pow] at hpx hpv
  have htlo := by simpa using hP.1
  exact ⟨by linarith, hP.2.1, hpx.trans hL, hpv.trans hL⟩

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
