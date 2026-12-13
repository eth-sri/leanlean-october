module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Cap
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.MaximalSelection
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Real

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
open PDE
open Set

section
variable {c eta : ℝ} (hc : 0 < c) (hc1 : c < 1) (heta : 0 < eta) (heta1 : eta < 1)
include hc hc1 heta heta1

/-- Positive gain and threshold make the density factor strictly between zero and one. -/
theorem density_factor_pos_lt_one : 0 < 1-c*eta ∧ 1-c*eta < 1 := by
  constructor <;> nlinarith

/-- An integer height makes the ink-spots multiplier contractive. -/
theorem exists_contractive_stack_height :
    ∃ m : ℕ, 0 < m ∧ 0 < (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) ∧
      (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) < 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1-c*eta)/(c*eta))
  have hce := mul_pos hc heta
  have hf := density_factor_pos_lt_one hc hc1 heta heta1
  have hmpos := (div_pos hf.1 hce).trans hm
  have hmn : 0 < m := by exact_mod_cast hmpos
  refine ⟨m, hmn, mul_pos (div_pos (by linarith) hmpos) hf.1, ?_⟩
  have hmul := (div_lt_iff₀ hce).mp hm
  have heq : (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) =
      (((m : ℝ)+1)*(1-c*eta))/(m : ℝ) := by ring
  rw [heq]
  apply (div_lt_iff₀ hmpos).mpr
  nlinarith

end

/-- The source acceleration coefficient depends only on the stack height. -/
def stackAcceleration (m : ℕ) : ℝ := 384*((m : ℝ)+2)+32

/-- A generous common native-coordinate bound for every stack path. -/
def stackPathBound (m : ℕ) : ℝ := 64*((m : ℝ)+2)

/-- Uniform Euclidean acceleration bound for the source stack Hermite path. -/
theorem stack_hermite_acceleration {d : ℕ} {r T : ℝ} (hr : 0 < r)
    (m : ℕ) (hTlo : r^2/8 ≤ T) (x0 v0 x1 v1 : Vec d)
    (hx : vecEuclideanNorm (x1-x0-T • v0) ≤ ((m : ℝ)+2)*r^3)
    (hv : vecEuclideanNorm (v1-v0) ≤ r) :
    6*vecEuclideanNorm (x1-x0-T • v0)/T^2+
      4*vecEuclideanNorm (v1-v0)/T ≤ stackAcceleration m/r := by
  have hT : 0 < T := (by positivity : 0 < r^2/8).trans_le hTlo
  have hs : (r^2/8)^2 ≤ T^2 := by nlinarith
  have h₁ : 6*vecEuclideanNorm (x1-x0-T • v0)/T^2 ≤
      6*(((m : ℝ)+2)*r^3)/(r^2/8)^2 := by
    apply div_le_div₀ (by positivity) (by nlinarith only [hx]) (by positivity) hs
  have h₂ : 4*vecEuclideanNorm (v1-v0)/T ≤ 4*r/(r^2/8) := by
    apply div_le_div₀ (by positivity) (by nlinarith only [hv]) (by positivity) hTlo
  have heq : 6*(((m : ℝ)+2)*r^3)/(r^2/8)^2+4*r/(r^2/8) = stackAcceleration m/r := by
    unfold stackAcceleration
    field_simp
    ring
  rw [← heq]
  exact add_le_add h₁ h₂

/-- Elementary absolute-value bounds for the four Hermite coefficients. -/
theorem hermite_unit_coefficients {z : ℝ} (hz : z ∈ Icc 0 1) :
    |3*z^2-2*z^3| ≤ 1 ∧ |z^3-z^2| ≤ 1 ∧
      |6*z-6*z^2| ≤ 6 ∧ |3*z^2-2*z| ≤ 5 := by
  have hz2 : z^2 ≤ z := by nlinarith only [hz.1, hz.2]
  have hz3 : z^3 ≤ z^2 := by nlinarith only [hz.1, hz.2, sq_nonneg z]
  have hc := pow_nonneg hz.1 3
  have hpos : 0 ≤ 3*z^2-2*z^3 := by nlinarith
  have hupper : 3*z^2-2*z^3 ≤ 1 := by
    have h := mul_nonneg (sq_nonneg (1-z)) (by linarith only [hz.1] : 0 ≤ 1+2*z)
    nlinarith
  refine ⟨abs_le.mpr ⟨by linarith, hupper⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

section
variable {d : ℕ}

/-- Source-relative position and velocity bounds for the unextended Hermite path. -/
theorem stack_hermite_bounds {r T : ℝ} (hr : 0 < r) (m : ℕ)
    (hTlo : r^2/8 ≤ T) (hThi : T ≤ ((m : ℝ)+1)*r^2)
    (x0 v0 x1 v1 : Vec d)
    (hx : vecEuclideanNorm (x1-x0-T • v0) ≤ ((m : ℝ)+2)*r^3)
    (hv : vecEuclideanNorm (v1-v0) ≤ r) {s : ℝ} (hs : s ∈ Icc 0 T) :
    vecEuclideanNorm (hermitePosition T x0 v0 x1 v1 s-x0-s • v0) ≤
      stackPathBound m*r^3 ∧
    vecEuclideanNorm (hermiteVelocity T x0 v0 x1 v1 s-v0) ≤ stackPathBound m*r := by
  have hT : 0 < T := (by positivity : 0 < r^2/8).trans_le hTlo
  have hz : s/T ∈ Icc 0 1 := ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hermite_unit_coefficients hz
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  constructor
  · rw [hermitePosition_eq hT.ne']
    have heq : x0+s • v0+(3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
        (T*((s/T)^3-(s/T)^2)) • (v1-v0)-x0-s • v0 =
        (3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
          (T*((s/T)^3-(s/T)^2)) • (v1-v0) := by abel
    rw [heq]
    have hsum := vecEuclideanNorm_add_le
      ((3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0))
      ((T*((s/T)^3-(s/T)^2)) • (v1-v0))
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul,
      abs_mul, abs_of_pos hT] at hsum
    have h₁ := mul_le_mul hc₁ hx (vecEuclideanNorm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hc₂ hv (vecEuclideanNorm_nonneg _) (by norm_num)
    have h₂' := mul_le_mul_of_nonneg_left h₂ hT.le
    have ht := mul_le_mul_of_nonneg_right hThi hr.le
    unfold stackPathBound
    nlinarith
  · change vecEuclideanNorm
      (v0+((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0)+
        (3*(s/T)^2-2*(s/T)) • (v1-v0)-v0) ≤ stackPathBound m*r
    rw [add_assoc, add_sub_cancel_left]
    have hsum := vecEuclideanNorm_add_le
      (((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0))
      ((3*(s/T)^2-2*(s/T)) • (v1-v0))
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_div,
      abs_of_pos hT] at hsum
    have h₁ : (|6*(s/T)-6*(s/T)^2|/T)*vecEuclideanNorm (x1-x0-T • v0) ≤
        (6/(r^2/8))*(((m : ℝ)+2)*r^3) := by
      apply mul_le_mul
      · exact div_le_div₀ (by norm_num) hc₃ (by positivity) hTlo
      · exact hx
      · exact vecEuclideanNorm_nonneg _
      · positivity
    have h₂ := mul_le_mul hc₄ hv (vecEuclideanNorm_nonneg _) (by norm_num)
    have heq : (6/(r^2/8))*(((m : ℝ)+2)*r^3) = 48*((m : ℝ)+2)*r := by
      field_simp
      ring
    rw [heq] at h₁
    unfold stackPathBound
    nlinarith

/-- The cap-center start time in physical coordinates. -/
def stackStartTime (P0 : KineticPoint d) (r : ℝ) : ℝ := P0.time-3*r^2/16

/-- The cap-center start position in physical coordinates. -/
def stackStartPosition (P0 : KineticPoint d) (r : ℝ) : Vec d :=
  P0.position-(3*r^2/16) • P0.velocity

/-- Travel duration from the cap-center start to a prescribed stack endpoint. -/
def stackTravelTime (P0 P : KineticPoint d) (r : ℝ) : ℝ :=
  P.time-stackStartTime P0 r

end

/-- The fixed source comparison box for a chosen stack height. -/
def stackComparisonRegion (d m : ℕ) : Set (KineticPoint d) :=
  {P | -2 < P.time ∧ P.time < (m : ℝ)+1 ∧
    vecEuclideanNorm P.position < stackPathBound m+1 ∧
    vecEuclideanNorm P.velocity < stackPathBound m+1}

section
variable {d : ℕ}

/-- Affine-image membership is inverse-coordinate membership. -/
theorem mem_kineticAffine_image_iff (P0 Z : KineticPoint d) {r : ℝ}
    (hr : r ≠ 0) (S : Set (KineticPoint d)) :
    Z ∈ kineticAffine P0 r '' S ↔ kineticAffineInverse P0 r Z ∈ S := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rwa [kineticAffineInverse_apply P0 hr]
  · intro h
    exact ⟨kineticAffineInverse P0 r Z, h, kineticAffine_apply_inverse P0 hr Z⟩

/-- Native position norm in inverse affine coordinates. -/
theorem inverse_position_norm (P0 Z : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    vecEuclideanNorm (kineticAffineInverse P0 r Z).position =
      vecEuclideanNorm (relativePosition P0 Z)/r^3 := by
  change vecEuclideanNorm ((r^3)⁻¹ • relativePosition P0 Z) = _
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
  ring

/-- Native velocity norm in inverse affine coordinates. -/
theorem inverse_velocity_norm (P0 Z : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    vecEuclideanNorm (kineticAffineInverse P0 r Z).velocity =
      vecEuclideanNorm (Z.velocity-P0.velocity)/r := by
  change vecEuclideanNorm (r⁻¹ • (Z.velocity-P0.velocity)) = _
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
  ring

/-- Travel duration and displacement mismatches supplied by a source stack endpoint. -/
theorem stack_endpoint_data (P0 P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hP : P ∈ forwardStack P0 r m) :
    r^2/8 ≤ stackTravelTime P0 P r ∧
      stackTravelTime P0 P r ≤ ((m : ℝ)+1)*r^2 ∧
      vecEuclideanNorm (P.position-stackStartPosition P0 r-
        stackTravelTime P0 P r • P0.velocity) ≤ ((m : ℝ)+2)*r^3 ∧
      vecEuclideanNorm (P.velocity-P0.velocity) ≤ r := by
  have hs := sq_pos_of_pos hr
  have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hP.2.2.1
  have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity : 0 < ((m+2 : ℕ) : ℝ)*r^3)).mp hP.2.2.2
  rw [sub_zero] at hx
  have heq : P.position-stackStartPosition P0 r-stackTravelTime P0 P r • P0.velocity =
      relativePosition P0 P := by
    ext i
    simp only [stackStartPosition, stackTravelTime, stackStartTime, relativePosition,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, hv.le⟩
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.1, hs]
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.2.1, hs]
  · rw [heq]
    push_cast at hx
    exact hx.le

/-- Increasing the acceleration bound preserves a skeleton. -/
theorem skeleton_mono_bound {x v : ℝ → Vec d} {H K a b : ℝ}
    (hx : IsSkeleton x v H a b) (hHK : H ≤ K) : IsSkeleton x v K a b :=
  ⟨hx.1, hx.2.1, fun s hs t ht => (hx.2.2 s hs t ht).trans
    (mul_le_mul_of_nonneg_right hHK (abs_nonneg _))⟩

/-- The cap-center free-transport displacement equals the path displacement. -/
theorem stack_relative_path (P0 : KineticPoint d) (r s : ℝ)
    (z : Vec d) :
    z-P0.position-(stackStartTime P0 r+s-P0.time) • P0.velocity =
      z-stackStartPosition P0 r-s • P0.velocity := by
  ext i
  simp only [stackStartTime, stackStartPosition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A stack endpoint admits a tangent-extended skeleton with uniform path bounds. -/
theorem exists_stack_path (P0 P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hP : P ∈ forwardStack P0 r m) :
    ∃ x v : ℝ → Vec d,
      IsSkeleton x v (stackAcceleration m/r) (-(r^2/32)) (stackTravelTime P0 P r) ∧
      x 0 = stackStartPosition P0 r ∧ v 0 = P0.velocity ∧
      x (stackTravelTime P0 P r) = P.position ∧
      v (stackTravelTime P0 P r) = P.velocity ∧
      (∀ s ≤ 0, x s = stackStartPosition P0 r+s • P0.velocity ∧ v s = P0.velocity) ∧
      (∀ s ∈ Icc (-(r^2/32)) (stackTravelTime P0 P r),
        vecEuclideanNorm (x s-stackStartPosition P0 r-s • P0.velocity) ≤
          stackPathBound m*r^3 ∧
        vecEuclideanNorm (v s-P0.velocity) ≤ stackPathBound m*r) := by
  obtain ⟨hlo, hhi, hpos, hvel⟩ := stack_endpoint_data P0 P hr m hP
  let T := stackTravelTime P0 P r
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hlo
  let xh := hermitePosition T (stackStartPosition P0 r) P0.velocity P.position P.velocity
  let vh := hermiteVelocity T (stackStartPosition P0 r) P0.velocity P.position P.velocity
  let H := 6*vecEuclideanNorm
    (P.position-stackStartPosition P0 r-T • P0.velocity)/T^2+
    4*vecEuclideanNorm (P.velocity-P0.velocity)/T
  have hsk : IsSkeleton xh vh H 0 T := hermite_isSkeleton hT _ _ _ _
  have hH : 0 ≤ H := by
    have hn₁ := vecEuclideanNorm_nonneg
      (P.position-stackStartPosition P0 r-T • P0.velocity)
    have hn₂ := vecEuclideanNorm_nonneg (P.velocity-P0.velocity)
    dsimp [H]
    positivity
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft (s : ℝ) (hs : s ≤ 0) :
      x s = stackStartPosition P0 r+s • P0.velocity ∧ v s = P0.velocity := by
    constructor
    · dsimp [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp only [xh, vh, hermitePosition_zero, hermiteVelocity_zero, sub_zero]
    · dsimp [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  refine ⟨x, v, skeleton_mono_bound
    (extendPosition_isSkeleton hT.le hH hsk _ _)
    (stack_hermite_acceleration hr m hlo _ _ _ _ hpos hvel),
    (by simpa using (hleft 0 le_rfl).1), (hleft 0 le_rfl).2, ?_, ?_, hleft, ?_⟩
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
      rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
      constructor <;> dsimp [stackPathBound] <;> positivity
    · have hs' : s ∈ Icc 0 T := ⟨(not_le.mp h).le, hs.2⟩
      dsimp [x, v]
      rw [extendPosition_eq hT.le hsk hs', extendVelocity_eq vh hT.le hs']
      exact stack_hermite_bounds hr m hlo hhi _ _ _ _ hpos hvel hs'

/-- The initial tangent corridor lies in the source cap with strict spatial margins. -/
theorem initial_corridor_subset_cap (P0 : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (x v : ℝ → Vec d)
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
  have hcube := pow_pos hr 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -(1/4 : ℝ) < (Z.time-P0.time)/r^2
    apply (lt_div_iff₀ hsq).mpr
    have := hZ.1.1
    dsimp [stackStartTime] at this
    nlinarith
  · change (Z.time-P0.time)/r^2 < -(1/8 : ℝ)
    apply (div_lt_iff₀ hsq).mpr
    have := hZ.1.2
    dsimp [stackStartTime] at this
    nlinarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
    rw [sub_zero, inverse_position_norm P0 Z hr, hrel]
    apply (div_lt_iff₀ hcube).mpr
    have := hZ.2.1
    norm_num at *
    nlinarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
    rw [sub_zero, inverse_velocity_norm P0 Z hr]
    apply (div_lt_iff₀ hr).mpr
    have hv := hZ.2.2
    rw [hl.2] at hv
    linarith

/-- A uniformly bounded path corridor stays in the fixed comparison box. -/
theorem full_corridor_subset_comparison (P0 P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (m : ℕ) (hhi : stackTravelTime P0 P r ≤ ((m : ℝ)+1)*r^2)
    (x v : ℝ → Vec d)
    (hb : ∀ s ∈ Icc (-(r^2/32)) (stackTravelTime P0 P r),
      vecEuclideanNorm (x s-stackStartPosition P0 r-s • P0.velocity) ≤
        stackPathBound m*r^3 ∧
      vecEuclideanNorm (v s-P0.velocity) ≤ stackPathBound m*r) :
    corridor (stackStartTime P0 r) (-(r^2/32)) (stackTravelTime P0 P r)
      (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
  intro Z hZ
  apply (mem_kineticAffine_image_iff P0 Z hr.ne' _).mpr
  have hsq := pow_pos hr 2
  have hcube := pow_pos hr 3
  obtain ⟨hx, hv⟩ := hb _ hZ.1
  have hrel : relativePosition P0 Z =
      (Z.position-x (Z.time-stackStartTime P0 r))+
        (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
          (Z.time-stackStartTime P0 r) • P0.velocity) := by
    rw [← stack_relative_path]
    ext i
    simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hn := vecEuclideanNorm_add_le
    (Z.position-x (Z.time-stackStartTime P0 r))
    (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
      (Z.time-stackStartTime P0 r) • P0.velocity)
  rw [← hrel] at hn
  have hvn := vecEuclideanNorm_add_le
    (Z.velocity-v (Z.time-stackStartTime P0 r))
    (v (Z.time-stackStartTime P0 r)-P0.velocity)
  rw [sub_add_sub_cancel] at hvn
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -2 < (Z.time-P0.time)/r^2
    apply (lt_div_iff₀ hsq).mpr
    have := hZ.1.1
    dsimp [stackStartTime] at this
    nlinarith
  · change (Z.time-P0.time)/r^2 < (m : ℝ)+1
    apply (div_lt_iff₀ hsq).mpr
    have := hZ.1.2
    dsimp [stackStartTime] at this
    nlinarith
  · rw [inverse_position_norm P0 Z hr]
    apply (div_lt_iff₀ hcube).mpr
    have := hZ.2.1
    norm_num at this
    nlinarith only [hn, hx, this, hcube]
  · rw [inverse_velocity_norm P0 Z hr]
    apply (div_lt_iff₀ hr).mpr
    have := hZ.2.2
    nlinarith only [hvn, hv, this, hr]

end

/-- The uniform path constant exceeds the source's required minimum. -/
theorem stackPathBound_large (m : ℕ) : (m : ℝ)+3 ≤ stackPathBound m := by
  dsimp [stackPathBound]
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

section
variable (d m : ℕ)

/-- The fixed comparison region is open. -/
theorem isOpen_stackComparisonRegion : IsOpen (stackComparisonRegion d m) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_lt (continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter
        (isOpen_lt (continuous_vecEuclideanNorm.comp continuous_velocity)
          continuous_const)))

/-- A compact rectangular envelope bounds the comparison region. -/
theorem isBounded_stackComparisonRegion :
    Bornology.IsBounded (stackComparisonRegion d m) := by
  let E := (KineticPoint.equivProd d) ⁻¹'
    (Icc (-2 : ℝ) ((m : ℝ)+1) ×ˢ
      (euclideanClosedBall (0 : Vec d) (stackPathBound m+1) ×ˢ
        euclideanClosedBall (0 : Vec d) (stackPathBound m+1)))
  have hL : 0 ≤ stackPathBound m+1 := by dsimp [stackPathBound]; positivity
  have hc : IsCompact E := (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
    (isCompact_Icc.prod ((isCompact_euclideanClosedBall _ hL).prod
      (isCompact_euclideanClosedBall _ hL)))
  apply hc.isBounded.subset
  intro P hP
  refine ⟨⟨hP.1.le, hP.2.1.le⟩, ?_, ?_⟩
  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change vecEuclideanNorm (P.position-0) ≤ stackPathBound m+1
    simpa only [sub_zero] using hP.2.2.1.le
  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change vecEuclideanNorm (P.velocity-0) ≤ stackPathBound m+1
    simpa only [sub_zero] using hP.2.2.2.le

/-- The unit backward-cylinder closure is strictly inside the comparison region. -/
theorem closure_unitCylinder_subset_comparison :
    closure (backwardCylinder (⟨0,0,0⟩ : KineticPoint d) 1) ⊆
      stackComparisonRegion d m := by
  intro P hP
  have hb := Covering.closure_cylinder_bounds (⟨0,0,0⟩ : KineticPoint d) 1 hP
  simp only [relativePosition, sub_zero, smul_zero, one_pow, zero_sub] at hb
  have hx := vecEuclideanNorm_sq P.position
  have hv := vecEuclideanNorm_sq P.velocity
  have hxn := vecEuclideanNorm_nonneg P.position
  have hvn := vecEuclideanNorm_nonneg P.velocity
  have hL := stackPathBound_large m
  have hm := Nat.cast_nonneg (α := ℝ) m
  refine ⟨by linarith [hb.1], by linarith [hb.2.1], ?_, ?_⟩ <;>
    nlinarith [hb.2.2.1, hb.2.2.2]

/-- Weak endpoint inequalities hold throughout the unit-stack closure. -/
theorem closure_unitStack_bounds :
    closure (forwardStack (⟨0,0,0⟩ : KineticPoint d) 1 m) ⊆
      {P | 0 ≤ P.time ∧ P.time ≤ (m : ℝ) ∧
        vecEuclideanNorm P.position ≤ (m : ℝ)+2 ∧
        vecEuclideanNorm P.velocity ≤ 1} := by
  apply closure_minimal
  · intro P hP
    change 0 < P.time-0 ∧ P.time-0 ≤ (m : ℝ)*1^2 ∧
      P.velocity ∈ euclideanBall 0 1 ∧
      relativePosition (⟨0,0,0⟩ : KineticPoint d) P ∈
        euclideanBall 0 (((m+2 : ℕ) : ℝ)*1^3) at hP
    simp only [sub_zero, one_pow, mul_one] at hP
    have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity : 0 < ((m+2 : ℕ) : ℝ))).mp
      hP.2.2.2
    have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hP.2.2.1
    simp only [relativePosition, sub_zero, smul_zero] at hx hv
    push_cast at hx
    exact ⟨hP.1.le, hP.2.1, hx.le, hv.le⟩
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (continuous_vecEuclideanNorm.comp continuous_position)
          continuous_const).inter
          (isClosed_le (continuous_vecEuclideanNorm.comp continuous_velocity)
            continuous_const)))

/-- The unit forward-stack closure is strictly inside the same comparison region. -/
theorem closure_unitStack_subset_comparison :
    closure (forwardStack (⟨0,0,0⟩ : KineticPoint d) 1 m) ⊆
      stackComparisonRegion d m := by
  intro P hP
  have hb := closure_unitStack_bounds d m hP
  have hL := stackPathBound_large m
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact ⟨by linarith [hb.1], by linarith [hb.2.1],
    by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩

end

/-- Exact source cap and comparison-region corridors for every stack endpoint. -/
theorem exists_stack_corridors {d : ℕ} (P0 P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hP : P ∈ forwardStack P0 r m) :
    ∃ x v : ℝ → Vec d,
      IsSkeleton x v ((384*((m : ℝ)+2)+32)/r)
        (-(r^2/32)) (P.time-stackStartTime P0 r) ∧
      x 0 = stackStartPosition P0 r ∧ v 0 = P0.velocity ∧
      x (P.time-stackStartTime P0 r) = P.position ∧
      v (P.time-stackStartTime P0 r) = P.velocity ∧
      r^2/8 ≤ P.time-stackStartTime P0 r ∧
      P.time-stackStartTime P0 r ≤ ((m : ℝ)+1)*r^2 ∧
      corridor (stackStartTime P0 r) (-(r^2/32)) 0 (r^3/(2*8^3)) (r/16) x v ⊆
        kineticAffine P0 r '' cap d ∧
      corridor (stackStartTime P0 r) (-(r^2/32)) (P.time-stackStartTime P0 r)
        (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
  obtain ⟨hlo, hhi, -, -⟩ := stack_endpoint_data P0 P hr m hP
  obtain ⟨x, v, hsk, hx0, hv0, hxT, hvT, hleft, hb⟩ := exists_stack_path P0 P hr m hP
  exact ⟨x, v, hsk, hx0, hv0, hxT, hvT, hlo, hhi,
    initial_corridor_subset_cap P0 hr x v hleft,
    full_corridor_subset_comparison P0 P hr m hhi x v hb⟩

section
variable (d m : ℕ)

/-- The same fixed comparison region encloses both reference closures. -/
theorem stackComparisonRegion_geometry :
    IsOpen (stackComparisonRegion d m) ∧ Bornology.IsBounded (stackComparisonRegion d m) ∧
      closure (backwardCylinder (⟨0,0,0⟩ : KineticPoint d) 1) ⊆ stackComparisonRegion d m ∧
      closure (forwardStack (⟨0,0,0⟩ : KineticPoint d) 1 m) ⊆
        stackComparisonRegion d m :=
  ⟨isOpen_stackComparisonRegion d m, isBounded_stackComparisonRegion d m,
    closure_unitCylinder_subset_comparison d m, closure_unitStack_subset_comparison d m⟩

/-- The author-reference box with one extra unit of lower-time buffer. -/
def referenceRegion (L : ℝ) : Set (KineticPoint d) :=
  {P | -((m : ℝ) + 5) < P.time ∧ P.time < 0 ∧
    vecEuclideanNorm P.position < L ∧ vecEuclideanNorm P.velocity < L}

/-- A sufficiently small scale places the buffered reference set inside the unit cylinder. -/
theorem referenceRegion_scaled_subset_unit {L eps : ℝ}
    (heps : 0 < eps) (heps1 : eps ≤ 1) (ht : eps * ((m : ℝ) + 5) < 1)
    (hspace : eps * L < 1) :
    kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' referenceRegion d m L ⊆
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  have heps2 : eps ^ 2 ≤ eps := by nlinarith only [heps.le, heps1]
  have heps3 : eps ^ 3 ≤ eps := by
    have he := mul_le_mul_of_nonneg_right heps2 heps.le
    nlinarith only [he, heps2]
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨hlo, hhi, hx, hv⟩ := hP
  have htime : eps ^ 2 * ((m : ℝ) + 5) < 1 :=
    (mul_le_mul_of_nonneg_right heps2 (by positivity)).trans_lt ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) - 1 ^ 2 < 0 + eps ^ 2 * P.time
    have he := mul_lt_mul_of_pos_left hlo (pow_pos heps 2)
    norm_num only [one_pow, zero_sub, zero_add]
    linarith only [he, htime]
  · change 0 + eps ^ 2 * P.time < (0 : ℝ)
    simpa only [zero_add] using mul_neg_of_pos_of_neg (pow_pos heps 2) hhi
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1)).mpr
    change vecEuclideanNorm (0 + eps • P.velocity - 0) < 1
    rw [zero_add, sub_zero, vecEuclideanNorm_smul, abs_of_pos heps]
    exact (mul_lt_mul_of_pos_left hv heps).trans hspace
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by norm_num : (0 : ℝ) < 1 ^ 3)).mpr
    have hrel : relativePosition (⟨0, 0, 0⟩ : KineticPoint d)
        (kineticAffine ⟨0, 0, 0⟩ eps P) = eps ^ 3 • P.position := by
      simp
    rw [hrel, sub_zero, vecEuclideanNorm_smul, abs_of_pos (pow_pos heps 3)]
    norm_num only [one_pow]
    have hx0 := vecEuclideanNorm_nonneg P.position
    exact ((mul_le_mul_of_nonneg_right heps3 hx0).trans_lt
      (mul_lt_mul_of_pos_left hx heps)).trans hspace

/-- Every finite positive spatial bound admits a scale preserving the unit domain. -/
theorem exists_buffered_reference_scale {L : ℝ} (hL : 0 < L) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' referenceRegion d m L ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  let D := 2 * ((m : ℝ) + 5 + L + 1)
  let eps := D⁻¹
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hD : 0 < D := by dsimp only [D]; linarith only [hm, hL]
  have heps := inv_pos.mpr hD
  have heq := inv_mul_cancel₀ hD.ne'
  have hD1 : 1 < D := by dsimp only [D]; linarith only [hm, hL]
  have heps1 : eps < 1 := by
    have he := mul_lt_mul_of_pos_left hD1 heps
    rw [mul_one, heq] at he
    exact he
  have htime : eps * ((m : ℝ) + 5) < 1 := by
    have hd : (m : ℝ) + 5 < D := by dsimp only [D]; linarith only [hm, hL]
    exact (mul_lt_mul_of_pos_left hd heps).trans_eq heq
  have hspace : eps * L < 1 := by
    have hd : L < D := by dsimp only [D]; linarith only [hm, hL]
    exact (mul_lt_mul_of_pos_left hd heps).trans_eq heq
  exact ⟨eps, heps, heps1,
    referenceRegion_scaled_subset_unit d m heps heps1.le htime hspace⟩

end

/-- Reference-set containment automatically preserves the admissibility domain. -/
theorem buffered_reference_preserves_domain {d : ℕ} (P0 : KineticPoint d) {R eps L : ℝ}
    (hR : 0 < R) (m : ℕ)
    (hunit : kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' referenceRegion d m L ⊆
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)
    (O : Set (KineticPoint d)) (hO : closure (backwardCylinder P0 R) ⊆ O) :
    closure (kineticAffine P0 (R * eps) '' referenceRegion d m L) ⊆ O := by
  apply (closure_mono ?_).trans hO
  rw [← kineticAffine_image_unitCylinder P0 hR]
  rintro _ ⟨P, hP, rfl⟩
  have hcomp := congrFun (kineticAffine_comp P0 (⟨0, 0, 0⟩ : KineticPoint d) R eps) P
  have hzero : kineticAffine P0 R (⟨0, 0, 0⟩ : KineticPoint d) = P0 := by
    simp only [kineticAffine, mul_zero, smul_zero, zero_smul, add_zero]
  rw [hzero] at hcomp
  exact ⟨kineticAffine ⟨0, 0, 0⟩ eps P, hunit ⟨P, hP, rfl⟩, hcomp⟩

section
variable (d m : ℕ)

/-- The source's reference sampling center before its small dilation. -/
def samplingCenter : KineticPoint d := ⟨-((m : ℝ) + 2), 0, 0⟩

/-- The source's reference sampling cylinder before its small dilation. -/
def samplingCylinder : Set (KineticPoint d) :=
  backwardCylinder (samplingCenter d m) 1

/-- The buffered reference region is open in physical coordinates. -/
theorem isOpen_referenceRegion (L : ℝ) : IsOpen (referenceRegion d m L) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_lt (continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter
        (isOpen_lt (continuous_vecEuclideanNorm.comp continuous_velocity)
          continuous_const)))

/-- A finite rectangular envelope bounds the reference region. -/
theorem isBounded_referenceRegion {L : ℝ} (hL : 0 ≤ L) :
    Bornology.IsBounded (referenceRegion d m L) := by
  let E := (KineticPoint.equivProd d) ⁻¹'
    (Icc (-((m : ℝ) + 5)) 0 ×ˢ
      (euclideanClosedBall (0 : Vec d) L ×ˢ
        euclideanClosedBall (0 : Vec d) L))
  have hc : IsCompact E := (KineticPoint.homeomorphProd d).isCompact_preimage.mpr
    (isCompact_Icc.prod ((isCompact_euclideanClosedBall _ hL).prod
      (isCompact_euclideanClosedBall _ hL)))
  apply hc.isBounded.subset
  intro P hP
  refine ⟨⟨hP.1.le, hP.2.1.le⟩, ?_, ?_⟩
  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change vecEuclideanNorm (P.position - 0) ≤ L
    simpa only [sub_zero] using hP.2.2.1.le
  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
    change vecEuclideanNorm (P.velocity - 0) ≤ L
    simpa only [sub_zero] using hP.2.2.2.le

/-- Sampling closure coordinates have the exact unit Euclidean bounds. -/
theorem sampling_closure_bounds (P : KineticPoint d)
    (hP : P ∈ closure (samplingCylinder d m)) :
    -((m : ℝ) + 3) ≤ P.time ∧ P.time ≤ -((m : ℝ) + 2) ∧
      vecEuclideanNorm P.position ≤ 1 ∧ vecEuclideanNorm P.velocity ≤ 1 := by
  have hb := Covering.closure_cylinder_bounds (samplingCenter d m) 1 hP
  simp only [samplingCenter, relativePosition, sub_zero, smul_zero, one_pow] at hb
  refine ⟨by linarith only [hb.1], hb.2.1, ?_, ?_⟩
  · have hn := vecEuclideanNorm_nonneg P.position
    have hs := vecEuclideanNorm_sq P.position
    nlinarith only [hn, hs, hb.2.2.2]
  · have hn := vecEuclideanNorm_nonneg P.velocity
    have hs := vecEuclideanNorm_sq P.velocity
    nlinarith only [hn, hs, hb.2.2.1]

/-- The added time buffer strictly encloses the entire sampling-cylinder closure. -/
theorem sampling_closure_subset_reference {L : ℝ} (hL : 1 < L) :
    closure (samplingCylinder d m) ⊆ referenceRegion d m L := by
  intro P hP
  obtain ⟨htlo, htup, hx, hv⟩ := sampling_closure_bounds d m P hP
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨by linarith only [htlo], by linarith only [htup, hm],
    hx.trans_lt hL, hv.trans_lt hL⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
