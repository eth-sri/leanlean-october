module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.ReferenceGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.InkSpots.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationDimensionless
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Physical transport of the constructed reference skeleton -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth

section
variable {d : ℕ}

/-- Position path in physical affine coordinates, parameterized from its own start time. -/
def physicalPathPosition (P0 : KineticPoint d) (scale start : ℝ)
    (x : ℝ → PDE.Vec d) (s : ℝ) : PDE.Vec d :=
  P0.position + scale ^ 3 • x (s / scale ^ 2) +
    (scale ^ 2 * start + s) • P0.velocity

/-- Velocity of the physically transported position path. -/
def physicalPathVelocity (P0 : KineticPoint d) (scale : ℝ)
    (v : ℝ → PDE.Vec d) (s : ℝ) : PDE.Vec d :=
  P0.velocity + scale • v (s / scale ^ 2)

/-- Physical transport preserves position-velocity derivative compatibility. -/
theorem physicalPath_derivative (P0 : KineticPoint d) {scale}
    (_hscale : scale ≠ 0) start {x v}
    (hkin : ∀ s, HasDerivAt x (v s) s) s :
    HasDerivAt (physicalPathPosition P0 scale start x)
      (physicalPathVelocity P0 scale v s) s := by
  apply hasDerivAt_pi.mpr
  intro i
  have hin := (hasDerivAt_id s).div_const (scale ^ 2)
  have h :=
    (((((hasDerivAt_pi.mp (hkin (s / scale ^ 2))) i).comp s hin).const_mul (scale ^ 3)).const_add (P0.position i)).add (((hasDerivAt_const s (scale ^ 2 * start)).add
    (hasDerivAt_id s)).mul_const (P0.velocity i))
  have hd : scale ^ 3 * (v (s / scale ^ 2) i * (1 / scale ^ 2)) +
      (0 + 1) * P0.velocity i = physicalPathVelocity P0 scale v s i := by
    simp only [physicalPathVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    field_simp
    ring
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t => rfl)

end

open Set

/-! # Physical corridor inclusion derived from the reference corridor geometry -/

/-- A transported unit-width corridor lies in the transported reference region. -/
theorem physical_corridor_subset_image {d} (P0 : KineticPoint d) {scale}
    (hscale : 0 < scale) start T x v
    G (hcorr : corridor start (-1) T 1 1 x v ⊆ G) :
    corridor (P0.time + scale ^ 2 * start) (-(scale ^ 2)) (scale ^ 2 * T)
      (scale ^ 3) scale (physicalPathPosition P0 scale start x)
      (physicalPathVelocity P0 scale v) ⊆ kineticAffine P0 scale '' G := by
  intro Q hQ
  let s := Q.time - (P0.time + scale ^ 2 * start)
  let Z := kineticAffineInverse P0 scale Q
  have hs : Z.time - start = s / scale ^ 2 := by
    dsimp [Z, s, kineticAffineInverse]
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
  · rw [hx, PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hscale 3))]
    exact (mul_le_mul_of_nonneg_left hQ.2.1
      (inv_nonneg.mpr (pow_nonneg hscale.le 3))).trans_eq (inv_mul_cancel₀ (pow_ne_zero 3 hscale.ne'))
  · rw [hv, PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hscale)]
    exact (mul_le_mul_of_nonneg_left hQ.2.2 (inv_nonneg.mpr hscale.le)).trans_eq (inv_mul_cancel₀ hscale.ne')

/-- Smaller closed intervals and Euclidean widths preserve corridor inclusion. -/
theorem corridor_mono {d} tminus {a a' b b' kx kx' kv kv'}
    (ha : a ≤ a') (hb : b' ≤ b) (hx : kx' ≤ kx) (hv : kv' ≤ kv)
    (x v : ℝ → PDE.Vec d) :
    corridor tminus a' b' kx' kv' x v ⊆ corridor tminus a b kx kv x v := fun P hP => ⟨⟨ha.trans hP.1.1, hP.1.2.trans hb⟩, hP.2.1.trans hx, hP.2.2.trans hv⟩

/-! # Source cap centers and exact endpoints of physical reference paths -/

/-- The cap-center affine image is exactly the source propagation start. -/
theorem cap_center_affine {d : ℕ} P r :
    kineticAffine P r (⟨-(3 / 16), 0, 0⟩ : KineticPoint d) =
      ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ := by
  ext i
  all_goals simp only [kineticAffine, stackStartTime, stackStartPosition,
    smul_zero, add_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals ring

/-! # Initial cap comparison for physically transported reference corridors -/

/-- The fixed macroscopic initial tube is contained in the cap of any larger sampling radius. -/
theorem macroscopic_initial_subset_cap {d} P0 P
    {scale r0 r} (hscale : 0 < scale) (hr0 : 0 < r0) (hr : r0 ≤ r)
    x v
    (hleft : ∀ s ≤ 0,
      x s = stackStartPosition P r + s • P.velocity ∧ v s = P.velocity) :
    corridor (kineticAffine P0 scale
        ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩).time
      (-((r0 ^ 2 / 32) * scale ^ 2)) 0 ((r0 ^ 3 / 1024) * scale ^ 3)
      ((r0 / 16) * scale)
      (physicalPathPosition P0 scale (stackStartTime P r) x)
      (physicalPathVelocity P0 scale v) ⊆
      kineticAffine (kineticAffine P0 scale P) (scale * r) '' cap d := by
  let S : KineticPoint d := ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩
  have hc :
    kineticAffine P0 scale
      ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ =
    ⟨stackStartTime (kineticAffine P0 scale P) (scale * r),
      stackStartPosition (kineticAffine P0 scale P) (scale * r),
      (kineticAffine P0 scale P).velocity⟩ := by
    rw [← cap_center_affine]
    exact (congrFun (kineticAffine_comp P0 P scale r)
      ⟨-(3 / 16), 0, 0⟩).trans (cap_center_affine _ _)
  have hleft' s (hs : s ≤ 0) :
    physicalPathPosition P0 scale S.time x s =
      (kineticAffine P0 scale S).position + s • (kineticAffine P0 scale S).velocity ∧
    physicalPathVelocity P0 scale v s = (kineticAffine P0 scale S).velocity := by
    have he := hleft (s / scale ^ 2) (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg scale))
    constructor
    · unfold physicalPathPosition
      rw [he.1]
      ext i
      simp only [kineticAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · unfold physicalPathVelocity
      rw [he.2]
      rfl
  have hinc := initial_corridor_subset_cap (kineticAffine P0 scale P)
    (mul_pos hscale (hr0.trans_le hr))
    (physicalPathPosition P0 scale S.time x) (physicalPathVelocity P0 scale v)
    (fun s hs => by grind)
  rw [congrArg KineticPoint.time hc]
  apply Subset.trans _ hinc
  apply corridor_mono
  · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr 2) (sq_nonneg scale)]
  · exact le_rfl
  · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr 3) (pow_nonneg hscale.le 3)]
  · nlinarith [mul_le_mul_of_nonneg_left hr hscale.le]

/-! # Dimensionless propagation data for the source cap-to-stack corridors -/

/-! # Scale-independent macroscopic propagation ratios -/

/-- The exact source acceleration bound for reference travel paths. -/
def macroscopicAcceleration (m : ℕ) : ℝ := 6 * ((m : ℝ) + 5) + 8

/-! # Uniform macroscopic propagation through the constructed buffered reference region -/

/-- A cap on a sampling cylinder of radius at least `r0` controls the entire target cylinder.
The cap premise is the local near-full conclusion, to be discharged by the density argument. -/
theorem exists_macroscopic_cap_constant d (hd : 1 ≤ d) lam Lam
    (hlam : 0 < lam) (hLam : lam ≤ Lam) m r0
    (hr0 : 0 < r0) (hr01 : r0 < 1) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧
      ∀ p C_A, 1 ≤ p → ∀ A, FullElliptic lam Lam A →
      ∀ P0 scale, 0 < scale →
      ∀ O, IsOpen O →
        closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
      ∀ u, (∀ Z ∈ O, 0 ≤ u Z) →
        IsAdmissibleSupersolution A O p C_A u →
      ∀ Q r ell, r0 ≤ r →
        backwardCylinder Q r ⊆ samplingCylinder d m → 0 ≤ ell →
        (∀ Z ∈ kineticAffine (kineticAffine P0 scale Q) (scale * r) '' cap d,
          ell ≤ u Z) →
        ∀ P ∈ backwardCylinder ⟨0, 0, 0⟩ 1,
          c * ell ≤ u (kineticAffine P0 scale P) := by
  let M := (m : ℝ) + 3
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr02 : r0 ^ 2 ≤ 1 := by nlinarith only [hr0, hr01]
  have hr03 : r0 ^ 3 ≤ 1 := (pow_le_pow_left₀ hr0.le hr01.le 3).trans_eq (by norm_num)
  obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
    (r0 ^ 2 / (32 * M)) (macroscopicAcceleration m * Real.sqrt M)
    (r0 ^ 3 / (1024 * M ^ (3 / 2 : ℝ))) (r0 / (16 * Real.sqrt M))
    hlam hLam (by positivity) (by
      bound)
    (by unfold macroscopicAcceleration; positivity) (by positivity) (by positivity)
  refine ⟨c, hc, hc1, ?_⟩
  intro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hQ hell hcap
    P hP
  let S : KineticPoint d := ⟨stackStartTime Q r, stackStartPosition Q r, Q.velocity⟩
  have hS :
    ⟨stackStartTime Q r, stackStartPosition Q r, Q.velocity⟩ ∈
    closure (samplingCylinder d m) := by
    apply subset_closure
    apply hQ
    rw [← cap_center_affine]
    apply (kineticAffine_mem_cylinder Q _ (hr0.trans_le hr)).mpr
    exact (closedCap_subset_unitCylinder d) (cap_subset_closedCap d (by
        norm_num [cap, PDE.euclideanBall, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]))
  obtain ⟨hTlo, hThi, hx, hv⟩ := reference_endpoint_bounds m S P hS hP
  obtain ⟨hstlo, _, hsx, hsv⟩ := sampling_closure_bounds d m S hS
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let T := P.time - S.time
  have hT : 0 < T := by linarith only [hTlo, hm]
  let xh := hermitePosition T S.position S.velocity P.position P.velocity
  let vh := hermiteVelocity T S.position S.velocity P.position P.velocity
  let H := 6 * PDE.vecEuclideanNorm (P.position - S.position - T • S.velocity) / T ^ 2 +
    4 * PDE.vecEuclideanNorm (P.velocity - S.velocity) / T
  have hH : 0 ≤ H := by
    have hx0 := PDE.vecEuclideanNorm_nonneg (P.position - S.position - T • S.velocity)
    have hv0 := PDE.vecEuclideanNorm_nonneg (P.velocity - S.velocity)
    positivity
  have hsk : IsSkeleton xh vh H 0 T := hermite_isSkeleton hT _ _ _ _
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft (s : ℝ) (hs : s ≤ 0) : x s = S.position + s • S.velocity ∧
      v s = S.velocity := by
    constructor
    · dsimp [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp [xh, vh, hermitePosition_zero, hermiteVelocity_zero]
    · dsimp [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  have hbounds : ∀ s ∈ Icc (-1) T,
      PDE.vecEuclideanNorm (x s) ≤ (m : ℝ) + 4 + 8 * stackPathBound m ∧
        PDE.vecEuclideanNorm (v s) ≤ 1 + 2 * stackPathBound m := by
    intro s hs
    by_cases h : s ≤ 0
    · rw [(hleft s h).1, (hleft s h).2]
      have habs : |s| ≤ 1 := by rw [abs_of_nonpos h]; linarith only [hs.1]
      have hvbound := mul_le_mul habs hsv (PDE.vecEuclideanNorm_nonneg _) (by norm_num)
      have hb := PDE.vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [PDE.vecEuclideanNorm_smul] at hb
      constructor <;> linarith only [hb, hvbound, hsx, hsv, hm, hB]
    · have hs' : s ∈ Icc 0 T := ⟨(lt_of_not_ge h).le, hs.2⟩
      have hb := stack_hermite_bounds (by norm_num : (0 : ℝ) < 2) m
        (by linarith : (2 : ℝ) ^ 2 / 8 ≤ T)
        (by linarith : T ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ 2)
        S.position S.velocity P.position P.velocity
        (by linarith) (hv) hs'
      norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num] at hb
      have hxs : x s = xh s := extendPosition_eq hT.le hsk hs'
      have hvs : v s = vh s := extendVelocity_eq vh hT.le hs'
      rw [hxs, hvs]
      have heq : xh s = S.position + s • S.velocity +
          (xh s - S.position - s • S.velocity) := by abel
      have hvq : vh s = S.velocity + (vh s - S.velocity) := by abel
      have hxp := PDE.vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg hs'.1] at hxp
      constructor
      · rw [heq]
        linarith only [(PDE.vecEuclideanNorm_add_le (S.position + s • S.velocity)
          (xh s - S.position - s • S.velocity)), hxp, (mul_le_mul_of_nonneg_left hsv hs'.1), hsx, (hs.2.trans hThi), hb.1]
      · rw [hvq]
        linarith only [(PDE.vecEuclideanNorm_add_le S.velocity (vh s - S.velocity)), hsv, hb.2]
  have hxP : x (P.time - S.time) = P.position := by
    dsimp [x]
    rw [extendPosition_eq hT.le hsk (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  have hvP : v (P.time - S.time) = P.velocity := by
    dsimp [v]
    rw [extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  have hxd := hasDerivAt_extendPosition hT.le hsk
  have hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ (6 * (m + 5) + 8) * |s - t| := by
    intro s t
    exact (extendVelocity_lipschitz hT.le hH hsk s t).trans
      (mul_le_mul_of_nonneg_right
        (reference_hermite_acceleration m hTlo _ _ _ _ hx hv) (abs_nonneg _))
  have hcorr : corridor S.time (-1) (P.time - S.time) 1 1 x v ⊆ referenceRegion d m (referenceBound m) := by
    intro Q hQ
    have hb := hbounds (Q.time - S.time) hQ.1
    have hxq : Q.position = (Q.position - x (Q.time - S.time)) +
        x (Q.time - S.time) := by abel
    have hvq : Q.velocity = (Q.velocity - v (Q.time - S.time)) +
        v (Q.time - S.time) := by abel
    refine ⟨by linarith only [hQ.1.1, hstlo],
      by linarith only [hQ.1.2, hP.2.1], ?_, ?_⟩
    · rw [hxq]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans_lt
      dsimp [referenceBound]
      linarith only [hQ.2.1, hb.1, hB]
    · rw [hvq]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans_lt
      dsimp [referenceBound]
      linarith only [hQ.2.2, hb.2, hB, hm]
  obtain ⟨hTlo, hThi, _, _⟩ := reference_endpoint_bounds m S P hS hP
  let tminus := (kineticAffine P0 scale S).time
  let TP := scale ^ 2 * (P.time - S.time)
  have ht : (kineticAffine P0 scale P).time - tminus = TP := by
    dsimp [kineticAffine, tminus, TP]
    ring
  have htminus : tminus = P0.time + scale ^ 2 * S.time := rfl
  have hM : 0 < (m : ℝ) + 3 := by positivity
  have hsqrt : Real.sqrt (((m : ℝ) + 3) * scale ^ 2) =
      Real.sqrt ((m : ℝ) + 3) * scale := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq_eq_abs, abs_of_pos hscale]
  have hpow : (((m : ℝ) + 3) * scale ^ 2) ^ (3 / 2 : ℝ) =
      ((m : ℝ) + 3) ^ (3 / 2 : ℝ) * scale ^ 3 := by
    rw [Real.mul_rpow hM.le (sq_nonneg scale), ← Real.rpow_natCast scale 2,
      ← Real.rpow_mul hscale.le]
    norm_num
  have hscT : (r0 ^ 2 / (32 * (m + 3))) * (((m : ℝ) + 3) * scale ^ 2) = (r0 ^ 2 / 32) * scale ^ 2 := by
    field_simp
  have hscH : (macroscopicAcceleration m * Real.sqrt (m + 3)) / Real.sqrt ((m + 3) * scale ^ 2) = macroscopicAcceleration m / scale := by
    rw [hsqrt]
    field_simp
  have hscX : (r0 ^ 3 / (1024 * ((m + 3) ^ (3 / 2 : ℝ)))) * ((m + 3) * scale ^ 2) ^ (3 / 2 : ℝ) = (r0 ^ 3 / 1024) * scale ^ 3 := by
    rw [hpow]
    field_simp
  have hscV : (r0 / (16 * Real.sqrt (m + 3))) * Real.sqrt ((m + 3) * scale ^ 2) = (r0 / 16) * scale := by
    rw [hsqrt]
    field_simp
  have hsk :
    IsSkeleton (physicalPathPosition P0 scale S.time x) (physicalPathVelocity P0 scale v)
    ((6 * (↑m + 5) + 8) / scale) ((-((r0 ^ 2 / 32) * scale ^ 2))) TP :=
    ⟨(show Continuous (physicalPathVelocity P0 scale v) from by
        exact (continuous_const (y := P0.velocity)).add (((continuous_extendVelocity hT.le hsk.1).comp (continuous_id.div_const _)).const_smul scale)).continuousOn,
      fun s _ => (physicalPath_derivative P0 hscale.ne' S.time hxd s).hasDerivWithinAt,
      fun s _ t _ => (by
          have heq : physicalPathVelocity P0 scale v s - physicalPathVelocity P0 scale v t =
              scale • (v (s / scale ^ 2) - v (t / scale ^ 2)) := by
            simp only [physicalPathVelocity, smul_sub]
            abel
          rw [heq, PDE.vecEuclideanNorm_smul, abs_of_pos hscale]
          apply (mul_le_mul_of_nonneg_left (hLip (s / scale ^ 2) (t / scale ^ 2)) hscale.le).trans_eq
          rw [← sub_div, abs_div, abs_of_pos (pow_pos hscale 2)]
          field_simp)⟩
  obtain ⟨hxend, hvend⟩ :
    physicalPathPosition P0 scale S.time x (scale ^ 2 * (P.time - S.time)) =
      (kineticAffine P0 scale P).position ∧
    physicalPathVelocity P0 scale v (scale ^ 2 * (P.time - S.time)) =
      (kineticAffine P0 scale P).velocity := by
    have ht : (scale ^ 2 * (P.time - S.time)) / scale ^ 2 = P.time - S.time := by
      field_simp
    constructor
    · unfold physicalPathPosition
      rw [ht, hxP]
      ext i
      simp only [kineticAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · unfold physicalPathVelocity
      rw [ht, hvP]
      rfl
  have hfinal := hprop (M * scale ^ 2) (mul_pos (by positivity) (sq_pos_of_pos hscale))
    p C_A hp A hA O hO tminus (kineticAffine P0 scale P)
      (hregion (subset_closure ⟨P, unitCylinder_subset_reference d m hP, rfl⟩))
  rw [ht, neg_mul, hscT, hscH, hscX, hscV] at hfinal
  apply hfinal (by
    have hn : r0 ^ 2 / 32 ≤ (m : ℝ) + 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hn (sq_nonneg scale)).trans (by
      simpa [mul_comm] using (mul_le_mul_of_nonneg_left hTlo (sq_nonneg scale)))) ((mul_le_mul_of_nonneg_left hThi (sq_nonneg scale)).trans_eq (mul_comm _ _))
        (physicalPathPosition P0 scale S.time x)
        (physicalPathVelocity P0 scale v)
    (hsk) hxend hvend (by
      apply Subset.trans _ (fun Z hZ => hregion (subset_closure hZ))
      apply Subset.trans _ (physical_corridor_subset_image P0 hscale S.time
        (P.time - S.time) x v _ hcorr)
      rw [htminus]
      apply corridor_mono
      · nlinarith only [mul_le_mul_of_nonneg_right hr02 (sq_nonneg scale), sq_nonneg scale]
      · exact le_rfl
      · nlinarith only [mul_le_mul_of_nonneg_right hr03 (pow_nonneg hscale.le 3),
          pow_nonneg hscale.le 3]
      · nlinarith only [mul_le_mul_of_nonneg_right hr01.le hscale.le, hscale])
    ell hell u hnonneg hu
  intro Z hZ htZ
  apply hcap Z
  apply (macroscopic_initial_subset_cap P0 Q hscale hr0 hr x v hleft)
  exact ⟨⟨hZ.1.1, sub_nonpos.mpr htZ⟩, hZ.2⟩

open MeasureTheory

/-! # Measurability of source levels using continuity only on the admissibility domain -/

section
variable {d : ℕ}

/-- Relative superlevels are measurable without assuming global measurability of u. -/
theorem measurableSet_superlevel_inter {O E}
    (hO : IsOpen O) (hE : MeasurableSet E) (hEO : E ⊆ O)
    {u : KineticPoint d → ℝ} (hu : ContinuousOn u O) ell :
    MeasurableSet ({P | ell ≤ u P} ∩ E) := by
  classical
  let f := O.piecewise u (fun _ => 0)
  have heq : {P | ell ≤ u P} ∩ E = {P | ell ≤ f P} ∩ E := by
    ext P
    by_cases hp : P ∈ E
    · simp [mem_inter_iff, mem_ofPred_eq, hp, and_true, f,
        piecewise_eq_of_mem O u (fun _ => 0) (hEO hp)]
    · simp [hp]
  rw [heq]
  exact (measurableSet_le measurable_const (hu.measurable_piecewise continuous_const.continuousOn
    hO.measurableSet)).inter hE

/-- All source level intersections are bounded by their comparison region. -/
theorem superlevel_inter_isBounded {E}
    (hE : Bornology.IsBounded E) (u : KineticPoint d → ℝ) ell :
    Bornology.IsBounded ({P | ell ≤ u P} ∩ E) :=
  hE.subset inter_subset_right

/-- Exact source volume scaling also holds after conversion to real volume. -/
theorem volume_affine_image_toReal (P0 : KineticPoint d) {R}
    (hR : 0 < R) E :
    (volume (kineticAffine P0 R '' E)).toReal = R ^ (4 * d + 2) * (volume E).toReal := by
  rw [volume_kineticAffine_image P0 hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hR _).le]

end

/-! # Boundedness and exact set transport for affine level sets -/

/-- Every bounded kinetic set has a compact coordinate envelope. -/
theorem bounded_kinetic_compact_envelope {d} {E}
    (hE : Bornology.IsBounded E) : ∃ K : Set (KineticPoint d), IsCompact K ∧ E ⊆ K := by
  let e := KineticPoint.isometryEquivProd d
  refine ⟨(KineticPoint.homeomorphProd d).symm '' closure (e '' E),
    (e.isometry.lipschitzWith.isBounded_image hE).isCompact_closure.image (KineticPoint.homeomorphProd d).symm.continuous, ?_⟩
  intro P hP
  exact ⟨e P, subset_closure ⟨P, hP, rfl⟩, e.symm_apply_apply P⟩

section
variable {d : ℕ} (P0 : KineticPoint d)

/-- A nonzero affine preimage of a bounded kinetic set remains bounded. -/
theorem isBounded_kineticAffine_preimage {R}
    (hR : R ≠ 0) {E} (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (kineticAffine P0 R ⁻¹' E) := by
  obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
  exact ((kineticAffineHomeomorph P0 R hR).isCompact_preimage.mpr hK).isBounded.subset
    (preimage_mono hEK)

/-- Affine pullbacks of measurable levels are measurable in the same Lebesgue space. -/
theorem measurableSet_kineticAffine_preimage R
    {E} (hE : MeasurableSet E) :
    MeasurableSet (kineticAffine P0 R ⁻¹' E) :=
  hE.preimage (continuous_kineticAffine P0 R).measurable

end

/-! # General affine cylinder and stack images from the exact unit identities -/

section
variable {d : ℕ} (P0 P : KineticPoint d) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
include hR hr

/-- Composing kinetic affine maps transports an arbitrary source cylinder exactly. -/
theorem kineticAffine_image_cylinder :
    kineticAffine P0 R '' backwardCylinder P r =
      backwardCylinder (kineticAffine P0 R P) (R * r) := by
  rw [← kineticAffine_image_unitCylinder P hr, image_image, ← Function.comp_def,
    kineticAffine_comp,
    kineticAffine_image_unitCylinder _ (mul_pos hR hr)]

end

/-! # Ink-spots iteration in physical sampling cylinders with the exact volume factor -/

/-- The proved ink-spots constants work uniformly after any kinetic affine change of scale. -/
theorem exists_affine_ink_spots_constants d (hd : 1 ≤ d) :
    ∃ c C, 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ m, 0 < m →
      ∀ eta r0, 0 < eta → eta < 1 → 0 < r0 → r0 < 1 →
      ∀ P0 R, 0 < R →
      ∀ E F : Set (KineticPoint d),
        Bornology.IsBounded E → Bornology.IsBounded F →
        MeasurableSet E → MeasurableSet F → E ⊆ F ∩ backwardCylinder P0 R →
        (∀ P r, 0 < r →
          backwardCylinder P r ⊆ backwardCylinder P0 R →
          (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
            (volume (E ∩ backwardCylinder P r)).toReal →
          r < r0 * R ∧ forwardStack P r m ⊆ F) →
        (volume E).toReal ≤ ((m + 1) / m) * (1 - c * eta) *
          ((volume (F ∩ backwardCylinder P0 R)).toReal +
            R ^ (4 * d + 2) * C * m * r0 ^ 2) := by
  obtain ⟨c, C, hc, hc1, hC, hink⟩ := kinetic_crawling_ink_spots_aux d hd
  refine ⟨c, C, hc, hc1, hC, ?_⟩
  intro m hm eta r0 heta heta1 hr0 hr01 P0 R hR E F hEb hFb hE hF hEF hstack
  let phi := kineticAffine P0 R
  let Ep := phi ⁻¹' E
  let Fp := phi ⁻¹' F
  let Q := backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1
  have hfactor : 0 < R ^ (4 * d + 2) := pow_pos hR _
  have hphiInj : Function.Injective phi :=
    (kineticAffineHomeomorph P0 R hR.ne').injective
  have hphiF : phi '' Fp = F :=
    (kineticAffineHomeomorph P0 R hR.ne').toEquiv.image_preimage F
  have hphiQ :=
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
    have hinter : phi '' (Ep ∩ backwardCylinder P r) =
        E ∩ backwardCylinder (phi P) (R * r) := by
      rw [image_inter hphiInj, hphiE, himage]
    have hdensep : (1 - eta) *
        (volume (backwardCylinder (phi P) (R * r))).toReal ≤
          (volume (E ∩ backwardCylinder (phi P) (R * r))).toReal := by
      rw [← hinter, ← himage, volume_affine_image_toReal P0 hR,
        volume_affine_image_toReal P0 hR]
      nlinarith only [mul_le_mul_of_nonneg_left hdense hfactor.le]
    obtain ⟨hsmall, hforward⟩ := hstack (phi P) (R * r) (mul_pos hR hr) (by
      rw [← himage, ← kineticAffine_image_unitCylinder P0 hR]
      exact image_mono hsub) hdensep
    refine ⟨?_, ?_⟩
    · nlinarith only [hsmall, hR]
    · intro Z hZ
      apply hforward
      rw [← (show kineticAffine P0 R '' forwardStack P r m = forwardStack (kineticAffine P0 R P) (R * r) m from by
          rw [← kineticAffine_image_forwardStack P hr m, image_image, ← Function.comp_def,
            kineticAffine_comp,
            kineticAffine_image_forwardStack _ (mul_pos hR hr) m])]
      exact ⟨Z, hZ, rfl⟩
  have hbound := hink m hm eta r0 heta heta1 hr0 hr01 Ep Fp
    (isBounded_kineticAffine_preimage P0 hR.ne' hEb)
    (isBounded_kineticAffine_preimage P0 hR.ne' hFb)
    (measurableSet_kineticAffine_preimage P0 R hE).nullMeasurableSet
      (measurableSet_kineticAffine_preimage P0 R hF).nullMeasurableSet (by
      intro P hP
      have hh := hEF hP
      exact ⟨hh.1, (kineticAffine_mem_cylinder P0 P hR).mp hh.2⟩) hlocal
  have hvolE := volume_affine_image_toReal P0 hR Ep
  have hvolF := volume_affine_image_toReal P0 hR (Fp ∩ Q)
  rw [hphiE] at hvolE
  rw [hphiFQ] at hvolF
  rw [hvolE, hvolF]
  nlinarith only [mul_le_mul_of_nonneg_left hbound hfactor.le]

/-! # Physical sampling cylinders and comparison regions in the unit domain -/

section
variable {d : ℕ}

/-- The physical sampling cylinder is the affine image of its literal reference cylinder. -/
theorem physical_sampling_image P0 {scale}
    (hscale : 0 < scale) m :
    kineticAffine P0 scale '' samplingCylinder d m =
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale := by
  rw [samplingCylinder, kineticAffine_image_cylinder P0 _ scale 1 hscale zero_lt_one,
    mul_one]

section
variable (P0 P : KineticPoint d) {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) (m : ℕ)
  (hsub : backwardCylinder P r ⊆
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale)
include hscale hr hsub

/-- Every physical sampling subcylinder has an exact positive-radius reference preimage. -/
theorem physical_sampling_subcylinder :
    backwardCylinder (kineticAffineInverse P0 scale P) (r / scale) ⊆
      samplingCylinder d m := by
  have hi := kineticAffine_image_cylinder P0 (kineticAffineInverse P0 scale P)
    scale (r / scale) hscale (div_pos hr hscale)
  rw [kineticAffine_apply_inverse P0 hscale.ne', mul_div_cancel₀ r hscale.ne'] at hi
  intro Z hZ
  have hp := hsub (hi ▸ mem_image_of_mem (kineticAffine P0 scale) hZ)
  rw [← physical_sampling_image P0 hscale m] at hp
  simpa only [kineticAffineInverse_apply P0 hscale.ne'] using
    (mem_kineticAffine_image_iff P0 _ hscale.ne' _).mp hp

/-- The local stack-comparison closure lies in the same physical reference closure. -/
theorem physical_sampling_comparison_image_subset :
    kineticAffine P r '' stackComparisonRegion d m ⊆
      kineticAffine P0 scale '' referenceRegion d m (referenceBound m) := by
  let Q := kineticAffineInverse P0 scale P
  have hc : kineticAffine P r = kineticAffine P0 scale ∘ kineticAffine Q (r / scale) := by
    rw [kineticAffine_comp, kineticAffine_apply_inverse P0 hscale.ne',
      mul_div_cancel₀ r hscale.ne']
  rw [hc]
  rintro Z ⟨Y, hY, rfl⟩
  exact ⟨kineticAffine Q (r / scale) Y, (sampling_comparison_image_subset m Q (div_pos hr hscale)
    (physical_sampling_subcylinder P0 P hscale hr m hsub)) ⟨Y, hY, rfl⟩, rfl⟩

end

/-- The comparison region contains each entire forward stack, including its top face. -/
theorem forwardStack_subset_comparison P {r}
    (hr : 0 < r) m :
    forwardStack P r m ⊆ kineticAffine P r '' stackComparisonRegion d m := by
  rw [← kineticAffine_image_forwardStack P hr m]
  apply image_mono
  exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.2

end

/-! # Macroscopic cap comparison stated entirely in physical coordinates -/

/-- The uniform cap comparison applies to every physical sampling subcylinder above cutoff. -/
theorem exists_physical_macroscopic_cap_constant d (hd : 1 ≤ d) lam Lam
    (hlam : 0 < lam) (hLam : lam ≤ Lam) m r0
    (hr0 : 0 < r0) (hr01 : r0 < 1) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧
      ∀ p C_A, 1 ≤ p → ∀ A, FullElliptic lam Lam A →
      ∀ P0 scale, 0 < scale →
      ∀ O, IsOpen O →
        closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
      ∀ u, (∀ Z ∈ O, 0 ≤ u Z) →
        IsAdmissibleSupersolution A O p C_A u →
      ∀ Q r ell, 0 < r → r0 * scale ≤ r →
        backwardCylinder Q r ⊆
          backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale →
        0 ≤ ell → (∀ Z ∈ kineticAffine Q r '' cap d, ell ≤ u Z) →
        ∀ P ∈ backwardCylinder P0 scale, c * ell ≤ u P := by
  obtain ⟨c, hc, hc1, hmacro⟩ :=
    exists_macroscopic_cap_constant d hd lam Lam hlam hLam m r0 hr0 hr01
  refine ⟨c, hc, hc1, ?_⟩
  intro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hbig hsub
    hell hcap P hP
  let Qref := kineticAffineInverse P0 scale Q
  let Pref := kineticAffineInverse P0 scale P
  have hbound := hmacro p C_A hp A hA P0 scale hscale O hO hregion u hnonneg hu
    Qref (r / scale) ell ((le_div_iff₀ hscale).mpr hbig) (physical_sampling_subcylinder P0 Q hscale hr m hsub) hell (by
      simpa [Qref, kineticAffine_apply_inverse P0 hscale.ne', mul_div_cancel₀ r hscale.ne'] using hcap) Pref (by
      apply (kineticAffine_mem_cylinder P0 Pref hscale).mp
      simpa [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hP)
  simpa [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hbound

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth
