module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.MacroscopicPropagationScaling
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped MatrixOrder ENNReal Topology Convolution BigOperators Pointwise ContDiff Matrix.Norms.Elementwise

namespace KineticAleksandrovChallenge

/-- The transported path is a source skeleton on any required closed interval. -/
theorem physicalPath_isSkeleton {d : ℕ} (P0 : KineticPoint d) {scale H : ℝ}
    (hscale : 0 < scale) (start a b : ℝ) {x v : ℝ → Vec d} (hv : Continuous v)
    (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    IsSkeleton (physicalPathPosition P0 scale start x) (physicalPathVelocity P0 scale v)
      (H / scale) a b :=
  ⟨((continuous_const ).add ((hv.comp (continuous_id.div_const _)).const_smul scale)).continuousOn,
    fun s _ => ((by
        apply hasDerivAt_pi.mpr
        intro i
        have h := (((((hasDerivAt_pi.mp (hkin (s / scale ^ 2))) i).comp s ((hasDerivAt_id s).div_const (scale ^ 2))).const_mul (scale ^ 3)).const_add (P0.position i)).add (((hasDerivAt_const s (scale ^ 2 * start)).add
          (hasDerivAt_id s)).mul_const (P0.velocity i))
        have hd : scale ^ 3 * (v (s / scale ^ 2) i * (1 / scale ^ 2)) +
            (0 + 1) * P0.velocity i = physicalPathVelocity P0 scale v s i := by
          simp [physicalPathVelocity, Pi.smul_apply]
          field_simp
          ring
        aesop : HasDerivAt (physicalPathPosition P0 scale start x)
            (physicalPathVelocity P0 scale v s) s)).hasDerivWithinAt,
    fun s _ t _ => by
        have heq : physicalPathVelocity P0 scale v s - physicalPathVelocity P0 scale v t =
            scale • (v (s / scale ^ 2) - v (t / scale ^ 2)) := by
          simp only [physicalPathVelocity, smul_sub]
          abel
        rw [heq, vecEuclideanNorm_smul, abs_of_pos hscale]
        apply (mul_le_mul_of_nonneg_left (hLip (s / scale ^ 2) (t / scale ^ 2)) hscale.le).trans_eq
        rw [← sub_div, abs_div, abs_of_pos (pow_pos hscale 2)]
        field_simp⟩

/-- Closed rectangular envelope of the source cap. -/
def closedCap (d : ℕ) : Set (KineticPoint d) :=
  (KineticPoint.equivProd d) ⁻¹'
    (Icc (-(1 / 4)) (-(1 / 8)) ×ˢ
      (euclideanClosedBall 0 (8⁻¹ ^ 3) ×ˢ
        euclideanClosedBall 0 (1 / 8)))

/-- The cap is contained in its closed envelope. -/
theorem cap_subset_closedCap (d : ℕ) : cap d ⊆ closedCap d := by
  intro P hP
  rcases hP with ⟨ht, ht', hx, hv⟩
  exact ⟨⟨ht.le, ht'.le⟩, euclideanBall_subset_euclideanClosedBall 0 _ hx,
    euclideanBall_subset_euclideanClosedBall 0 _ hv⟩

theorem euclideanClosedBall_subset_euclideanBall {d : ℕ}
    {x₀ : Vec d} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    euclideanClosedBall x₀ r ⊆ euclideanBall x₀ R := by
  intro x hx
  change euclideanSqDist x x₀ < R ^ 2
  change euclideanSqDist x x₀ ≤ r ^ 2 at hx
  nlinarith

/-- The closed envelope lies strictly inside the unit backward cylinder. -/
theorem closedCap_subset_unitCylinder (d : ℕ) :
    closedCap d ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 := by
  intro P hP
  change P.time ∈ Icc (-(1 / 4)) (-(1 / 8)) ∧
    P.position ∈ euclideanClosedBall 0 (8⁻¹ ^ 3) ∧
    P.velocity ∈ euclideanClosedBall 0 (1 / 8) at hP
  rcases hP with ⟨⟨ht, ht'⟩, hx, hv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · exact euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hv
  · simpa [relativePosition, sub_zero] using
      euclideanClosedBall_subset_euclideanBall (by norm_num) (by norm_num) hx

/-- The cap-center affine image is exactly the source propagation start. -/
theorem cap_center_affine {d : ℕ} (P : KineticPoint d) (r : ℝ) :
    kineticAffine P r ⟨-(3 / 16), 0, 0⟩ =
      ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ := by
  ext i
  all_goals simp [stackStartTime, stackStartPosition,
    Pi.add_apply]
  all_goals ring

/-- Native position norm in inverse affine coordinates. -/
theorem inverse_position_norm {d : ℕ} (P0 Z : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    vecEuclideanNorm (kineticAffineInverse P0 r Z).position =
      vecEuclideanNorm (relativePosition P0 Z)/r^3 := by
  change vecEuclideanNorm ((r^3)⁻¹ • relativePosition P0 Z) = _
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
  ring

/-- Native velocity norm in inverse affine coordinates. -/
theorem inverse_velocity_norm {d : ℕ} (P0 Z : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    vecEuclideanNorm (kineticAffineInverse P0 r Z).velocity =
      vecEuclideanNorm (Z.velocity-P0.velocity)/r := by
  change vecEuclideanNorm (r⁻¹ • (Z.velocity-P0.velocity)) = _
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
  ring

/-- The initial tangent corridor lies in the source cap with strict spatial margins. -/
theorem initial_corridor_subset_cap {d : ℕ} (P0 : KineticPoint d) {r : ℝ}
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
  · apply (lt_div_iff₀ hsq).mpr
    have := hZ.1.1
    dsimp [stackStartTime] at this
    nlinarith
  · apply (div_lt_iff₀ hsq).mpr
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

/-- The physical image of an initial tangent is the tangent at the physical initial point. -/
theorem physicalPath_initial_tangent {d : ℕ} (P0 S : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (x v : ℝ → Vec d)
    (hleft : ∀ s ≤ 0, x s = S.position + s • S.velocity ∧ v s = S.velocity)
    (s : ℝ) (hs : s ≤ 0) :
    physicalPathPosition P0 scale S.time x s =
        (kineticAffine P0 scale S).position + s • (kineticAffine P0 scale S).velocity ∧
      physicalPathVelocity P0 scale v s = (kineticAffine P0 scale S).velocity := by
  have he := hleft (s / scale ^ 2) (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg scale))
  constructor
  · unfold physicalPathPosition
    rw [he.1]
    ext i
    simp
    field_simp
    ring
  · unfold physicalPathVelocity
    simp_all

/-- The fixed macroscopic initial tube is contained in the cap of any larger sampling radius. -/
theorem macroscopic_initial_subset_cap {d : ℕ} (P0 P : KineticPoint d)
    {scale r0 r : ℝ} (hscale : 0 < scale) (hr0 : 0 < r0) (hr : r0 ≤ r)
    (x v : ℝ → Vec d)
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
  -- Affine composition identifies the physical source cap center without coordinate changes.
  have physical_cap_center : kineticAffine P0 scale
          ⟨stackStartTime P r, stackStartPosition P r, P.velocity⟩ =
        ⟨stackStartTime (kineticAffine P0 scale P) (scale * r),
          stackStartPosition (kineticAffine P0 scale P) (scale * r),
          (kineticAffine P0 scale P).velocity⟩ := by
    rw [← cap_center_affine P r]
    exact (congrFun (kineticAffine_comp P0 P scale r)
      ⟨-(3 / 16), 0, 0⟩).trans (cap_center_affine _ _)
  have hc := physical_cap_center
  have hsq := pow_le_pow_left₀ hr0.le hr 2
  have hleft' (s : ℝ) (hs : s ≤ 0) :=
    physicalPath_initial_tangent P0 S hscale x v hleft s hs
  rw [congrArg KineticPoint.time hc]
  apply Subset.trans _ (initial_corridor_subset_cap (kineticAffine P0 scale P)
    (mul_pos hscale (hr0.trans_le hr))
    (physicalPathPosition P0 scale S.time x) (physicalPathVelocity P0 scale v)
    (fun s hs => by aesop))
  apply corridor_mono
  · nlinarith
  · simp
  · rw [mul_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr 3) (pow_nonneg hscale.le 3)]
  nlinarith

/-- The uniform cap comparison applies to every physical sampling subcylinder above cutoff. -/
theorem exists_physical_macroscopic_cap_constant (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (m : ℕ) (r0 : ℝ)
    (hr0 : 0 < r0) (hr01 : r0 < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P0 : KineticPoint d) (scale : ℝ), 0 < scale →
      ∀ O : Set (KineticPoint d), IsOpen O →
        closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
        IsComparable A O u →
      ∀ (Q : KineticPoint d) (r ell : ℝ), 0 < r → r0 * scale ≤ r →
        backwardCylinder Q r ⊆
          backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale →
        0 ≤ ell → (∀ Z ∈ kineticAffine Q r '' cap d, ell ≤ u Z) →
        ∀ P ∈ backwardCylinder P0 scale, c * ell ≤ u P := by
  -- A cap on a sampling cylinder of radius at least `r0` controls the entire target cylinder.
  -- The cap premise is the local near-full conclusion, to be discharged by the density argument.
  obtain ⟨c, hc, hc1, hmacro⟩ : ∃ c , 0 < c ∧ c ≤ 1 ∧
          ∀ A , FullElliptic lam Lam A →
          ∀ P0 scale, 0 < scale →
          ∀ O , IsOpen O →
            closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) ⊆ O →
          ∀ u , (∀ Z ∈ O, 0 ≤ u Z) →
            IsComparable A O u →
          ∀ Q r ell, r0 ≤ r →
            backwardCylinder Q r ⊆ samplingCylinder d m → 0 ≤ ell →
            (∀ Z ∈ kineticAffine (kineticAffine P0 scale Q) (scale * r) '' cap d,
              ell ≤ u Z) →
            ∀ P ∈ backwardCylinder ⟨0, 0, 0⟩ 1,
              c * ell ≤ u (kineticAffine P0 scale P) := by
      let M := (m : ℝ) + 3
      have hM : 0 < M := by positivity
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hr02 : r0 ^ 2 ≤ 1 := by nlinarith only [hr0, hr01]
      have hr03 : r0 ^ 3 ≤ 1 := (pow_le_pow_left₀ hr0.le hr01.le 3).trans_eq (by norm_num)
      obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
        (r0 ^ 2 / (32 * M)) (macroscopicAcceleration m * Real.sqrt M)
        (r0 ^ 3 / (1024 * M ^ (3 / 2 : ℝ))) (r0 / (16 * Real.sqrt M))
        hlam hLam (by positivity) (by
          apply (div_le_one (by positivity)).mpr
          linarith only [hr02, hm])
        (by unfold macroscopicAcceleration; positivity) (by positivity) (by positivity)
      refine ⟨c, hc, hc1, ?_⟩
      intro A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hQ hell hcap
        P hP
      have hrp := hr0.trans_le hr
      let S : KineticPoint d := ⟨stackStartTime Q r, stackStartPosition Q r, Q.velocity⟩
      -- Every sampling subcylinder's cap center is a valid reference-path start.
      have sampling_cap_center_mem : ⟨stackStartTime Q r, stackStartPosition Q r, Q.velocity⟩ ∈
            closure (samplingCylinder d m) := by
        apply subset_closure
        apply hQ
        rw [← cap_center_affine Q r]
        apply (kineticAffine_mem_cylinder Q _ hrp).mpr
        -- The literal cap-center point has strict margins in the source cap.
        exact (closedCap_subset_unitCylinder d) (cap_subset_closedCap d (by norm_num [cap, euclideanBall]))
      have hS := sampling_cap_center_mem
      obtain ⟨x, v, hxP, hvP, hleft, hvc, hxd, hLip, hcorr⟩ :=
        exists_reference_corridor m S P hS hP
      obtain ⟨hTlo, hThi, _, _⟩ := reference_endpoint_bounds m S P hS hP
      let tminus := (kineticAffine P0 scale S).time
      let TP := scale ^ 2 * (P.time - S.time)
      have ht : (kineticAffine P0 scale P).time - tminus = TP := by
        dsimp only [kineticAffine, tminus, TP]
        ring
      have htminus : tminus = P0.time + scale ^ 2 * S.time := rfl
      have hTPlo : (r0 ^ 2 / 32) * scale ^ 2 ≤ TP := by
        have he := mul_le_mul_of_nonneg_left hTlo (sq_nonneg scale)
        have hn : r0 ^ 2 / 32 ≤ m + 1 := by linarith only [hr02, hm]
        exact (mul_le_mul_of_nonneg_right hn (sq_nonneg scale)).trans (by
          simpa only [mul_comm] using he)
      have hTPhi : TP ≤ M * scale ^ 2 := (mul_le_mul_of_nonneg_left hThi (sq_nonneg scale)).trans_eq (mul_comm _ _)
      obtain ⟨hscT, hscH, hscX, hscV⟩ := macroscopic_propagation_scaling m r0 hscale
      let xp := physicalPathPosition P0 scale S.time x
      let vp := physicalPathVelocity P0 scale v
      have hsk := physicalPath_isSkeleton P0 hscale S.time
        (-((r0 ^ 2 / 32) * scale ^ 2)) TP hvc hxd hLip
      -- Transported path endpoints match the affine target exactly.
      obtain ⟨hxend, hvend⟩ : physicalPathPosition P0 scale S.time x (scale ^ 2 * (P.time - S.time)) =
              (kineticAffine P0 scale P).position ∧
            physicalPathVelocity P0 scale v (scale ^ 2 * (P.time - S.time)) =
              (kineticAffine P0 scale P).velocity := by
        have ht : (scale ^ 2 * (P.time - S.time)) / scale ^ 2 = P.time - S.time := by
          field_simp
        constructor
        · unfold physicalPathPosition
          rw [ht, hxP]
          ext i
          simp only [kineticAffine]
          ring
        · unfold physicalPathVelocity
          simp_all
      have hcphys : corridor tminus (-((r0 ^ 2 / 32) * scale ^ 2)) TP
          ((r0 ^ 3 / 1024) * scale ^ 3) ((r0 / 16) * scale) xp vp ⊆ O := by
        apply Subset.trans _ (fun Z hZ => hregion (subset_closure hZ))
        -- A transported unit-width corridor lies in the transported reference region.
        have physical_corridor_subset_image : corridor (P0.time + scale ^ 2 * S.time) (-(scale ^ 2)) (scale ^ 2 * (P.time - S.time))
              (scale ^ 3) scale (physicalPathPosition P0 scale S.time x)
              (physicalPathVelocity P0 scale v) ⊆ kineticAffine P0 scale '' (referenceRegion d m (referenceBound m)) := by
          intro Q hQ
          let s := Q.time - (P0.time + scale ^ 2 * S.time)
          let Z := kineticAffineInverse P0 scale Q
          have hs : Z.time - S.time = s / scale ^ 2 := by
            dsimp only [Z, s, kineticAffineInverse]
            field_simp
            ring
          have hx : Z.position - x (Z.time - S.time) =
              (scale ^ 3)⁻¹ • (Q.position - physicalPathPosition P0 scale S.time x s) := by
            rw [hs]
            ext i
            simp only [Z, kineticAffineInverse, physicalPathPosition, relativePosition,
              Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp
            ring
          have hv : Z.velocity - v (Z.time - S.time) =
              scale⁻¹ • (Q.velocity - physicalPathVelocity P0 scale v s) := by
            rw [hs]
            ext i
            simp only [Z, kineticAffineInverse, physicalPathVelocity, relativeVelocity,
              Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp
            ring
          apply (mem_kineticAffine_image_iff P0 Q hscale.ne' (referenceRegion d m (referenceBound m))).mpr
          apply hcorr
          refine ⟨?_, ?_, ?_⟩
          · rw [hs]
            constructor
            · apply (le_div_iff₀ (pow_pos hscale 2)).mpr
              simpa only [neg_one_mul] using hQ.1.1
            · exact (div_le_iff₀ (pow_pos hscale 2)).mpr
                (hQ.1.2.trans_eq (mul_comm (scale ^ 2) (P.time - S.time)))
          · rw [hx, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hscale 3))]
            exact (mul_le_mul_of_nonneg_left hQ.2.1
              (inv_nonneg.mpr (pow_nonneg hscale.le 3))).trans_eq (inv_mul_cancel₀ (pow_ne_zero 3 hscale.ne'))
          · rw [hv, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hscale)]
            exact (mul_le_mul_of_nonneg_left hQ.2.2 (inv_nonneg.mpr hscale.le)).trans_eq (inv_mul_cancel₀ hscale.ne')
        apply Subset.trans _ (physical_corridor_subset_image)
        rw [htminus]
        apply corridor_mono
        · nlinarith only [mul_le_mul_of_nonneg_right hr02 (sq_nonneg scale), sq_nonneg scale]
        · exact le_rfl
        · nlinarith only [mul_le_mul_of_nonneg_right hr03 (pow_nonneg hscale.le 3),
            pow_nonneg hscale.le 3]
        · nlinarith only [mul_le_mul_of_nonneg_right hr01.le hscale.le, hscale]
      have hPO :=
        hregion (subset_closure ⟨P, unitCylinder_subset_reference d m hP, rfl⟩)
      have hcapInitial := macroscopic_initial_subset_cap P0 Q hscale hr0 hr x v hleft
      have hfinal := hprop (M * scale ^ 2) (mul_pos hM (sq_pos_of_pos hscale))
        A hA O hO tminus (kineticAffine P0 scale P) hPO
      rw [ht, neg_mul, hscT, hscH, hscX, hscV] at hfinal
      apply hfinal hTPlo hTPhi xp vp
        (by simpa only [macroscopicAcceleration] using hsk) hxend hvend hcphys
        ell hell u hnonneg hu
      intro Z hZ htZ
      apply hcap Z
      apply hcapInitial
      exact ⟨⟨hZ.1.1, sub_nonpos.mpr htZ⟩, hZ.2⟩
  refine ⟨c, hc, hc1, ?_⟩
  intro A hA P0 scale hscale O hO hregion u hnonneg hu Q r ell hr hbig hsub
    hell hcap P hP
  let Qref := kineticAffineInverse P0 scale Q
  let Pref := kineticAffineInverse P0 scale P
  have hrref : r0 ≤ r / scale := (le_div_iff₀ hscale).mpr hbig
  have hsubref := physical_sampling_subcylinder P0 Q hscale hr m hsub
  have hPref : Pref ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
    apply (kineticAffine_mem_cylinder P0 Pref hscale).mp
    simpa only [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hP
  have hcapref : ∀ Z ∈ kineticAffine (kineticAffine P0 scale Qref) (scale * (r / scale)) ''
      cap d, ell ≤ u Z := by
    simpa only [Qref, kineticAffine_apply_inverse P0 hscale.ne',
      mul_div_cancel₀ r hscale.ne'] using hcap
  have hbound := hmacro A hA P0 scale hscale O hO hregion u hnonneg hu
    Qref (r / scale) ell hrref hsubref hell hcapref Pref hPref
  simpa only [Pref, kineticAffine_apply_inverse P0 hscale.ne'] using hbound

/-- Reference-set containment automatically preserves the admissibility domain. -/
theorem buffered_reference_preserves_domain {d : ℕ} (P0 : KineticPoint d) {R eps L : ℝ}
    (hR : 0 < R) (m : ℕ)
    (hunit : kineticAffine ⟨0, 0, 0⟩ eps '' referenceRegion d m L ⊆
      backwardCylinder ⟨0, 0, 0⟩ 1)
    (O : Set (KineticPoint d)) (hO : closure (backwardCylinder P0 R) ⊆ O) :
    closure (kineticAffine P0 (R * eps) '' referenceRegion d m L) ⊆ O := by
  apply (closure_mono ?_).trans hO
  rw [← kineticAffine_image_unitCylinder P0 hR]
  rintro _ ⟨P, hP, rfl⟩
  have hcomp := congrFun (kineticAffine_comp P0 ⟨0, 0, 0⟩ R eps) P
  have hzero : kineticAffine P0 R ⟨0, 0, 0⟩ = P0 := by
    aesop
  grind

/-- Relative superlevels are measurable without assuming global measurability of u. -/
theorem measurableSet_superlevel_inter {d : ℕ} {O E : Set (KineticPoint d)}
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
theorem superlevel_inter_isBounded {d : ℕ} {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) (u : KineticPoint d → ℝ) (ell : ℝ) :
    Bornology.IsBounded ({P | ell ≤ u P} ∩ E) :=
  hE.subset inter_subset_right

/-- All subcylinder comparison boxes share the same reference region. -/
theorem sampling_comparison_image_subset {d : ℕ} (m : ℕ) (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ samplingCylinder d m) :
    kineticAffine P r '' stackComparisonRegion d m ⊆ referenceRegion d m (referenceBound m) := by
  -- Subcylinders have radius at most one and centers in the bounded sampling closure.
  obtain ⟨hr1, htlo, htup, hx, hv⟩ : r ≤ 1 ∧ -(m + 3) ≤ P.time ∧ P.time ≤ -(m + 2) ∧
        vecEuclideanNorm P.position ≤ 1 ∧ vecEuclideanNorm P.velocity ≤ 1 := by
    have hc := closure_mono hsub
      (top_mem_closure_cylinder P hr (center_mem_euclideanBall _ hr))
    have hb := sampling_closure_bounds d m P hc
    -- The free-transport center at the bottom time belongs to the cylinder closure.
    have hbottom := (sampling_closure_bounds d m _
      (closure_mono hsub (by
          let f : ℝ → KineticPoint d := fun t =>
            ⟨t, P.position + (t - P.time) • P.velocity, P.velocity⟩
          have hsub : f '' Ioo (P.time - r ^ 2) P.time ⊆ backwardCylinder P r := by
            rintro _ ⟨t, ht, rfl⟩
            refine ⟨ht.1, ht.2, center_mem_euclideanBall _ hr, ?_⟩
            have heq : relativePosition P (f t) = 0 := by
              ext i
              simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
              ring
            rw [heq]
            exact center_mem_euclideanBall 0 (pow_pos hr 3)
          have ht : P.time - r ^ 2 ∈ closure (Ioo (P.time - r ^ 2) P.time) := by
            rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
            exact ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩
          have h := closure_mono hsub
            ((KineticPoint.continuous_mk continuous_id
            (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
            continuous_const).continuousOn.image_closure (mem_image_of_mem f ht))
          aesop))).1
    exact ⟨by nlinarith, hb⟩
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hr3 : r ^ 3 ≤ 1 := by
    nlinarith
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨hytlo, hytup, hyx, hyv⟩ := hY
  have hytime : |Y.time| ≤ m + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have htxlo := mul_lt_mul_of_pos_left hytlo (sq_pos_of_pos hr)
  have htxup := mul_le_mul_of_nonneg_left hytup.le (sq_nonneg r)
  have htm := mul_le_mul_of_nonneg_right hr2 (show 0 ≤ (m : ℝ) + 1 by positivity)
  have hyxscaled : r ^ 3 * vecEuclideanNorm Y.position ≤ stackPathBound m + 1 := by
    simpa using mul_le_mul hr3 hyx.le (vecEuclideanNorm_nonneg _) (by norm_num)
  have hyvscaled : r * vecEuclideanNorm Y.velocity ≤ stackPathBound m + 1 := by
    simpa using mul_le_mul hr1 hyv.le (vecEuclideanNorm_nonneg _) (by norm_num)
  have htimescaled : r ^ 2 * |Y.time| ≤ m + 3 := by
    have he := mul_le_mul hr2 hytime (abs_nonneg _) (by norm_num)
    simpa using he
  have htransport : vecEuclideanNorm ((r ^ 2 * Y.time) • P.velocity) ≤ m + 3 := by
    rw [vecEuclideanNorm_smul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have he := mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg r) (abs_nonneg Y.time))
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -(m + 5) < P.time + r ^ 2 * Y.time
    linarith
  · change P.time + r ^ 2 * Y.time < 0
    linarith
  · change vecEuclideanNorm
        (P.position + r ^ 3 • Y.position + (r ^ 2 * Y.time) • P.velocity) < referenceBound m
    have he := vecEuclideanNorm_add_le
      (P.position + r ^ 3 • Y.position) ((r ^ 2 * Y.time) • P.velocity)
    have he' := vecEuclideanNorm_add_le P.position (r ^ 3 • Y.position)
    rw [vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3)] at he'
    dsimp only [referenceBound]
    linarith
  · change vecEuclideanNorm (P.velocity + r • Y.velocity) < referenceBound m
    have he := vecEuclideanNorm_add_le P.velocity (r • Y.velocity)
    rw [vecEuclideanNorm_smul, abs_of_pos hr] at he
    dsimp only [referenceBound]
    linarith

/-- The local stack-comparison closure lies in the same physical reference closure. -/
theorem physical_sampling_comparison_image_subset {d : ℕ} (P0 P : KineticPoint d)
    {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) (m : ℕ)
    (hsub : backwardCylinder P r ⊆
      backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) :
    kineticAffine P r '' stackComparisonRegion d m ⊆
      kineticAffine P0 scale '' referenceRegion d m (referenceBound m) := by
  let Q := kineticAffineInverse P0 scale P
  have hi := sampling_comparison_image_subset m Q (div_pos hr hscale) (physical_sampling_subcylinder P0 P hscale hr m hsub)
  have hc : kineticAffine P r = kineticAffine P0 scale ∘ kineticAffine Q (r / scale) := by
    rw [kineticAffine_comp, kineticAffine_apply_inverse P0 hscale.ne',
      mul_div_cancel₀ r hscale.ne']
  rw [hc]
  grind

/-- The uniform path constant exceeds the source's required minimum. -/
theorem stackPathBound_large (m : ℕ) : m+3 ≤ stackPathBound m := by
  dsimp [stackPathBound]
  linarith

/-- Weak endpoint inequalities hold throughout the unit-stack closure. -/
theorem closure_unitStack_bounds (d m : ℕ) :
    closure (forwardStack (⟨0,0,0⟩ : KineticPoint d) 1 m) ⊆
      {P | 0 ≤ P.time ∧ P.time ≤ m ∧
        vecEuclideanNorm P.position ≤ m+2 ∧
        vecEuclideanNorm P.velocity ≤ 1} := by
  apply closure_minimal
  · intro P hP
    simp at hP
    have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity)).mp
      hP.2.2.2
    have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hP.2.2.1
    simp [relativePosition, sub_zero] at hx hv
    exact ⟨hP.1.le, hP.2.1, hx.le, hv.le⟩
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (continuous_vecEuclideanNorm.comp continuous_position)
          continuous_const).inter
          (isClosed_le (continuous_vecEuclideanNorm.comp continuous_velocity)
            continuous_const)))

/-- The same fixed comparison region encloses both reference closures. -/
theorem stackComparisonRegion_geometry (d m : ℕ) :
    IsOpen (stackComparisonRegion d m) ∧ Bornology.IsBounded (stackComparisonRegion d m) ∧
      closure (backwardCylinder ⟨0,0,0⟩ 1) ⊆ stackComparisonRegion d m ∧
      closure (forwardStack ⟨0,0,0⟩ 1 m) ⊆
        stackComparisonRegion d m :=
  ⟨((isOpen_lt continuous_const continuous_time).inter
        ((isOpen_lt continuous_time continuous_const).inter
          ((isOpen_lt (continuous_vecEuclideanNorm.comp continuous_position)
            continuous_const).inter
            (isOpen_lt (continuous_vecEuclideanNorm.comp continuous_velocity)
              continuous_const)))), (by
                  have hL : 0 ≤ stackPathBound m+1 := by dsimp [stackPathBound]; positivity
                  apply ((KineticPoint.homeomorphProd d).isCompact_preimage.mpr
                    (isCompact_Icc.prod ((isCompact_euclideanClosedBall _ hL).prod
                      (isCompact_euclideanClosedBall _ hL)))).isBounded.subset
                  intro P hP
                  refine ⟨⟨hP.1.le, hP.2.1.le⟩, ?_, ?_⟩
                  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
                    change vecEuclideanNorm (P.position-0) ≤ stackPathBound m+1
                    simpa using hP.2.2.1.le
                  · apply (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hL).mpr
                    change vecEuclideanNorm (P.velocity-0) ≤ stackPathBound m+1
                    simpa using hP.2.2.2.le),
    (by
        intro P hP
        have hb := closure_cylinder_bounds ⟨0,0,0⟩ 1 hP
        simp only [relativePosition, sub_zero, smul_zero, one_pow, zero_sub] at hb
        have hx := vecEuclideanNorm_sq P.position
        have hv := vecEuclideanNorm_sq P.velocity
        have hL := stackPathBound_large m
        refine ⟨by linarith [hb.1], by linarith [hb.2.1], ?_, ?_⟩ <;>
          nlinarith [hb.2.2.1, hb.2.2.2]), (by
        intro P hP
        have hb := closure_unitStack_bounds d m hP
        have hL := stackPathBound_large m
        exact ⟨by linarith [hb.1], by linarith [hb.2.1],
          by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩)⟩

/-- Membership in a forward stack is transported from the source unit stack. -/
theorem kineticAffine_mem_forwardStack {d : ℕ} (P₀ P : KineticPoint d)
    {R : ℝ} (hR : 0 < R) (m : ℕ) :
    kineticAffine P₀ R P ∈ forwardStack P₀ R m ↔
      P ∈ forwardStack ⟨0, 0, 0⟩ 1 m := by
  have hx : R ^ 3 • P.position ∈
      euclideanBall 0 ((m + 2 : ℕ) * R ^ 3) ↔
      P.position ∈ euclideanBall 0 (m + 2 : ℕ) := by
    have hm : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hm (pow_pos hR 3)),
      mem_euclideanBall_iff_vecEuclideanNorm_lt hm]
    simp only [sub_zero, vecEuclideanNorm_smul, abs_of_pos (pow_pos hR 3)]
    rw [mul_comm ((m + 2 : ℕ) : ℝ), mul_lt_mul_iff_right₀ (pow_pos hR 3)]
  simp only [mem_forwardStack_iff, kineticAffine_time, kineticAffine_velocity,
    relativePosition_kineticAffine, one_pow]
  simp only [relativePosition, sub_zero, smul_zero, mul_one]
  rw [add_comm P₀.velocity, affine_mem_euclideanBall_iff_of_pos P₀.velocity P.velocity hR]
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
    kineticAffine P₀ R '' forwardStack ⟨0, 0, 0⟩ 1 m =
      forwardStack P₀ R m := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact (kineticAffine_mem_forwardStack P₀ Q hR m).mpr hQ
  · intro hP
    refine ⟨kineticAffineInverse P₀ R P, ?_, kineticAffine_apply_inverse P₀ hR.ne' P⟩
    apply (kineticAffine_mem_forwardStack P₀ _ hR m).mp
    simpa [kineticAffine_apply_inverse P₀ hR.ne' P] using hP

/-- The comparison region contains each entire forward stack, including its top face. -/
theorem forwardStack_subset_comparison {d : ℕ} (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (m : ℕ) :
    forwardStack P r m ⊆ kineticAffine P r '' stackComparisonRegion d m := by
  rw [← kineticAffine_image_forwardStack P hr m]
  apply image_mono
  exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.2

/-- Sampling-cylinder closures remain inside the buffered comparison closure. -/
theorem physical_sampling_closure_subset {d : ℕ} (P0 : KineticPoint d) {scale : ℝ}
    (hscale : 0 < scale) (m : ℕ) :
    closure (backwardCylinder (kineticAffine P0 scale (samplingCenter d m)) scale) ⊆
      closure (kineticAffine P0 scale '' referenceRegion d m (referenceBound m)) := by
  rw [← physical_sampling_image P0 hscale m]
  apply closure_mono
  apply image_mono
  exact subset_closure.trans (sampling_closure_subset_reference d m (referenceBound_large m))

/-- A sufficiently small scale places the buffered reference set inside the unit cylinder. -/
theorem referenceRegion_scaled_subset_unit (d m : ℕ) {L eps : ℝ}
    (heps : 0 < eps) (heps1 : eps ≤ 1) (ht : eps * (m + 5) < 1)
    (hspace : eps * L < 1) :
    kineticAffine ⟨0, 0, 0⟩ eps '' referenceRegion d m L ⊆
      backwardCylinder ⟨0, 0, 0⟩ 1 := by
  have heps2 : eps ^ 2 ≤ eps := by nlinarith
  have heps3 : eps ^ 3 ≤ eps := by
    nlinarith
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨hlo, hhi, hx, hv⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 - 1 ^ 2 < 0 + eps ^ 2 * P.time
    nlinarith
  · simpa using mul_neg_of_pos_of_neg (pow_pos heps 2) hhi
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
    change vecEuclideanNorm (0 + eps • P.velocity - 0) < 1
    rw [zero_add, sub_zero, vecEuclideanNorm_smul, abs_of_pos heps]
    nlinarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by norm_num)).mpr
    have hrel : relativePosition ⟨0, 0, 0⟩
        (kineticAffine ⟨0, 0, 0⟩ eps P) = eps ^ 3 • P.position := by
      simp
    rw [hrel, sub_zero, vecEuclideanNorm_smul, abs_of_pos (pow_pos heps 3)]
    norm_num only
    have hx0 := vecEuclideanNorm_nonneg P.position
    nlinarith

/-- One smaller reference scale preserves all positivity and admissibility data. -/
theorem exists_reference_geometry (d m : ℕ) :
    ∃ eps , 0 < eps ∧ eps < 1 ∧
      IsOpen (referenceRegion d m (referenceBound m)) ∧
      Bornology.IsBounded (referenceRegion d m (referenceBound m)) ∧
      closure (samplingCylinder d m) ⊆ referenceRegion d m (referenceBound m) ∧
      backwardCylinder ⟨0, 0, 0⟩ 1 ⊆
        referenceRegion d m (referenceBound m) ∧
      kineticAffine ⟨0, 0, 0⟩ eps ''
        referenceRegion d m (referenceBound m) ⊆
        backwardCylinder ⟨0, 0, 0⟩ 1 ∧
      closure (kineticAffine ⟨0, 0, 0⟩ eps '' samplingCylinder d m) ⊆
        backwardCylinder ⟨0, 0, 0⟩ 1 := by
  have hL := referenceBound_large m
  -- Every finite positive spatial bound admits a scale preserving the unit domain.
  obtain ⟨eps, heps, heps1, himage⟩ : ∃ eps , 0 < eps ∧ eps < 1 ∧
        kineticAffine ⟨0, 0, 0⟩ eps '' referenceRegion d m (referenceBound m) ⊆
          backwardCylinder ⟨0, 0, 0⟩ 1 := by
    let D := 2 * (m + 5 + (referenceBound m) + 1)
    let eps := D⁻¹
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hD : 0 < D := by positivity
    have heps := inv_pos.mpr hD
    have heq := inv_mul_cancel₀ hD.ne'
    have heps1 : eps < 1 := by
      nlinarith
    have htime : eps * (m + 5) < 1 := by
      nlinarith
    have hspace : eps * (referenceBound m) < 1 := by
      nlinarith
    exact ⟨eps, heps, heps1,
      referenceRegion_scaled_subset_unit d m heps heps1.le htime hspace⟩
  have hsigma := sampling_closure_subset_reference d m hL
  refine ⟨eps, heps, heps1, isOpen_referenceRegion d m _,
    isBounded_referenceRegion d m (le_of_lt (lt_trans (by norm_num) hL)), hsigma,
    unitCylinder_subset_reference d m, himage, ?_⟩
  let e := kineticAffineHomeomorph (⟨0, 0, 0⟩ : KineticPoint d) eps heps.ne'
  change closure (e '' samplingCylinder d m) ⊆ _
  rw [← e.image_closure]
  exact (image_mono hsigma).trans himage

/-- An integer height makes the ink-spots multiplier contractive. -/
theorem exists_contractive_stack_height {c eta : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ m : ℕ, 0 < m ∧ 0 < (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) ∧
      (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) < 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1-c*eta)/(c*eta))
  have hce : 0 < c*eta := mul_pos hc heta
  -- Positive gain and threshold make the density factor strictly between zero and one.
  have density_factor_pos_lt_one : 0 < 1-c*eta ∧ 1-c*eta < 1 := by constructor <;> nlinarith
  have hf := density_factor_pos_lt_one
  have hmpos : 0 < (m : ℝ) := (div_pos hf.1 hce).trans hm
  have hmn : 0 < m := by exact_mod_cast hmpos
  refine ⟨m, hmn, mul_pos (div_pos (by linarith) hmpos) hf.1, ?_⟩
  have hmul := (div_lt_iff₀ hce).mp hm
  have heq : (((m : ℝ)+1)/(m : ℝ))*(1-c*eta) =
      (((m : ℝ)+1)*(1-c*eta))/(m : ℝ) := by ring
  rw [heq]
  apply (div_lt_iff₀ hmpos).mpr
  nlinarith

/-- The source acceleration coefficient depends only on the stack height. -/
def stackAcceleration (m : ℕ) : ℝ := 384*(m+2)+32

/-- Travel duration from the cap-center start to a prescribed stack endpoint. -/
def stackTravelTime {d : ℕ} (P0 P : KineticPoint d) (r : ℝ) : ℝ :=
  P.time-stackStartTime P0 r

/-- Travel duration and displacement mismatches supplied by a source stack endpoint. -/
theorem stack_endpoint_data {d : ℕ} (P0 P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hP : P ∈ forwardStack P0 r m) :
    r^2/8 ≤ stackTravelTime P0 P r ∧
      stackTravelTime P0 P r ≤ (m+1)*r^2 ∧
      vecEuclideanNorm (P.position-stackStartPosition P0 r-
        stackTravelTime P0 P r • P0.velocity) ≤ (m+2)*r^3 ∧
      vecEuclideanNorm (P.velocity-P0.velocity) ≤ r := by
  have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity)).mp hP.2.2.2
  rw [sub_zero] at hx
  have heq : P.position-stackStartPosition P0 r-stackTravelTime P0 P r • P0.velocity =
      relativePosition P0 P := by
    ext i
    simp [stackStartPosition, stackTravelTime, stackStartTime, relativePosition,
      smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hP.2.2.1).le⟩
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.1]
  · unfold stackTravelTime stackStartTime
    nlinarith only [hP.2.1]
  · rw [heq]
    push_cast at hx
    exact hx.le

/-- A stack endpoint admits a tangent-extended skeleton with uniform path bounds. -/
theorem exists_stack_path {d : ℕ} (P0 P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (hP : P ∈ forwardStack P0 r m) :
    ∃ x v ,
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
  have hT := lt_of_lt_of_le (by positivity) hlo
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
  -- Uniform Euclidean acceleration bound for the source stack Hermite path.
  refine ⟨x, v, skeleton_mono_bound
    (extendPosition_isSkeleton hT.le hH hsk _ _)
    (by
        have h₁ : 6*vecEuclideanNorm ((P.position)-(stackStartPosition P0 r)-(stackTravelTime P0 P r) • (P0.velocity))/(stackTravelTime P0 P r)^2 ≤
            6*((m+2)*r^3)/(r^2/8)^2 := by
          gcongr
        have h₂ : 4*vecEuclideanNorm ((P.velocity)-(P0.velocity))/(stackTravelTime P0 P r) ≤ 4*r/(r^2/8) := by
          gcongr
        have heq : 6*((m+2)*r^3)/(r^2/8)^2+4*r/(r^2/8) = stackAcceleration m/r := by
          unfold stackAcceleration
          field_simp
          ring
        linarith),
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

/-- The cap-center free-transport displacement equals the path displacement. -/
theorem stack_relative_path {d : ℕ} (P0 : KineticPoint d) (r s : ℝ)
    (z : Vec d) :
    z-P0.position-(stackStartTime P0 r+s-P0.time) • P0.velocity =
      z-stackStartPosition P0 r-s • P0.velocity := by
  ext i
  simp [stackStartTime, stackStartPosition, Pi.sub_apply]
  ring

end KineticAleksandrovChallenge
