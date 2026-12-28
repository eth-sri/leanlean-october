module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Holder.MacroscopicPropagationScaling
public import HypoellipticAleksandrov.Holder.NearFull
public import HypoellipticAleksandrov.Autonomous.Propagation
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Autonomous.VisitTimeQuadraticZeroOffWindow
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology Classical ENNReal MatrixOrder

namespace KineticAleksandrovChallenge

/-- A fixed positive patch reaches every endpoint with the indicated bounded displacement.
The displacement is measured relative to the initial transport velocity. -/
theorem return_fixed_patch_path (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 8) :
    ∃ c , 0 < c ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ (z P : Point) k,
      1 / 2 ≤ z.time → 1 / 2 ≤ P.time - z.time → P.time - z.time ≤ 3 →
      vecEuclideanNorm (P.position - z.position -
        (P.time - z.time) • z.velocity) ≤ 12 →
      vecEuclideanNorm (P.velocity - z.velocity) ≤ 4 →
      0 ≤ k → (∀ q ∈ backwardCylinder z r, k ≤ u q) → c * k ≤ u P := by
  obtain ⟨c, hc, _hc1, hprop⟩ := propagation 1 (by omega) lam Lam hlam hLam
    1000 (r ^ 3 / 2) (r / 2) (r ^ 2 / 8) 4
    (by norm_num) (by positivity) (by positivity) (by positivity)
    (by nlinarith [sq_nonneg r])
  obtain ⟨C_A, hadm⟩ := return_solution_admissible hlam hLam
  refine ⟨c, hc, ?_⟩
  intro A u hu z P k hzt hgap hgap1 hx hv hk hpatch
  let a := r ^ 2 / 8
  let tminus := z.time - a
  let T := P.time - tminus
  let x0 := z.position - a • z.velocity
  let xh := hermitePosition T x0 z.velocity P.position P.velocity
  let vh := hermiteVelocity T x0 z.velocity P.position P.velocity
  have hr2 : r ^ 2 ≤ 1 / 64 := by nlinarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hT : 0 < T := by linarith
  have hThi : T ≤ 4 := by dsimp [T, tminus, a]; linarith
  have hres : P.position - x0 - T • z.velocity =
      P.position - z.position - (P.time - z.time) • z.velocity := by
    module
  have hacc : 6 * vecEuclideanNorm (P.position - x0 - T • z.velocity) / T ^ 2 +
      4 * vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 1000 := by
    rw [hres]
    have h₁ : 6 * vecEuclideanNorm
        (P.position - z.position - (P.time - z.time) • z.velocity) / T ^ 2 ≤ 288 := by
      apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
      nlinarith
    have h₂ : 4 * vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 32 := by
      apply (div_le_iff₀ hT).mpr
      nlinarith
    linarith
  have hs := hermite_isSkeleton hT x0 z.velocity P.position P.velocity
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hacc0 : 0 ≤ 6 * vecEuclideanNorm (P.position - x0 - T • z.velocity) / T ^ 2 +
      4 * vecEuclideanNorm (P.velocity - z.velocity) / T :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg _))
      (sq_nonneg T))
      (div_nonneg (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg _)) hT.le)
  have hsk : IsSkeleton x v 1000 (-a) T := by
    apply skeleton_mono_bound (extendPosition_isSkeleton hT.le hacc0 hs (-a) T)
    exact hacc
  have hleft (s : ℝ) (hs : s ≤ 0) : x s = x0 + s • z.velocity ∧ v s = z.velocity := by
    constructor
    · dsimp only [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp only [xh, vh, hermitePosition_zero, hermiteVelocity_zero, sub_zero]
    · dsimp only [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  have hxend : x T = P.position := by
    rw [show x T = xh T from extendPosition_eq hT.le hs (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  have hvend : v T = P.velocity := by
    rw [show v T = vh T from extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  have htube : corridor tminus (-a) T (r ^ 3 / 2) (r / 2) x v ⊆
      {q | 0 < q.time} := by
    intro q hq
    change 0 < q.time
    have hqt := hq.1.1
    dsimp [tminus, a] at hqt
    linarith
  apply hprop _ (autonomous_fullElliptic A)
    _ (isOpen_lt continuous_const continuous_time) tminus P
    (by change 0 < P.time; linarith) (by linarith) hThi
    x v hsk hxend hvend htube k hk u (fun q hq => hu.2.1 q hq) (hadm A u hu).1.isComparable
  intro q hq hqt
  change q.time - tminus ∈ Icc (-a) T ∧
    vecEuclideanNorm (q.position - x (q.time - tminus)) ≤ r ^ 3 / 2 ∧
    vecEuclideanNorm (q.velocity - v (q.time - tminus)) ≤ r / 2 at hq
  have hs0 := sub_nonpos.mpr hqt
  obtain ⟨hxq, hvq⟩ := hleft (q.time - tminus) hs0
  apply hpatch q
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := hq.1.1
    dsimp [tminus, a] at ht
    nlinarith [sq_pos_of_pos hr]
  · linarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
    rw [hvq] at hq
    exact hq.2.2.trans_lt (by linarith)
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mpr
    simp only [sub_zero]
    have he : relativePosition z q = q.position - x (q.time - tminus) := by
      rw [hxq]
      dsimp [relativePosition, x0, tminus]
      module
    rw [he]
    exact hq.2.1.trans_lt (by nlinarith [pow_pos hr 3])

theorem norm_point_sub_le (x y : Vec 1) :
    vecEuclideanNorm (x - y) ≤ vecEuclideanNorm x + vecEuclideanNorm y := by
  simpa [sub_eq_add_neg, vecEuclideanNorm_neg] using
    vecEuclideanNorm_add_le x (-y)

/-- Coordinate bounds for every point in the closure of a source backward cylinder. -/
theorem returnCylinder_bounds (z p : Point) (r : ℝ) (hr : 0 < r)
    (hp : p ∈ closure (backwardCylinder z r)) :
    |p.time - z.time| ≤ r ^ 2 ∧
      vecEuclideanNorm (p.velocity - z.velocity) ≤ r ∧
      vecEuclideanNorm (relativePosition z p) ≤ r ^ 3 := by
  have hclosed : IsClosed {q | |q.time - z.time| ≤ r ^ 2 ∧
      vecEuclideanNorm (q.velocity - z.velocity) ≤ r ∧
      vecEuclideanNorm (relativePosition z q) ≤ r ^ 3} := by
    apply (isClosed_le ((continuous_time.sub continuous_const).abs) continuous_const).inter
    apply (isClosed_le
      (continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
      continuous_const).inter
    exact isClosed_le
      (continuous_vecEuclideanNorm.comp
        ((continuous_position.sub continuous_const).sub
          ((continuous_time.sub continuous_const).smul continuous_const)))
      continuous_const
  apply closure_minimal ?_ hclosed hp
  intro q hq
  refine ⟨abs_le.mpr ⟨by linarith [hq.1], by nlinarith [hq.2.1]⟩,
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hq.2.2.1).le, ?_⟩
  simpa using
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hq.2.2.2).le

/-- A radius proportional to the box gap leaves room for all surrounding cylinders. -/
theorem returnBox_cylinder_subset (v a b : ℝ) (hv : |v| ≤ 1)
    (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (z : Point) (hz : z ∈ returnBox v a) :
    closure (backwardCylinder z (2 * ((b - a) / 4096))) ⊆ returnBox v b := by
  let r := 2 * ((b - a) / 4096)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hrsq : r ^ 2 ≤ r := by nlinarith
  have hrcube : r ^ 3 ≤ r := by
    have hh := mul_le_mul_of_nonneg_right hrsq hr.le
    nlinarith
  have hvelz :=
    ((returnBox_subset_reference v a hv (by linarith)) hz).2.2
  intro p hp
  obtain ⟨ht, hvp, hxp⟩ := returnCylinder_bounds z p r hr hp
  have htime := abs_add_le (p.time - z.time) (z.time - 1)
  have hve := vecEuclideanNorm_add_le (p.velocity - z.velocity)
    (z.velocity - fun _ => v)
  have hxe := vecEuclideanNorm_add_le (relativePosition z p)
    (z.position + (p.time - z.time) • z.velocity)
  have hxe' := vecEuclideanNorm_add_le z.position ((p.time - z.time) • z.velocity)
  rw [vecEuclideanNorm_smul] at hxe'
  have hmul := mul_le_mul ht hvelz (vecEuclideanNorm_nonneg _) (sq_nonneg r)
  have hpos : relativePosition z p +
      (z.position + (p.time - z.time) • z.velocity) = p.position := by
    unfold relativePosition
    module
  rw [hpos] at hxe
  have hvs : p.velocity - z.velocity + (z.velocity - fun _ => v) =
      p.velocity - fun _ => v := by abel
  rw [hvs] at hve
  have hts : p.time - z.time + (z.time - 1) = p.time - 1 := by ring
  rw [hts] at htime
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [r] at * <;>
    linarith [hz.1, hz.2.1, hz.2.2]

/-- The generic Holder theorem gives a modulus measured against the larger supremum. -/
theorem return_holder_modulus (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ alpha D : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < D ∧
      ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ a b v ,
      1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 →
      ∀ (z p : Point) ell, z ∈ returnBox v a →
      0 < ell → ell ≤ (b - a) / 8192 →
      p ∈ closure (backwardCylinder z ell) →
      |u z - u p| ≤ D * sSup (u '' returnBox v b) *
        (ell / ((b - a) / 8192)) ^ alpha := by
  obtain ⟨C_A, _hCA, hadm⟩ := (smoothAutonomousP6_holds lam Lam hlam hLam)
  obtain ⟨alpha, C, halpha, halpha1, hholder⟩ :=
    kinetic_holder_of_aleksandrov_aux 1 (by omega) lam Lam 6 C_A
      hlam hLam (by norm_num)
  let D := max C 1 * 4 ^ alpha
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨alpha, D, halpha, halpha1, mul_pos hCpos (by positivity), ?_⟩
  intro A u hu a b v ha hab hb hv z p ell hz hell hellh hp
  let h := (b - a) / 8192
  let mid := (a + b) / 2
  let O := returnBox v b
  let K : Set Point := {z, p}
  let E := holderNeighbourhood h K
  have hh : 0 < h := by positivity
  have hamid : a < mid := by dsimp [mid]; linarith
  have hmidb : mid < b := by dsimp [mid]; linarith
  have hpcl : p ∈ closure (backwardCylinder z (2 * h)) :=
    closure_mono (backwardCylinder_radius_mono z hell (by dsimp [h]; linarith)) hp
  have hinner : closure (backwardCylinder z (2 * h)) ⊆ returnBox v mid := by
    have he : 2 * h = 2 * ((mid - a) / 4096) := by ring
    rw [he]
    exact returnBox_cylinder_subset v a mid hv ha hamid (by linarith) z hz
  have hzmid := returnBox_mono v hamid.le hz
  have hpmid := hinner hpcl
  have hKmid : K ⊆ returnBox v mid := by
    intro q hq
    rcases hq with hq | hq <;> subst q
    · exact hzmid
    · exact hpmid
  have hQ : ∀ q ∈ K, closure (backwardCylinder q (2 * h)) ⊆ O := by
    intro q hq
    have he : 2 * h = 2 * ((b - mid) / 4096) := by ring
    rw [he]
    exact returnBox_cylinder_subset v mid b hv (by linarith)
      hmidb hb q (hKmid hq)
  have hKO := hKmid.trans (returnBox_mono v hmidb.le)
  have hOpos : O ⊆ {q | 0 < q.time} := by
    intro q hq
    have hr := returnBox_subset_reference v b hv hb hq
    change 0 < q.time
    linarith [hr.1.1]
  -- The reference boxes are open in the kinetic topology.
  have returnBox_isOpen : IsOpen (returnBox v b) := (isOpen_lt ((continuous_time.sub continuous_const).abs) continuous_const).inter
      ((isOpen_lt (continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter (isOpen_lt
          (continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
          continuous_const))
  have hO := returnBox_isOpen
  have hreg : IsKineticC112On u O := by
    rcases hu.2.2.1 with ⟨hc, ht, hx, hv, hct, hcx, hcv, hcvv⟩
    exact ⟨hc.mono hOpos, fun q hq => ht q (hOpos hq), fun q hq => hx q (hOpos hq),
      fun q hq => hv q (hOpos hq), hct.mono hOpos, hcx.mono hOpos,
      hcv.mono hOpos, hcvv.mono hOpos⟩
  have hadmiss :=
    hadm A O hO u hreg
      (ae_restrict_of_forall_mem hO.measurableSet (fun q hq => hu.2.2.2 q (hOpos hq)))
  obtain ⟨M, hM⟩ := hu.1
  have hbounded := fun q hq => hM q (hOpos hq)
  have hEll := autonomous_fullElliptic A
  have hmod := hholder _ hEll.1 hEll.2.1 hEll.2.2.1 hEll.2.2.2 O hO u
    ⟨M, hbounded⟩ hadmiss K hKO (isCompact_singleton.insert z) h hh hQ
    z (by simp [K]) p (by simp [K])
  have hEO : E ⊆ O := by
    intro q hq
    simp only [E, holderNeighbourhood, mem_iUnion] at hq
    obtain ⟨w, hw, hq⟩ := hq
    exact hQ w hw (subset_closure hq)
  have hEne : E.Nonempty := by
    obtain ⟨q, hq⟩ := backwardCylinder_nonempty z (by positivity : 0 < 2 * h)
    exact ⟨q, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨by simp [K], hq⟩⟩⟩
  have habO : BddAbove (u '' O) := ⟨M, by
    rintro _ ⟨q, hq, rfl⟩
    exact (le_abs_self _).trans (hbounded q hq)⟩
  have habE := habO.mono (image_mono hEO)
  have hbbE : BddBelow (u '' E) := ⟨0, by
    rintro _ ⟨q, hq, rfl⟩
    exact hu.2.1 q (hOpos (hEO hq))⟩
  have hosc0 := oscillationOn_nonneg hEne habE hbbE
  have hosc : oscillationOn u E ≤ sSup (u '' O) := by
    have hs :=
      csSup_le (hEne.image u) (fun _ hx => le_csSup habO (image_mono hEO hx))
    have hi := le_csInf (hEne.image u) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hu.2.1 q (hOpos (hEO hq)))
    unfold oscillationOn
    linarith
  -- A cylinder of radius `ell` has quasi-distance at most four times its radius from its top.
  have returnCylinder_distance : quasiDistance z p ≤ 4 * ell := by
    obtain ⟨ht, hv, hx⟩ := returnCylinder_bounds z p ell hell hp
    have hinv : relativePosition p z = -relativePosition z p +
        (p.time - z.time) • (p.velocity - z.velocity) := by
      unfold relativePosition
      module
    have hxi := vecEuclideanNorm_add_le (-relativePosition z p)
      ((p.time - z.time) • (p.velocity - z.velocity))
    rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul, ← hinv] at hxi
    have hmul := mul_le_mul ht hv (vecEuclideanNorm_nonneg _) (sq_nonneg ell)
    have hmax : max (vecEuclideanNorm (relativePosition z p))
        (vecEuclideanNorm (relativePosition p z)) ≤ (2 * ell) ^ 3 := by
      apply max_le <;> nlinarith
    have hroot := Real.rpow_le_rpow (le_max_of_le_left (vecEuclideanNorm_nonneg _)) hmax (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hcube : ((2 * ell) ^ 3) ^ (1 / 3 : ℝ) = 2 * ell := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hcube] at hroot
    have htime : Real.sqrt |z.time - p.time| ≤ ell := by
      rw [abs_sub_comm]
      exact (Real.sqrt_le_iff).mpr ⟨hell.le, ht⟩
    unfold quasiDistance
    rw [vecEuclideanNorm_sub_comm z.velocity p.velocity]
    exact (add_le_add (add_le_add htime hv) hroot).trans_eq (by ring)
  have hdist := returnCylinder_distance
  have hd0 := quasiDistance_nonneg z p
  have hratio : quasiDistance z p / h ≤ 4 * (ell / h) := (div_le_div_of_nonneg_right hdist hh.le).trans_eq (by ring)
  have hrpow := Real.rpow_le_rpow (div_nonneg hd0 hh.le) hratio halpha.le
  rw [Real.mul_rpow (by norm_num) (div_nonneg hell.le hh.le)] at hrpow
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hosc0)
    (Real.rpow_nonneg (div_nonneg hd0 hh.le) alpha)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hosc hCpos.le)
    (Real.rpow_nonneg (div_nonneg hd0 hh.le) alpha)
  have hMb0 := hosc0.trans hosc
  have h₃ := mul_le_mul_of_nonneg_left hrpow (mul_nonneg hCpos.le hMb0)
  exact (hmod.trans (h₁.trans (h₂.trans h₃))).trans_eq (by ring)

/-- Passing to a smaller-box supremum preserves the nonlinear positive-patch estimate. -/
theorem return_holder_patch_solution (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ alpha beta c₀ : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < c₀ ∧
      ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ a b v ,
      1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 →
      ∀ zStar ∈ returnFutureRegion,
      0 < sSup (u '' returnBox v b) →
      c₀ * (b - a) ^ beta * sSup (u '' returnBox v a) ^ (1 + beta / alpha) *
        sSup (u '' returnBox v b) ^ (-beta / alpha) ≤ u zStar := by
  -- The pointwise height estimate obtained from Holder continuity and power propagation.
  obtain ⟨alpha, beta, c₀, ha, ha1, hb, hc, hpoint⟩ : ∃ alpha beta c₀ : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < c₀ ∧
          ∀ (A : SmoothAutonomous lam Lam) u,
          IsNonnegativeHomogeneousSolution A u → ∀ a b v ,
          1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 →
          ∀ z zStar , z ∈ returnBox v a → zStar ∈ returnFutureRegion →
          0 < sSup (u '' returnBox v b) →
          c₀ * (b - a) ^ beta * (u z) ^ (1 + beta / alpha) *
            sSup (u '' returnBox v b) ^ (-beta / alpha) ≤ u zStar := by
      obtain ⟨alpha, D, ha, ha1, hD, hmod⟩ := return_holder_modulus lam Lam hlam hLam
      -- A positive neighbourhood reaches the later reference box with only a power loss.
      obtain ⟨beta, cp, hb, hcp, hpatch⟩ : ∃ beta c₀ : ℝ, 0 < beta ∧ 0 < c₀ ∧
            ∀ (A : SmoothAutonomous lam Lam) u,
            IsNonnegativeHomogeneousSolution A u → ∀ ell k z zStar,
            0 < ell → ell ≤ 1 → 0 ≤ k → z ∈ returnReferenceRegion →
            zStar ∈ returnFutureRegion → (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
            c₀ * ell ^ beta * k ≤ u zStar := by
        obtain ⟨c, hc, hc1, hd⟩ := return_patch_doublings lam Lam hlam hLam
        obtain ⟨m, hm, hmloss⟩ := return_loss_exponent hc
        obtain ⟨cf, hcf, hf⟩ := return_fixed_patch_path lam Lam hlam hLam
          (1 / 128) (by norm_num) (by norm_num)
        refine ⟨m, cf * (1 / 128) ^ m, by exact_mod_cast hm, by positivity, ?_⟩
        intro A u hu ell k z zStar hell hell1 hk hz hstar hpatch
        let e := min ell (1 / 128)
        have he : 0 < e := lt_min hell (by norm_num)
        have heell : e ≤ ell := min_le_left _ _
        have hecut : e ≤ 1 / 128 := min_le_right _ _
        have hebase : (1 / 128) * ell ≤ e := by
          apply le_min
          · linarith
          · linarith
        obtain ⟨N, hRlo, hRhi⟩ := return_doubling_cutoff (1 / 128) e (by norm_num) he hecut
        have hsmall : returnExpandedRadius e N ≤ 1 / 64 := by linarith
        have hinit :=
          fun p hp => hpatch p (backwardCylinder_radius_mono z he heell hp)
        have hexpand := hd A u hu z e k N he (by linarith [hz.1.1]) hsmall hk hinit
        let zN := returnExpandedCenter z e N
        let dt := (8 / 3) * ((returnExpandedRadius e N) ^ 2 - e ^ 2)
        have hdt0 : 0 ≤ dt := by
          have hR := returnExpandedRadius_mono he.le (Nat.zero_le N)
          rw [show returnExpandedRadius e 0 = e by simp [returnExpandedRadius]] at hR
          have hs := pow_le_pow_left₀ he.le hR 2
          dsimp [dt]
          linarith
        have hdt1 : dt ≤ 1 / 128 := by
          have hRp : 0 ≤ returnExpandedRadius e N := by dsimp [returnExpandedRadius]; positivity
          dsimp [dt]
          nlinarith [sq_nonneg e]
        have htN : zN.time = z.time + dt := rfl
        have hxN : zN.position = z.position + dt • z.velocity := rfl
        have hvN : zN.velocity = z.velocity := rfl
        have hNlo : 1 / 2 ≤ zN.time := by rw [htN]; linarith [hz.1.1]
        have hgaplo : 1 / 2 ≤ zStar.time - zN.time := by
          rw [htN]
          linarith [hstar.1.1, hz.1.2]
        have hgaphi : zStar.time - zN.time ≤ 3 := by
          rw [htN]
          linarith [hstar.1.2, hz.1.1]
        have hxNb : vecEuclideanNorm zN.position ≤ 1 := by
          rw [hxN]
          have h := vecEuclideanNorm_add_le z.position (dt • z.velocity)
          rw [vecEuclideanNorm_smul, abs_of_nonneg hdt0] at h
          have hmul := mul_le_mul_of_nonneg_left hz.2.2 hdt0
          linarith [hz.2.1]
        have hvNb : vecEuclideanNorm zN.velocity ≤ 2 := by rw [hvN]; exact hz.2.2
        have hdisp : vecEuclideanNorm
            (zStar.position - zN.position - (zStar.time - zN.time) • zN.velocity) ≤ 12 := by
          have h₁ := norm_point_sub_le zStar.position zN.position
          have h₂ := norm_point_sub_le (zStar.position - zN.position)
            ((zStar.time - zN.time) • zN.velocity)
          rw [vecEuclideanNorm_smul, abs_of_nonneg (by linarith)] at h₂
          have hm := mul_le_mul_of_nonneg_left hvNb (by linarith :
            0 ≤ zStar.time - zN.time)
          linarith [hstar.2.1]
        have hvel : vecEuclideanNorm (zStar.velocity - zN.velocity) ≤ 4 :=
          (norm_point_sub_le _ _).trans (by linarith [hstar.2.2])
        have hlast := hf A u hu zN zStar (c ^ N * k) hNlo hgaplo hgaphi hdisp hvel
          (mul_nonneg (pow_nonneg hc.le N) hk) (fun p hp => hexpand p
            (backwardCylinder_radius_mono zN (by norm_num) hRlo hp))
        have hpower := return_loss_power hc.le he.le hmloss (by linarith)
        have hsmallpower : (1 / 128) ^ m * ell ^ m ≤ e ^ m := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hebase m
        have hcoeff := hsmallpower.trans hpower
        have hfinal := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff hcf.le) hk
        rw [Real.rpow_natCast]
        simpa only [mul_assoc] using hfinal.trans (by simpa only [mul_assoc] using hlast)
      let δ := returnHolderRadiusFactor alpha D
      let c₀ := (cp * δ ^ beta / 2) / 8192 ^ beta
      have hδ := returnHolderRadiusFactor_bounds alpha D ha hD
      have hδpos := hδ.1
      have hc₀ : 0 < c₀ := by positivity
      refine ⟨alpha, beta, c₀, ha, ha1, hb, hc₀, ?_⟩
      intro A u hu a b v habase hab hb1 hv z zStar hz hstar hMb
      have hzref := returnBox_subset_reference v a hv (by linarith) hz
      have huz0 := hu.2.1 z (by linarith [hzref.1.1])
      by_cases huz : u z = 0
      · rw [huz, Real.zero_rpow (by positivity), mul_zero, zero_mul]
        exact hu.2.1 zStar (by linarith [hstar.1.1])
      have huzpos := lt_of_le_of_ne huz0 (Ne.symm huz)
      let M := sSup (u '' returnBox v b)
      let h := (b - a) / 8192
      let ell := δ * h * (u z / M) ^ (1 / alpha)
      have hh : 0 < h := by positivity
      have hh1 : h ≤ 1 := by dsimp [h]; linarith
      have hOpos : returnBox v b ⊆ {q | 0 < q.time} := by
        intro q hq
        have hqref := returnBox_subset_reference v b hv hb1 hq
        change 0 < q.time
        linarith [hqref.1.1]
      obtain ⟨B, hB⟩ := hu.1
      have hbounded : BddAbove (u '' returnBox v b) := ⟨B, by
        rintro _ ⟨q, hq, rfl⟩
        exact (le_abs_self _).trans (hB q (hOpos hq))⟩
      have huzM := le_csSup hbounded
        (mem_image_of_mem u (returnBox_mono v hab.le hz))
      have hradius := return_holder_radius alpha D h (u z) M ha hD hh huzpos hMb huzM
      have hlower : ∀ q ∈ backwardCylinder z ell, u z / 2 ≤ u q := by
        intro q hq
        have hc := hmod A u hu a b v habase hab hb1 hv z q ell hz
          hradius.1 hradius.2.1 (subset_closure hq)
        have hdiff := hc.trans hradius.2.2
        linarith [(abs_le.mp hdiff).2]
      have hheight := hpatch A u hu ell (u z / 2) z zStar hradius.1
        (hradius.2.1.trans hh1) (by positivity) hzref hstar hlower
      have he := return_holder_height_factor alpha beta cp δ h (u z) M
        hδ.1.le hh.le huzpos hMb
      have hhpower : h ^ beta = (b - a) ^ beta / (8192 : ℝ) ^ beta :=
        Real.div_rpow (by linarith) (by norm_num) beta
      rw [he, hhpower] at hheight
      convert hheight using 1; ring
  refine ⟨alpha, beta, c₀, ha, ha1, hb, hc, ?_⟩
  intro A u hu a b v habase hab hb1 hv zStar hstar hMb
  obtain ⟨M, hM⟩ := hu.1
  obtain ⟨f, _hmono, hlim, hf⟩ := exists_seq_tendsto_sSup ⟨u (point 1 0 v), mem_image_of_mem u (returnBox_center v a (by linarith))⟩ ⟨M, by
    rintro _ ⟨q, hq, rfl⟩
    exact (le_abs_self _).trans (hM q (by linarith [(returnBox_subset_reference v a hv (by linarith) hq).1.1]))⟩
  let g := fun x => c₀ * (b - a) ^ beta * x ^ (1 + beta / alpha) *
    sSup (u '' returnBox v b) ^ (-beta / alpha)
  have hseq : ∀ n, g (f n) ≤ u zStar := by
    grind
  exact le_of_tendsto ((((Real.continuous_rpow_const (by positivity)).const_mul
      (c₀ * (b - a) ^ beta)).mul_const _).continuousAt.tendsto.comp hlim) (Eventually.of_forall hseq)

/-- A nonlinear height comparison implies a linear absorption bound. -/
theorem return_height_absorption (beta gamma c eps d Ma Mb U : ℝ)
    (hgamma : 0 < gamma) (hc : 0 < c) (heps : 0 < eps) (hd : 0 < d)
    (hMa : 0 ≤ Ma) (hMb : Ma ≤ Mb) (hU : 0 ≤ U)
    (hheight : 0 < Mb → c * d ^ beta * Ma ^ (1 + gamma) * Mb ^ (-gamma) ≤ U) :
    Ma ≤ eps * Mb + (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
  have hMb0 := hMa.trans hMb
  have herr0 : 0 ≤ (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by positivity
  by_cases hsmall : Ma ≤ eps * Mb
  · linarith
  have hMapos := (mul_nonneg heps.le hMb0).trans_lt (lt_of_not_ge hsmall)
  have hMbpos := hMapos.trans_le hMb
  have hpow := Real.rpow_le_rpow (mul_nonneg hMb0 heps.le)
    (by nlinarith : Mb * eps ≤ Ma) hgamma.le
  rw [Real.mul_rpow hMb0 heps.le] at hpow
  have hinv : Mb ^ gamma * Mb ^ (-gamma) = 1 := by
    rw [← Real.rpow_add hMbpos, add_neg_cancel, Real.rpow_zero]
  have hlower : eps ^ gamma * Ma ≤ Ma ^ (1 + gamma) * Mb ^ (-gamma) := by
    rw [Real.rpow_add hMapos, Real.rpow_one]
    calc
      _ = (eps ^ gamma * Ma) * (Mb ^ gamma * Mb ^ (-gamma)) := by grind
      _ = (Mb ^ gamma * eps ^ gamma) * (Ma * Mb ^ (-gamma)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hpow
    (mul_nonneg hMa (Real.rpow_nonneg hMb0 (-gamma))))
      _ = _ := by ring
  have hbound : Ma ≤ U / (c * d ^ beta * eps ^ gamma) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [((mul_le_mul_of_nonneg_left hlower
    (mul_nonneg hc.le (Real.rpow_nonneg hd.le beta))).trans
    (by simpa [mul_assoc] using hheight hMbpos))]
  have he : U / (c * d ^ beta * eps ^ gamma) =
      (c * eps ^ gamma)⁻¹ * d ^ (-beta) * U := by
    rw [Real.rpow_neg hd.le]
    field_simp
  rw [he] at hbound
  exact hbound.trans (le_add_of_nonneg_left (mul_nonneg heps.le hMb0))

open Finset in
/-- Iterated substitution in a nonnegative-coefficient recurrence. -/
theorem return_recurrence_substitution (f : ℕ → ℝ) (q r B : ℝ)
    (hq : 0 ≤ q) (hstep : ∀ n, f n ≤ q * f (n + 1) + B * r ^ n)
    (n N : ℕ) :
    f n ≤ q ^ N * f (n + N) + B * r ^ n * ∑ j ∈ range N, (q * r) ^ j := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    have htail := mul_le_mul_of_nonneg_left (ih (n + 1)) hq
    apply (hstep n).trans
    apply (add_le_add htail (le_refl (B * r ^ n))).trans_eq
    rw [geom_sum_succ, pow_succ]
    simp only [pow_succ]
    have hindex : n + 1 + N = n + (N + 1) := by omega
    rw [hindex]
    ring

open Finset in
/-- A bounded sequence loses the terminal supremum when the absorption ratio is small. -/
theorem return_recurrence_bound (f : ℕ → ℝ) (q r B M : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r) (hqr : q * r < 1)
    (hB : 0 ≤ B) (hbounded : ∀ n, f n ≤ M)
    (hstep : ∀ n, f n ≤ q * f (n + 1) + B * r ^ n) :
    f 0 ≤ B / (1 - q * r) := by
  have hsum (N : ℕ) : (∑ j ∈ range N, (q * r) ^ j) ≤ 1 / (1 - q * r) := by
    simpa using
      (geom_sum_Ico_le_of_lt_one (m := 0) (mul_nonneg hq hr) hqr)
  have hN (N : ℕ) : f 0 ≤ q ^ N * M + B / (1 - q * r) := by
    have h := return_recurrence_substitution f q r B hq hstep 0 N
    simp at h
    apply h.trans
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hbounded N) (pow_nonneg hq N))
      (mul_le_mul_of_nonneg_left (hsum N) hB)).trans_eq (by ring)
  have ht : Tendsto (fun N => q ^ N * M + B / (1 - q * r)) atTop
      (𝓝 (B / (1 - q * r))) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const M).add_const
        (B / (1 - q * r))
  exact ge_of_tendsto ht (Eventually.of_forall hN)

/-- Every radius belongs to the permitted half-to-one interval. -/
theorem returnIterationRadius_bounds (n : ℕ) :
    1 / 2 ≤ returnIterationRadius n ∧ returnIterationRadius n < 1 := by
  have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)
  have hb : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have h := pow_le_one₀ (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := n)
    nlinarith
  dsimp [returnIterationRadius]
  constructor <;> linarith

/-- The error term grows by the fixed factor `2^beta` at each iteration. -/
theorem returnIterationRadius_gap_power (n : ℕ) (beta : ℝ) :
    (returnIterationRadius (n + 1) - returnIterationRadius n) ^ (-beta) =
      4 ^ beta * (2 ^ beta) ^ n := by
  rw [returnIterationRadius_gap,
    Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) n),
    ← Real.rpow_pow_comm (by norm_num)]
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
  norm_num

/-- The larger supremum disappears, leaving a uniform unit-scale return comparison. -/
theorem return_time_unit_solution (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ v , |v| ≤ 1 →
      ∀ zStar ∈ returnFutureRegion, u (point 1 0 v) ≤ C * u zStar := by
  obtain ⟨alpha, beta, c₀, ha, _ha1, hb, hc, hheight⟩ :=
    return_holder_patch_solution lam Lam hlam hLam
  let r := (2 : ℝ) ^ beta
  let eps := 1 / (2 * r)
  let K := (c₀ * eps ^ (beta / alpha))⁻¹
  let C := 2 * K * 4 ^ beta
  have hr : 0 < r := by positivity
  have hr1 : 1 ≤ r := Real.one_le_rpow (by norm_num) hb.le
  have heps : 0 < eps := by positivity
  have heps1 : eps < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have her : eps * r = 1 / 2 := by grind
  refine ⟨C, by positivity, ?_⟩
  intro A u hu v hv zStar hstar
  obtain ⟨M, hM⟩ := hu.1
  have hprops (R : ℝ) (hRlo : 1 / 2 ≤ R) (hRhi : R ≤ 1) :
      BddAbove (u '' returnBox v R) ∧ 0 ≤ sSup (u '' returnBox v R) ∧
        sSup (u '' returnBox v R) ≤ M := by
    have hpos : returnBox v R ⊆ {q | 0 < q.time} := by
      intro q hq
      change 0 < q.time
      linarith [(returnBox_subset_reference v R hv hRhi hq).1.1]
    have hbd : BddAbove (u '' returnBox v R) := ⟨M, by
      rintro _ ⟨q, hq, rfl⟩
      grind⟩
    have hcenter := returnBox_center v R (by linarith)
    exact ⟨hbd, (hu.2.1 _ (by grind)).trans
      (le_csSup hbd (mem_image_of_mem u hcenter)), csSup_le ((show (returnBox v R).Nonempty from ⟨point 1 0 v, hcenter⟩).image u) (by
        grind)⟩
  let f := fun n => sSup (u '' returnBox v (returnIterationRadius n))
  have hf0 (n : ℕ) :=
    (hprops _ (returnIterationRadius_bounds n).1 (returnIterationRadius_bounds n).2.le).2.1
  have hfM (n : ℕ) :=
    (hprops _ (returnIterationRadius_bounds n).1 (returnIterationRadius_bounds n).2.le).2.2
  have hU := hu.2.1 zStar (by linarith [hstar.1.1])
  have hstep (n : ℕ) : f n ≤ eps * f (n + 1) +
      (K * 4 ^ beta * u zStar) * r ^ n := by
    have hgap : 0 < returnIterationRadius (n + 1) - returnIterationRadius n := by
      rw [returnIterationRadius_gap]
      positivity
    have hfmono : f n ≤ f (n + 1) := by
      apply csSup_le
      · exact ⟨u (point 1 0 v), mem_image_of_mem u (returnBox_center v _
          (by linarith [(returnIterationRadius_bounds n).1]))⟩
      · intro x hx
        exact le_csSup (hprops _ (returnIterationRadius_bounds (n + 1)).1
          (returnIterationRadius_bounds (n + 1)).2.le).1
          (image_mono (returnBox_mono v (by linarith)) hx)
    have hh := return_height_absorption beta (beta / alpha) c₀ eps
      (returnIterationRadius (n + 1) - returnIterationRadius n) (f n) (f (n + 1))
      (u zStar) (by positivity) hc heps hgap (hf0 n) hfmono hU
      (fun hMb => by
        simpa only [f, neg_div] using hheight A u hu _ _ v (returnIterationRadius_bounds n).1
          (by linarith) (returnIterationRadius_bounds (n + 1)).2.le hv zStar hstar hMb)
    rw [returnIterationRadius_gap_power] at hh
    linarith
  have hbound := return_recurrence_bound f eps r (K * 4 ^ beta * u zStar) M
    heps.le heps1 hr.le (by linarith) (by positivity) hfM hstep
  rw [her] at hbound
  have hcenter :=
    le_csSup (hprops _ (returnIterationRadius_bounds 0).1
      (returnIterationRadius_bounds 0).2.le).1
      (mem_image_of_mem u (returnBox_center v _ (by norm_num [returnIterationRadius])))
  grind

/-- The negative of a viscous classical solution solves the problem with negated datum. -/
theorem IsClassicalViscousTerminalSolution.neg {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    {u : KineticPoint n → ℝ} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsClassicalViscousTerminalSolution Ω γ B b ε τ (-F) (fun q => -u q) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hu
  refine ⟨⟨C, hC0, fun p hp => by grind⟩, hcont.neg, hsmooth.neg, ?_, ?_, ?_⟩
  · intro p hp
    have h := viscousTransportedOperator_const_mul (B := B) (b := b) (ε := ε) (-1) (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ hp)
    grind
  · simp_all
  grind

/-- A viscous classical solution with terminal datum at most `c ≥ 0` is at most `c`. -/
theorem classical_le_const {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) {c : ℝ} (hc : 0 ≤ c)
    (hFc : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F (y, z) ≤ c) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u p ≤ c := by
  intro p₀ hp₀
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hres := growth_comparison (u := fun q => u q - c) hΩ hγ hlam
    hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith
  · refine ⟨C₁, fun p hp => ?_⟩
    grind
  · exact (hu.2.1.mono (hslab _)).sub continuousOn_const
  · intro p hp
    exact (hu.isSliceRegularAt hΩ hγ (hact _ hp)).sub (IsSliceRegularAt.const c p)
  · intro p hp
    rw [viscousTransportedOperator_sub (hu.isSliceRegularAt hΩ hγ (hact _ hp)) (IsSliceRegularAt.const c p),
      hu.2.2.2.1 p (hact _ hp), viscousTransportedOperator_const]
    simp
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have e1 := hu.2.2.2.2.1 p hterm
    have := hFc p.position p.velocity hterm.2
    linarith
  · intro p hp hfr
    show u p - c ≤ 0
    rw [hu.2.2.2.2.2 p ⟨hp.2.1, hfr⟩]
    linarith

end KineticAleksandrovChallenge
