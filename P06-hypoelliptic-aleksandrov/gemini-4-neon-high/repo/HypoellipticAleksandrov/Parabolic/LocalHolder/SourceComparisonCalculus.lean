module

public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ResidualNorm
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitGeometry
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData
public import HypoellipticAleksandrov.Parabolic.C2ToScalarC12
public import HypoellipticAleksandrov.Coefficients.Ellipticity
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.TietzeExtension
import HypoellipticAleksandrov.Parabolic.ScalarDirichletComparison
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open PDE

variable {N : ℕ} (T : ℝ) (v : Vec N)

section
open Set
section
variable {r : ℝ} (hr : 0 < r)
include hr

/-- Unit points map into the physical backward cylinder of radius `r`. -/
theorem parabolicAffine_mapsTo_backward_ball :
    MapsTo (parabolicAffine (T - r ^ 2) v r)
      (Ioo (0 : ℝ) 1 ×ˢ euclideanBall 0 1)
      (scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v r)) := by
  intro z hz
  change (T - r ^ 2 + r ^ 2 * z.1, v + r • z.2) ∈ _
  constructor
  · have hs := sq_pos_of_pos hr
    constructor <;> nlinarith only [hs, hz.1.1, hz.1.2]
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos hr]
    have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mp hz.2
    simp only [sub_zero] at hn
    nlinarith

/-- Inverse coordinates of a physical point recover the point exactly. -/
theorem parabolicAffine_inverse_apply (z : TimeVelocity N) :
    parabolicAffine (T - r ^ 2) v r
      ((z.1 - (T - r ^ 2)) / r ^ 2, r⁻¹ • (z.2 - v)) = z := by
  apply Prod.ext
  · change T - r ^ 2 + r ^ 2 * ((z.1 - (T - r ^ 2)) / r ^ 2) = z.1
    field_simp [hr.ne']
    ring
  · change v + r • (r⁻¹ • (z.2 - v)) = z.2
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The half-radius backward cylinder corresponds to the later Harnack slab. -/
theorem backward_half_ball_inverse_mem {z : TimeVelocity N}
    (hz : z ∈ scalarParabolicOpenCylinder (T - (r / 2) ^ 2) T
      (euclideanBall v (r / 2))) :
    ((z.1 - (T - r ^ 2)) / r ^ 2, r⁻¹ • (z.2 - v)) ∈
      Ioo (3 / 4 : ℝ) 1 ×ˢ euclideanBall 0 (1 / 2 : ℝ) := by
  constructor
  · constructor
    · rw [lt_div_iff₀ (sq_pos_of_pos hr)]
      nlinarith only [hz.1.1]
    · rw [div_lt_iff₀ (sq_pos_of_pos hr)]
      linarith only [hz.1.2]
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)]
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
    have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hr)).mp hz.2
    calc r⁻¹ * vecEuclideanNorm (z.2 - v) < r⁻¹ * (r / 2) :=
        mul_lt_mul_of_pos_left hn (inv_pos.mpr hr)
      _ = 1 / 2 := by field_simp

end

/-- The physical dyadic radius used in the forced oscillation iteration. -/
def dyadicRadius (r : ℝ) (n : ℕ) : ℝ := r * (1 / 2 : ℝ) ^ n

/-- Positive radii remain positive at each finite dyadic stage. -/
theorem dyadicRadius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < dyadicRadius r n :=
  mul_pos hr (pow_pos (by norm_num) n)

/-- Every dyadic radius is bounded by the original radius. -/
theorem dyadicRadius_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : dyadicRadius r n ≤ r :=
  (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) :
      (1 / 2 : ℝ) ^ n ≤ 1) hr).trans_eq (mul_one r)

section
variable (r : ℝ) (n : ℕ)

/-- Successor radii are exactly half the preceding radii. -/
theorem dyadicRadius_succ :
    dyadicRadius r (n + 1) = dyadicRadius r n / 2 := by
  simp only [dyadicRadius, pow_succ]
  ring

/-- Squared dyadic radii give the geometric quadratic forcing. -/
theorem dyadicRadius_sq :
    dyadicRadius r n ^ 2 = r ^ 2 * (1 / 4 : ℝ) ^ n := by
  rw [dyadicRadius, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

end

/-- Smaller closed backward cylinders lie in larger closed backward cylinders. -/
theorem backward_ball_closed_mono
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    scalarParabolicClosedCylinder (T - s ^ 2) T (euclideanBall v s) ⊆
      scalarParabolicClosedCylinder (T - r ^ 2) T (euclideanBall v r) := by
  intro z hz
  constructor
  · constructor
    · have hsq : s ^ 2 ≤ r ^ 2 := sq_le_sq₀ hs.le (hs.le.trans hsr) |>.mpr hsr
      linarith only [hz.1.1, hsq]
    · exact hz.1.2
  · apply closure_mono _ hz.2
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (hs.trans_le hsr)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hy).trans_le hsr

/-- Every positive-radius backward cylinder is nonempty. -/
theorem backward_ball_nonempty
    {r : ℝ} (hr : 0 < r) :
    (scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall v r)).Nonempty := by
  refine ⟨(T - r ^ 2 / 2, v), ?_, ?_⟩
  · have hsq := sq_pos_of_pos hr
    constructor <;> linarith only [hsq]
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self]
    simpa [vecEuclideanNorm, vecNormSq, vecDot] using hr
end

section
open Set KineticAleksandrov.LocalA
section
variable {N : ℕ}

/-- The literal parabolic distance is nonnegative. -/
theorem parabolicDistance_nonneg (z z' : TimeVelocity N) :
    0 ≤ parabolicDistance z z' :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (vecEuclideanNorm_nonneg _)

/-- The time difference is bounded by the square of the parabolic distance. -/
theorem abs_time_sub_le_parabolicDistance_sq (z z' : TimeVelocity N) :
    |z.1 - z'.1| ≤ parabolicDistance z z' ^ 2 := by
  have hnorm := vecEuclideanNorm_nonneg (z.2 - z'.2)
  have hs := Real.sqrt_nonneg |z.1 - z'.1|
  have he := Real.sq_sqrt (abs_nonneg (z.1 - z'.1))
  unfold parabolicDistance
  rw [← Real.sqrt_eq_rpow]
  nlinarith

/-- The velocity difference is bounded by the parabolic distance. -/
theorem velocity_sub_le_parabolicDistance (z z' : TimeVelocity N) :
    vecEuclideanNorm (z.2 - z'.2) ≤ parabolicDistance z z' :=
  le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)

/-- Distinct points have strictly positive parabolic distance. -/
theorem parabolicDistance_pos {z z' : TimeVelocity N} (hne : z ≠ z') :
    0 < parabolicDistance z z' := by
  have hnon := parabolicDistance_nonneg z z'
  by_contra h
  have hz := le_antisymm (not_lt.mp h) hnon
  have ht := abs_time_sub_le_parabolicDistance_sq z z'
  have hv := velocity_sub_le_parabolicDistance z z'
  rw [hz] at ht hv
  have ht0 := sub_eq_zero.mp (abs_eq_zero.mp (by
    exact le_antisymm (by simpa only [show (0 : ℝ) ^ 2 = 0 by norm_num] using ht)
      (abs_nonneg _)))
  have hv0 := sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
    (le_antisymm hv (vecEuclideanNorm_nonneg _)))
  exact hne (Prod.ext ht0 hv0)

/-- A positive future margin can always be chosen below the fixed top time zero. -/
theorem exists_pair_top {z z' : TimeVelocity N}
    (hz : z.1 < 0) (hz' : z'.1 < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, max z.1 z'.1 < T ∧ T < 0 ∧ T - max z.1 z'.1 ≤ δ ^ 2 := by
  let t := max z.1 z'.1
  have ht := max_lt hz hz'
  let e := min (δ ^ 2) (-t) / 2
  have he := half_pos (lt_min (sq_pos_of_pos hδ) (neg_pos.mpr ht))
  have heδ : e ≤ δ ^ 2 :=
    (div_le_self (le_of_lt (lt_min (sq_pos_of_pos hδ) (neg_pos.mpr ht)))
      (by norm_num)).trans (min_le_left _ _)
  have het : e < -t := by
    have hmin := min_le_right (δ ^ 2) (-t)
    dsimp only [e]
    linarith only [hmin, ht]
  exact ⟨t + e, lt_add_of_pos_right t he, by linarith only [het],
    by simpa only [t, add_sub_cancel_left] using heδ⟩

/-- A ball closure retains its Euclidean norm bound. -/
theorem norm_sub_le_of_mem_ball_closure (v : Vec N) {r : ℝ}
    (hr : 0 < r) {y : Vec N} (hy : y ∈ closure (euclideanBall v r)) :
    vecEuclideanNorm (y - v) ≤ r := by
  have hc : IsClosed {y : Vec N | vecEuclideanNorm (y - v) ≤ r} :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  exact closure_minimal (fun y hy =>
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hy).le) hc hy

/-- The fixed-radius common cylinder remains inside the outer source cylinder. -/
theorem pair_base_closed_cylinder_subset {z : TimeVelocity N}
    (hz : z ∈ scalarParabolicOpenCylinder (-1 / 4) 0
      (euclideanBall 0 (1 / 2 : ℝ))) {T : ℝ} (hzt : z.1 < T) (hT : T < 0) :
    scalarParabolicClosedCylinder (T - (1 / 8 : ℝ) ^ 2) T
      (euclideanBall z.2 (1 / 8 : ℝ)) ⊆
    scalarParabolicOpenCylinder (-9 / 16) 0 (euclideanBall 0 (3 / 4 : ℝ)) := by
  intro y hy
  constructor
  · constructor <;> linarith only [hy.1.1, hy.1.2, hz.1.1, hzt, hT]
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)]
    have hcenter := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by norm_num : (0 : ℝ) < 1 / 2)).mp hz.2
    have hdiff := norm_sub_le_of_mem_ball_closure z.2
      (by norm_num : (0 : ℝ) < 1 / 8) hy.2
    have htri := vecEuclideanNorm_add_le (y.2 - z.2) z.2
    rw [sub_add_cancel] at htri
    simp only [sub_zero] at hcenter ⊢
    linarith

/-- Both points fit in a common cylinder of radius at least twice their distance. -/
theorem pair_mem_common_backward_cylinder {z z' : TimeVelocity N}
    (hne : z ≠ z') {T r : ℝ} (hT : max z.1 z'.1 < T)
    (hmargin : T - max z.1 z'.1 ≤ parabolicDistance z z' ^ 2)
    (hr : 2 * parabolicDistance z z' ≤ r) :
    z ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall z.2 r) ∧
    z' ∈ scalarParabolicOpenCylinder (T - r ^ 2) T (euclideanBall z.2 r) := by
  let δ := parabolicDistance z z'
  have hδ : 0 < δ := parabolicDistance_pos hne
  have hrpos : 0 < r := (mul_pos (by norm_num) hδ).trans_le hr
  have ht := abs_time_sub_le_parabolicDistance_sq z z'
  have hd := abs_le.mp ht
  have hdiff : max z.1 z'.1 - z.1 ≤ δ ^ 2 := by
    rcases le_total z.1 z'.1 with h | h
    · rw [max_eq_right h]
      linarith only [hd.1]
    · rw [max_eq_left h, sub_self]
      exact sq_nonneg δ
  have hdiff' : max z.1 z'.1 - z'.1 ≤ δ ^ 2 := by
    rcases le_total z.1 z'.1 with h | h
    · rw [max_eq_right h, sub_self]
      exact sq_nonneg δ
    · rw [max_eq_left h]
      exact hd.2
  have hsq : 2 * δ ^ 2 < r ^ 2 := by
    nlinarith
  have hzt := (le_max_left _ _).trans_lt hT
  have hz't := (le_max_right _ _).trans_lt hT
  constructor
  · constructor
    · constructor
      · linarith only [hmargin, hdiff, hsq]
      · exact hzt
    · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hrpos, sub_self]
      simpa [vecEuclideanNorm, vecNormSq, vecDot] using hrpos
  · constructor
    · constructor
      · linarith only [hmargin, hdiff', hsq]
      · exact hz't
    · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hrpos,
        vecEuclideanNorm_sub_comm]
      have hv := velocity_sub_le_parabolicDistance z z'
      exact hv.trans_lt (by linarith only [hr, hδ])
end

end

section
open Set Metric
/-- Continuous compact-carrier data have smooth compact approximants in any open neighborhood. -/
theorem exists_smooth_compact_boundary_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (w : E → ℝ) (hw : ContinuousOn w K) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ ∀ x ∈ K, |f x - w x| < ε := by
  let W : C(K, ℝ) := ⟨fun x => w x, continuousOn_iff_continuous_domRestrict.mp hw⟩
  obtain ⟨G, hG⟩ := W.exists_restrict_eq hK.isClosed
  have heq : ∀ x ∈ K, G x = w x := by
    intro x hx
    exact congrArg (fun F : C(K, ℝ) => F ⟨x, hx⟩) hG
  have huc : UniformContinuousOn G (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous G.continuous.continuousOn
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hgc⟩ :=
    G.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  obtain ⟨χ, hχ, hχc, hχU, _, hχK⟩ :=
    KineticAleksandrov.SectionTwo.exists_smooth_cutoff hK hU hKU
  refine ⟨fun x => χ x * g x, hχ.mul hg, hχc.mul_right,
    tsupport_mul_subset_left.trans hχU, ?_⟩
  intro x hx
  change |χ x * g x - w x| < ε
  rw [hχK x hx, one_mul, ← heq x hx, ← Real.dist_eq]
  apply (hgc x (ε / 2) ?_).trans_lt (half_lt_self hε)
  intro y hy
  rw [mem_ball, lt_min_iff] at hy
  exact (hGδ y (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) x
    (self_subset_cthickening _ hx) hy.2).le
end

section
open TimeVelocityMultiIndex
open scoped Matrix.Norms.Elementwise
section
variable {d : ℕ}

/-- Every finite coordinate derivative of an infinitely differentiable function is smooth. -/
theorem contDiff_coordinateIteratedFDeriv_infty
    (alpha : TimeVelocityMultiIndex d) (w : TimeVelocity d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateIteratedFDeriv alpha w) := by
  unfold coordinateIteratedFDeriv
  have hi := hw.iteratedFDeriv_right
    (m := (⊤ : ℕ∞)) (i := alpha.coordinateList.length) (by simp)
  exact (contDiff_const (c := ContinuousMultilinearMap.apply ℝ _ _
    (fun i => timeVelocityBasis (alpha.coordinateList.get i)))).clm_apply hi

/-- The classical time derivative of a smooth ambient extension is smooth. -/
theorem contDiff_scalarTimeDerivative_infty (w : TimeVelocity d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTimeDerivative w) := by
  have h := contDiff_coordinateIteratedFDeriv_infty (Pi.single (timeCoord d) 1) w hw
  have heq :=
    funext (scalarTimeDerivative_eq_coordinateIteratedFDeriv_of_contDiff_two
      (hw.of_le (by simp)))
  rwa [heq]

/-- Every Hessian entry of a smooth ambient extension is smooth. -/
theorem contDiff_scalarSpatialHessian_entry_infty (w : TimeVelocity d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => scalarSpatialHessian w z i j) := by
  have h := contDiff_coordinateIteratedFDeriv_infty
    (Pi.single (velocityCoord j) 1 + Pi.single (velocityCoord i) 1) w hw
  have heq :=
    funext (fun z => scalarSpatialHessian_apply_eq_coordinateIteratedFDeriv_of_contDiff_two
      (hw.of_le (by simp)) z i j)
  rwa [heq]

/-- The signed backward residual of a smooth ambient extension is an actual smooth source. -/
theorem contDiff_smooth_backward_residual (A : CoefficientField d)
    (hA : IsSmoothCoefficient A) (w : TimeVelocity d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => scalarTimeDerivative w z +
      matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)) := by
  apply (contDiff_scalarTimeDerivative_infty w hw).add
  unfold matrixContraction
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ ℝ j).comp
    ((contDiff_apply ℝ (Fin d → ℝ) i).comp hA)).mul
      (contDiff_scalarSpatialHessian_entry_infty w hw i j)
end

end

section
open Set
/-- The backward source barrier, independent of velocity. -/
def sourceTimeBarrier {n : ℕ} (M T : ℝ) (z : TimeVelocity n) : ℝ := M * (T - z.1)

/-- The source time barrier is smooth. -/
theorem contDiff_sourceTimeBarrier {n : ℕ} (M T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (@sourceTimeBarrier n M T) :=
  contDiff_const.mul (contDiff_const.sub contDiff_fst)

/-- The barrier's scalar time derivative is minus its amplitude. -/
theorem scalarTimeDerivative_sourceTimeBarrier {n : ℕ} (M T : ℝ) (z : TimeVelocity n) :
    scalarTimeDerivative (sourceTimeBarrier M T) z = -M := by
  change deriv (fun r : ℝ => M * (T - r)) z.1 = -M
  have h := ((hasDerivAt_const z.1 T).sub (hasDerivAt_id z.1)).const_mul M
  simpa using h.deriv

/-- Velocity differentiation annihilates the time barrier. -/
theorem scalarSpatialGradient_sourceTimeBarrier {n : ℕ} (M T : ℝ) (z : TimeVelocity n) :
    scalarSpatialGradient (sourceTimeBarrier M T) z = 0 := by
  ext i
  simp only [scalarSpatialGradient, sourceTimeBarrier, classicalGradient,
    fderiv_const_apply, zero_apply, Pi.zero_apply]

/-- The time barrier has zero spatial Hessian. -/
theorem scalarSpatialHessian_sourceTimeBarrier {n : ℕ} (M T : ℝ) (z : TimeVelocity n) :
    scalarSpatialHessian (sourceTimeBarrier M T) z = 0 := by
  have heq : (fun y : Vec n =>
      classicalGradient (fun w => sourceTimeBarrier M T (z.1, w)) y) =
      fun _ => (0 : Vec n) := by
    funext y
    exact scalarSpatialGradient_sourceTimeBarrier M T (z.1, y)
  ext i j
  change (fderiv ℝ (fun y : Vec n =>
    classicalGradient (fun w => sourceTimeBarrier M T (z.1, w)) y) z.2
      (basisVec i)) j = 0
  rw [heq, fderiv_const_apply]
  rfl

/-- The scalar backward operator of the barrier is the constant source minus M. -/
theorem scalarOperator_sourceTimeBarrier {n : ℕ} (A : CoefficientField n)
    (M T : ℝ) (z : TimeVelocity n) :
    scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0)
      (sourceTimeBarrier M T) z = -M := by
  rw [scalarParabolicZeroOrderOperator_apply, scalarTimeDerivative_sourceTimeBarrier,
    scalarSpatialGradient_sourceTimeBarrier, scalarSpatialHessian_sourceTimeBarrier]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    vecDot, Pi.zero_apply, zero_mul, add_zero]

/-- The barrier has its literal terminal and lateral boundary data. -/
theorem sourceTimeBarrier_isClassicalBackward {n : ℕ} (A : CoefficientField n)
    (a T M : ℝ) (Ω : Set (Vec n)) :
    IsClassicalBackwardDirichletSolution a T Ω A (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => -M) (fun _ => 0) (sourceTimeBarrier M T) (sourceTimeBarrier M T) := by
  refine ⟨(contDiff_sourceTimeBarrier M T).continuous.continuousOn,
    isScalarC12On_of_contDiff_two
      ((contDiff_sourceTimeBarrier M T).of_le (by simp)) _, ?_, ?_, ?_⟩
  · intro z hz
    exact scalarOperator_sourceTimeBarrier A M T z
  · intro y hy
    simp only [sourceTimeBarrier, sub_self, mul_zero]
  · intro z hz
    rfl

/-- A signed bounded source gives the sharp finite-horizon bound for zero-boundary solutions. -/
theorem abs_zeroBoundary_solution_le_time {n : ℕ} {Ω : Set (Vec n)} {a T : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haT : a < T)
    (A : CoefficientField n) (hAc : IsContinuousCoefficient A)
    (hApsd : ∀ t v, (A t v).PosSemidef)
    (F : ℝ → Vec n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ z ∈ scalarParabolicOpenCylinder a T Ω, |F z.1 z.2| ≤ M)
    (u : TimeVelocity n → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a T Ω A
      (fun _ _ => 0) (fun _ _ => 0) F (fun _ => 0) (fun _ => 0) u) :
    ∀ z ∈ scalarParabolicClosedCylinder a T Ω, |u z| ≤ M * (T - z.1) := by
  have hupper := le_on_closedCylinder_of_isClassicalBackwardDirichletSolution
    hΩo hΩb haT A (fun _ _ => 0) (fun _ _ => 0) hAc continuous_const hApsd
    (fun _ _ => le_rfl) F (fun _ _ => -M) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (sourceTimeBarrier M T) u (sourceTimeBarrier M T)
    hu (sourceTimeBarrier_isClassicalBackward A a T M Ω)
    (fun z hz => (abs_le.mp (hF z hz)).1) (fun _ _ => le_rfl)
    (fun z hz => mul_nonneg hM (sub_nonneg.mpr hz.1.2))
  have hlower := le_on_closedCylinder_of_isClassicalBackwardDirichletSolution
    hΩo hΩb haT A (fun _ _ => 0) (fun _ _ => 0) hAc continuous_const hApsd
    (fun _ _ => le_rfl) (fun _ _ => -(-M)) F (fun _ => 0) (fun _ => 0)
    (sourceTimeBarrier (-M) T) (fun _ => 0) (sourceTimeBarrier (-M) T) u
    (sourceTimeBarrier_isClassicalBackward A a T (-M) Ω) hu
    (fun z hz => by simpa only [neg_neg] using (abs_le.mp (hF z hz)).2) (fun _ _ => le_rfl)
    (fun z hz => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM)
      (sub_nonneg.mpr hz.1.2))
  intro z hz
  apply abs_le.mpr
  constructor
  · simpa only [sourceTimeBarrier, neg_mul] using hlower z hz
  · exact hupper z hz
end

section
open Set Matrix KineticAleksandrov
open scoped MatrixOrder Matrix.Norms.Elementwise
section
variable {d : ℕ} (v₀ : Vec d) (r lam M : ℝ)
include v₀ r lam M

/-- The source-M quadratic barrier in the native Euclidean geometry. -/
def sourceBallBarrier (y : Vec d) : ℝ :=
  M * (r ^ 2 - vecNormSq (y - v₀)) / (2 * (d : ℝ) * lam)

/-- The polynomial source barrier is smooth. -/
theorem contDiff_sourceBallBarrier :
    ContDiff ℝ (⊤ : ℕ∞) (sourceBallBarrier v₀ r lam M) :=
  (contDiff_const.mul (contDiff_const.sub
    (contDiff_vecNormSq.comp (contDiff_id.sub contDiff_const)))).div_const _

/-- The source barrier is nonnegative on the closed Euclidean ball. -/
theorem sourceBallBarrier_nonneg
    (hlam : 0 < lam) (hM : 0 ≤ M) {y : Vec d}
    (hy : y ∈ closure (euclideanBall v₀ r)) :
    0 ≤ sourceBallBarrier v₀ r lam M y := by
  have hs : closure (euclideanBall v₀ r) ⊆
      {y | vecNormSq (y - v₀) ≤ r ^ 2} := by
    apply closure_minimal
    · intro y hy
      exact (show vecNormSq (y - v₀) < r ^ 2 from hy).le
    · exact isClosed_le (contDiff_vecNormSq_sub v₀).continuous continuous_const
  exact div_nonneg (mul_nonneg hM (sub_nonneg.mpr (hs hy)))
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hlam.le)

/-- The source barrier has zero trace on the Euclidean ball frontier. -/
theorem sourceBallBarrier_zero_frontier
    {y : Vec d} (hy : y ∈ frontier (euclideanBall v₀ r)) :
    sourceBallBarrier v₀ r lam M y = 0 := by
  rw [(isOpen_euclideanBall v₀ r).frontier_eq] at hy
  have hs : closure (euclideanBall v₀ r) ⊆
      {y | vecNormSq (y - v₀) ≤ r ^ 2} := by
    apply closure_minimal
    · intro y hy
      exact (show vecNormSq (y - v₀) < r ^ 2 from hy).le
    · exact isClosed_le (contDiff_vecNormSq_sub v₀).continuous continuous_const
  have heq : vecNormSq (y - v₀) = r ^ 2 :=
    le_antisymm (hs hy.1) (le_of_not_gt hy.2)
  simp only [sourceBallBarrier, heq, sub_self, mul_zero, zero_div]

/-- The stationary quadratic has the literal negative trace forcing. -/
theorem scalarOperator_sourceBallBarrier
    (A : CoefficientField d) (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0)
      (fun z => sourceBallBarrier v₀ r lam M z.2) z =
      -(2 * M * (A z.1 z.2).trace) / (2 * (d : ℝ) * lam) := by
  let Ψ : ℝ → ℝ := fun s => M * (r ^ 2 - s) / (2 * (d : ℝ) * lam)
  have hΨ : ContDiff ℝ 2 Ψ :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _
  have hd (s : ℝ) : deriv Ψ s = -M / (2 * (d : ℝ) * lam) := by
    simpa only [zero_sub, mul_neg, neg_div, mul_one, Pi.sub_def, id_eq] using
      (((hasDerivAt_const s (r ^ 2)).sub (hasDerivAt_id s)).const_mul M
        |>.div_const (2 * (d : ℝ) * lam)).deriv
  have hdd (s : ℝ) : deriv (deriv Ψ) s = 0 := by
    rw [funext hd]
    exact deriv_const _ _
  have ht : scalarTimeDerivative (fun z => sourceBallBarrier v₀ r lam M z.2) z = 0 := by
    change deriv (fun _ : ℝ => sourceBallBarrier v₀ r lam M z.2) z.1 = 0
    exact deriv_const _ _
  rw [scalarParabolicZeroOrderOperator_apply, ht]
  simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  change matrixContraction _ (sliceHessian (fun y => Ψ (vecNormSq (y - v₀))) _) = _
  rw [matrixContraction_sliceHessian_comp_vecNormSq_sub hΨ.contDiffAt, hd, hdd]
  ring

end

/-- Lower ellipticity gives the source-M supersolution inequality. -/
theorem scalarOperator_sourceBallBarrier_le {d : ℕ} (hd : 0 < d)
    (v₀ : Vec d) (r lam M : ℝ) (hlam : 0 < lam) (hM : 0 ≤ M)
    (A : CoefficientField d) (hlo : HasLowerEllipticity lam A) (z : TimeVelocity d) :
    scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0)
      (fun z => sourceBallBarrier v₀ r lam M z.2) z ≤ -M := by
  rw [scalarOperator_sourceBallBarrier]
  have htr := (Matrix.le_iff.mp (hlo z.1 z.2)).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htr
  simp at htr
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hd)) hlam)).2
  nlinarith [mul_nonneg hM (show 0 ≤ (A z.1 z.2).trace - (d : ℝ) * lam by linarith)]
end

section
open Filter Set Matrix
open scoped Topology
section
variable {n : ℕ} {u v : TimeVelocity n → ℝ} {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D) {z : TimeVelocity n} (hz : z ∈ D)
include hu hv hz

/-- Time derivatives commute with subtraction of classical functions. -/
theorem scalarTimeDerivative_sub :
    scalarTimeDerivative (fun q => u q - v q) z =
      scalarTimeDerivative u z - scalarTimeDerivative v z := by
  exact ((hu.timeSlice_hasDerivAt hz).sub (hv.timeSlice_hasDerivAt hz)).deriv

/-- Spatial gradients commute with subtraction of classical functions. -/
theorem scalarSpatialGradient_sub :
    scalarSpatialGradient (fun q => u q - v q) z =
      scalarSpatialGradient u z - scalarSpatialGradient v z := by
  ext i
  change fderiv ℝ (fun y : Vec n => u (z.1, y) - v (z.1, y)) z.2
      (basisVec i) = _
  rw [fderiv_fun_sub ((hu.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))
    ((hv.spatialSlice_contDiffAt hz).differentiableAt (by norm_num))]
  rfl

end

section
variable {n : ℕ}

private theorem scalarSpatialHessian_apply_eq_sndFDeriv
    {u : TimeVelocity n → ℝ} {z : TimeVelocity n}
    (hu : ContDiffAt ℝ 2 (fun y : Vec n => u (z.1, y)) z.2)
    (i j : Fin n) :
    scalarSpatialHessian u z i j =
      fderiv ℝ (fderiv ℝ (fun y : Vec n => u (z.1, y))) z.2
        (basisVec i) (basisVec j) := by
  let g : Vec n → ℝ := fun y => u (z.1, y)
  have hsecond : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z.2) z.2 :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun y : Vec n => fderiv ℝ g y (basisVec j)) z.2 := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).differentiableAt
  change (fderiv ℝ (fun y : Vec n => fun j =>
      fderiv ℝ g y (basisVec j)) z.2 (basisVec i)) j = _
  rw [fderiv_pi hdiff]
  have hj := (hsecond.clm_apply (hasFDerivAt_const (basisVec j) z.2)).fderiv
  have hjApply := congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hj
  simpa [ContinuousLinearMap.flip_apply] using hjApply

/-- Spatial Hessians commute with subtraction of classical functions. -/
theorem scalarSpatialHessian_sub {u v : TimeVelocity n → ℝ}
    {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D)
    {z : TimeVelocity n} (hz : z ∈ D) :
    scalarSpatialHessian (fun q => u q - v q) z =
      scalarSpatialHessian u z - scalarSpatialHessian v z := by
  let g_u : Vec n → ℝ := fun y => u (z.1, y)
  let g_v : Vec n → ℝ := fun y => v (z.1, y)
  have hfirst : fderiv ℝ (fun y => g_u y - g_v y) =ᶠ[𝓝 z.2]
      fun y => fderiv ℝ g_u y - fderiv ℝ g_v y := by
    filter_upwards [(hu.spatialSlice_contDiffAt hz).eventually (by norm_num),
      (hv.spatialSlice_contDiffAt hz).eventually (by norm_num)] with y huy hvy
    exact fderiv_fun_sub (huy.differentiableAt (by norm_num))
      (hvy.differentiableAt (by norm_num))
  have huSecond : HasFDerivAt (fun y : Vec n => fderiv ℝ g_u y)
      (fderiv ℝ (fderiv ℝ g_u) z.2) z.2 :=
    ((hu.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hvSecond : HasFDerivAt (fun y : Vec n => fderiv ℝ g_v y)
      (fderiv ℝ (fderiv ℝ g_v) z.2) z.2 :=
    ((hv.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hsecond : fderiv ℝ (fderiv ℝ (fun y => g_u y - g_v y)) z.2 =
      fderiv ℝ (fderiv ℝ g_u) z.2 - fderiv ℝ (fderiv ℝ g_v) z.2 := by
    calc
      fderiv ℝ (fderiv ℝ (fun y => g_u y - g_v y)) z.2 =
          fderiv ℝ (fun y => fderiv ℝ g_u y - fderiv ℝ g_v y) z.2 :=
        hfirst.fderiv_eq
      _ = fderiv ℝ (fderiv ℝ g_u) z.2 - fderiv ℝ (fderiv ℝ g_v) z.2 :=
        fderiv_fun_sub huSecond.differentiableAt hvSecond.differentiableAt
  ext i j
  rw [Matrix.sub_apply,
    scalarSpatialHessian_apply_eq_sndFDeriv
    ((hu.spatialSlice_contDiffAt hz).sub (hv.spatialSlice_contDiffAt hz)) i j,
    scalarSpatialHessian_apply_eq_sndFDeriv (hu.spatialSlice_contDiffAt hz) i j,
    scalarSpatialHessian_apply_eq_sndFDeriv (hv.spatialSlice_contDiffAt hz) i j,
    hsecond]
  rfl

/-- The anisotropic classical carrier is closed under subtraction. -/
theorem isScalarC12On_sub {u v : TimeVelocity n → ℝ}
    {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D) :
    IsScalarC12On (fun q => u q - v q) D := by
  refine ⟨hu.continuousOn.sub hv.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hu.timeSlice_differentiableAt hz).sub (hv.timeSlice_differentiableAt hz)
  · intro z hz
    exact (hu.spatialSlice_contDiffAt hz).sub (hv.spatialSlice_contDiffAt hz)
  · apply (hu.continuousOn_scalarTimeDerivative.sub
      hv.continuousOn_scalarTimeDerivative).congr
    intro z hz
    exact scalarTimeDerivative_sub hu hv hz
  · apply (hu.continuousOn_scalarSpatialGradient.sub
      hv.continuousOn_scalarSpatialGradient).congr
    intro z hz
    exact scalarSpatialGradient_sub hu hv hz
  · apply (hu.continuousOn_scalarSpatialHessian.sub
      hv.continuousOn_scalarSpatialHessian).congr
    intro z hz
    exact scalarSpatialHessian_sub hu hv hz

/-- The backward operator is linear on classical functions. -/
theorem scalarParabolicZeroOrderOperator_sub
    (a : CoefficientField n) (b : ℝ → Vec n → Vec n)
    (c : ℝ → Vec n → ℝ) {u v : TimeVelocity n → ℝ}
    {D : Set (TimeVelocity n)} (hu : IsScalarC12On u D) (hv : IsScalarC12On v D)
    {z : TimeVelocity n} (hz : z ∈ D) :
    scalarParabolicZeroOrderOperator a b c (fun q => u q - v q) z =
      scalarParabolicZeroOrderOperator a b c u z -
        scalarParabolicZeroOrderOperator a b c v z := by
  rw [scalarParabolicZeroOrderOperator_apply, scalarParabolicZeroOrderOperator_apply,
    scalarParabolicZeroOrderOperator_apply, scalarTimeDerivative_sub hu hv hz,
    scalarSpatialGradient_sub hu hv hz, scalarSpatialHessian_sub hu hv hz]
  have hHessian : matrixContraction (a z.1 z.2)
      (scalarSpatialHessian u z - scalarSpatialHessian v z) =
      matrixContraction (a z.1 z.2) (scalarSpatialHessian u z) -
        matrixContraction (a z.1 z.2) (scalarSpatialHessian v z) := by
    unfold matrixContraction
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hGradient : vecDot (b z.1 z.2)
      (scalarSpatialGradient u z - scalarSpatialGradient v z) =
      vecDot (b z.1 z.2) (scalarSpatialGradient u z) -
        vecDot (b z.1 z.2) (scalarSpatialGradient v z) := by
    unfold vecDot
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hHessian, hGradient]
  ring
end

end

end HypoellipticAleksandrov.Parabolic.LocalHolder
