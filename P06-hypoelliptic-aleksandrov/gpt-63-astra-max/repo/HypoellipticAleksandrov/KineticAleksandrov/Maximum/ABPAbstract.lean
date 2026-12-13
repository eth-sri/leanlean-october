module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed

/-! # Boundary limits under the Section-5 retractions -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set

/-- Uniform continuity transfers a compact-boundary upper bound through a close map. -/
theorem boundary_value_le_of_close_map {E} [MetricSpace E]
    {K S} {u} (hK : IsCompact K) (hu : ContinuousOn u K)
    (hSK : S ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ T : E → E,
      (∀ x ∈ S, T x ∈ K) → (∀ x ∈ S, dist (T x) x < η) →
      ∀ x ∈ S, max (u (T x)) 0 ≤ sSup ((fun x => max (u x) 0) '' S) + ε := by
  have hc : ContinuousOn (fun x => max (u x) 0) K := hu.sup continuousOn_const
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨η,hη,?_⟩
  intro T hTK hdist x hx
  have hd := hclose (T x) (hTK x hx) x (hSK hx) (hdist x hx)
  have hs := le_csSup ((hK.bddAbove_image hc).mono (image_mono hSK)) (mem_image_of_mem (fun x => max (u x) 0) hx)
  rw [Real.dist_eq] at hd
  have hle := (abs_lt.mp hd).2
  linarith

/-- Exit-boundary values on inner cylinders approach the original exit-boundary bound. -/
theorem comparison_exit_boundary_approx {d}
    Z₀ R hR (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    {ε} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ δ hδ0 hδlt,
      δ < η → ∀ P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt,
        max (u P) 0 ≤ sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) + ε := by
  have hS : exitBoundary Z₀ R hR ⊆ closure (forwardCylinder Z₀ R hR) :=
    fun _ h => h.1
  obtain ⟨r,hr,hbound⟩ := boundary_value_le_of_close_map
    (isCompact_closure_forwardCylinder Z₀ R hR) hu hS hε
  obtain ⟨η,hη,hclose⟩ := innerRetraction_uniformly_to_identity Z₀ R hR r hr
  refine ⟨η,hη,?_⟩
  intro δ hδ0 hδlt hδη P hP
  rw [← innerRetraction_image_exitBoundary] at hP
  obtain ⟨x,hx,rfl⟩ := hP
  apply hbound (innerRetraction Z₀ R hR δ hδ0 hδlt) ?_ ?_ x hx
  · intro y hy
    apply subset_closure (closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt ?_)
    rw [← innerRetraction_image_closure]
    exact mem_image_of_mem _ (hS hy)
  · exact fun y hy => hclose δ hδ0 hδlt hδη y (hS hy)

open HypoellipticAleksandrov.Parabolic

/-! # Strictification by the source terminal-time tilt -/

section
variable {d : ℕ}

/-- The terminal-time affine function has unit time derivative and zero spatial derivatives. -/
theorem comparison_time_sub_formulas T P :
    kineticTimeDerivative (fun Q => Q.time - T) P = 1 ∧
    kineticPositionGradient (fun Q => Q.time - T) P = 0 ∧
    kineticVelocityGradient (fun Q => Q.time - T) P = 0 ∧
    kineticVelocityHessian (fun Q : KineticPoint d => Q.time - T) P = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [kineticTimeDerivative]
    simp
  · ext i
    simp [kineticPositionGradient]
  · ext i
    simp [kineticVelocityGradient]
  · have hg : (fun v : PDE.Vec d =>
        PDE.classicalGradient (fun _ => P.time - T) v) = fun _ => 0 := by
      funext v
      ext i
      simp
    unfold kineticVelocityHessian
    rw [hg]
    ext i j
    simp

/-- The forward operator of the terminal-time affine function equals one. -/
theorem comparison_forwardOperator_time_sub
    A T P :
    forwardKineticOperator A (fun Q : KineticPoint d => Q.time - T) P = 1 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_time_sub_formulas T P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [PDE.vecDot, HypoellipticAleksandrov.matrixContraction]

end

/-! # The kinetic comparison principle on the exact exit boundary -/

section
variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)

/-- The terminal face supplies an exit-boundary point for every positive-radius cylinder. -/
theorem comparison_exitBoundary_nonempty :
    (exitBoundary Z₀ R hR).Nonempty := by
  let P : KineticPoint d := ⟨Z₀.time + R ^ 2,Z₀.position + R ^ 2 • Z₀.velocity,Z₀.velocity⟩
  refine ⟨P,(mem_exitBoundary_iff Z₀ P R hR).2 ⟨?_,Or.inl rfl⟩⟩
  rw [comparison_closure_forwardCylinder_eq]
  have hx : relativePosition Z₀ P = 0 := by
    ext i
    simp only [relativePosition,P,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  change (Z₀.time ≤ Z₀.time + R ^ 2 ∧ Z₀.time + R ^ 2 ≤ Z₀.time + R ^ 2) ∧
    relativePosition Z₀ P ∈ PDE.euclideanClosedBall 0 (R ^ 3) ∧
    relativeVelocity Z₀ P ∈ PDE.euclideanClosedBall 0 R
  rw [hx]
  simp [P,relativeVelocity,PDE.euclideanClosedBall,PDE.euclideanSqDist,
    PDE.vecNormSq,PDE.vecDot,sq_nonneg]

/-- A scalar boundary bound propagates for a strict subsolution on a compact cylinder. -/
theorem comparison_strict_compact_bound
    {D} (hD : IsOpen D)
    (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D)
    {u} (hu : IsKineticC112On u D)
    (A : FullKineticCoefficient d)
    (hA : ∀ P ∈ D, (A P.time P.position P.velocity).PosSemidef)
    (hstrict : ∀ P ∈ D, 0 < u P → 0 < forwardKineticOperator A u P)
    M (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  intro P hP
  by_contra hn
  have hpos := not_le.mp hn
  obtain ⟨p,hp,hmax⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).exists_isMaxOn
    ⟨P,hP⟩ (hu.continuousOn.mono hQD)
  exact (not_le.mpr hpos) ((hmax hP).trans (hboundary p
    (by
      by_contra hnot
      exact (not_le.mpr (hstrict p (hQD hp) (lt_of_le_of_lt hM (lt_of_lt_of_le hpos (hmax hP)))))
        (comparison_operator_nonpos_at_max Z₀ R hR hD hQD hu A hp hnot hmax (hA p (hQD hp))))))

section
variable (A : FullKineticCoefficient d) (u : KineticPoint d → ℝ)
  (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
  (hcont : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
  (hreg : IsKineticC112On u (forwardCylinder Z₀ R hR))
include hA hcont hreg

/-- Retractions and exhaustion pass a strict comparison bound to the original closure. -/
theorem comparison_boundary_limit
    (hstrict : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 < forwardKineticOperator A u P)
    M (hM : 0 ≤ M) (hboundary : ∀ P ∈ exitBoundary Z₀ R hR, u P ≤ M) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤ M := by
  have hb : sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) ≤ M := by
    apply csSup_le ((comparison_exitBoundary_nonempty Z₀ R hR).image _)
    rintro _ ⟨P,hP,rfl⟩
    exact max_le (hboundary P hP) hM
  have hinterior : ∀ P ∈ forwardCylinder Z₀ R hR, u P ≤ M := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨η,hη,hbound⟩ := comparison_exit_boundary_approx Z₀ R hR u hcont hε
    obtain ⟨τ,hτ,hexhaust⟩ := innerCylinder_exhaustion Z₀ R hR P hP
    let δ := min (R ^ 2 / 4) (min η τ / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδlt : δ < R ^ 2 / 2 := by
      have h := min_le_left (R ^ 2 / 4) (min η τ / 2)
      nlinarith [sq_pos_of_pos hR]
    obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
    obtain ⟨hr',heqB⟩ := innerExitBoundary_eq_exitBoundary Z₀ R hR δ hδ0 hδlt
    have hPinner := hexhaust δ hδ0 hδlt (by
      have h1 : δ ≤ min η τ / 2 := min_le_right _ _
      linarith only [h1,min_le_right η τ,hτ])
    rw [heq] at hPinner
    apply comparison_strict_compact_bound (innerCentre Z₀ δ) _ hr
      (isOpen_forwardCylinder Z₀ R hR) (by
        rw [← heq]
        exact closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt) hreg A hA hstrict (M + ε)
      (by linarith) ?_ P (subset_closure hPinner)
    intro p hp
    have hpB := hp
    rw [← heqB] at hpB
    refine (le_max_left (u p) 0).trans ((hbound δ hδ0 hδlt ?_ p hpB).trans
      (by linarith only [hb]))
    have h1 : δ ≤ min η τ / 2 := min_le_right _ _
    linarith only [h1,min_le_left η τ,hη]
  exact le_on_closure hinterior hcont continuousOn_const

/-- The source kinetic comparison principle with pointwise positive semidefinite coefficients. -/
theorem kinetic_comparison
    (hsub : ∀ P ∈ forwardCylinder Z₀ R hR, 0 < u P →
      0 ≤ forwardKineticOperator A u P) :
    ∀ P ∈ closure (forwardCylinder Z₀ R hR), u P ≤
      sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) := by
  let M := sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR)
  have hbd : BddAbove ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) :=
    ((isCompact_closure_forwardCylinder Z₀ R hR).bddAbove_image
      (hcont.sup continuousOn_const)).mono (image_mono (fun _ h => h.1))
  intro P hP
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε / (R ^ 2 + 1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨hle,hregular,hstrict⟩ :
    let w := fun P => u P + e * (P.time - Z₀.time - R ^ 2)
    (∀ P ∈ closure (forwardCylinder Z₀ R hR), w P ≤ u P) ∧
      IsKineticC112On w (forwardCylinder Z₀ R hR) ∧
      (∀ P ∈ forwardCylinder Z₀ R hR, 0 < w P →
        e ≤ forwardKineticOperator A w P) := by
    let T := Z₀.time + R ^ 2
    simp only [sub_sub]
    have ht :
      IsKineticC112On (·.time - T) (forwardCylinder Z₀ R hR) := by
      refine ⟨(continuous_time.sub continuous_const).continuousOn,
        fun _ _ => differentiableAt_id.sub_const T,
        fun P _ => show ContDiffAt ℝ 1 (fun _ => P.time - T) P.position from
          contDiffAt_const,
        fun P _ => show ContDiffAt ℝ 2 (fun _ => P.time - T) P.velocity from
          contDiffAt_const,?_,?_,?_,?_⟩
      · rw [funext fun P => (comparison_time_sub_formulas T P).1]
        exact continuousOn_const
      · rw [funext fun P => (comparison_time_sub_formulas T P).2.1]
        exact continuousOn_const
      · rw [funext fun P => (comparison_time_sub_formulas T P).2.2.1]
        exact continuousOn_const
      · rw [funext fun P => (comparison_time_sub_formulas T P).2.2.2]
        exact continuousOn_const
    have hle : ∀ P ∈ closure (forwardCylinder Z₀ R hR),
        u P + e * (P.time - T) ≤ u P := by
      intro P hP
      have hp := (closure_forwardCylinder_bounds Z₀ R hR hP).1.2
      change P.time ≤ T at hp
      linarith only [mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hp)]
    refine ⟨hle,comparison_regular_add hreg (comparison_regular_const_mul ht e),?_⟩
    intro P hP hpos
    rw [comparison_forwardOperator_add hreg (comparison_regular_const_mul ht e) A hP,
      comparison_forwardOperator_const_mul ht e A hP,comparison_forwardOperator_time_sub,mul_one]
    linarith only [hsub P hP (lt_of_lt_of_le hpos (hle P (subset_closure hP)))]
  have hbound := comparison_boundary_limit Z₀ R hR A _ hA (hcont.add (continuous_const.mul
    ((continuous_time.sub continuous_const).sub continuous_const)).continuousOn) hregular
    (fun p hp hpos => lt_of_lt_of_le he (hstrict p hp hpos)) M (by
      obtain ⟨p,hp⟩ := comparison_exitBoundary_nonempty Z₀ R hR
      exact (le_max_right (u p) 0).trans (le_csSup hbd (mem_image_of_mem _ hp)))
    (fun p hp => (hle p hp.1).trans ((le_max_left (u p) 0).trans
      (le_csSup hbd (mem_image_of_mem _ hp)))) P hP
  have ht := (closure_forwardCylinder_bounds Z₀ R hR hP).1.1
  change Z₀.time ≤ P.time at ht
  have herr : e * R ^ 2 ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [hε.le]
  change u P + e * (P.time - Z₀.time - R ^ 2) ≤ M at hbound
  nlinarith only [hbound,ht,he.le,herr]

end

end

open MeasureTheory

/-! # The source defect and the smooth positive-set cutoff -/

/-- The source cutoff vanishes below half the positive threshold and equals one above it. -/
def abpPositiveCutoff (ε : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((2 * s - ε) / ε)

/-- Smoothness and the exact range and threshold properties of the cutoff. -/
theorem abpPositiveCutoff_spec {ε} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (abpPositiveCutoff ε) ∧
      (∀ s, 0 ≤ abpPositiveCutoff ε s ∧ abpPositiveCutoff ε s ≤ 1) ∧
      (∀ s, s ≤ ε / 2 → abpPositiveCutoff ε s = 0) ∧
      (∀ s, ε ≤ s → abpPositiveCutoff ε s = 1) := by
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),?_,?_,?_⟩
  · intro s
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    linarith only [hs]
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hε]
    linarith only [hs]

/-- Contraction of two continuous matrix fields is continuous in the native matrix API. -/
theorem continuousOn_matrixContraction {E} [TopologicalSpace E] {d}
    {D} {A H : E → PDE.Mat d}
    (hA : ContinuousOn A D) (hH : ContinuousOn H D) :
    ContinuousOn (fun P => HypoellipticAleksandrov.matrixContraction (A P) (H P)) D := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hA)).mul
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hH))

/-- The forward operator of a classical function is continuous for continuous coefficients. -/
theorem continuousOn_forwardKineticOperator {d} {D}
    {u} (hu : IsKineticC112On u D) A
    (hA : ContinuousOn (fun P : KineticPoint d => A P.time P.position P.velocity) D) :
    ContinuousOn (forwardKineticOperator A u) D := by
  refine (hu.continuousOn_kineticTimeDerivative.add ?_).add
    (continuousOn_matrixContraction hA hu.continuousOn_kineticVelocityHessian)
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_velocity).continuousOn.mul
    ((continuous_apply i).comp_continuousOn hu.continuousOn_kineticPositionGradient)

/-- The continuous defect and its positive-set cutoff have the source a.e. domination. -/
theorem abp_defect_cutoff {d} {Q} (hQ : MeasurableSet Q)
    A u g₀
    (hu : IsKineticC112On u Q)
    (hA : ContinuousOn (fun P : KineticPoint d => A P.time P.position P.velocity) Q)
    (hg₀0 : ∀ P ∈ Q, 0 ≤ g₀ P)
    (hsub : ∀ᵐ P ∂(volume.restrict Q), -g₀ P ≤ forwardKineticOperator A u P)
    ε (hε : 0 < ε) :
    let g := fun P => max (-forwardKineticOperator A u P) 0
    ContinuousOn g Q ∧ (∀ P, 0 ≤ g P) ∧
      (∀ P, 0 ≤ forwardKineticOperator A u P + g P) ∧
      (∀ᵐ P ∂(volume.restrict Q), 0 ≤ abpPositiveCutoff ε (u P) * g P ∧
        abpPositiveCutoff ε (u P) * g P ≤ {z | 0 < u z}.indicator g₀ P) := by
  have hcut := abpPositiveCutoff_spec hε
  refine ⟨(continuousOn_forwardKineticOperator hu A hA).neg.sup continuousOn_const,
    fun P => le_max_right _ _,fun P => ?_,?_⟩
  · linarith only [le_max_left (-forwardKineticOperator A u P) 0]
  · filter_upwards [hsub,ae_restrict_mem hQ] with P hP hPQ
    refine ⟨mul_nonneg (hcut.2.1 _).1 (le_max_right _ _),?_⟩
    by_cases hpos : 0 < u P
    · rw [indicator_of_mem (show P ∈ {z | 0 < u z} from hpos)]
      exact (mul_le_of_le_one_left (le_max_right _ _) (hcut.2.1 _).2).trans
        (max_le (by linarith only [hP]) (hg₀0 P hPQ))
    · rw [indicator_of_notMem (show P ∉ {z | 0 < u z} from hpos),
        hcut.2.2.1 _ (by linarith [not_lt.mp hpos]),zero_mul]

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Smooth cutoffs and uniform mollification

Two elementary approximation facts in a finite-dimensional real normed space, used to build
the smooth majorants of the kinetic Aleksandrov maximum principle.

* `exists_smooth_cutoff`: a compact set `K` inside an open set `U` carries a smooth cutoff
  `χ : E → [0,1]` equal to `1` on `K` and vanishing off `cthickening ε₀ K`, where
  `cthickening (2 * ε₀) K ⊆ U`.
* `exists_smooth_uniform_approx`: a continuous compactly supported nonnegative function is
  uniformly approximated, within any `η > 0`, by a nonnegative smooth function that vanishes
  off an arbitrarily small thickening of the support set.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set Metric
open scoped Pointwise Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- A continuous, compactly supported, nonnegative function is uniformly approximated by a
nonnegative smooth function vanishing off the `r`-thickening of any set carrying the
function. -/
theorem exists_smooth_uniform_approx (μ : Measure E) [μ.IsAddHaarMeasure]
    {H} (hH : Continuous H) (hHc : HasCompactSupport H) (hnn : ∀ z, 0 ≤ H z)
    {S} (hS : ∀ z, z ∉ S → H z = 0) {r} (hr : 0 < r) {η} (hη : 0 < η) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, 0 ≤ ψ z) ∧ (∀ z, |ψ z - H z| ≤ η) ∧
      ∀ z, z ∉ cthickening r S → ψ z = 0 := by
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1
    (hHc.uniformContinuous_of_continuous hH) η hη
  set rad : ℝ := min r δ' with hrad
  have hrad_pos := lt_min hr hδ'
  let φ : ContDiffBump (0 : E) := ⟨rad / 2, rad, half_pos hrad_pos, half_lt_self hrad_pos⟩
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] H, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hH.locallyIntegrable
  · intro z
    rw [convolution_def]
    refine integral_nonneg fun t => ?_
    exact mul_nonneg (φ.nonneg_normed t) (hnn _)
  · intro z
    have := φ.dist_normed_convolution_le (μ := μ) (x₀ := z)
      hH.aestronglyMeasurable (fun x hx => (hu (lt_of_lt_of_le (mem_ball.1 hx)
        (min_le_right _ _))).le)
    exact this
  · intro z hz
    by_contra hne
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
      (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hne)
    rw [φ.support_normed_eq] at ha
    refine hz (mem_cthickening_of_dist_le _ b r S (by
      by_contra hbS
      exact hb (hS b hbS)) ?_)
    have : ‖a‖ < rad := by simpa using ha
    rw [dist_add_self_left, ← dist_zero_right] at *
    exact (this.trans_le (min_le_left _ _)).le

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Smooth `Lᵖ`-sharp majorants on compact subsets of an open set

Abstract form of the source step Proposition 6.2.  Let `U` be open in a
finite-dimensional real normed space `E` with an additive Haar measure `μ`, let `K ⊆ U` be
compact, let `h` be continuous and nonnegative on `U`, and let `h ≤ F` almost everywhere on
`U`.  Then for every `ε > 0` there is a nonnegative compactly supported smooth `g` with
`tsupport g ⊆ U`, `g ≥ h` pointwise on `K`, and
`‖g‖_{Lᵖ(U)} ≤ ‖F‖_{Lᵖ(U)} + ε`.

No measurability of `F` is assumed: if `F` is not a.e. strongly measurable on `U`, then
`eLpNorm F p (μ.restrict U) = ∞` and the norm inequality is vacuous, while all other
conclusions hold regardless.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section
variable (μ : Measure E) [μ.IsAddHaarMeasure] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K ⊆ U) {h F : E → ℝ} (hcont : ContinuousOn h U) (hnn : ∀ z ∈ U, 0 ≤ h z)
  (hF : ∀ᵐ z ∂(μ.restrict U), h z ≤ F z) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
include hU hK hKU hcont hnn hF hp hpt

/-- Smooth, compactly supported, nonnegative majorants with sharp `Lᵖ` control.

The construction is: smooth cutoff `χ` equal to `1` on `K`, mollify `χ h`, add the uniform
mollification error times `χ`.  The error is controlled in `Lᵖ` by the finite measure of a
compact thickening of `K` inside `U`. -/
theorem exists_smooth_majorant_eLpNorm_le {ε} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z ∈ K, h z ≤ g z) ∧
      eLpNorm g p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := by
  obtain ⟨ε₀, hε₀, hS2U, χ, hχ, hχ01, hχK, hχ0⟩ :
    ∃ ε₀, 0 < ε₀ ∧ cthickening (2 * ε₀) K ⊆ U ∧
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ K, χ z = 1) ∧ ∀ z, z ∉ cthickening ε₀ K → χ z = 0 := by
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
    refine ⟨δ / 2, half_pos hδ, by rwa [mul_div_cancel₀ _ two_ne_zero], ?_⟩
    obtain ⟨χ, hχ, hrange, hzero, hone⟩ :=
      exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤)) isOpen_thickening.isClosed_compl hK.isClosed
        (disjoint_compl_left_iff.2 (self_subset_thickening (half_pos hδ) K))
    refine ⟨χ, hχ, fun z => hrange (mem_range_self z), fun z ↦ (hone z).1, fun z hz => ?_⟩
    refine (hzero z).1 ?_
    exact fun hz' => hz (thickening_subset_cthickening _ _ hz')
  have hS2c : IsCompact (cthickening (2 * ε₀) K) := hK.cthickening
  have hS1S2 : cthickening ε₀ K ⊆ cthickening (2 * ε₀) K :=
    cthickening_mono (by linarith) K
  have hS1U := hS1S2.trans hS2U
  set H : E → ℝ := fun z => χ z * h z with hHdef
  have hH0 : ∀ z, z ∉ cthickening ε₀ K → H z = 0 := fun z hz => by simp [hHdef, hχ0 z hz]
  have hHnn : ∀ z, 0 ≤ H z := by
    intro z
    by_cases hz : z ∈ U
    · exact mul_nonneg (hχ01 z).1 (hnn z hz)
    · rw [hH0 z (fun h' => hz (hS1U h'))]
  have hHcont : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hχ.continuous.continuousAt.mul (hcont.continuousAt (hU.mem_nhds hz))
    · have hev : H =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds fun h' => hz (hS1U h')] with w hw
        exact hH0 w hw
      exact continuousAt_const.congr hev.symm
  set m : ℝ≥0∞ := μ (cthickening (2 * ε₀) K) ^ (1 / p.toReal) with hm
  set η : ℝ := ε / (2 * (m.toReal + 1)) with hηdef
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨ψ, hψ, hψ0, hψH, hψS⟩ :=
    exists_smooth_uniform_approx μ hHcont (HasCompactSupport.intro hK.cthickening hH0) hHnn hH0 hε₀ hη
  have hS1S2' : cthickening ε₀ (cthickening ε₀ K) ⊆ cthickening (2 * ε₀) K := by
    refine (cthickening_cthickening_subset hε₀.le hε₀.le K).trans ?_
    rw [two_mul]
  have hψS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z = 0 :=
    fun z hz => hψS z fun h' => hz (hS1S2' h')
  have hχS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → χ z = 0 :=
    fun z hz => hχ0 z fun h' => hz (hS1S2 h')
  have hHS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → H z = 0 :=
    fun z hz => hH0 z fun h' => hz (hS1S2 h')
  have hgS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z + η * χ z = 0 :=
    fun z hz => by rw [hψS2 z hz, hχS2 z hz]; ring
  refine ⟨fun z => ψ z + η * χ z, ContDiff.add hψ (contDiff_const.mul hχ),
    HasCompactSupport.intro hS2c hgS2, by
    refine (closure_minimal ?_ isClosed_cthickening).trans hS2U
    intro z hz
    by_contra hz'
    exact hz (hgS2 z hz'),
    fun z => add_nonneg (hψ0 z) (mul_nonneg hη.le (hχ01 z).1), ?_, ?_⟩
  · intro z hz
    have h1 : H z = h z := by simp [hHdef, hχK z hz]
    have h2 := (abs_le.1 (hψH z)).1
    show h z ≤ ψ z + η * χ z
    rw [hχK z hz, ← h1]
    linarith
  · set G : E → ℝ := fun z => ψ z - H z + η * χ z with hG
    have hGcont : Continuous G :=
      (hψ.continuous.sub hHcont).add (continuous_const.mul hχ.continuous)
    have hsplit : (fun z => ψ z + η * χ z) = H + G := by
      funext z
      simp
      ring
    have hGbd : ∀ z, ‖G z‖ ≤ (cthickening (2 * ε₀) K).indicator (fun _ => 2 * η) z := by
      intro z
      by_cases hz : z ∈ cthickening (2 * ε₀) K
      · rw [indicator_of_mem hz, Real.norm_eq_abs]
        have h1 := hψH z
        have h2 := mul_le_of_le_one_right hη.le (hχ01 z).2
        rw [← abs_of_nonneg (mul_nonneg hη.le (hχ01 z).1)] at h2
        calc |G z| ≤ |ψ z - H z| + |η * χ z| := abs_add_le _ _
          _ ≤ 2 * η := by linarith
      · rw [indicator_of_notMem hz]
        have : G z = 0 := by
          simp only [hG, hψS2 z hz, hχS2 z hz, hHS2 z hz]
          ring
        simp [this]
    have hS2m : MeasurableSet (cthickening (2 * ε₀) K) := isClosed_cthickening.measurableSet
    have hGn : eLpNorm G p (μ.restrict U) ≤ ENNReal.ofReal ε := by
      calc eLpNorm G p (μ.restrict U)
          ≤ eLpNorm ((cthickening (2 * ε₀) K).indicator fun _ => 2 * η) p (μ.restrict U) :=
            eLpNorm_mono_ae_real hGcont.aestronglyMeasurable (Filter.Eventually.of_forall hGbd)
        _ = ‖(2 * η)‖ₑ * (μ.restrict U) (cthickening (2 * ε₀) K) ^ (1 / p.toReal) :=
            eLpNorm_indicator_const hS2m.nullMeasurableSet (zero_lt_one.trans_le hp).ne' hpt
        _ = ENNReal.ofReal (2 * η) * m := by
            rw [Measure.restrict_eq_self _ hS2U, Real.enorm_eq_ofReal (by positivity)]
        _ = ENNReal.ofReal (2 * η * m.toReal) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * η), ENNReal.ofReal_toReal
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS2c.measure_lt_top.ne)]
        _ ≤ ENNReal.ofReal ε := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 2 * η * (m.toReal + 1) = ε := by
              rw [hηdef]
              field_simp
            nlinarith [this, hη]
    have hHn : eLpNorm H p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) := by
      refine eLpNorm_mono_ae_real hHcont.aestronglyMeasurable ?_
      filter_upwards [hF, ae_restrict_mem hU.measurableSet] with z hzF hzU
      rw [Real.norm_eq_abs, abs_of_nonneg (hHnn z)]
      calc H z = χ z * h z := rfl
        _ ≤ h z := mul_le_of_le_one_left (hnn z hzU) (hχ01 z).2
        _ ≤ F z := hzF
    rw [hsplit]
    calc eLpNorm (H + G) p (μ.restrict U)
        ≤ eLpNorm H p (μ.restrict U) + eLpNorm G p (μ.restrict U) := eLpNorm_add_le hp
      _ ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := add_le_add hHn hGn

end

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set
open scoped ENNReal

/-!
# Smooth majorants on kinetic points

Kinetic form of the source step Proposition 6.2.  The kinetic carrier
`KineticPoint d` is identified with `ℝ × (Vec d × Vec d)` by `KineticPoint.equivProd`,
which is a homeomorphism carrying kinetic volume to product Lebesgue measure.  Smoothness
of a function `g : KineticPoint d → ℝ` is read in these coordinates, i.e. as
`ContDiff ℝ (⊤ : ℕ∞) (g ∘ (KineticPoint.equivProd d).symm)`.
-/

/-- Product Lebesgue measure on the coordinate space of kinetic points is an additive Haar
measure. -/
theorem isAddHaarMeasure_volume_coordinates d :
    (volume : Measure (ℝ × (PDE.Vec d × PDE.Vec d))).IsAddHaarMeasure := by
  have h1 : (volume : Measure (PDE.Vec d × PDE.Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact Measure.prod.instIsAddHaarMeasure volume volume

/-- Kinetic form of the majorant lemma. -/
theorem exists_smooth_majorant_kinetic {d} {U K}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {h F} (hcont : ContinuousOn h U) (hnn : ∀ z ∈ U, 0 ≤ h z)
    (hF : ∀ᵐ z ∂(volume.restrict U), h z ≤ F z)
    {p} (hp : 1 ≤ p) (hpt : p ≠ ∞) {ε} (hε : 0 < ε) :
    ∃ g : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun x => g ((KineticPoint.equivProd d).symm x)) ∧
      HasCompactSupport g ∧ tsupport g ⊆ U ∧ (∀ z, 0 ≤ g z) ∧ (∀ z ∈ K, h z ≤ g z) ∧
      eLpNorm g p (volume.restrict U) ≤ eLpNorm F p (volume.restrict U) + ENNReal.ofReal ε := by
  have := isAddHaarMeasure_volume_coordinates d
  let e := KineticPoint.homeomorphProd d
  have hmp : MeasurePreserving e volume volume := KineticPoint.measurePreserving_equivProd d
  have hemb := e.measurableEmbedding
  have hpre : ∀ s, e ⁻¹' (e.symm ⁻¹' s) = s := fun s => rfl
  have hmpU := by
    simpa only [hpre] using hmp.restrict_preimage_emb hemb (e.symm ⁻¹' U)
  obtain ⟨g₀, hg1, hg2, hg3, hg4, hg5, hg6⟩ := exists_smooth_majorant_eLpNorm_le volume (hU.preimage e.symm.continuous) (e.symm.isCompact_preimage.2 hK)
    (preimage_mono hKU) (hcont.comp e.symm.continuous.continuousOn (fun x hx => hx)) (fun x ↦ hnn _) ((MeasurePreserving.symm e.toMeasurableEquiv hmpU).quasiMeasurePreserving.ae hF) hp hpt hε
  have hnormEq' : ∀ f : ℝ × (PDE.Vec d × PDE.Vec d) → ℝ,
      eLpNorm f p (volume.restrict (e.symm ⁻¹' U)) = eLpNorm (f ∘ e) p (volume.restrict U) := by
    intro f
    rw [← hmpU.map_eq, hemb.eLpNorm_map_measure]
  have hnormEq : eLpNorm (F ∘ e.symm) p (volume.restrict (e.symm ⁻¹' U)) =
      eLpNorm F p (volume.restrict U) := by
    rw [hnormEq']
    congr 1
  refine ⟨g₀ ∘ e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hg1
  · exact hg2.comp_homeomorph e
  · rw [tsupport_comp_eq_preimage]
    exact fun z hz => hg3 hz
  · exact fun z => hg4 _
  · intro z hz
    have := hg5 (e z) hz
    simpa using this
  · rw [← hnormEq, ← hnormEq']
    exact hg6

open HypoellipticAleksandrov.Parabolic

/-! # Comparison with a nonnegative source potential on compact inner cylinders -/

/-- Potential comparison with the operator inequality derived from its source premises. -/
theorem abp_potential_comparison {d}
    Z₀ R hR
    A (u W g : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (forwardCylinder Z₀ R hR))
    (hW : IsKineticC112On W (forwardCylinder Z₀ R hR))
    (hW0 : ∀ P ∈ forwardCylinder Z₀ R hR, 0 ≤ W P)
    (hWop : ∀ P ∈ forwardCylinder Z₀ R hR, forwardKineticOperator A W P = -g P)
    (hA : ∀ P ∈ forwardCylinder Z₀ R hR, (A P.time P.position P.velocity).PosSemidef)
    δ hδ0 hδlt
    ε (hε : 0 < ε)
    (hmajor : ∀ P ∈ closure (innerCylinder Z₀ R hR δ hδ0 hδlt),
      abpPositiveCutoff ε (u P) * max (-forwardKineticOperator A u P) 0 ≤ g P)
    M (hboundary : ∀ P ∈ innerExitBoundary Z₀ R hR δ hδ0 hδlt,
      max (u P) 0 ≤ M) :
    ∀ P ∈ innerCylinder Z₀ R hR δ hδ0 hδlt, u P ≤ M + W P + ε := by
  let w := fun P => u P + (-1) * W P + (-ε)
  have hw := comparison_regular_add
    (comparison_regular_add hu (comparison_regular_const_mul hW (-1)))
    (comparison_regular_const (-ε) (forwardCylinder Z₀ R hR))
  obtain ⟨hr,heq⟩ := innerCylinder_eq_forwardCylinder Z₀ R hR δ hδ0 hδlt
  obtain ⟨hr',heqB⟩ := innerExitBoundary_eq_exitBoundary Z₀ R hR δ hδ0 hδlt
  let Q := forwardCylinder (innerCentre Z₀ δ) (innerRatio R hR δ hδ0 hδlt * R) hr
  have hcl : closure Q ⊆ forwardCylinder Z₀ R hR := by
    dsimp [Q]
    rw [← heq]
    exact closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt
  have hQi := subset_closure.trans hcl
  have hsub : ∀ P ∈ Q, 0 < w P → 0 ≤ forwardKineticOperator A w P := by
    intro P hP hpos
    have hPQ := hQi hP
    have hθ := (abpPositiveCutoff_spec hε).2.2.2 (u P) (by linarith only [hpos,hW0 P hPQ])
    have hm := hmajor P (by
      rw [heq]
      exact subset_closure hP)
    rw [hθ,one_mul] at hm
    rw [comparison_forwardOperator_add
      (comparison_regular_add hu (comparison_regular_const_mul hW (-1)))
      (comparison_regular_const (-ε) _) A hPQ,
      comparison_forwardOperator_add hu (comparison_regular_const_mul hW (-1)) A hPQ,
      comparison_forwardOperator_const_mul hW (-1) A hPQ,
      comparison_forwardOperator_const, hWop P hPQ]
    linarith only [hm,le_max_left (-forwardKineticOperator A u P) 0]
  have hcompare := kinetic_comparison (innerCentre Z₀ δ) _ hr A w
    (fun P hP => hA P (hQi hP)) (hw.continuousOn.mono hcl)
    (comparison_regular_mono hw hQi) hsub
  intro P hP
  rw [heq] at hP
  have h := (hcompare P (subset_closure hP)).trans (by
    apply csSup_le ((comparison_exitBoundary_nonempty (innerCentre Z₀ δ) _ hr).image _)
    rintro _ ⟨P,hP,rfl⟩
    refine (max_le_max_right 0 ?_).trans (hboundary P (by
      rw [heqB]
      exact hP))
    linarith only [hW0 P (hcl hP.1),hε])
  linarith only [h]

end HypoellipticAleksandrov.KineticAleksandrov

/-! # From the source Green measures to the localised Aleksandrov estimate -/

namespace HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov.Parabolic Set MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
local notation "Q" => forwardCylinder Z₀ R hR
local notation "μQ" => volume.restrict Q

/-- The Green-measure argument needs only continuous, pointwise positive diffusion. -/
theorem kinetic_abp_abstract_of_continuous
    A
    (hAcont : ContinuousOn (fun P => A P.time P.position P.velocity) Q)
    (hApos : ∀ P ∈ Q, (A P.time P.position P.velocity).PosSemidef)
    q (hq : 1 < q) K (hK : 0 < K)
    (Γ : KineticPoint d → Measure (KineticPoint d))
    (hpotential : ∀ g,
      ContDiff ℝ (⊤ : ℕ∞) (fun z => g ((KineticPoint.equivProd d).symm z)) →
      HasCompactSupport g → tsupport g ⊆ Q → (∀ P, 0 ≤ g P) →
      IsKineticC112On (fun P => ∫ z, g z ∂Γ P) Q ∧
      (∀ P ∈ Q, 0 ≤ ∫ z, g z ∂Γ P) ∧
      (∀ P ∈ Q, forwardKineticOperator A (fun P => ∫ z, g z ∂Γ P) P = -g P))
    (hdensity : ∀ P ∈ Q, ∃ G,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      Γ P = (μQ).withDensity (fun z => ENNReal.ofReal (G z)) ∧
      (eLpNorm G (ENNReal.ofReal q) μQ).toReal ≤ K ∧ MemLp G (ENNReal.ofReal q) μQ)
    u g₀
    (hcont : ContinuousOn u (closure Q)) (hreg : IsKineticC112On u Q)
    (hg₀0 : ∀ P ∈ Q, 0 ≤ g₀ P)
    (hLp : MemLp g₀ (ENNReal.ofReal (q / (q - 1))) μQ)
    (hsub : ∀ᵐ P ∂μQ, -g₀ P ≤ forwardKineticOperator A u P) :
    ∀ P ∈ closure Q, u P ≤
      sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR) +
      K * (eLpNorm ({P | 0 < u P}.indicator g₀)
        (ENNReal.ofReal (q / (q - 1))) μQ).toReal := by
  let : IsFiniteMeasureOnCompacts (volume : Measure (KineticPoint d)) :=
    Measure.IsFiniteMeasureOnCompacts.map
      volume
      (KineticPoint.homeomorphProd d).symm
  let p := q / (q - 1)
  have hpq := Real.HolderConjugate.conjExponent hq
  have hQ := isOpen_forwardCylinder Z₀ R hR
  let F := {P | 0 < u P}.indicator g₀
  have hFeq : (Q ∩ {P | 0 < u P}).indicator g₀ =ᵐ[μQ] F := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
    simp [indicator, hP, F]
  have hFs : MeasurableSet (Q ∩ {P | 0 < u P}) :=
    (hreg.continuousOn.isOpen_inter_preimage hQ isOpen_Ioi).measurableSet
  have hFp := (hLp.indicator hFs).ae_eq hFeq
  let N := (eLpNorm F (ENNReal.ofReal p) μQ).toReal
  let M := sSup ((fun P => max (u P) 0) '' exitBoundary Z₀ R hR)
  have hinterior : ∀ P ∈ Q, u P ≤ M + K * N := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ζ hζ
    let ε := ζ / 4
    let η := ζ / (4 * (K + 1))
    have hε : 0 < ε := by positivity
    have hη : 0 < η := div_pos hζ (by positivity)
    have hbudget : K * η ≤ ζ / 4 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨τ,hτ,hboundary⟩ := comparison_exit_boundary_approx Z₀ R hR u hcont hε
    obtain ⟨a,ha,hexhaust⟩ := innerCylinder_exhaustion Z₀ R hR P hP
    let δ := min (R ^ 2 / 4) (min τ a / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδlt : δ < R ^ 2 / 2 := by
      have hd : δ ≤ R ^ 2 / 4 := min_le_left _ _
      nlinarith [sq_pos_of_pos hR]
    obtain ⟨hdef,hdef0,_,hdom⟩ := abp_defect_cutoff hQ.measurableSet A u g₀
      hreg hAcont hg₀0 hsub ε hε
    have hcut := abpPositiveCutoff_spec hε
    obtain ⟨g,hgs,hgc,hgQ,hg0,hmajor,hgnorm⟩ := exists_smooth_majorant_kinetic hQ
      (isCompact_closure_innerCylinder Z₀ R hR δ hδ0 hδlt)
      (closure_innerCylinder_subset Z₀ R hR δ hδ0 hδlt) ((hcut.1.continuous.comp_continuousOn hreg.continuousOn).mul hdef)
      (fun P _ => mul_nonneg (hcut.2.1 _).1 (hdef0 P))
      (hdom.mono fun _ h => h.2) (ENNReal.one_le_ofReal.mpr (hpq.symm.lt).le)
      ENNReal.ofReal_ne_top hη
    have hgc' := hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous
    have hgp : MemLp g (ENNReal.ofReal p) μQ :=
      (hgc'.memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self
    obtain ⟨hW,hW0,hWop⟩ := hpotential g hgs hgc hgQ hg0
    have hcompare := abp_potential_comparison Z₀ R hR A u
      (∫ z, g z ∂Γ ·) g hreg hW hW0 hWop hApos δ hδ0 hδlt ε hε
      hmajor (M + ε) (hboundary δ hδ0 hδlt (by
        have h1 : δ ≤ min τ a / 2 := min_le_right _ _
        linarith only [h1,min_le_left τ a,hτ])) P (hexhaust δ hδ0 hδlt (by
        have h1 : δ ≤ min τ a / 2 := min_le_right _ _
        linarith only [h1,min_le_right τ a,ha]))
    obtain ⟨G,hG,hG0,hΓ,hGnorm,hGq⟩ := hdensity P hP
    have hWbound := abp_potential_holder μQ (Γ P) G g hpq hG hG0
      (Filter.Eventually.of_forall hg0) hΓ hGq hgp hGnorm
    have hb : (∫ z, g z ∂Γ P) ≤ K * (N + η) :=
      hWbound.trans (mul_le_mul_of_nonneg_left (by
        have hn := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hFp.eLpNorm_ne_top,ENNReal.ofReal_ne_top⟩) hgnorm
        rw [ENNReal.toReal_add hFp.eLpNorm_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hη.le] at hn
        exact hn) hK.le)
    dsimp only [ε] at hcompare
    linarith
  exact le_on_closure hinterior hcont continuousOn_const

end HypoellipticAleksandrov.KineticAleksandrov
