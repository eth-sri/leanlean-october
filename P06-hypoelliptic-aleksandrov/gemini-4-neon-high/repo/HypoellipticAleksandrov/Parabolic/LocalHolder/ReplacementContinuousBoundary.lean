module

public import HypoellipticAleksandrov.Parabolic.LocalHolder.SourceComparisonCalculus
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletData
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.Parabolic.TimeReversal
public import HypoellipticAleksandrov.Parabolic.ScalarDirichletSup
public import HypoellipticAleksandrov.Parabolic.LocalHolder.ReplacementApproxUniformLp
public import HypoellipticAleksandrov.Parabolic.Dirichlet.HormanderInteriorRegularity
public import HypoellipticAleksandrov.Parabolic.Dirichlet.RotheDirichlet
import HypoellipticAleksandrov.KineticAleksandrov.Occupation.LocalizedKrylov
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import HypoellipticAleksandrov.Parabolic.ScalarDirichletComparison
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open PDE Matrix Real Finset
open Set

variable {d : ℕ}

section
open Filter MeasureTheory Dirichlet KineticAleksandrov
open scoped ENNReal MatrixOrder Matrix.Norms.Elementwise
/-- Every smooth signed source has a continuous zero-boundary classical correction on a ball. -/
theorem exists_signed_source_ball_correction (hd : 0 < d)
    (v₀ : Vec d) (r : ℝ) (hr : 0 < r) (a T : ℝ) (haT : a < T)
    (lam Lam : ℝ) (hlam : 0 < lam) (_hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A) (_hhi : HasUpperEllipticity Lam A)
    (F : TimeVelocity d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ W : TimeVelocity d → ℝ,
      IsClassicalBackwardDirichletSolution a T (euclideanBall v₀ r) A
        (fun _ _ => 0) (fun _ _ => 0) (fun t y => F (t, y))
        (fun _ => 0) (fun _ => 0) W := by
  let Ω := euclideanBall v₀ r
  have hΩ : IsOpen Ω := isOpen_euclideanBall v₀ r
  have hΩb : Bornology.IsBounded Ω := Occupation.isBounded_euclideanBall v₀ hr
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let M := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hFM : ∀ z ∈ scalarParabolicClosedCylinder (a - 1) T Ω, |F z| ≤ M := fun z hz => by
    rw [← norm_eq_abs]; exact (hC z hz).trans (le_max_left _ _)
  have hq_pos : ∀ y ∈ Ω, 0 < sourceBallBarrier v₀ r lam M y := fun y hy =>
    div_pos (mul_pos hM_pos (sub_pos.2 (show vecNormSq (y - v₀) < r ^ 2 from hy)))
      (mul_pos (mul_pos two_pos (Nat.cast_pos.2 hd)) hlam)
  exact exists_classical_backward_dirichlet_zero_source hd hΩ hΩb a T lam haT hlam A
    (fun _ _ => 0) hA contDiff_const hlo F hF (sourceBallBarrier v₀ r lam M)
    (contDiff_sourceBallBarrier v₀ r lam M) hq_pos (fun _ hy => sourceBallBarrier_zero_frontier v₀ r lam M hy)
    M hM_pos.le hFM (fun t _ y _ => scalarOperator_sourceBallBarrier_le hd v₀ r lam M hlam hM_pos.le A hlo (t, y))
end

section
open KineticAleksandrov
open scoped MatrixOrder Matrix.Norms.Elementwise
/-- Smooth ambient boundary data have a homogeneous classical backward replacement. -/
theorem exists_smooth_backward_homogeneous_replacement (hd : 0 < d)
    (v₀ : Vec d) (r : ℝ) (hr : 0 < r) (a T : ℝ) (haT : a < T)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A)
    (w : TimeVelocity d → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ∃ v : TimeVelocity d → ℝ,
      IsClassicalBackwardDirichletSolution a T (euclideanBall v₀ r) A
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun y => w (T, y)) w v := by
  let F : TimeVelocity d → ℝ := fun z => scalarTimeDerivative w z +
    matrixContraction (coefficientAt A z) (scalarSpatialHessian w z)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_smooth_backward_residual A hA w hw
  obtain ⟨u, hu⟩ := exists_signed_source_ball_correction hd v₀ r hr a T haT
    lam Lam hlam hLam A hA hlo hhi F hF
  have hwr := isScalarC12On_of_contDiff_two (hw.of_le (by simp))
    (scalarParabolicOpenCylinder a T (euclideanBall v₀ r))
  refine ⟨fun z => w z - u z,
    hw.continuous.continuousOn.sub hu.1, isScalarC12On_sub hwr hu.2.1, ?_, ?_, ?_⟩
  · intro z hz
    rw [scalarParabolicZeroOrderOperator_sub A (fun _ _ => 0) (fun _ _ => 0)
      hwr hu.2.1 hz, hu.2.2.1 z hz]
    have hwF : scalarParabolicZeroOrderOperator A (fun _ _ => 0) (fun _ _ => 0) w z = F z := by
      simp only [scalarParabolicZeroOrderOperator_apply, Pi.zero_apply, vecDot,
        zero_mul, sum_const_zero, add_zero]
      rfl
    rw [hwF, sub_self]
  · intro y hy
    change w (T, y) - u (T, y) = w (T, y)
    rw [hu.2.2.2.1 y hy, sub_zero]
  · intro z hz
    change w z - u z = w z
    rw [hu.2.2.2.2 z hz, sub_zero]

/-- Subtracting supplied classical solutions subtracts their source and boundary data. -/
theorem isClassicalBackwardDirichletSolution_sub {n : ℕ}
    {a T : ℝ} {Ω : Set (Vec n)} {A : CoefficientField n}
    {b : ℝ → Vec n → Vec n} {c F G : ℝ → Vec n → ℝ}
    {φ χ : Vec n → ℝ} {h k u v : TimeVelocity n → ℝ}
    (hu : IsClassicalBackwardDirichletSolution a T Ω A b c F φ h u)
    (hv : IsClassicalBackwardDirichletSolution a T Ω A b c G χ k v) :
    IsClassicalBackwardDirichletSolution a T Ω A b c
      (fun t x => F t x - G t x) (fun x => φ x - χ x)
      (fun z => h z - k z) (fun z => u z - v z) := by
  refine ⟨hu.1.sub hv.1, isScalarC12On_sub hu.2.1 hv.2.1, ?_, ?_, ?_⟩
  · intro z hz
    rw [scalarParabolicZeroOrderOperator_sub A b c hu.2.1 hv.2.1 hz,
      hu.2.2.1 z hz, hv.2.2.1 z hz]
  · intro y hy
    change u (T, y) - v (T, y) = φ y - χ y
    rw [hu.2.2.2.1 y hy, hv.2.2.2.1 y hy]
  · intro z hz
    change u z - v z = h z - k z
    rw [hu.2.2.2.2 z hz, hv.2.2.2.2 z hz]
end

section
variable {d : ℕ}

/-- Time reflection reverses the scalar time derivative for the anisotropic carrier. -/
theorem scalarTimeDerivative_timeReflectedScalar_C12
    {u : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)} (hu : IsScalarC12On u D)
    {z : TimeVelocity d} (hz : timeReflection z ∈ D) :
    scalarTimeDerivative (timeReflectedScalar u) z =
      -scalarTimeDerivative u (timeReflection z) := by
  have h := (hu.timeSlice_hasDerivAt hz).comp z.1
    ((hasDerivAt_const z.1 (1 : ℝ)).sub (hasDerivAt_id z.1))
  change deriv (fun t => u (1 - t, z.2)) z.1 = _
  simpa only [Function.comp_def, timeReflection, Pi.sub_apply, id_eq, zero_sub,
    mul_neg, mul_one] using h.deriv

/-- Spatial Hessians are unaffected by reflecting only time. -/
theorem scalarSpatialHessian_timeReflectedScalar_C12
    (u : TimeVelocity d → ℝ) (z : TimeVelocity d) :
    scalarSpatialHessian (timeReflectedScalar u) z =
      scalarSpatialHessian u (timeReflection z) := rfl

/-- The anisotropic classical carrier transports through the existing time reflection. -/
theorem isScalarC12On_timeReflectedScalar {u : TimeVelocity d → ℝ}
    {D : Set (TimeVelocity d)} (hu : IsScalarC12On u D) :
    IsScalarC12On (timeReflectedScalar u) (timeReflection ⁻¹' D) := by
  have hmaps : MapsTo timeReflection (timeReflection ⁻¹' D) D := fun _ hz => hz
  refine ⟨hu.continuousOn.comp continuous_timeReflection.continuousOn hmaps, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro z hz
    have h := (hu.timeSlice_hasDerivAt hz).comp z.1
      ((hasDerivAt_const z.1 (1 : ℝ)).sub (hasDerivAt_id z.1))
    exact h.differentiableAt
  · intro z hz
    exact hu.spatialSlice_contDiffAt hz
  · apply (hu.continuousOn_scalarTimeDerivative.comp
      continuous_timeReflection.continuousOn hmaps).neg.congr
    intro z hz
    exact scalarTimeDerivative_timeReflectedScalar_C12 hu hz
  · exact hu.continuousOn_scalarSpatialGradient.comp
      continuous_timeReflection.continuousOn hmaps
  · exact hu.continuousOn_scalarSpatialHessian.comp
      continuous_timeReflection.continuousOn hmaps

/-- Homogeneous solutions with uniformly close boundary data are uniformly close inside. -/
theorem abs_homogeneous_solution_sub_le_boundary_error
    {Ω : Set (Vec d)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a T : ℝ) (haT : a < T) (A : CoefficientField d)
    (hAc : IsContinuousCoefficient A) (hApsd : ∀ t y, (A t y).PosSemidef)
    (φ₁ φ₂ : Vec d → ℝ) (b₁ b₂ u v : TimeVelocity d → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a T Ω A
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) φ₁ b₁ u)
    (hv : IsClassicalBackwardDirichletSolution a T Ω A
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) φ₂ b₂ v)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hφ : ∀ y ∈ closure Ω, |φ₁ y - φ₂ y| ≤ ε)
    (hb : ∀ z ∈ scalarParabolicLateralFace a T Ω, |b₁ z - b₂ z| ≤ ε) :
    ∀ z ∈ scalarParabolicClosedCylinder a T Ω, |u z - v z| ≤ 2 * ε := by
  have huv := isClassicalBackwardDirichletSolution_sub hu hv
  intro z hz
  have h := abs_le_terminal_lateral_source_envelope_of_isClassicalBackwardDirichletSolution
    hΩ hΩb haT A (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => (0 : ℝ) - 0)
    (fun y => φ₁ y - φ₂ y) (fun z => b₁ z - b₂ z) (fun z => u z - v z)
    hAc continuous_const hApsd (fun _ _ => le_rfl) huv
    ε ε 0 hε hε le_rfl hφ hb (fun _ _ => by simp only [sub_self, abs_zero, le_refl]) hz
  simpa only [mul_zero, add_zero, two_mul] using h

end

section
open Filter Dirichlet KineticAleksandrov
open scoped Topology MatrixOrder Matrix.Norms.Elementwise
/-- A pairwise metric bound by a vanishing scalar sequence gives the Cauchy property. -/
theorem cauchySeq_of_dist_le_vanishing_sum {E : Type*} [PseudoMetricSpace E]
    (u : ℕ → E) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n m, dist (u n) (u m) ≤ 2 * (ε n + ε m)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hε.eventually_lt_const (show 0 < δ / 4 by positivity))
  refine ⟨N, fun n hn m hm => ?_⟩
  have hnδ := hN n hn
  have hmδ := hN m hm
  exact lt_of_le_of_lt (hb n m) (by linarith)

/-- Continuous closed-cylinder data have a uniformly convergent sequence of smooth replacements. -/
theorem exists_uniform_smooth_boundary_replacements (hd : 0 < d)
    (v₀ : Vec d) (r : ℝ) (hr : 0 < r) (a T : ℝ) (haT : a < T)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A)
    (w : TimeVelocity d → ℝ)
    (hw : ContinuousOn w (scalarParabolicClosedCylinder a T (euclideanBall v₀ r))) :
    ∃ (f v : ℕ → TimeVelocity d → ℝ)
      (U : ℕ → C(scalarParabolicClosedCylinder a T (euclideanBall v₀ r), ℝ))
      (V : C(scalarParabolicClosedCylinder a T (euclideanBall v₀ r), ℝ)),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, ∀ z ∈ scalarParabolicClosedCylinder a T (euclideanBall v₀ r),
        |f n z - w z| < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, IsClassicalBackwardDirichletSolution a T (euclideanBall v₀ r) A
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun y => f n (T, y)) (f n) (v n)) ∧
      (∀ n z, U n z = v n z) ∧ Tendsto U atTop (𝓝 V) ∧
      ∀ z : scalarParabolicClosedCylinder a T (euclideanBall v₀ r),
        (z : TimeVelocity d) ∈ scalarParabolicTerminalLateralBoundary a T
        (euclideanBall v₀ r) → V z = w z := by
  classical
  let Ω := euclideanBall v₀ r
  let K := scalarParabolicClosedCylinder a T Ω
  have hΩ : IsOpen Ω := isOpen_euclideanBall v₀ r
  have hΩb : Bornology.IsBounded Ω := Occupation.isBounded_euclideanBall v₀ hr
  have hK : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := one_div_pos.mpr (by positivity)
  have happrox (n : ℕ) : ∃ f : TimeVelocity d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ z ∈ K, |f z - w z| < ε n := by
    obtain ⟨f, hf, _, _, hb⟩ := exists_smooth_compact_boundary_approx hK
      isOpen_univ (subset_univ _) w hw (hεpos n)
    exact ⟨f, hf, hb⟩
  choose f hf hfb using happrox
  have hvex (n : ℕ) := exists_smooth_backward_homogeneous_replacement hd v₀ r hr a T haT
    lam Lam hlam hLam A hA hlo hhi (f n) (hf n)
  choose v hv using hvex
  let U : ℕ → C(K, ℝ) := fun n =>
    ⟨fun z => v n z, continuousOn_iff_continuous_domRestrict.mp (hv n).1⟩
  have hdiff (n m : ℕ) : dist (U n) (U m) ≤ 2 * (ε n + ε m) := by
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro z
    change |v n z - v m z| ≤ _
    apply abs_homogeneous_solution_sub_le_boundary_error hΩ hΩb a T haT A
      hA.continuous (Occupation.posSemidef_of_lower_loewner hlam hlo)
      (fun y => f n (T, y)) (fun y => f m (T, y)) (f n) (f m) (v n) (v m)
      (hv n) (hv m) (ε n + ε m) (by positivity) ?_ ?_ z z.property
    · intro y hy
      have hz : (T, y) ∈ K := ⟨⟨haT.le, le_rfl⟩, hy⟩
      calc
        |f n (T, y) - f m (T, y)| ≤ |f n (T, y) - w (T, y)| +
            |f m (T, y) - w (T, y)| := by
              simpa only [abs_sub_comm (w (T, y)) (f m (T, y))] using
                abs_sub_le (f n (T, y)) (w (T, y)) (f m (T, y))
        _ ≤ ε n + ε m := add_le_add (hfb n _ hz).le (hfb m _ hz).le
    · intro z hz
      have hzK : z ∈ K := ⟨hz.1, frontier_subset_closure hz.2⟩
      calc
        |f n z - f m z| ≤ |f n z - w z| + |f m z - w z| := by
          simpa only [abs_sub_comm (w z) (f m z)] using abs_sub_le (f n z) (w z) (f m z)
        _ ≤ ε n + ε m := add_le_add (hfb n _ hzK).le (hfb m _ hzK).le
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_vanishing_sum U ε hε hdiff)
  refine ⟨f, v, U, V, hf, hfb, hv, fun _ _ => rfl, hV, ?_⟩
  intro z hz
  have hfz : Tendsto (fun n => f n z) atTop (𝓝 (w z)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => (show dist (f n z) (w z) < ε n by
        simpa only [dist_eq] using hfb n z z.property).le) hε
  have hUz : ∀ n, U n z = f n z := by
    intro n
    change v n z = f n z
    rcases hz with hz | hz
    · have ht : z.val.1 = T := mem_singleton_iff.mp hz.1
      simpa only [← ht, Prod.mk.eta] using (hv n).2.2.2.1 z.val.2 hz.2
    · exact (hv n).2.2.2.2 z hz
  have hlim : Tendsto (fun n => U n z) atTop (𝓝 (V z)) :=
    ((continuous_eval_const z).tendsto V).comp hV
  have hlimw : Tendsto (fun n => U n z) atTop (𝓝 (w z)) := by
    simpa only [hUz] using hfz
  exact tendsto_nhds_unique hlim hlimw
end

section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
/-- Arbitrary continuous closed-ball data have an actual classical homogeneous replacement. -/
theorem exists_continuous_backward_homogeneous_replacement (hd : 0 < d)
    (v₀ : Vec d) (r : ℝ) (hr : 0 < r) (a T : ℝ) (haT : a < T)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (A : CoefficientField d) (hA : IsSmoothCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A)
    (w : TimeVelocity d → ℝ)
    (hw : ContinuousOn w (scalarParabolicClosedCylinder a T (euclideanBall v₀ r))) :
    ∃ v : TimeVelocity d → ℝ,
      IsClassicalBackwardDirichletSolution a T (euclideanBall v₀ r) A
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun y => w (T, y)) w v := by
  classical
  let Ω := euclideanBall v₀ r
  let K := scalarParabolicClosedCylinder a T Ω
  obtain ⟨f, u, U, V, hf, hfb, hu, hUeq, hlim, htrace⟩ :=
    exists_uniform_smooth_boundary_replacements hd v₀ r hr a T haT
      lam Lam hlam hlamLam A hA hlo hhi w hw
  have hEq (n : ℕ) (z : TimeVelocity d) (hz : z ∈ Ioo a T ×ˢ Ω) :
      scalarTimeDerivative (u n) z +
        matrixContraction (coefficientAt A z) (scalarSpatialHessian (u n) z) = 0 := by
    have he := (hu n).2.2.1 z hz
    simpa only [scalarParabolicZeroOrderOperator_apply, coefficientAt, vecDot, Pi.zero_apply,
      zero_mul, sum_const_zero, add_zero] using he
  have hΩopen : IsOpen Ω := isOpen_euclideanBall v₀ r
  have hD : IsOpen (Ioo a T ×ˢ Ω) := isOpen_Ioo.prod hΩopen
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := v₀) (r := r)).subset fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
      intro i
      have hsq : (y i - v₀ i) ^ 2 ≤ euclideanSqDist y v₀ := by
        simpa [euclideanSqDist, vecNormSq, vecDot, sq] using
          single_le_sum (f := fun j : Fin d => (y j - v₀ j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have hlt : (y i - v₀ i) ^ 2 < r ^ 2 := lt_of_le_of_lt hsq hy
      rw [Pi.sub_apply, norm_eq_abs]
      nlinarith [sq_abs (y i - v₀ i)]
  have hKc : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hDK : Ioo a T ×ˢ Ω ⊆ K := fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, subset_closure hz.2⟩
  obtain ⟨B₀, hB₀⟩ := (Metric.isBounded_range_of_tendsto U hlim).exists_norm_le
  have hbound : ∀ n, ∀ z ∈ Ioo a T ×ˢ Ω, |u n z| ≤ max B₀ 0 := fun n z hz => by
    rw [← hUeq n ⟨z, hDK hz⟩, ← norm_eq_abs]
    exact ((U n).norm_coe_le_norm ⟨z, hDK hz⟩).trans ((hB₀ _ (mem_range_self n)).trans (le_max_left _ _))
  have htend : ∀ z ∈ Ioo a T ×ˢ Ω, Tendsto (fun n => u n z) atTop (𝓝 (continuousMapZeroExtension V z)) := fun z hz => by
    have hev : Tendsto (fun n => U n ⟨z, hDK hz⟩) atTop (𝓝 (V ⟨z, hDK hz⟩)) :=
      (ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim).tendsto_at ⟨z, hDK hz⟩
    have hfun : (fun n => u n z) = fun n => U n ⟨z, hDK hz⟩ := funext fun n => (hUeq n ⟨z, hDK hz⟩).symm
    rw [hfun, continuousMapZeroExtension, dite_eq_left (hDK hz)]
    exact hev
  have ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => coefficientAt A z i j) (Ioo a T ×ˢ Ω) :=
    fun i j => ((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin d → ℝ) i)).comp_contDiffOn hA.contDiffOn
  obtain ⟨hv12, hveq⟩ := Dirichlet.uniformLimit_isScalarC12On_and_pde hD hlam ha
    (fun z _ => hlo z.1 z.2) (fun n => (hu n).2.1) hEq
    ((continuousOn_continuousMapZeroExtension V).mono hDK) hbound htend
  refine ⟨continuousMapZeroExtension V,
    continuousOn_continuousMapZeroExtension V, hv12, ?_, ?_, ?_⟩
  · intro z hz
    simpa only [scalarParabolicZeroOrderOperator_apply, coefficientAt, vecDot, Pi.zero_apply,
      zero_mul, sum_const_zero, add_zero] using hveq z hz
  · intro y hy
    have hzK : (T, y) ∈ K := ⟨⟨haT.le, le_rfl⟩, hy⟩
    change continuousMapZeroExtension V (T, y) = w (T, y)
    rw [continuousMapZeroExtension, dite_eq_left hzK]
    exact htrace ⟨(T, y), hzK⟩ (Or.inl ⟨mem_singleton T, hy⟩)
  · intro z hz
    have hzK : z ∈ K := ⟨hz.1, frontier_subset_closure hz.2⟩
    rw [continuousMapZeroExtension, dite_eq_left hzK]
    exact htrace ⟨z, hzK⟩ (Or.inr hz)
end

end HypoellipticAleksandrov.Parabolic.LocalHolder
