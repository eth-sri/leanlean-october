module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.InnerCylinderReflectedRetraction
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Basic

/-! # Linearity on the source anisotropic classical class -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov.Parabolic Set

section
variable {d : ℕ}

section
variable {u v : KineticPoint d → ℝ}

section
variable {P : KineticPoint d}

/-- Additivity of the kinetic time derivative under its slice differentiability. -/
theorem comparison_time_add
    (hu : DifferentiableAt ℝ (fun t => u ⟨t,P.position,P.velocity⟩) P.time)
    (hv : DifferentiableAt ℝ (fun t => v ⟨t,P.position,P.velocity⟩) P.time) :
    kineticTimeDerivative (fun Q => u Q + v Q) P =
      kineticTimeDerivative u P + kineticTimeDerivative v P := deriv_add hu hv

/-- Additivity of the kinetic velocity Hessian with only velocity-slice regularity. -/
theorem comparison_hessian_add
    (hu : ContDiffAt ℝ 2 (fun w => u ⟨P.time,P.position,w⟩) P.velocity)
    (hv : ContDiffAt ℝ 2 (fun w => v ⟨P.time,P.position,w⟩) P.velocity) :
    kineticVelocityHessian (fun Q => u Q + v Q) P =
      kineticVelocityHessian u P + kineticVelocityHessian v P := sliceHessian_add hu hv

end

/-- Sums preserve the exact anisotropic kinetic classical class. -/
theorem comparison_regular_add
    {D} (hu : IsKineticC112On u D) (hv : IsKineticC112On v D) :
    IsKineticC112On (fun P => u P + v P) D := by
  refine ⟨hu.continuousOn.add hv.continuousOn,fun P hP =>
    (hu.timeSlice_differentiableAt hP).add (hv.timeSlice_differentiableAt hP),
    fun P hP => (hu.positionSlice_contDiffAt hP).add (hv.positionSlice_contDiffAt hP),
    fun P hP => (hu.velocitySlice_contDiffAt hP).add (hv.velocitySlice_contDiffAt hP),
    ?_,?_,?_,?_⟩
  · apply (hu.continuousOn_kineticTimeDerivative.add hv.continuousOn_kineticTimeDerivative).congr
    intro P hP
    exact comparison_time_add (hu.timeSlice_differentiableAt hP)
      (hv.timeSlice_differentiableAt hP)
  · apply (hu.continuousOn_kineticPositionGradient.add
      hv.continuousOn_kineticPositionGradient).congr
    intro P hP
    exact classicalGradient_add
      ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
      ((hv.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
  · apply (hu.continuousOn_kineticVelocityGradient.add
      hv.continuousOn_kineticVelocityGradient).congr
    intro P hP
    exact classicalGradient_add
      ((hu.velocitySlice_contDiffAt hP).differentiableAt (by norm_num))
      ((hv.velocitySlice_contDiffAt hP).differentiableAt (by norm_num))
  · apply (hu.continuousOn_kineticVelocityHessian.add hv.continuousOn_kineticVelocityHessian).congr
    intro P hP
    exact comparison_hessian_add (hu.velocitySlice_contDiffAt hP)
      (hv.velocitySlice_contDiffAt hP)

end

/-- Scalar multiplication preserves the exact anisotropic kinetic classical class. -/
theorem comparison_regular_const_mul {u : KineticPoint d → ℝ}
    {D} (hu : IsKineticC112On u D) c :
    IsKineticC112On (fun P => c * u P) D := by
  refine ⟨continuousOn_const.mul hu.continuousOn,
    fun P hP => (hu.timeSlice_differentiableAt hP).const_mul c,
    fun P hP => contDiffAt_const.mul (hu.positionSlice_contDiffAt hP),
    fun P hP => contDiffAt_const.mul (hu.velocitySlice_contDiffAt hP),?_,?_,?_,?_⟩
  · apply ((continuousOn_const (c := c)).mul hu.continuousOn_kineticTimeDerivative).congr
    intro P hP
    exact deriv_const_mul c (hu.timeSlice_differentiableAt hP)
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticPositionGradient).congr
    intro P hP
    exact classicalGradient_const_mul c
      ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticVelocityGradient).congr
    intro P hP
    exact classicalGradient_const_mul c
      ((hu.velocitySlice_contDiffAt hP).differentiableAt (by norm_num))
  · apply ((continuousOn_const (c := c)).smul hu.continuousOn_kineticVelocityHessian).congr
    intro P hP
    exact sliceHessian_const_mul c (hu.velocitySlice_contDiffAt hP)

/-- The general forward operator is additive on its source classical class. -/
theorem comparison_forwardOperator_add {u v}
    {D} (hu : IsKineticC112On u D) (hv : IsKineticC112On v D)
    (A : FullKineticCoefficient d) {P} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => u Q + v Q) P =
      forwardKineticOperator A u P + forwardKineticOperator A v P := by
  rw [forwardKineticOperator_apply,
    comparison_time_add (hu.timeSlice_differentiableAt hP) (hv.timeSlice_differentiableAt hP),
    show kineticPositionGradient (fun Q => u Q + v Q) P =
      kineticPositionGradient u P + kineticPositionGradient v P from classicalGradient_add
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))
        ((hv.positionSlice_contDiffAt hP).differentiableAt (by norm_num)),
    comparison_hessian_add (hu.velocitySlice_contDiffAt hP) (hv.velocitySlice_contDiffAt hP)]
  simp [HypoellipticAleksandrov.matrixContraction_add_right, PDE.vecDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, forwardKineticOperator_apply]
  ring

/-- The general forward operator is homogeneous on its source classical class. -/
theorem comparison_forwardOperator_const_mul {u}
    {D} (hu : IsKineticC112On u D) c
    (A : FullKineticCoefficient d) {P} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => c * u Q) P = c * forwardKineticOperator A u P := by
  rw [forwardKineticOperator_apply,
    show kineticTimeDerivative (c * u ·) P = c * kineticTimeDerivative u P from
      deriv_const_mul c (hu.timeSlice_differentiableAt hP),
    show kineticPositionGradient (c * u ·) P = c • kineticPositionGradient u P from
      classicalGradient_const_mul c
        ((hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num))]
  have hh : kineticVelocityHessian (fun Q => c * u Q) P = c • kineticVelocityHessian u P := sliceHessian_const_mul c (hu.velocitySlice_contDiffAt hP)
  rw [hh]
  simp only [HypoellipticAleksandrov.matrixContraction_smul_right, PDE.vecDot, Pi.smul_apply,
    smul_eq_mul, forwardKineticOperator_apply]
  rw [show (∑ i, P.velocity i * (c * kineticPositionGradient u P i)) =
    c * ∑ i, P.velocity i * kineticPositionGradient u P i by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  ring

end

/-! # Constant shifts in the classical kinetic comparison argument -/

section
variable {d : ℕ}

/-- All classical kinetic derivatives of a constant vanish. -/
theorem comparison_const_formulas c P :
    kineticTimeDerivative (fun _ => c) P = 0 ∧
    kineticPositionGradient (fun _ => c) P = 0 ∧
    kineticVelocityGradient (fun _ => c) P = 0 ∧
    kineticVelocityHessian (fun _ : KineticPoint d => c) P = 0 := by
  refine ⟨deriv_const _ _,?_,?_,?_⟩
  · ext i
    simp [kineticPositionGradient]
  · ext i
    simp [kineticVelocityGradient]
  · have hg : (fun v : PDE.Vec d => PDE.classicalGradient (fun _ => c) v) =
        fun _ => 0 := by
      funext v
      ext i
      simp
    unfold kineticVelocityHessian
    rw [hg]
    ext i j
    simp

/-- Constants belong to the exact anisotropic kinetic classical class on every set. -/
theorem comparison_regular_const c D :
    IsKineticC112On (fun _ : KineticPoint d => c) D := by
  refine ⟨continuousOn_const,fun _ _ => differentiableAt_const c,
    fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_const,?_,?_,?_,?_⟩
  · rw [funext fun P => (comparison_const_formulas c P).1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.2.1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.2.2]
    exact continuousOn_const

/-- The general forward kinetic operator annihilates constants. -/
theorem comparison_forwardOperator_const
    A c P :
    forwardKineticOperator A (fun _ : KineticPoint d => c) P = 0 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_const_formulas c P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [PDE.vecDot, HypoellipticAleksandrov.matrixContraction]

/-- Restriction to a smaller set preserves the exact anisotropic classical class. -/
theorem comparison_regular_mono {u : KineticPoint d → ℝ}
    {D S} (hu : IsKineticC112On u D) (hSD : S ⊆ D) :
    IsKineticC112On u S :=
  ⟨hu.continuousOn.mono hSD,
    fun _ hp => hu.timeSlice_differentiableAt (hSD hp),
    fun _ hp => hu.positionSlice_contDiffAt (hSD hp),
    fun _ hp => hu.velocitySlice_contDiffAt (hSD hp),
    hu.continuousOn_kineticTimeDerivative.mono hSD,
    hu.continuousOn_kineticPositionGradient.mono hSD,
    hu.continuousOn_kineticVelocityGradient.mono hSD,
    hu.continuousOn_kineticVelocityHessian.mono hSD⟩

end

open Filter
open scoped Topology

/-! # Closed cylinders and their face coordinates for comparison -/

/-- The Euclidean open ball has the expected closure on the native vector carrier. -/
theorem comparison_closure_euclideanBall_zero {d} {R} (hR : 0 < R) :
    closure (PDE.euclideanBall (0 : PDE.Vec d) R) = PDE.euclideanClosedBall 0 R := by
  apply Subset.antisymm
  · exact closure_minimal (PDE.euclideanBall_subset_euclideanClosedBall _ _)
      (PDE.isClosed_euclideanClosedBall _ _)
  · intro x hx
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
      have hc : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    change PDE.vecNormSq (r • x - 0) < R ^ 2
    change PDE.vecNormSq (x - 0) ≤ R ^ 2 at hx
    simp only [sub_zero, PDE.vecNormSq_smul] at hx ⊢
    have hsq : r ^ 2 < 1 := by nlinarith [hr.1,hr.2]
    calc r ^ 2 * PDE.vecNormSq x ≤ r ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg r)
      _ < R ^ 2 := by nlinarith [sq_pos_of_pos hR]

section
variable {d : ℕ} (Z₀ : KineticPoint d)

/-- A forward cylinder is the open product box in its free-transport coordinates. -/
theorem comparison_forwardCylinder_eq_preimage R hR :
    forwardCylinder Z₀ R hR = (relativeHomeomorph Z₀) ⁻¹'
      (Ioo Z₀.time (Z₀.time + R ^ 2) ×ˢ
        (PDE.euclideanBall 0 (R ^ 3) ×ˢ PDE.euclideanBall 0 R)) := by
  ext P
  simp only [mem_forwardCylinder_iff, mem_preimage, mem_prod, mem_Ioo]
  simp [PDE.euclideanBall, PDE.euclideanSqDist, relativeVelocity, sub_zero]
  tauto

/-- The closed forward cylinder is the exact closed product box, including all faces. -/
theorem comparison_closure_forwardCylinder_eq R hR :
    closure (forwardCylinder Z₀ R hR) =
      relativeClosedBox Z₀ Z₀.time (Z₀.time + R ^ 2) R (R ^ 3) := by
  rw [comparison_forwardCylinder_eq_preimage, ← (relativeHomeomorph Z₀).preimage_closure,
    closure_prod_eq, closure_prod_eq, closure_Ioo (by nlinarith [sq_pos_of_pos hR]),
    comparison_closure_euclideanBall_zero (pow_pos hR 3),
    comparison_closure_euclideanBall_zero hR]
  rfl

/-- Forward kinetic cylinders are open in the physical topology. -/
theorem isOpen_forwardCylinder R hR :
    IsOpen (forwardCylinder Z₀ R hR) := by
  rw [comparison_forwardCylinder_eq_preimage]
  exact (isOpen_Ioo.prod ((PDE.isOpen_euclideanBall _ _).prod
    (PDE.isOpen_euclideanBall _ _))).preimage (relativeHomeomorph Z₀).continuous

end

/-! # Inward transport at the non-exit position faces -/

/-- A vector with strictly inward normal component stays in the closed ball for short time. -/
theorem comparison_inward_segment {d} (Y V : PDE.Vec d) r
    (hY : PDE.vecNormSq Y ≤ r ^ 2)
    (hin : ¬ (PDE.vecNormSq Y = r ^ 2 ∧ 0 ≤ PDE.vecDot V Y)) :
    ∃ η, 0 < η ∧ ∀ h : ℝ, 0 ≤ h → h < η →
      PDE.vecNormSq (Y + h • V) ≤ r ^ 2 := by
  by_cases hstrict : PDE.vecNormSq Y < r ^ 2
  · have he : ∀ᶠ h in 𝓝 (0 : ℝ), PDE.vecNormSq (Y + h • V) < r ^ 2 := by
      apply (PDE.continuous_vecNormSq.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt.eventually_lt continuousAt_const
      simpa using hstrict
    obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨η,hη,fun h hh hhη => (he ?_).le⟩
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg hh] using hhη
  · have heq := le_antisymm hY (le_of_not_gt hstrict)
    have hdot := lt_of_not_ge (hin ⟨heq,·⟩)
    have hnorm := PDE.vecNormSq_nonneg V
    have hden : 0 < PDE.vecNormSq V + 1 := by positivity
    refine ⟨-PDE.vecDot V Y / (PDE.vecNormSq V + 1), div_pos (neg_pos.mpr hdot) hden,?_⟩
    intro h hh hhη
    have hb :=
      (lt_div_iff₀ hden).mp hhη
    have hm : h * (2 * PDE.vecDot V Y + h * PDE.vecNormSq V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh (by linarith)
    have hd : PDE.vecDot Y (h • V) = h * PDE.vecDot V Y := by
      simp [PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [PDE.vecNormSq_add_expand, PDE.vecNormSq_smul, hd, heq]
    nlinarith only [hm]

/-! # Classical transport differentiation with anisotropic regularity -/

section
variable {d : ℕ}

/-- The position differential encoded by the existing classical gradient. -/
def comparisonPositionDifferential (u : KineticPoint d → ℝ)
    (P : KineticPoint d) : PDE.Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, kineticPositionGradient u P i • ContinuousLinearMap.proj i

/-- The encoded differential agrees with the actual position-slice differential. -/
theorem comparisonPositionDifferential_eq_fderiv
    u (P : KineticPoint d) :
    comparisonPositionDifferential u P =
      fderiv ℝ (fun x => u ⟨P.time,x,P.velocity⟩) P.position := by
  ext v
  rw [PDE.fderiv_apply_eq_vecDot_classicalGradient]
  simp [comparisonPositionDifferential, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, kineticPositionGradient, PDE.vecDot]

/-- Continuous partial derivatives give the derivative along physical free transport. -/
theorem hasDerivAt_freeTransport {D}
    (hD : IsOpen D) {u} (hu : IsKineticC112On u D)
    {P : KineticPoint d} (hP : P ∈ D) :
    HasDerivAt (fun r => u ⟨P.time + r,P.position + r • P.velocity,P.velocity⟩)
      (kineticTimeDerivative u P + PDE.vecDot P.velocity (kineticPositionGradient u P)) 0 := by
  let ι : ℝ × PDE.Vec d → KineticPoint d := fun z => ⟨z.1,z.2,P.velocity⟩
  have hι : Continuous ι :=
    KineticPoint.continuous_mk continuous_fst continuous_snd continuous_const
  have hev : ∀ᶠ z in 𝓝 (P.time,P.position), ι z ∈ D :=
    hι.continuousAt (hD.mem_nhds hP)
  let f := fun s x => u ⟨s,x,P.velocity⟩
  let ft := fun s x =>
    ContinuousLinearMap.toSpanSingleton ℝ (kineticTimeDerivative u ⟨s,x,P.velocity⟩)
  let fx := fun s x =>
    comparisonPositionDifferential u ⟨s,x,P.velocity⟩
  have hx : ∀ᶠ z in 𝓝 (P.time,P.position), HasFDerivAt (f z.1 ·) (fx z.1 z.2) z.2 := by
    filter_upwards [hev] with z hz
    dsimp only [fx]
    rw [comparisonPositionDifferential_eq_fderiv]
    exact (hu.positionSlice_contDiffAt hz).differentiableAt (by norm_num) |>.hasFDerivAt
  have hiP : ι (P.time,P.position) = P := by cases P; rfl
  have hj := (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := ft) (f₂ := fx)
    (u := (P.time,P.position)) (by
      filter_upwards [hev] with z hz
      exact (hu.timeSlice_differentiableAt hz).hasDerivAt.hasFDerivAt) hx (by
      have hc : ContinuousAt (kineticTimeDerivative u) (ι (P.time,P.position)) := hu.continuousOn_kineticTimeDerivative.continuousAt (hD.mem_nhds hP)
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
        (hc.comp hι.continuousAt)) (by
      have hc : ContinuousAt (comparisonPositionDifferential u) (ι (P.time,P.position)) := by
        rw [hiP]
        exact (show ContinuousOn (comparisonPositionDifferential u) D from by
            apply continuousOn_finsetSum
            intro i _
            exact ((continuous_apply i).comp_continuousOn
              hu.continuousOn_kineticPositionGradient).smul continuousOn_const).continuousAt (hD.mem_nhds hP)
      change ContinuousAt (comparisonPositionDifferential u ∘ ι) (P.time,P.position)
      exact hc.comp hι.continuousAt)).hasFDerivAt
  have hline : HasDerivAt (fun r => (P.time + r,P.position + r • P.velocity))
      (1,P.velocity) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id 0).const_add P.time).prodMk
        (((hasDerivAt_id 0).smul_const P.velocity).const_add P.position)
  have hj' := hj
  rw [show (P.time,P.position) =
    (P.time + 0,P.position + (0 : ℝ) • P.velocity) by simp only [add_zero,zero_smul]] at hj'
  have hc := hj'.comp_hasDerivAt 0 hline
  convert hc using 1
  · rfl
  · simp only [Function.HasUncurry.uncurry,id_eq,add_zero,zero_smul,
      ContinuousLinearMap.coprod_apply,
      ft,fx,ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    rw [comparisonPositionDifferential_eq_fderiv,
      PDE.fderiv_apply_eq_vecDot_classicalGradient, PDE.vecDot_comm]
    rfl

end

/-! # The classical operator at a closed-cylinder maximum outside the exit faces -/

/-- At a non-exit closed-cylinder maximum, transport plus diffusion is nonpositive.
Only the source anisotropic regularity on an open neighbourhood is used. -/
theorem comparison_operator_nonpos_at_max {d : ℕ} (Z₀ : KineticPoint d) (R : ℝ)
    (hR : 0 < R) {D : Set (KineticPoint d)} (hD : IsOpen D) (hQD : closure (forwardCylinder Z₀ R hR) ⊆ D) {u : KineticPoint d → ℝ} (hu : IsKineticC112On u D) (A : FullKineticCoefficient d) {P}
    (hP : P ∈ closure (forwardCylinder Z₀ R hR))
    (hnot : P ∉ exitBoundary Z₀ R hR)
    (hmax : IsMaxOn u (closure (forwardCylinder Z₀ R hR)) P)
    (hA : (A P.time P.position P.velocity).PosSemidef) :
    forwardKineticOperator A u P ≤ 0 := by
  have htransport := hasDerivAt_freeTransport hD hu (hQD hP)
  rcases closure_forwardCylinder_bounds Z₀ R hR hP with ⟨⟨ht0,ht1⟩,hx,hv⟩
  change Z₀.time ≤ P.time at ht0
  change P.time ≤ _ at ht1
  obtain ⟨r,hr,hstay⟩ := comparison_inward_segment _ _ _ (by
    change PDE.vecNormSq (relativePosition Z₀ P - 0) ≤ _ at hx
    simpa using hx) (by
    intro hh
    apply hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inr (Or.inr ?_)⟩)
    refine ⟨?_,hh.2⟩
    simpa [PDE.euclideanSphere, PDE.euclideanSqDist, mem_ofPred_eq, relativeHomeomorph, sub_zero] using hh.1)
  have hη := lt_min hr (sub_pos.mpr (by
    apply lt_of_le_of_ne ht1
    intro heq
    exact hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inl heq⟩)))
  have hstay : ∀ h, 0 ≤ h → h < (min r (Z₀.time + R ^ 2 - P.time)) → ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ∈ closure (forwardCylinder Z₀ R hR) := by
    intro h hh hη
    rw [comparison_closure_forwardCylinder_eq]
    change (Z₀.time ≤ P.time + h ∧ P.time + h ≤ Z₀.time + R ^ 2) ∧
      relativePosition Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ∈
        PDE.euclideanClosedBall 0 (R ^ 3) ∧
      relativeVelocity Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ ∈
        PDE.euclideanClosedBall 0 R
    refine ⟨⟨by linarith,by have := lt_of_lt_of_le hη (min_le_right _ _); linarith⟩,?_,hv⟩
    have heq : relativePosition Z₀ ⟨P.time + h,P.position + h • P.velocity,P.velocity⟩ =
        relativePosition Z₀ P + h • relativeVelocity Z₀ P := by
      ext i
      simp only [relativePosition, relativeVelocity, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    simpa only [PDE.euclideanClosedBall, PDE.euclideanSqDist, mem_ofPred_eq,
        relativeHomeomorph, sub_zero] using
      hstay h hh (lt_of_lt_of_le hη (min_le_left _ _))
  have ht := deriv_nonpos_of_future_localMax htransport.differentiableAt (by
    filter_upwards [Iio_mem_nhds hη] with h hh hhn
    simpa using hmax (hstay h hhn hh))
  rw [htransport.deriv] at ht
  have hdiff := matrixContraction_sliceHessian_nonpos_of_localMax
    (hu.velocitySlice_contDiffAt (hQD hP)) (by
      filter_upwards [(PDE.isOpen_euclideanBall Z₀.velocity R).mem_nhds
        (by
          have hb := (closure_forwardCylinder_bounds Z₀ R hR hP).2.2
          change PDE.vecNormSq (P.velocity - Z₀.velocity - 0) ≤ _ at hb
          simp only [sub_zero] at hb
          apply lt_of_le_of_ne hb
          intro heq
          apply hnot ((mem_exitBoundary_iff Z₀ P R hR).2 ⟨hP,Or.inr (Or.inl ?_)⟩)
          exact heq)] with v hv
      apply hmax
      rw [comparison_closure_forwardCylinder_eq]
      have hb := closure_forwardCylinder_bounds Z₀ R hR hP
      change (Z₀.time ≤ P.time ∧ P.time ≤ Z₀.time + R ^ 2) ∧
        relativePosition Z₀ P ∈ PDE.euclideanClosedBall 0 (R ^ 3) ∧
        v - Z₀.velocity ∈ PDE.euclideanClosedBall 0 R
      refine ⟨hb.1,hb.2.1,?_⟩
      simpa [PDE.euclideanClosedBall, PDE.euclideanSqDist, mem_ofPred_eq, sub_zero] using
        PDE.euclideanBall_subset_euclideanClosedBall _ _ hv) hA
  rw [forwardKineticOperator_apply, kineticVelocityHessian_eq_sliceHessian]
  exact add_nonpos ht hdiff

end HypoellipticAleksandrov.KineticAleksandrov
