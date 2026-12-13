module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitGeometry
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import HypoellipticAleksandrov.Parabolic.KineticClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.LocalStatement
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Set

section
open Filter
open scoped Topology
section
variable {d : ℕ}

/-- A uniform error increases oscillation by at most twice that error. -/
theorem corrector_oscillation_le {u w : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (hne : E.Nonempty)
    (hab : BddAbove (u '' E)) (hbb : BddBelow (u '' E))
    {ε : ℝ} (he : ∀ P ∈ E, |w P - u P| ≤ ε) :
    Holder.oscillationOn w E ≤ Holder.oscillationOn u E + 2 * ε := by
  have hhi : ∀ P ∈ E, w P ≤ sSup (u '' E) + ε := by
    intro P hP
    have hp := (abs_le.mp (he P hP)).2
    have hs := le_csSup hab (mem_image_of_mem u hP)
    linarith
  have hlo : ∀ P ∈ E, sInf (u '' E) - ε ≤ w P := by
    intro P hP
    have hp := (abs_le.mp (he P hP)).1
    have hs := csInf_le hbb (mem_image_of_mem u hP)
    linarith
  have ho := Holder.oscillationOn_le hne hlo hhi
  dsimp only [Holder.oscillationOn] at ho ⊢
  linarith

/-- Oscillation is continuous under uniform convergence on a nonempty bounded range. -/
theorem corrector_oscillation_tendsto {E : Set (KineticPoint d)}
    {u : KineticPoint d → ℝ} {w : ℕ → KineticPoint d → ℝ}
    (hne : E.Nonempty) (hab : BddAbove (u '' E)) (hbb : BddBelow (u '' E))
    (ht : TendstoUniformlyOn w u atTop E) :
    Tendsto (fun j => Holder.oscillationOn (w j) E) atTop (𝓝 (Holder.oscillationOn u E)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ht) (ε / 3) (by positivity)] with j hj
  have he : ∀ P ∈ E, |w j P - u P| ≤ ε / 3 := by
    intro P hP
    simpa only [Real.dist_eq, abs_sub_comm] using (hj P hP).le
  have hwa : BddAbove (w j '' E) := by
    refine ⟨sSup (u '' E) + ε / 3, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have h := (abs_le.mp (he P hP)).2
    have h' := le_csSup hab (mem_image_of_mem u hP)
    linarith
  have hwb : BddBelow (w j '' E) := by
    refine ⟨sInf (u '' E) - ε / 3, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have h := (abs_le.mp (he P hP)).1
    have h' := csInf_le hbb (mem_image_of_mem u hP)
    linarith
  have h1 := corrector_oscillation_le hne hab hbb he
  have h2 := corrector_oscillation_le (u := w j) (w := u) hne hwa hwb
    (fun P hP => by rw [abs_sub_comm]; exact he P hP)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Pairwise Hölder bounds pass to a uniform limit with convergent amplitudes. -/
theorem corrector_holder_limit {E : Set (KineticPoint d)}
    {u : KineticPoint d → ℝ} {u_j : ℕ → KineticPoint d → ℝ}
    (hu : TendstoUniformlyOn u_j u atTop E)
    {M_j : ℕ → ℝ} {M C α R : ℝ} (hM : Tendsto M_j atTop (𝓝 M))
    (P₀ : KineticPoint d)
    (hb : ∀ j, ∀ P ∈ E, ∀ Q ∈ E,
      |u_j j P - u_j j Q| ≤ C * M_j j * (kineticIncrement P₀ P Q / R) ^ α) :
    ∀ P ∈ E, ∀ Q ∈ E,
      |u P - u Q| ≤ C * M * (kineticIncrement P₀ P Q / R) ^ α := by
  intro P hP Q hQ
  have hl := ((hu.tendsto_at hP).sub (hu.tendsto_at hQ)).abs
  have hr := (hM.const_mul C).mul_const
    ((kineticIncrement P₀ P Q / R) ^ α)
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun j => hb j P hP Q hQ)
end

end

section
open Filter Parabolic
open scoped Topology
section
variable {d : ℕ}

/-- The position differential reconstructed from the coordinate gradient. -/
def positionDifferential (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, kineticPositionGradient u P i • ContinuousLinearMap.proj i

/-- Reconstruction agrees with the actual physical slice differential. -/
theorem positionDifferential_eq (u : KineticPoint d → ℝ)
    (P : KineticPoint d) :
    positionDifferential u P = fderiv ℝ (physicalPositionSlice u P) P.position := by
  ext v
  rw [fderiv_apply_eq_vecDot_classicalGradient]
  simp only [positionDifferential, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rfl

/-- Continuous position jets give a continuous family of linear differentials. -/
theorem continuousOn_positionDifferential {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hu : IsKineticC112On u D) :
    ContinuousOn (positionDifferential u) D := by
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).comp_continuousOn
    hu.continuousOn_kineticPositionGradient).smul continuousOn_const

/-- Time and position partial derivatives assemble at every interior point. -/
theorem kinetic_timePosition_hasFDerivAt {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    {P : KineticPoint d} (hP : P ∈ D) :
    HasFDerivAt (fun q : ℝ × Vec d => u ⟨q.1, q.2, P.velocity⟩)
      ((kineticTimeDerivative u P • ContinuousLinearMap.id ℝ ℝ).coprod
        (positionDifferential u P)) (P.time, P.position) := by
  let e : ℝ × Vec d → KineticPoint d := fun q => ⟨q.1, q.2, P.velocity⟩
  have he : Continuous e :=
    KineticPoint.continuous_mk continuous_fst continuous_snd continuous_const
  let E := e ⁻¹' D
  have hE := hD.preimage he
  have hp := hP
  have ht :=
    hu.continuousOn_kineticTimeDerivative.comp he.continuousOn (fun _ h => h)
  have hx :=
    (continuousOn_positionDifferential hu).comp he.continuousOn (fun _ h => h)
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod
    (f := fun t x => u ⟨t, x, P.velocity⟩) (u := (P.time, P.position))
    (f₁ := fun t x => kineticTimeDerivative u ⟨t, x, P.velocity⟩ •
      ContinuousLinearMap.id ℝ ℝ)
    (f₂ := fun t x => positionDifferential u ⟨t, x, P.velocity⟩)
  · filter_upwards [hE.mem_nhds hp] with q hq
    change HasFDerivAt (fun r => u ⟨r, q.2, P.velocity⟩)
      (kineticTimeDerivative u (e q) • ContinuousLinearMap.id ℝ ℝ) q.1
    convert (hu.timeSlice_hasDerivAt hq).hasFDerivAt using 1
    ext
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  · filter_upwards [hE.mem_nhds hp] with q hq
    change HasFDerivAt (physicalPositionSlice u (e q))
      (positionDifferential u (e q)) q.2
    rw [positionDifferential_eq]
    exact ((hu.positionSlice_contDiffAt hq).differentiableAt (by norm_num)).hasFDerivAt
  · exact (ht.continuousAt (hE.mem_nhds hp)).smul continuousAt_const
  · exact hx.continuousAt (hE.mem_nhds hp)

/-- A moving physical position contributes its transport derivative to the time jet. -/
theorem kinetic_moving_time_hasDerivAt {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} (hD : IsOpen D) (hu : IsKineticC112On u D)
    (a c : ℝ) (b w v : Vec d) (t : ℝ)
    (hp : (⟨a + c * t, b + t • w, v⟩ : KineticPoint d) ∈ D) :
    HasDerivAt (fun s => u ⟨a + c * s, b + s • w, v⟩)
      (c * kineticTimeDerivative u ⟨a + c * t, b + t • w, v⟩ +
        vecDot w (kineticPositionGradient u ⟨a + c * t, b + t • w, v⟩)) t := by
  have hc : HasDerivAt (fun s : ℝ => (a + c * s, b + s • w)) (c, w) t :=
    by simpa only [mul_one, one_smul, id_eq] using
      (((hasDerivAt_id t).const_mul c).const_add a).prodMk
        (((hasDerivAt_id t).smul_const w).const_add b)
  have h := (kinetic_timePosition_hasFDerivAt hD hu hp).comp_hasDerivAt t hc
  simp only [Function.comp_def, ContinuousLinearMap.coprod_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at h
  convert h using 1
  rw [positionDifferential_eq, fderiv_apply_eq_vecDot_classicalGradient]
  simp only [vecDot, kineticPositionGradient, mul_comm]
  rfl
end

end

section
open Parabolic
section
variable {d : ℕ}

/-- The fixed-position embedding is continuous in the literal physical coordinates. -/
theorem continuous_fixedPosition (x : Vec d) :
    Continuous (fun z : TimeVelocity d => (⟨z.1, x, z.2⟩ : KineticPoint d)) :=
  KineticPoint.continuous_mk continuous_fst continuous_const continuous_snd

/-- Restriction to a fixed position preserves the anisotropic scalar regularity. -/
theorem kineticC112_fixedPosition {u : KineticPoint d → ℝ}
    {D : Set (KineticPoint d)} {E : Set (TimeVelocity d)}
    (hu : IsKineticC112On u D) (x : Vec d)
    (hE : ∀ z ∈ E, (⟨z.1, x, z.2⟩ : KineticPoint d) ∈ D) :
    IsScalarC12On (fun z => u ⟨z.1, x, z.2⟩) E := by
  have hc : ContinuousOn
      (fun z : TimeVelocity d => (⟨z.1, x, z.2⟩ : KineticPoint d)) E :=
    (continuous_fixedPosition x).continuousOn
  refine ⟨hu.continuousOn.comp hc hE, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hu.timeSlice_differentiableAt (hE z hz)
  · intro z hz
    exact hu.velocitySlice_contDiffAt (hE z hz)
  · exact hu.continuousOn_kineticTimeDerivative.comp hc hE
  · exact hu.continuousOn_kineticVelocityGradient.comp hc hE
  · exact hu.continuousOn_kineticVelocityHessian.comp hc hE

/-- The source's fixed-position parabolic cylinder lies inside the unit kinetic cylinder. -/
theorem normalized_slice_mem (x : Vec d)
    (hx : x ∈ euclideanBall 0 (1 / 8 : ℝ))
    (z : TimeVelocity d)
    (hz : z ∈ scalarParabolicOpenCylinder (-9 / 16) 0
      (euclideanBall 0 (3 / 4 : ℝ))) :
    (⟨z.1, x, z.2⟩ : KineticPoint d) ∈
      backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 := by
  rcases hz with ⟨⟨htlo, hthi⟩, hv⟩
  change (0 : ℝ) - 1 ^ 2 < z.1 ∧ z.1 < 0 ∧
    z.2 ∈ euclideanBall 0 1 ∧
    relativePosition (⟨0, 0, 0⟩ : KineticPoint d) ⟨z.1, x, z.2⟩ ∈
      euclideanBall 0 (1 ^ 3)
  refine ⟨by linarith only [htlo], hthi, ?_, ?_⟩
  · exact euclideanBall_mono (by norm_num) (by norm_num) hv
  · simpa only [relativePosition, sub_zero, smul_zero, one_pow] using
      euclideanBall_mono (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1) hx

/-- The normalized homogeneous kinetic equation is the forced scalar slice equation. -/
theorem normalized_slice_equation
    (A : CoefficientField d) (u : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1))
    (he : ∀ P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1,
      backwardOperatorOfTimeVelocityCoefficient A u P = 0)
    (x : Vec d) (hx : x ∈ euclideanBall 0 (1 / 8 : ℝ)) :
    let w : TimeVelocity d → ℝ := fun z => u ⟨z.1, x, z.2⟩
    IsScalarC12On w (scalarParabolicOpenCylinder (-9 / 16) 0
      (euclideanBall 0 (3 / 4 : ℝ))) ∧
    ∀ z ∈ scalarParabolicOpenCylinder (-9 / 16) 0
        (euclideanBall 0 (3 / 4 : ℝ)),
      scalarTimeDerivative w z - matrixContraction (coefficientAt A z)
        (scalarSpatialHessian w z) =
      -vecDot z.2 (kineticPositionGradient u ⟨z.1, x, z.2⟩) := by
  dsimp only
  refine ⟨kineticC112_fixedPosition hu x (normalized_slice_mem x hx), ?_⟩
  intro z hz
  have h := he ⟨z.1, x, z.2⟩ (normalized_slice_mem x hx z hz)
  rw [backwardOperatorOfTimeVelocityCoefficient_apply] at h
  change kineticTimeDerivative u ⟨z.1, x, z.2⟩ -
    matrixContraction (A z.1 z.2) (kineticVelocityHessian u ⟨z.1, x, z.2⟩) = _
  linarith only [h]
end

end

section
open MeasureTheory Parabolic
open scoped MatrixOrder
/-- Joint smooth-coefficient spatial and Hölder estimate consumed by the Borel limit. -/
def SmoothLocalRegularityStatement : Prop :=
    ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    ∃ (C_m : ℕ → ℝ) (C α : ℝ), (∀ m, 0 ≤ C_m m) ∧ 0 < C ∧ 0 < α ∧ α < 1 ∧
      ∀ (A : CoefficientField d),
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticityAE lam A → HasUpperEllipticityAE Lam A →
      ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
      ∀ (u : KineticPoint d → ℝ),
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
          backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
        (∀ P ∈ backwardCylinder P₀ R,
          ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice u P) P.position) ∧
        (∀ (m : ℕ), 1 ≤ m → ∀ P ∈ backwardCylinder P₀ (3 * R / 4),
          R ^ (3 * m) * ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ ≤
            C_m m * Holder.oscillationOn u (backwardCylinder P₀ R)) ∧
        (∀ P ∈ backwardCylinder P₀ (R / 2),
          ∀ Q ∈ backwardCylinder P₀ (R / 2),
            |u P - u Q| ≤ C * Holder.oscillationOn u (backwardCylinder P₀ R) *
              (kineticIncrement P₀ P Q / R) ^ α)
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
