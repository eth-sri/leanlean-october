module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import HypoellipticAleksandrov.Parabolic.HarnackUnitCylinder.ScalarHessian
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceAbsorption
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceCoefficient

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE
open Filter HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Evolution HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped Topology

section
variable {d : ℕ}

/-- The projection `(σ, v, z) ↦ (σ, v)` of packed evolution space onto time and velocity. -/
def evolutionToTimeVelocity (d : ℕ) : EvolutionVec d →L[ℝ] TimeVelocity d :=
  (Evolution.timeCoord d).prod (diffusedCoord d)

@[simp] theorem evolutionToTimeVelocity_apply (x : EvolutionVec d) :
    evolutionToTimeVelocity d x = (Evolution.timeCoord d x, diffusedCoord d x) := rfl

theorem timeCoord_basisT : Evolution.timeCoord d (basisT : EvolutionVec d) = 1 := by
  simp [basisT]

theorem timeCoord_basisV (j : Fin d) :
    Evolution.timeCoord d (basisV j : EvolutionVec d) = 0 := by
  simp [basisV]

theorem timeCoord_basisZ (l : Fin d) :
    Evolution.timeCoord d (basisZ l : EvolutionVec d) = 0 := by
  simp [basisZ]

theorem evolutionToTimeVelocity_basisT :
    evolutionToTimeVelocity d (basisT : EvolutionVec d) = (1, 0) := by
  simp [basisT]

theorem diffusedCoord_basisV (j : Fin d) :
    diffusedCoord d (basisV j : EvolutionVec d) = basisVec j := by
  simp only [basisV, diffusedCoord_packPoint]
  rfl

theorem evolutionToTimeVelocity_line (x w : EvolutionVec d)
    (hw : Evolution.timeCoord d w = 0) (t : ℝ) :
    evolutionToTimeVelocity d (x + t • w) =
      ((evolutionToTimeVelocity d x).1,
        (evolutionToTimeVelocity d x).2 + t • diffusedCoord d w) := by simp_all

/-- The time line derivative of a `z`-independent function. -/
theorem hasLineDerivAt_zIndep_time {w : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hD : IsOpen D) (hw : IsScalarC12On w D) {x : EvolutionVec d}
    (hx : evolutionToTimeVelocity d x ∈ D) :
    HasLineDerivAt ℝ (w ∘ evolutionToTimeVelocity d)
      (scalarTimeDerivative w (evolutionToTimeVelocity d x)) x basisT := by
  have h := ((scalarC12_hasFDerivAt hD hw hx).comp x
    (evolutionToTimeVelocity d).hasFDerivAt).hasLineDerivAt basisT
  simpa only [ContinuousLinearMap.comp_apply, evolutionToTimeVelocity_basisT,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, map_zero, add_zero] using h

/-- Spatial line derivatives of a `z`-independent function. -/
theorem hasLineDerivAt_zIndep_spatial {w : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hw : IsScalarC12On w D) {x v : EvolutionVec d} (hx : evolutionToTimeVelocity d x ∈ D)
    (hv : Evolution.timeCoord d v = 0) :
    HasLineDerivAt ℝ (w ∘ evolutionToTimeVelocity d)
      (vecDot (scalarSpatialGradient w (evolutionToTimeVelocity d x))
        (diffusedCoord d v)) x v := by
  have h := ((hw.spatialSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (diffusedCoord d v)
  rw [fderiv_apply_eq_vecDot_classicalGradient] at h
  unfold HasLineDerivAt at h ⊢
  simpa only [Function.comp_def, evolutionToTimeVelocity_line x v hv,
    scalarSpatialGradient] using! h

/-- Spatial line derivatives of gradient entries are scalar Hessian entries. -/
theorem hasLineDerivAt_zIndep_gradient {w : TimeVelocity d → ℝ} {D : Set (TimeVelocity d)}
    (hw : IsScalarC12On w D) {x v : EvolutionVec d} (hx : evolutionToTimeVelocity d x ∈ D)
    (hv : Evolution.timeCoord d v = 0) (i j : Fin d)
    (hdir : diffusedCoord d v = basisVec i) :
    HasLineDerivAt ℝ (fun y => scalarSpatialGradient w (evolutionToTimeVelocity d y) j)
      (scalarSpatialHessian w (evolutionToTimeVelocity d x) i j) x v := by
  have hc2 := hw.spatialSlice_contDiffAt hx
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => w ((evolutionToTimeVelocity d x).1, y)))
      (evolutionToTimeVelocity d x).2 :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.clm_apply (differentiableAt_const (basisVec j))).hasFDerivAt
    |>.hasLineDerivAt (basisVec i)
  have he : fderiv ℝ (fun y => fderiv ℝ
      (fun y => w ((evolutionToTimeVelocity d x).1, y)) y (basisVec j))
      (evolutionToTimeVelocity d x).2 (basisVec i) =
      scalarSpatialHessian w (evolutionToTimeVelocity d x) i j := by
    have hz : fderiv ℝ (fun _ : Vec d => basisVec j)
        (evolutionToTimeVelocity d x).2 = 0 := (hasFDerivAt_const (basisVec j) _).fderiv
    rw [fderiv_clm_apply hd (differentiableAt_const (basisVec j))]
    erw [hz]
    simpa only [ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using! (scalarSpatialHessian_eq_secondFDeriv hc2 i j).symm
  rw [he] at h
  unfold HasLineDerivAt at h ⊢
  simpa only [evolutionToTimeVelocity_line x v hv, hdir,
    scalarSpatialGradient, classicalGradient] using! h

/-- **Weak form for `z`-independent smooth functions.**  For `w` smooth on the open set `D`
and a smooth compactly supported test `ψ` supported in `π ⁻¹' D`,
`∫ (w ∘ π) Lop^* ψ = ∫ (P₀ w ∘ π) ψ` with `P₀ = ∂_σ + B : D_v²`. -/
theorem integral_transportedAdjoint_zIndep {B' : CoefficientField d}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B'))
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {D : Set (TimeVelocity d)} (hD : IsOpen D) {w : TimeVelocity d → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' D) :
    (∫ x in evolutionToTimeVelocity d ⁻¹' D, w (evolutionToTimeVelocity d x) *
        transportedAdjoint (zIndependentCoefficient B') b ψ x) =
      ∫ x in evolutionToTimeVelocity d ⁻¹' D,
        scalarParabolicOperator B' (fun _ _ => 0) w (evolutionToTimeVelocity d x) * ψ x := by
  have hu : IsScalarC12On w D :=
    isScalarC12On_of_isOpen_contDiffOn_two hD (hw.of_le (by norm_num))
  set Qp := evolutionToTimeVelocity d with hQp
  have hQc := Qp.continuous
  have hU := hD.preimage hQc
  let T : EvolutionVec d → ℝ := fun x => scalarTimeDerivative w (Qp x)
  let V : Fin d → EvolutionVec d → ℝ := fun i x => scalarSpatialGradient w (Qp x) i
  let Z : Fin d → EvolutionVec d → ℝ := fun _ _ => 0
  let H : Fin d → Fin d → EvolutionVec d → ℝ := fun i j x => scalarSpatialHessian w (Qp x) i j
  let K : Fin d → EvolutionVec d → ℝ := fun _ _ => 0
  have hmaps : MapsTo Qp (Qp ⁻¹' D) D := fun x hx => hx
  have hw0 :=
    hu.continuousOn.comp hQc.continuousOn hmaps
  have hT :=
    hu.continuousOn_scalarTimeDerivative.comp hQc.continuousOn hmaps
  have hg0 :=
    hu.continuousOn_scalarSpatialGradient.comp hQc.continuousOn hmaps
  have hh0 : ContinuousOn (fun x => scalarSpatialHessian w (Qp x)) (Qp ⁻¹' D) :=
    hu.continuousOn_scalarSpatialHessian.comp hQc.continuousOn hmaps
  have hV : ∀ i, ContinuousOn (V i) (Qp ⁻¹' D) := fun i =>
    (continuous_apply i).comp_continuousOn hg0
  have hH : ∀ i j, ContinuousOn (H i j) (Qp ⁻¹' D) := fun i j =>
    (show Continuous (fun A : Mat d => A i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_continuousOn hh0
  have hdT : ∀ x ∈ Qp ⁻¹' D, HasLineDerivAt ℝ (w ∘ Qp) (T x) x basisT := fun x hx =>
    hasLineDerivAt_zIndep_time hD hu hx
  have hdV : ∀ i x, x ∈ Qp ⁻¹' D → HasLineDerivAt ℝ (w ∘ Qp) (V i x) x (basisV i) := by
    intro i x hx
    have h := hasLineDerivAt_zIndep_spatial hu hx (timeCoord_basisV i)
    rw [diffusedCoord_basisV, vecDot_basisVec_right] at h
    exact h
  have hdZ : ∀ i x, x ∈ Qp ⁻¹' D → HasLineDerivAt ℝ (w ∘ Qp) (Z i x) x (basisZ i) := by
    intro i x hx
    have h := hasLineDerivAt_zIndep_spatial hu hx (timeCoord_basisZ i)
    have hz : diffusedCoord d (basisZ i : EvolutionVec d) = 0 := by
      simp [basisZ]
    rw [hz] at h
    simpa [vecDot] using h
  have hdH : ∀ i j x, x ∈ Qp ⁻¹' D → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j) := by
    intro i j x hx
    have h := hasLineDerivAt_zIndep_gradient hu hx (timeCoord_basisV j) j i
      (diffusedCoord_basisV j)
    have hsy := scalarSpatialHessian_isSymm_of_c12 hu hx
    have he : scalarSpatialHessian w (Qp x) j i = H i j x :=
      congrFun (congrFun hsy i) j
    change HasLineDerivAt ℝ (V i) (scalarSpatialHessian w (Qp x) j i) x (basisV j) at h
    rw [he] at h
    exact h
  have hdK : ∀ i x, x ∈ Qp ⁻¹' D → HasLineDerivAt ℝ (Z i) (K i x) x (basisZ i) := by
    intro i x _
    exact (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _
  have key := integral_regularizedAdjoint_of_jets (U := Qp ⁻¹' D) (zIndependentCoefficient B') b
    0 hB hb (w ∘ Qp) T V Z H K hw0 hT hV (fun _ => continuousOn_const)
    hH (fun _ => continuousOn_const) hdT hdV hdZ hdH hdK ψ hψ hc hs
  have hreg : ∀ x, regularizedAdjoint (zIndependentCoefficient B') b 0 ψ x =
      transportedAdjoint (zIndependentCoefficient B') b ψ x := fun x => by
    simp [regularizedAdjoint]
  simp only [hreg] at key
  refine key.trans ?_
  refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
  congr 1
  simp only [T, H, Z, K, mul_zero, Finset.sum_const_zero, add_zero,
    scalarParabolicOperator_apply, matrixContraction, vecDot, zIndependentCoefficient_apply]
  simp [hQp]
end

section
variable {d : ℕ}

/-- Product rule for a time cutoff. -/
theorem fderiv_cutoff_mul {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {f : EvolutionVec d → ℝ}
    {x : EvolutionVec d} (hf : DifferentiableAt ℝ f x) (v : EvolutionVec d) :
    fderiv ℝ (fun y => χ (Evolution.timeCoord d y) * f y) x v =
      χ (Evolution.timeCoord d x) * fderiv ℝ f x v +
        deriv χ (Evolution.timeCoord d x) * Evolution.timeCoord d v * f x := by
  have hc : HasFDerivAt (fun y => χ (Evolution.timeCoord d y))
      (deriv χ (Evolution.timeCoord d x) • Evolution.timeCoord d) x :=
    (hχ _).hasDerivAt.comp_hasFDerivAt x (Evolution.timeCoord d).hasFDerivAt
  rw [(hc.fun_mul hf.hasFDerivAt).fderiv]
  simp
  ring

/-- The cutoff commutation formula for the transported adjoint. -/
theorem transportedAdjoint_cutoff_mul {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    (hB : IsSmoothFullKineticCoefficient B) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : EvolutionVec d) :
    transportedAdjoint B b (fun y => χ (Evolution.timeCoord d y) * ψ y) x =
      χ (Evolution.timeCoord d x) * transportedAdjoint B b ψ x -
        deriv χ (Evolution.timeCoord d x) * ψ x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE d).contDiff
  have hF : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) :=
    fun i j => (hA i j).mul hψ
  have hG : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EvolutionVec d => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) := fun i j => contDiff_fderiv_apply (hF i j) _
  have hψd : ∀ y, DifferentiableAt ℝ ψ y := fun y => differentiableAt_of_contDiff hψ y
  unfold transportedAdjoint
  have t1 := fderiv_cutoff_mul (d := d) hχd (hψd x) basisT
  have t3 : ∀ l, fderiv ℝ (fun y => χ (Evolution.timeCoord d y) * ψ y) x (basisZ l) =
      χ (Evolution.timeCoord d x) * fderiv ℝ ψ x (basisZ l) := by
    intro l
    rw [fderiv_cutoff_mul hχd (hψd x), timeCoord_basisZ]
    ring
  have t2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
        (χ (Evolution.timeCoord d w) * ψ w)) y (basisV j)) x (basisV i) =
      χ (Evolution.timeCoord d x) * fderiv ℝ (fun y => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) := by
    intro i j
    have hin : (fun y => fderiv ℝ (fun w : EvolutionVec d =>
        B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
          (χ (Evolution.timeCoord d w) * ψ w)) y (basisV j)) =
        fun y => χ (Evolution.timeCoord d y) * fderiv ℝ (fun w : EvolutionVec d =>
          B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
            (basisV j) := by
      funext y
      have hfun : (fun w : EvolutionVec d =>
          B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j *
            (χ (Evolution.timeCoord d w) * ψ w)) =
          fun w => χ (Evolution.timeCoord d w) * (B (Evolution.timeCoord d w)
            (diffusedCoord d w) (transportedCoord d w) i j * ψ w) := by
        funext w; ring
      rw [hfun, fderiv_cutoff_mul hχd ((hF i j).differentiable (by simp) y), timeCoord_basisV]
      ring
    rw [hin, fderiv_cutoff_mul hχd (((hG i j).differentiable (by simp)) x), timeCoord_basisV]
    ring
  simp only [t2, t3, t1, timeCoord_basisT]
  simp only [mul_left_comm _ (χ (Evolution.timeCoord d x)), ← Finset.mul_sum]
  ring

/-- The transported adjoint vanishes off the topological support of the test. -/
theorem transportedAdjoint_eq_zero_of_notMem_tsupport {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} (ψ : EvolutionVec d → ℝ) {x : EvolutionVec d}
    (hx : x ∉ tsupport ψ) : transportedAdjoint B b ψ x = 0 := by
  have hz : ∀ (φ : EvolutionVec d → ℝ) (v : EvolutionVec d), tsupport φ ⊆ tsupport ψ →
      fderiv ℝ φ x v = 0 := fun φ v hφ =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v)
      (fun h => hx (hφ (tsupport_evolution_fderiv_apply φ v h)))
  have h1 : fderiv ℝ ψ x basisT = 0 := hz ψ _ subset_rfl
  have h3 : ∀ l, fderiv ℝ ψ x (basisZ l) = 0 := fun l => hz ψ _ subset_rfl
  have h2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) = 0 := by
    intro i j
    refine hz _ _ ?_
    intro y hy
    have hy1 := tsupport_evolution_fderiv_apply _ (basisV j) hy
    exact tsupport_mul_subset_right hy1
  unfold transportedAdjoint
  simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, neg_zero, add_zero, sub_zero]
end

section
variable {d : ℕ}

/-- The transported adjoint of a smooth test is smooth. -/
theorem contDiff_transportedAdjoint {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedAdjoint B b ψ) := by
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j) :=
    fun i j => (hB i j).comp (evolutionProdCLE d).contDiff
  have hF : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun w : EvolutionVec d =>
      B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) :=
    fun i j => (hA i j).mul hψ
  have hG : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun y : EvolutionVec d =>
      fderiv ℝ (fun w : EvolutionVec d =>
        B (Evolution.timeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) := fun i j => contDiff_fderiv_apply (hF i j) _
  unfold transportedAdjoint
  refine (((contDiff_fderiv_apply hψ _).neg).add ?_).sub ?_
  · exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_fderiv_apply (hG i j) _
  · refine ContDiff.sum fun l _ => ?_
    exact ((contDiff_pi.1 hb l).comp (diffusedCoord d).contDiff).mul
      (contDiff_fderiv_apply hψ _)

/-- The transported adjoint of a compactly supported test is compactly supported. -/
theorem hasCompactSupport_transportedAdjoint {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} {ψ : EvolutionVec d → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (transportedAdjoint B b ψ) :=
  HasCompactSupport.intro hc fun _ hx => transportedAdjoint_eq_zero_of_notMem_tsupport ψ hx

/-- The cutoff in the source-time variable. -/
def sliceCutoff (r h t : ℝ) : ℝ := layerStep ((r - t) / h)

theorem contDiff_sliceCutoff (r h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sliceCutoff r h) :=
  contDiff_layerStep.comp ((contDiff_const.sub contDiff_id).div_const h)

theorem deriv_sliceCutoff (r h t : ℝ) :
    deriv (sliceCutoff r h) t = -(h⁻¹ * layerKernel ((r - t) / h)) := by
  have h1 : HasDerivAt (fun t : ℝ => (r - t) / h) (-h⁻¹) t := by
    have := ((hasDerivAt_id t).const_sub r).div_const h
    simpa [div_eq_mul_inv] using this
  have h2 := (hasDerivAt_layerStep ((r - t) / h)).comp t h1
  have : deriv (sliceCutoff r h) t = layerKernel ((r - t) / h) * -h⁻¹ := h2.deriv
  rw [this]
  ring

/-- Where the cutoff is nonzero, the time is below `r - h`. -/
theorem lt_of_sliceCutoff_ne_zero {r h t : ℝ} (hh : 0 < h) (hne : sliceCutoff r h t ≠ 0) :
    t < r - h := by
  by_contra hlt
  apply hne
  apply layerStep_of_le
  rw [div_le_iff₀ hh]
  linarith [not_lt.1 hlt]

/-- **Cut-off weak identity for one source slice.** -/
theorem slice_cutoff_identity {B' : CoefficientField d}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B'))
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {D : Set (TimeVelocity d)} (hD : IsOpen D) {V u : TimeVelocity d → ℝ}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V D)
    (hVeq : ∀ p ∈ D, scalarParabolicOperator B' (fun _ _ => 0) V p = 0)
    (huV : ∀ p ∈ D, u p = V p) (hum : Measurable u) (C : ℝ) (hub : ∀ p, |u p| ≤ C)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (r : ℝ) (hψD : ∀ x ∈ tsupport ψ, Evolution.timeCoord d x < r →
      evolutionToTimeVelocity d x ∈ D)
    (h : ℝ) (hh : 0 < h) :
    (∫ x, u (evolutionToTimeVelocity d x) *
        (layerStep ((r - Evolution.timeCoord d x) / h) *
          transportedAdjoint (zIndependentCoefficient B') b ψ x)) +
      ∫ x, u (evolutionToTimeVelocity d x) *
        (h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) = 0 := by
  set Qp := evolutionToTimeVelocity d with hQp
  set Ladj := transportedAdjoint (zIndependentCoefficient B') b with hLadj
  have hQc := Qp.continuous
  have hU := hD.preimage hQc
  have hχ := contDiff_sliceCutoff r h
  let φ : EvolutionVec d → ℝ := fun x => sliceCutoff r h (Evolution.timeCoord d x) * ψ x
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := (hχ.comp (Evolution.timeCoord d).contDiff).mul hψ
  have hφc : HasCompactSupport φ := hc.mul_left
  have hφsub : tsupport φ ⊆ Qp ⁻¹' D := by
    intro x hx
    have h1 := tsupport_mul_subset_right hx
    have h2 : tsupport φ ⊆ {x | Evolution.timeCoord d x ≤ r - h} := by
      apply closure_minimal
      · intro y hy
        have hy1 := left_ne_zero_of_mul hy
        exact (lt_of_sliceCutoff_ne_zero hh hy1).le
      · exact isClosed_le (Evolution.timeCoord d).continuous continuous_const
    exact hψD x h1 (by have := h2 hx; simp only [mem_ofPred_eq] at this; linarith)
  have key := integral_transportedAdjoint_zIndep hB hb hD hV hφs hφc hφsub
  have hR : (∫ x in Qp ⁻¹' D, scalarParabolicOperator B' (fun _ _ => 0) V (Qp x) * φ x) = 0 := by
    rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp only [hVeq _ hx, zero_mul]
  rw [hR] at key
  have hL : (∫ x in Qp ⁻¹' D, V (Qp x) * Ladj φ x) = ∫ x, u (Qp x) * Ladj φ x := by
    rw [setIntegral_congr_fun hU.measurableSet (g := fun x => u (Qp x) * Ladj φ x)]
    · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : x ∉ tsupport φ := fun h' => hx (hφsub h')
      rw [hLadj, transportedAdjoint_eq_zero_of_notMem_tsupport φ this, mul_zero]
    · intro x hx
      simp only [huV _ hx]
  rw [hL] at key
  have hexp : ∀ x, Ladj φ x = sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x +
      h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x := by
    intro x
    simp only [hLadj, φ]
    rw [transportedAdjoint_cutoff_mul hB hχ hψ x, deriv_sliceCutoff]
    ring
  simp_rw [hexp, mul_add] at key
  have hLc : Continuous (Ladj ψ) := (contDiff_transportedAdjoint hB hb hψ).continuous
  have hLcs : HasCompactSupport (Ladj ψ) := hasCompactSupport_transportedAdjoint hc
  have hmeasu : Measurable (fun x => u (Qp x)) := hum.comp hQc.measurable
  have hbd : ∀ᵐ x ∂(volume : Measure (EvolutionVec d)), ‖u (Qp x)‖ ≤ C :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hub (Qp x)
  have i1 : Integrable (fun x => u (Qp x) * (sliceCutoff r h (Evolution.timeCoord d x) *
      Ladj ψ x)) := by
    have : Integrable (fun x => sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x) :=
      ((hχ.continuous.comp (Evolution.timeCoord d).continuous).mul hLc
        ).integrable_of_hasCompactSupport hLcs.mul_left
    exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
  have i2 : Integrable (fun x => u (Qp x) * (h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h)
      * ψ x)) := by
    have hk : Continuous (fun x : EvolutionVec d =>
        h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) :=
      (continuous_const.mul (continuous_layerKernel.comp
        ((continuous_const.sub (Evolution.timeCoord d).continuous).div_const h))).mul hψ.continuous
    have : Integrable (fun x : EvolutionVec d =>
        h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) :=
      hk.integrable_of_hasCompactSupport hc.mul_left
    exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
  exact (integral_add i1 i2).symm.trans key
end

section
variable {d : ℕ}

/-- Packing product coordinates `(σ, (v, z))` into the packed evolution space. -/
def packQ (d : ℕ) (q : ℝ × (Vec d × Vec d)) : EvolutionVec d :=
  packPoint q.1 q.2.1 q.2.2

@[simp] theorem timeCoord_packQ (q : ℝ × (Vec d × Vec d)) :
    Evolution.timeCoord d (packQ d q) = q.1 := timeCoord_packPoint _ _ _

@[simp] theorem diffusedCoord_packQ (q : ℝ × (Vec d × Vec d)) :
    diffusedCoord d (packQ d q) = q.2.1 := diffusedCoord_packPoint _ _ _

@[simp] theorem evolutionToTimeVelocity_packQ (q : ℝ × (Vec d × Vec d)) :
    evolutionToTimeVelocity d (packQ d q) = (q.1, q.2.1) :=
  Prod.ext (timeCoord_packQ q) (diffusedCoord_packQ q)

theorem packQ_eq_symm (q : ℝ × (Vec d × Vec d)) :
    packQ d q = (evolutionProdMeasurableEquiv d).symm q := by
  rw [MeasurableEquiv.eq_symm_apply, evolutionProdMeasurableEquiv_apply]
  simp [packQ]

theorem continuous_packQ : Continuous (packQ d) := by
  have : packQ d = (evolutionProdCLE d).symm := by
    funext q; rfl
  rw [this]
  exact (evolutionProdCLE d).symm.continuous

/-- Integrals over the packed space are integrals over product coordinates. -/
theorem integral_evolution_eq_prod (F : EvolutionVec d → ℝ) :
    ∫ x, F x = ∫ q : ℝ × (Vec d × Vec d), F (packQ d q) := by
  have h := (measurePreserving_evolutionProdMeasurableEquiv (n := d)).integral_comp'
    (fun q => F ((evolutionProdMeasurableEquiv d).symm q))
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [h]
  simp only [← packQ_eq_symm]

theorem hasCompactSupport_comp_packQ {f : EvolutionVec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun q => f (packQ d q)) := by
  have : (fun q => f (packQ d q)) = f ∘ (evolutionProdCLE d).symm.toHomeomorph := by
    funext q; rfl
  rw [this]
  exact hf.comp_homeomorph _

/-- **The weak identity of one source slice.**  In product coordinates the integral of the bounded
Borel extension `u` of the slice solution against `Lop^* ψ` over the slab `σ < r` equals minus the
terminal boundary term `∫ m₀`, where `m₀` is the left limit of `u ψ` at `σ = r`. -/
theorem slice_weak_identity {B' : CoefficientField d}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B'))
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    {D : Set (TimeVelocity d)} (hD : IsOpen D) {V u : TimeVelocity d → ℝ}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V D)
    (hVeq : ∀ p ∈ D, scalarParabolicOperator B' (fun _ _ => 0) V p = 0)
    (huV : ∀ p ∈ D, u p = V p) (hum : Measurable u) (C : ℝ) (hC0 : 0 ≤ C)
    (hub : ∀ p, |u p| ≤ C)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (r : ℝ) (hψD : ∀ x ∈ tsupport ψ, Evolution.timeCoord d x < r →
      evolutionToTimeVelocity d x ∈ D)
    (m₀ : Vec d × Vec d → ℝ)
    (hlim : ∀ w : Vec d × Vec d,
      Tendsto (fun t => u (t, w.1) * ψ (packQ d (t, w))) (𝓝[<] r) (𝓝 (m₀ w))) :
    (∫ q : ℝ × (Vec d × Vec d), {q : ℝ × (Vec d × Vec d) | q.1 < r}.indicator
        (fun q => u (q.1, q.2.1) *
          transportedAdjoint (zIndependentCoefficient B') b ψ (packQ d q)) q) +
      ∫ w : Vec d × Vec d, m₀ w = 0 := by
  have hLc :=
    (contDiff_transportedAdjoint hB hb hψ).continuous
  have hLcs := hasCompactSupport_transportedAdjoint (B := zIndependentCoefficient B') (b := b) hc
  refine layer_slice_identity (volume : Measure (Vec d × Vec d)) r
    (fun q => u (q.1, q.2.1)) (fun q => ψ (packQ d q))
    (fun q => transportedAdjoint (zIndependentCoefficient B') b ψ (packQ d q))
    (hum.comp (measurable_fst.prodMk (measurable_snd.fst))) C hC0 (fun q => hub _)
    (hψ.continuous.comp continuous_packQ) (hasCompactSupport_comp_packQ hc)
    (hLc.comp continuous_packQ) (hasCompactSupport_comp_packQ hLcs) ?_ m₀ hlim
  intro h hh
  have h1 := slice_cutoff_identity hB hb hD hV hVeq huV hum C hub hψ hc r hψD h hh
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h1
  simp only [evolutionToTimeVelocity_packQ, timeCoord_packQ] at h1
  rw [← h1]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
end

section
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
variable (K : MovingFiberKernel Ω γ)

/-- The slice integrand has the terminal value `g(r,v)` as a left limit at interior points. -/
theorem slice_leftLimit {B : CoefficientField d} (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hγ : Continuous γ)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (g : TimeVelocity d → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (T : ℝ)
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) (r : ℝ) (v : Vec d)
    (hv : (r, v) ∈ duhamelFiber Ω γ T) :
    Tendsto (fun t : ℝ => parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g (t, v) r) (𝓝[<] r)
      (𝓝 (g (r, v))) := by
  obtain ⟨V, -, hVc, -, -, hterm, hVeq⟩ := slice_regularity K hΩa hP g hgs hgc T hgU r
  have hU := isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
  have hcl : (r, v) ∈ sliceClosedCylinder Ω γ r := ⟨le_rfl, subset_closure hv.2⟩
  have hev : ∀ᶠ t in 𝓝[<] r, (t, v) ∈ sliceClosedCylinder Ω γ r := by
    have hn :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hv)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht2
    exact ⟨le_of_lt ht2, subset_closure ht.2⟩
  have hcw := hVc _ hcl
  have hmap : Tendsto (fun t : ℝ => (t, v)) (𝓝[<] r) (𝓝[sliceClosedCylinder Ω γ r] (r, v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev⟩
    exact ((continuous_id.prodMk continuous_const).tendsto r).mono_left nhdsWithin_le_nhds
  have h1 := hcw.tendsto.comp hmap
  rw [hterm v (hcl.2)] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with t ht
  exact (hVeq (t, v) ht).symm

/-- The left limit of `u_r ψ` at `σ = r` is `g(r,v) ψ(r,v,z)`. -/
theorem slice_terminal_limit {B : CoefficientField d} (hΩa : IsAdmissibleEvolutionDomain Ω)
    (hγ : Continuous γ)
    (hP : SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (g : TimeVelocity d → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (T : ℝ)
    (hgU : tsupport g ⊆ duhamelFiber Ω γ T) (C : ℝ)
    (hub : ∀ p r, |parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g p r| ≤ C)
    {ψ : EvolutionVec d → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' duhamelFiber Ω γ T)
    (r : ℝ) (w : Vec d × Vec d) :
    Tendsto (fun t : ℝ => parabolicDuhamelIntegrand K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩa) g (t, w.1) r * ψ (packQ d (t, w)))
      (𝓝[<] r) (𝓝 (g (r, w.1) * ψ (packQ d (r, w)))) := by
  have hψt : Tendsto (fun t : ℝ => ψ (packQ d (t, w))) (𝓝[<] r) (𝓝 (ψ (packQ d (r, w)))) :=
    ((hψ.comp (continuous_packQ.comp (continuous_id.prodMk continuous_const))).tendsto r).mono_left
      nhdsWithin_le_nhds
  by_cases h0 : ψ (packQ d (r, w)) = 0
  · rw [h0, mul_zero]
    have hb : Tendsto (fun t : ℝ => C * |ψ (packQ d (t, w))|) (𝓝[<] r) (𝓝 0) := by
      have := (hψt.abs).const_mul C
      simpa [h0] using this
    refine squeeze_zero_norm (fun t => ?_) hb
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hub _ _) (abs_nonneg _)
  · have hsupp : packQ d (r, w) ∈ tsupport ψ := subset_closure h0
    have hfib := hψs hsupp
    have hv : (r, w.1) ∈ duhamelFiber Ω γ T := by
      simpa only [mem_preimage, evolutionToTimeVelocity_packQ] using hfib
    exact (slice_leftLimit K hΩa hγ hP g hgs hgc T hgU r w.1 hv).mul hψt
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
