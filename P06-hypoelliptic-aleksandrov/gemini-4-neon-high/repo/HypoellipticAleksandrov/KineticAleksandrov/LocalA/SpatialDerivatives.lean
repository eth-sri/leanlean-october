module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesDensity
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesKernelBounds
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ConeSupportOrder
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitComparison
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesSmooth
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonBoundary
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open MeasureTheory Parabolic SectionTwo Set

section
open Filter
open scoped ENNReal Convolution
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
  (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
  (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
  (hT : T.1 - P.1.time = R ^ 2 / 8)

include hv hT

/-- The canonical inverse density is nonnegative for product-almost every exit coordinate. -/
theorem ballExit_density_nonneg :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    ∀ᵐ p ∂volume.prod (exitMarginal ν), 0 ≤ exitJointDensity ν p := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const (measurable_exitJointDensity ν))).mpr
  exact Eventually.of_forall fun y =>
    (ballExitPositionKernel_density hH hLE hd hlam hLam B hB v₀ hR P T hv hT).mono
      (fun z hz => hz.2 y)

/-- Compactly extended boundary data pair with the canonical density by literal convolution. -/
theorem ballExit_boundary_convolution
    (H : ℝ × (Vec d × Vec d) → ℝ) (hHc : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hb : ∀ q, ‖H q‖ ≤ M) (x : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    let f := spatialBoundaryLpData (exitMarginal ν) H hHc hc M hb P.1 v₀
    let G := exitL1Density ν
    (∫ Q, (H (KineticPoint.equivProd d (boundaryPositionShift x Q)) : ℂ)
      ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) =
      (f ⋆[spatialDensityPairing (exitMarginal ν), volume] (G ∘ Neg.neg)) x := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  let μ := exitMarginal ν
  let f := spatialBoundaryLpData μ H hHc hc M hb P.1 v₀
  let G := exitL1Density ν
  let F : Vec d × TimeVelocity d → ℝ :=
    fun p => H (spatialBoundaryCoordinates P.1 v₀ (x + p.1, p.2))
  have hFc : Continuous F := hHc.comp
    ((uniformContinuous_spatialBoundaryCoordinates P.1 v₀).continuous.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd))
  have hFi : Integrable (fun p => (F p : ℂ)) ν :=
    Integrable.of_bound (Complex.continuous_ofReal.comp hFc).aestronglyMeasurable M
      (Eventually.of_forall fun p => by simpa only [Complex.norm_real] using hb _)
  have hi := spatialDensity_integral volume μ ν (exitJointDensity ν)
    (measurable_exitJointDensity ν)
    (ballExit_density_nonneg hH hLE hd hlam hLam B hB v₀ hR P T hv hT)
    (ballExit_eq_withDensity_exitJointDensity hH hLE hd hlam hLam B hB v₀ hR P T hv hT)
    G (ballExitL1Density_coe hH hLE hd hlam hLam B hB v₀ hR P T hv hT)
    F hFi (fun y => f (x + y))
    (fun y => spatialBoundaryLpData_coe μ H hHc hc M hb P.1 v₀ (x + y))
  have hr : (∫ p, (F p : ℂ) ∂ν) =
      ∫ Q, (H (KineticPoint.equivProd d (boundaryPositionShift x Q)) : ℂ)
        ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T := by
    change (∫ p, (F p : ℂ) ∂Measure.map (exitCoordinates P.1 v₀)
      (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T)) = _
    refine (integral_map (f := fun p => (F p : ℂ))
      (continuous_exitCoordinates P.1 v₀).aemeasurable
      (Complex.continuous_ofReal.comp hFc).aestronglyMeasurable).trans ?_
    apply integral_congr_ae
    filter_upwards [] with Q
    apply congrArg Complex.ofReal
    apply congrArg H
    change (Q.time, (P.1.position + (x +
      (Q.position - P.1.position - (Q.time - P.1.time) • v₀)) +
      (Q.time - P.1.time) • v₀, Q.velocity)) = (Q.time, (Q.position + x, Q.velocity))
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · abel
      · rfl
  rw [← hr, hi]
  change (∫ y, spatialDensityPairing μ (f (x + y)) (G y)) =
    ∫ y, spatialDensityPairing μ (f y) (G (-(x - y)))
  have ha := integral_add_left_eq_self x (μ := (volume : Measure (Vec d)))
    (f := fun y => spatialDensityPairing μ (f y) (G (y - x)))
  simpa only [add_sub_cancel_left, neg_sub] using ha
end

section
open scoped Convolution
/-- The local cone representation becomes a convolution against one fixed exit density. -/
theorem spatial_local_convolution
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (Z₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (U : KineticPoint d → ℝ)
    (hUc : ContinuousOn U (closure (forwardCylinder Z₀ R hR)))
    (hUs : IsKineticC112On U (forwardCylinder Z₀ R hR))
    (hUe : ∀ Q ∈ forwardCylinder Z₀ R hR,
      forwardKineticOperator (ofTimeVelocityCoefficient B) U Q = 0)
    (P : LocalBallStart Z₀.velocity R)
    (hP : P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (T : {t : ℝ // P.1.time < t}) (hT : T.1 - P.1.time = R ^ 2 / 8)
    (H : ℝ × (Vec d × Vec d) → ℝ) (hHc : Continuous H)
    (hc : HasCompactSupport H) (M : ℝ) (hb : ∀ q, ‖H q‖ ≤ M) (c : ℝ)
    (hHe : ∀ Q ∈ closure (forwardCylinder Z₀ R hR),
      H (KineticPoint.equivProd d Q) = U Q - c)
    (x : Vec d)
    (hx : boundaryPositionShift x P.1 ∈
      forwardCylinder Z₀ (3 * R / 4) (by positivity)) :
    let ν := ballExit hH hLE hd hlam hLam B hB Z₀.velocity hR P T
    let f := spatialBoundaryLpData (exitMarginal ν) H hHc hc M hb P.1 Z₀.velocity
    let G := exitL1Density ν
    (U (boundaryPositionShift x P.1) - c : ℂ) =
      (f ⋆[spatialDensityPairing (exitMarginal ν), volume] (G ∘ Neg.neg)) x := by
  dsimp only
  let Px := boundaryStartShift x P
  let μx := ballExitRaw hH hLE hd hlam hLam B hB Z₀.velocity hR Px T
  have : IsFiniteMeasure μx :=
    (ballExitRaw_spec hH hLE hd hlam hLam B hB Z₀.velocity hR Px T).1
  have hr := local_cone_representation hH hLE hd hlam hLam B hB Z₀.velocity hR
    Z₀ U hUc hUs hUe Px rfl hx T hT
  have hs := ballExitRaw_local_outer hH hLE hd hlam hLam B hB Z₀ hR Px hx T hT
  have hi : Integrable (fun Q => H (KineticPoint.equivProd d Q)) μx :=
    Integrable.of_bound
      (hHc.comp (KineticPoint.homeomorphProd d).continuous).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun Q => hb _)
  have hm : μx univ = 1 := ballExitRaw_mass hH hLE hd hlam hLam B hB Z₀.velocity hR Px T
  have hre : U Px.1 = (∫ Q, H (KineticPoint.equivProd d Q) ∂μx) + c := by
    calc
      _ = ∫ Q, U Q ∂μx := hr
      _ = ∫ Q, (H (KineticPoint.equivProd d Q) + c) ∂μx := by
        apply integral_congr_ae
        filter_upwards [hs] with Q hQ
        rw [hHe Q hQ]
        exact (sub_add_cancel _ _).symm
      _ = _ := by
        rw [integral_add hi (integrable_const c)]
        simp only [integral_const, Measure.real, hm, ENNReal.toReal_one, one_smul]
  have hre' : (U Px.1 - c : ℂ) =
      ∫ Q, (H (KineticPoint.equivProd d Q) : ℂ) ∂μx := by
    rw [integral_complex_ofReal, hre, Complex.ofReal_add, add_sub_cancel_right]
  refine hre'.trans ?_
  change (∫ Q, (H (KineticPoint.equivProd d Q) : ℂ)
    ∂ballExitRaw hH hLE hd hlam hLam B hB Z₀.velocity hR (boundaryStartShift x P) T) = _
  rw [← ballExitRaw_translation hH hLE hd hlam hLam B hB Z₀.velocity hR x P T]
  refine (integral_map (f := fun Q => (H (KineticPoint.equivProd d Q) : ℂ))
    (boundaryPositionHomeomorph x).measurable.aemeasurable
    (Complex.continuous_ofReal.comp
      (hHc.comp (KineticPoint.homeomorphProd d).continuous)).aestronglyMeasurable).trans ?_
  exact ballExit_boundary_convolution hH hLE hd hlam hLam B hB Z₀.velocity hR P T
    hP.2.2.1 hT H hHc hc M hb x
end

section
open Filter
open scoped Topology Convolution
/-- The literal three-quarter forward cylinder is contained in the outer cylinder. -/
theorem spatial_inner_subset_outer {d : ℕ} (Z₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) :
    forwardCylinder Z₀ (3 * R / 4) (by positivity) ⊆ forwardCylinder Z₀ R hR := by
  intro P hP
  refine ⟨hP.1, hP.2.1.trans_le ?_, ?_, ?_⟩
  · nlinarith only [sq_nonneg R]
  · exact euclideanBall_mono (by positivity) (by linarith) hP.2.2.1
  · exact euclideanBall_mono (by positivity)
      (by nlinarith only [pow_nonneg hR.le 3]) hP.2.2.2

/-- The source-local spatial derivative bound uses the actual canonical density integral. -/
theorem spatial_forward_derivative_bound
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (Z₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (U : KineticPoint d → ℝ)
    (hUc : ContinuousOn U (closure (forwardCylinder Z₀ R hR)))
    (hUs : IsKineticC112On U (forwardCylinder Z₀ R hR))
    (hUe : ∀ Q ∈ forwardCylinder Z₀ R hR,
      forwardKineticOperator (ofTimeVelocityCoefficient B) U Q = 0)
    (P : LocalBallStart Z₀.velocity R)
    (hP : P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (T : {t : ℝ // P.1.time < t}) (hT : T.1 - P.1.time = R ^ 2 / 8)
    (m : ℕ) (hm : 1 ≤ m) :
    let G := exitL1Density (ballExit hH hLE hd hlam hLam B hB Z₀.velocity hR P T)
    ‖iteratedFDeriv ℝ m (physicalPositionSlice U P.1) P.1.position‖ ≤
      Holder.oscillationOn U (forwardCylinder Z₀ R hR) *
        ∫ y, ‖iteratedFDeriv ℝ m G y‖ := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB Z₀.velocity hR P T
  let μ := exitMarginal ν
  let G := exitL1Density ν
  let M := Holder.oscillationOn U (forwardCylinder Z₀ R hR)
  have hPo := spatial_inner_subset_outer Z₀ hR hP
  obtain ⟨hM, H, hHc, hc, hb, he⟩ := spatialData_local_extension Z₀ P.1 hR hPo U hUc
  let f := spatialBoundaryLpData μ H hHc hc M hb P.1 Z₀.velocity
  let L := spatialDensityPairing μ
  let g := G ∘ Neg.neg
  let W := f ⋆[L, volume] g
  have hGs :=
    ballExitL1Density_contDiff hH hLE hd hlam hLam B hB Z₀.velocity hR P T hP.2.2.1 hT
  have hGc := spatialDensity_hasCompactSupport G (R ^ 3)
    (ballExitL1Density_zero_outside hH hLE hd hlam hLam B hB Z₀.velocity hR
      P T hP.2.2.1 hT)
  let e := LinearIsometryEquiv.neg ℝ (E := Vec d)
  have hgc := hGc.comp_homeomorph e.toHomeomorph
  have hgs := hGs.comp contDiff_id.neg
  have hfc := continuous_spatialBoundaryLpData μ H hHc hc M hb P.1 Z₀.velocity
  have hfb := spatialBoundaryLpData_norm_le μ H hHc hc M hM hb P.1 Z₀.velocity
  have hshift : Continuous (fun x : Vec d => boundaryPositionShift x P.1) := by
    apply KineticPoint.continuous_mk continuous_const
      (continuous_const.add continuous_id) continuous_const
  have hmem : ∀ᶠ x : Vec d in 𝓝 0,
      boundaryPositionShift x P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity) :=
    hshift.continuousAt.preimage_mem_nhds
      ((isOpen_forwardCylinder Z₀ _ (by positivity)).mem_nhds
        (by simpa only [boundaryPositionShift, add_zero] using hP))
  let s : Vec d → ℝ := fun x => U (boundaryPositionShift x P.1) - U P.1
  have hsW : (fun x => (s x : ℂ)) =ᶠ[𝓝 0] W := by
    filter_upwards [hmem] with x hx
    simpa only [s, Complex.ofReal_sub] using spatial_local_convolution hH hLE hd hlam hLam
      B hB Z₀ hR U hUc hUs hUe P hP T hT H hHc hc M hb (U P.1) he x hx
  have hus := spatial_forward_slice_smooth hH B hB Z₀ hR U hUs hUe P.1 hPo
  have hsu : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => U (boundaryPositionShift x P.1)) (0 : Vec d) := by
    have ha : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : Vec d => P.1.position + x) (0 : Vec d) :=
      contDiffAt_const.add contDiffAt_id
    have hus' : ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice U P.1)
        (P.1.position + (0 : Vec d)) := by simpa only [add_zero] using hus
    exact hus'.comp (0 : Vec d) ha
  have hss : ContDiffAt ℝ (⊤ : ℕ∞) s 0 := hsu.sub contDiffAt_const
  have hnorm : ‖iteratedFDeriv ℝ m (fun x => (s x : ℂ)) 0‖ =
      ‖iteratedFDeriv ℝ m (physicalPositionSlice U P.1) P.1.position‖ := by
    change ‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ s) 0‖ = _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hss (by simp)]
    have hi := iteratedFDeriv_sub_apply (i := m) (hsu.of_le (by simp))
      (contDiffAt_const (c := U P.1))
    change ‖iteratedFDeriv ℝ m
      ((fun x => U (boundaryPositionShift x P.1)) - fun _ => U P.1) 0‖ = _
    rw [hi, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    change ‖iteratedFDeriv ℝ m
      (fun x => physicalPositionSlice U P.1 (P.1.position + x)) 0‖ = _
    rw [iteratedFDeriv_comp_add_left, add_zero]
  have hgnorm (y : Vec d) : ‖iteratedFDeriv ℝ m g y‖ =
      ‖iteratedFDeriv ℝ m G (-y)‖ := e.norm_iteratedFDeriv_comp_right G y m
  have hgint : (∫ y, ‖iteratedFDeriv ℝ m g y‖) = ∫ y, ‖iteratedFDeriv ℝ m G y‖ := by
    simp_rw [hgnorm]
    exact integral_neg_eq_self (fun y : Vec d => ‖iteratedFDeriv ℝ m G y‖) volume
  have hd := convolution_iteratedFDeriv_bound volume f hfc.locallyIntegrable
    M hM hfb m L g hgc hgs (0 : Vec d)
  rw [hgint] at hd
  have hd' :=
    hd.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (spatialDensityPairing_norm_le μ) hM).trans_eq
        (one_mul M)) (integral_nonneg fun _ => norm_nonneg _))
  rw [← hnorm, (hsW.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hd'
end

section
variable {d : ℕ}

/-- The backward source data become exactly the local forward homogeneous solution class. -/
theorem spatial_reflected_data {lam Lam : ℝ}
    (A : CoefficientField d) (hA : IsSectionTwoCoefficient lam Lam A)
    (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R) (u : KineticPoint d → ℝ)
    (hc : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hs : IsKineticC112On u (backwardCylinder P₀ R))
    (he : ∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
      backwardOperatorOfTimeVelocityCoefficient A u P = 0) :
    let U := u ∘ kineticReflection
    let Z₀ := kineticReflection P₀
    ContinuousOn U (closure (forwardCylinder Z₀ R hR)) ∧
      IsKineticC112On U (forwardCylinder Z₀ R hR) ∧
      ∀ Q ∈ forwardCylinder Z₀ R hR,
        forwardKineticOperator (ofTimeVelocityCoefficient (kineticReflectedCoefficient A)) U Q =
          0 := by
  dsimp only
  have heq := spatial_backward_equation_pointwise (isOpen_backwardCylinder P₀ R hR)
    A (sectionTwo_coefficient_smooth hA) u hs he
  refine ⟨?_, ?_, ?_⟩
  · rw [← TheoremA.preimage_closure_backwardCylinder_reflection P₀ R hR]
    exact hc.comp (continuous_kineticReflection d).continuousOn (fun _ h => h)
  · rw [← TheoremA.preimage_backwardCylinder_reflection P₀ R hR]
    exact isKineticC112On_kineticReflection u _ hs
  · intro Q hQ
    rw [reflectedKineticOperator_reflection, heq (kineticReflection Q) ?_, neg_zero]
    rw [← TheoremA.preimage_backwardCylinder_reflection P₀ R hR] at hQ
    exact hQ

/-- Reflection preserves the raw oscillation on the exact pair of cylinders. -/
theorem spatial_oscillation_reflection (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) (u : KineticPoint d → ℝ) :
    Holder.oscillationOn (u ∘ kineticReflection)
        (forwardCylinder (kineticReflection P₀) R hR) =
      Holder.oscillationOn u (backwardCylinder P₀ R) := by
  have hi : (u ∘ kineticReflection) '' forwardCylinder (kineticReflection P₀) R hR =
      u '' backwardCylinder P₀ R := by
    rw [image_comp, kineticReflection_image_forwardCylinder, kineticReflection_involutive]
  simp only [Holder.oscillationOn, hi]

/-- The original physical position slice is the reflected slice composed with negation. -/
theorem spatial_slice_reflection (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    physicalPositionSlice u P =
      physicalPositionSlice (u ∘ kineticReflection) (kineticReflection P) ∘ Neg.neg := by
  funext x
  simp only [physicalPositionSlice, Function.comp_apply, kineticReflection, neg_neg]

/-- The stipulated spatial derivative norm is unchanged by reflection, at every order. -/
theorem spatial_derivative_norm_reflection (u : KineticPoint d → ℝ)
    (P : KineticPoint d) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ =
      ‖iteratedFDeriv ℝ m (physicalPositionSlice (u ∘ kineticReflection)
        (kineticReflection P)) (kineticReflection P).position‖ := by
  rw [spatial_slice_reflection]
  exact (LinearIsometryEquiv.neg ℝ (E := Vec d)).norm_iteratedFDeriv_comp_right _ _ _

end

/-- Smooth time-velocity coefficients give all spatial derivatives with structural constants. -/
theorem smooth_timeVelocity_spatial_bounds
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_m : ℕ → ℝ, (∀ m, 0 ≤ C_m m) ∧
      ∀ (A : CoefficientField d), IsSectionTwoCoefficient lam Lam A →
      ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
      ∀ (u : KineticPoint d → ℝ),
      ContinuousOn u (closure (backwardCylinder P₀ R)) →
      IsKineticC112On u (backwardCylinder P₀ R) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R),
        backwardOperatorOfTimeVelocityCoefficient A u P = 0) →
      (∀ P ∈ backwardCylinder P₀ R,
        ContDiffAt ℝ (⊤ : ℕ∞) (physicalPositionSlice u P) P.position) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ P ∈ backwardCylinder P₀ (3 * R / 4),
        R ^ (3 * m) * ‖iteratedFDeriv ℝ m (physicalPositionSlice u P) P.position‖ ≤
          C_m m * Holder.oscillationOn u (backwardCylinder P₀ R) := by
  obtain ⟨C, hC, hkernel⟩ :=
    spatialDensity_uniform_integral_bound hH hLE d hd lam Lam hlam hLam
  refine ⟨C, hC, ?_⟩
  intro A hA P₀ R hR u huc hus hue
  let B := kineticReflectedCoefficient A
  let U := u ∘ kineticReflection
  let Z₀ := kineticReflection P₀
  have hB := sectionTwo_coefficient_reflection hA
  obtain ⟨hUc, hUs, hUe⟩ := spatial_reflected_data A hA P₀ hR u huc hus hue
  refine ⟨?_, ?_⟩
  · intro P hP
    have hp : kineticReflection P ∈ forwardCylinder Z₀ R hR := by
      rw [← kineticReflection_image_backwardCylinder P₀ R hR]
      exact ⟨P, hP, rfl⟩
    have hs := spatial_forward_slice_smooth hH B hB Z₀ hR U hUs hUe
      (kineticReflection P) hp
    rw [spatial_slice_reflection]
    exact hs.comp P.position contDiffAt_id.neg
  · intro m hm P hP
    have hri : 0 < 3 * R / 4 := by positivity
    have hQi : kineticReflection P ∈ forwardCylinder Z₀ (3 * R / 4) hri := by
      rw [← kineticReflection_image_backwardCylinder P₀ (3 * R / 4) hri]
      exact ⟨P, hP, rfl⟩
    let Q := kineticReflection P
    have hQo := spatial_inner_subset_outer Z₀ hR hQi
    let p : LocalBallStart Z₀.velocity R := ⟨Q, hQo.2.2.1⟩
    let T : {t : ℝ // p.1.time < t} :=
      ⟨p.1.time + R ^ 2 / 8, by nlinarith only [sq_pos_of_pos hR]⟩
    have hT : T.1 - p.1.time = R ^ 2 / 8 := by dsimp only [T]; ring
    have hfb := spatial_forward_derivative_bound hH hLE hd hlam hLam B hB Z₀ hR
      U hUc hUs hUe p hQi T hT m hm
    have hki := hkernel B hB Z₀.velocity R hR p T hQi.2.2.1 hT m
    have hM :=
      (spatialData_local_extension Z₀ Q hR hQo U hUc).1
    have hbound := hfb.trans (mul_le_mul_of_nonneg_left hki hM)
    have hscale : R ^ (3 * m) * R ^ (-3 * (m : ℝ)) = 1 := by
      rw [← Real.rpow_natCast R (3 * m), ← Real.rpow_add hR]
      have he : ((3 * m : ℕ) : ℝ) + -3 * (m : ℝ) = 0 := by push_cast; ring
      rw [he, Real.rpow_zero]
    rw [spatial_derivative_norm_reflection]
    calc
      _ ≤ R ^ (3 * m) * (Holder.oscillationOn U (forwardCylinder Z₀ R hR) *
          (C m * R ^ (-3 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hR.le _)
      _ = (C m * Holder.oscillationOn U (forwardCylinder Z₀ R hR)) *
          (R ^ (3 * m) * R ^ (-3 * (m : ℝ))) := by ring
      _ = C m * Holder.oscillationOn u (backwardCylinder P₀ R) := by
        rw [hscale, mul_one, spatial_oscillation_reflection P₀ hR u]

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
