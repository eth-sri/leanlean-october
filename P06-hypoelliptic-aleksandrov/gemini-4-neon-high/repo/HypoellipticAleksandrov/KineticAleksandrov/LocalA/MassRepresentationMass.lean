module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationApproximationBounds
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Finset
open Filter
open scoped Topology
open Parabolic Set

section
open MeasureTheory SectionTwo Evolution TheoremA
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- The packed physical domain is precisely the swapped native domain. -/
theorem localRepresentation_native_domain (D : Set (KineticPoint d)) :
    massPhysicalPoint ⁻¹' D = evolutionHomeomorph d ⁻¹' (sectionTwoPoint '' D) := by
  ext x
  constructor
  · intro hx
    exact ⟨massPhysicalPoint x, hx, rfl⟩
  · rintro ⟨P, hP, hEq⟩
    have hp : massPhysicalPoint x = P := congrArg sectionTwoPoint hEq.symm
    change massPhysicalPoint x ∈ D
    rw [hp]
    exact hP

/-- A bounded classical residual is canceled by its literal signed source potential. -/
theorem localRepresentation_source_correction
    (a T : ℝ) (haT : a < T) (u : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (localStrip a T v₀ R))
    (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (he : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u P = F P)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ P ∈ localStrip a T v₀ R, |F P| ≤ M) :
    let E := fun P => u P + ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F P
    ContDiffOn ℝ (⊤ : ℕ∞) (E ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R) ∧
    (∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) E P = 0) ∧
    ContinuousOn E (localClosedStrip a T v₀ R) ∧
    EqOn E u (localTrace a T v₀ R) := by
  dsimp only
  let D := localStrip a T v₀ R
  let D' := sectionTwoPoint '' D
  let W := ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F
  let E := fun P => u P + W P
  have hD : IsOpen D := isOpen_localStrip a T v₀ R
  have hD' := (sectionTwoHomeomorph d).isOpenMap _ hD
  obtain ⟨hWc, hWtr, _hWb⟩ := ballSourcePotential_bounded_traces hH hLE hd hlam hLam
    B hB v₀ hR a T M haT hM F hF hb
  have hw := ballSourcePotential_weak hH hLE hd hlam hLam B hB v₀ hR a T haT
    F hF ⟨M, hb⟩
  have hwn := (isWeakTransportedSolution_comp_iff _ _ _ _ _).2 hw
  rw [← localRepresentation_native_domain D] at hwn
  change IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
    (massPhysicalPoint ⁻¹' D) (W ∘ massPhysicalPoint)
    (fun x => -F (massPhysicalPoint x)) at hwn
  have hun := localRepresentation_classical_weak B hB hD u hu
  have hun' : IsWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      (massPhysicalPoint ⁻¹' D) (u ∘ massPhysicalPoint) (F ∘ massPhysicalPoint) := by
    refine ⟨hun.1, ?_⟩
    intro ψ hψ hcompact hs
    exact (hun.2 ψ hψ hcompact hs).trans
      (setIntegral_congr_fun (hD.preimage continuous_massPhysicalPoint).measurableSet
        (fun x hx => by simp only [Function.comp_apply, he _ hx]))
  have hcancel := localRepresentation_weak_cancel (zIndependentCoefficient B)
    (identityDrift d) (sectionTwoCoefficient_fullBounds lam Lam B hB).1
    (identityDrift_smooth d) (massPhysicalPoint ⁻¹' D)
    (u ∘ massPhysicalPoint) (W ∘ massPhysicalPoint) (F ∘ massPhysicalPoint) hun' hwn
  rw [localRepresentation_native_domain D] at hcancel
  have hEk : IsKineticWeakTransportedSolution (zIndependentCoefficient B) (identityDrift d)
      D' (E ∘ sectionTwoPoint) (fun _ => 0) :=
    (isWeakTransportedSolution_comp_iff _ _ _ _ _).1 hcancel
  have hEc : ContinuousOn E (localClosedStrip a T v₀ R) := hc.add hWc
  have hEsc : ContinuousOn (E ∘ sectionTwoPoint) D' :=
    (hEc.mono (localStrip_subset_closed a T v₀ R)).comp
      (continuous_sectionTwoPoint d).continuousOn (by
        rintro Q ⟨P, hP, rfl⟩
        exact hP)
  obtain ⟨hEsn, hEon⟩ := boundary_continuous_weak_smooth hH B hB D' hD'
    (E ∘ sectionTwoPoint) (fun _ => 0) hEsc hEk contDiffOn_const
  have hEsp := boundary_native_smooth_to_physical D E hEsn
  refine ⟨hEsp, ?_, hEc, ?_⟩
  · intro P hP
    let x := (evolutionHomeomorph d).symm (sectionTwoPoint P)
    have hx : x ∈ evolutionHomeomorph d ⁻¹' D' := by
      change evolutionHomeomorph d x ∈ D'
      rw [Homeomorph.apply_symm_apply]
      exact ⟨P, hP, rfl⟩
    have h := hEon x hx
    have hs : ContDiffAt ℝ 2 ((E ∘ sectionTwoPoint) ∘ evolutionHomeomorph d) x :=
      (hEsn.contDiffAt
        ((hD'.preimage (evolutionHomeomorph d).continuous).mem_nhds hx)).of_le (by simp)
    rw [transportedOperator_comp hs] at h
    dsimp only [x] at h
    rw [Homeomorph.apply_symm_apply] at h
    rw [forwardKineticOperator_eq_lop_identity B E]
    exact h
  · intro P hP
    change u P + W P = u P
    exact congrArg (fun t => u P + t) (hWtr P hP) |>.trans (add_zero _)

/-- The exit formula for bounded classical solutions with a bounded measurable residual. -/
theorem localRepresentation_bounded_source_formula
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (u : KineticPoint d → ℝ)
    (hu : IsKineticC112On u (localStrip P.1.time T.1 v₀ R))
    (hc : ContinuousOn u (localClosedStrip P.1.time T.1 v₀ R))
    (hub : ∃ L : ℝ, ∀ Q ∈ localClosedStrip P.1.time T.1 v₀ R, |u Q| ≤ L)
    (F : KineticPoint d → ℝ) (hF : Measurable F)
    (he : ∀ Q ∈ localStrip P.1.time T.1 v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u Q = F Q)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ Q ∈ localStrip P.1.time T.1 v₀ R, |F Q| ≤ M) :
    u P.1 + ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 F P.1 =
      ∫ Q, u Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T := by
  let W := ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 F
  let E := fun Q => u Q + W Q
  obtain ⟨hEs, hEe, hEc, hEtr⟩ := localRepresentation_source_correction
    hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 T.2 u hu hc F hF he M hM hb
  obtain ⟨hWc, _hWtr, hWb⟩ := ballSourcePotential_bounded_traces hH hLE hd hlam hLam
    B hB v₀ hR P.1.time T.1 M T.2 hM F hF hb
  have hWbound : ∀ Q ∈ localClosedStrip P.1.time T.1 v₀ R,
      |W Q| ≤ M * (T.1 - P.1.time) := by
    have hopen : ∀ Q ∈ localStrip P.1.time T.1 v₀ R,
        |W Q| ≤ M * (T.1 - P.1.time) := by
      intro Q hQ
      exact (hWb Q hQ).trans (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (sub_le_sub_left hQ.1.le T.1)) hM)
    have hcl := le_on_closure hopen
      (by rw [closure_localStrip T.2]; exact hWc.abs) continuousOn_const
    intro Q hQ
    exact hcl (by rwa [closure_localStrip T.2])
  obtain ⟨L, hL⟩ := hub
  have hEb : ∃ L' : ℝ, ∀ Q ∈ localClosedStrip P.1.time T.1 v₀ R, |E Q| ≤ L' := by
    refine ⟨L + M * (T.1 - P.1.time), fun Q hQ => ?_⟩
    exact (abs_add_le (u Q) (W Q)).trans (add_le_add (hL Q hQ) (hWbound Q hQ))
  have hEr :=
    isKineticC112On_of_contDiffOn (isOpen_localStrip P.1.time T.1 v₀ R)
      (boundary_physical_smooth_to_native hEs)
  have hid := ballExit_represents hH hLE hd hlam hLam B hB v₀ hR P T E hEc hEr hEb hEe
  refine hid.trans (integral_congr_ae ?_)
  filter_upwards [ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T] with Q hQ
  exact hEtr hQ
end

section
variable {d : ℕ}

/-- The position cutoff uses the cylinder's actual free-transport frame. -/
def localPositionCutoff (Z₀ : KineticPoint d) (χ : Vec d → ℝ)
    (P : KineticPoint d) : ℝ := χ (relativePosition Z₀ P)

/-- The local solution multiplied by a position cutoff, with no extension assumption. -/
def localCutoffSolution (Z₀ : KineticPoint d) (χ : Vec d → ℝ)
    (u : KineticPoint d → ℝ) (P : KineticPoint d) : ℝ := localPositionCutoff Z₀ χ P * u P

/-- Free-transport relative position is smooth on the physical product carrier. -/
theorem contDiff_relativePosition_native (Z₀ : KineticPoint d) :
    ContDiff ℝ (⊤ : ℕ∞)
      (relativePosition Z₀ ∘ (KineticPoint.equivProd d).symm) :=
  (contDiff_snd.fst.sub contDiff_const).sub
    ((contDiff_fst.sub contDiff_const).smul contDiff_const)

/-- A smooth position cutoff is smooth in physical product coordinates. -/
theorem contDiff_localPositionCutoff (Z₀ : KineticPoint d)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (localPositionCutoff Z₀ χ ∘ (KineticPoint.equivProd d).symm) :=
  hχ.comp (contDiff_relativePosition_native Z₀)

/-- Strict position membership and closed velocity membership give outer closure membership. -/
theorem local_closed_strip_mem_outer (Z₀ Q : KineticPoint d)
    {R a T : ℝ} (hR : 0 < R) (ha : Z₀.time ≤ a) (hT : T ≤ Z₀.time + R ^ 2)
    (hQ : Q ∈ localClosedStrip a T Z₀.velocity R)
    (hx : relativePosition Z₀ Q ∈ euclideanBall 0 (R ^ 3)) :
    Q ∈ closure (forwardCylinder Z₀ R hR) := by
  rw [comparison_closure_forwardCylinder_eq]
  refine ⟨⟨ha.trans hQ.1, hQ.2.1.trans hT⟩,
    euclideanBall_subset_euclideanClosedBall _ _ hx, ?_⟩
  change vecNormSq (Q.velocity - Z₀.velocity - 0) ≤ R ^ 2
  have hv := (closure_minimal (euclideanBall_subset_euclideanClosedBall _ _)
    (isClosed_euclideanClosedBall Z₀.velocity R)) hQ.2.2
  change vecNormSq (Q.velocity - Z₀.velocity) ≤ R ^ 2 at hv
  simpa only [sub_zero] using hv

/-- The cutoff solution is smooth inside the whole velocity strip. -/
theorem localCutoffSolution_contDiffOn (Z₀ : KineticPoint d)
    {R a T : ℝ} (hR : 0 < R) (ha : Z₀.time < a) (hT : T < Z₀.time + R ^ 2)
    (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' forwardCylinder Z₀ R hR))
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : tsupport χ ⊆ euclideanBall 0 (R ^ 3)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (localCutoffSolution Z₀ χ u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T Z₀.velocity R) := by
  rintro q ⟨P, hP, rfl⟩
  by_cases hx : relativePosition Z₀ P ∈ tsupport χ
  · have hp : P ∈ forwardCylinder Z₀ R hR :=
      ⟨ha.trans hP.1, hP.2.1.trans hT, hP.2.2, hs hx⟩
    have hopen :=
      (KineticPoint.homeomorphProd d).isOpenMap _ (isOpen_forwardCylinder Z₀ R hR)
    exact ((contDiff_localPositionCutoff Z₀ hχ).contDiffAt.mul
      (hu.contDiffAt (hopen.mem_nhds ⟨P, hp, rfl⟩))).contDiffWithinAt
  · have he : χ =ᶠ[𝓝 (relativePosition Z₀ P)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hrel := (contDiff_relativePosition_native Z₀).continuous.continuousAt
      (x := (KineticPoint.equivProd d) P)
    have hz : (localCutoffSolution Z₀ χ u ∘ (KineticPoint.equivProd d).symm) =ᶠ[
        𝓝 ((KineticPoint.equivProd d) P)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hrel.eventually he] with q hq
      change χ (relativePosition Z₀ ((KineticPoint.equivProd d).symm q)) *
        u ((KineticPoint.equivProd d).symm q) = 0
      change χ (relativePosition Z₀ ((KineticPoint.equivProd d).symm q)) = 0 at hq
      rw [hq, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt

/-- The original closed-cylinder continuity gives closed-strip continuity after cutoff. -/
theorem localCutoffSolution_continuousOn (Z₀ : KineticPoint d)
    {R a T : ℝ} (hR : 0 < R) (ha : Z₀.time ≤ a) (hT : T ≤ Z₀.time + R ^ 2)
    (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (χ : Vec d → ℝ) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ euclideanBall 0 (R ^ 3)) :
    ContinuousOn (localCutoffSolution Z₀ χ u) (localClosedStrip a T Z₀.velocity R) := by
  have hrel : Continuous (relativePosition Z₀) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  intro P hP
  by_cases hx : relativePosition Z₀ P ∈ tsupport χ
  · have hp := local_closed_strip_mem_outer Z₀ P hR ha hT hP (hs hx)
    have hmem : closure (forwardCylinder Z₀ R hR) ∈
        𝓝[localClosedStrip a T Z₀.velocity R] P := by
      have hpos := hrel.continuousAt.preimage_mem_nhds
        ((isOpen_euclideanBall 0 (R ^ 3)).mem_nhds (hs hx))
      apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hpos)
        self_mem_nhdsWithin)
      intro Q hQ
      exact local_closed_strip_mem_outer Z₀ Q hR ha hT hQ.2 hQ.1
    exact (hχ.comp hrel).continuousAt.continuousWithinAt.mul
      ((hu P hp).mono_of_mem_nhdsWithin hmem)
  · have he : χ =ᶠ[𝓝 (relativePosition Z₀ P)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hz : localCutoffSolution Z₀ χ u =ᶠ[𝓝 P] (fun _ => (0 : ℝ)) := by
      filter_upwards [hrel.continuousAt.eventually he] with Q hQ
      change χ (relativePosition Z₀ Q) * u Q = 0
      change χ (relativePosition Z₀ Q) = 0 at hQ
      rw [hQ, zero_mul]
    exact (continuousAt_const.congr_of_eventuallyEq hz).continuousWithinAt

/-- A cutoff with zero position germ has zero classical operator, even for arbitrary data. -/
theorem localCutoffSolution_operator_zero (Z₀ P : KineticPoint d)
    (A : FullKineticCoefficient d) (χ : Vec d → ℝ) (u : KineticPoint d → ℝ)
    (hx : relativePosition Z₀ P ∉ tsupport χ) :
    forwardKineticOperator A (localCutoffSolution Z₀ χ u) P = 0 := by
  have he :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hpoint :=
    image_eq_zero_of_notMem_tsupport hx
  have htime : (fun t => localCutoffSolution Z₀ χ u ⟨t, P.position, P.velocity⟩) =ᶠ[
      𝓝 P.time] (fun _ => (0 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => P.position - Z₀.position -
        (t - Z₀.time) • Z₀.velocity) :=
      continuous_const.sub ((continuous_id.sub continuous_const).smul continuous_const)
    filter_upwards [hc.continuousAt.eventually he] with t ht
    change χ (P.position - Z₀.position - (t - Z₀.time) • Z₀.velocity) = 0 at ht
    change χ (P.position - Z₀.position - (t - Z₀.time) • Z₀.velocity) *
      u ⟨t, P.position, P.velocity⟩ = 0
    rw [ht, zero_mul]
  have hpos : (fun x => localCutoffSolution Z₀ χ u ⟨P.time, x, P.velocity⟩) =ᶠ[
      𝓝 P.position] (fun _ => (0 : ℝ)) := by
    have hc : Continuous (fun x : Vec d => x - Z₀.position -
        (P.time - Z₀.time) • Z₀.velocity) :=
      (continuous_id.sub continuous_const).sub continuous_const
    filter_upwards [hc.continuousAt.eventually he] with x hx'
    change χ (x - Z₀.position - (P.time - Z₀.time) • Z₀.velocity) = 0 at hx'
    change χ (x - Z₀.position - (P.time - Z₀.time) • Z₀.velocity) *
      u ⟨P.time, x, P.velocity⟩ = 0
    rw [hx', zero_mul]
  have ht : kineticTimeDerivative (localCutoffSolution Z₀ χ u) P = 0 := by
    exact htime.deriv_eq.trans (deriv_const _ _)
  have hg : kineticPositionGradient (localCutoffSolution Z₀ χ u) P = 0 := by
    ext i
    change fderiv ℝ (fun x => localCutoffSolution Z₀ χ u ⟨P.time, x, P.velocity⟩)
      P.position (basisVec i) = 0
    rw [hpos.fderiv_eq]
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (hasFDerivAt_const (0 : ℝ) P.position).fderiv
  have hvel : (fun v => localCutoffSolution Z₀ χ u ⟨P.time, P.position, v⟩) =
      (fun _ => (0 : ℝ)) := by
    funext v
    change χ (relativePosition Z₀ P) * u ⟨P.time, P.position, v⟩ = 0
    rw [hpoint, zero_mul]
  have hh : kineticVelocityHessian (localCutoffSolution Z₀ χ u) P = 0 := by
    rw [kineticVelocityHessian_eq_sliceHessian, hvel]
    have hgrad : (fun y : Vec d => classicalGradient (fun _ => (0 : ℝ)) y) =
        (fun _ => (0 : Vec d)) := by
      funext y
      ext k
      rw [classicalGradient_apply, fderiv_const_apply]
      rfl
    ext i j
    change fderiv ℝ (fun y => classicalGradient (fun _ => (0 : ℝ)) y)
      P.velocity (basisVec i) j = 0
    rw [hgrad, fderiv_const_apply]
    rfl
  rw [forwardKineticOperator_apply, ht, hg, hh]
  simp only [vecDot, Pi.zero_apply, mul_zero, sum_const_zero,
    matrixContraction, add_zero, Matrix.zero_apply]

/-- Multiplication by a smooth time-position function creates only a transport defect. -/
theorem forward_operator_position_multiplier
    (A : FullKineticCoefficient d) (η : TimeVelocity d → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {u : KineticPoint d → ℝ} {D : Set (KineticPoint d)}
    (hu : IsKineticC112On u D) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (fun Q => η (Q.time, Q.position) * u Q) P =
      η (P.time, P.position) * forwardKineticOperator A u P +
        (scalarTimeDerivative η (P.time, P.position) +
          vecDot P.velocity (scalarSpatialGradient η (P.time, P.position))) * u P := by
  have hηt : DifferentiableAt ℝ (fun t => η (t, P.position)) P.time :=
    (hη.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num) |>.differentiableAt
  have hηx : DifferentiableAt ℝ (fun x => η (P.time, x)) P.position :=
    (hη.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by norm_num) |>.differentiableAt
  have hut := hu.timeSlice_differentiableAt hP
  have hux := (hu.positionSlice_contDiffAt hP).differentiableAt (by norm_num)
  have ht : kineticTimeDerivative (fun Q => η (Q.time, Q.position) * u Q) P =
      scalarTimeDerivative η (P.time, P.position) * u P +
        η (P.time, P.position) * kineticTimeDerivative u P := deriv_mul hηt hut
  have hx : kineticPositionGradient (fun Q => η (Q.time, Q.position) * u Q) P =
      η (P.time, P.position) • kineticPositionGradient u P +
        u P • scalarSpatialGradient η (P.time, P.position) := by
    ext i
    change fderiv ℝ ((fun x => η (P.time, x)) * fun x => u ⟨P.time, x, P.velocity⟩)
      P.position (basisVec i) = _
    rw [fderiv_mul hηx hux]
    simp only [add_apply, smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, kineticPositionGradient,
      scalarSpatialGradient, classicalGradient_apply]
  have hv : kineticVelocityHessian (fun Q => η (Q.time, Q.position) * u Q) P =
      η (P.time, P.position) • kineticVelocityHessian u P := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_const_mul _ (hu.velocitySlice_contDiffAt hP)
  rw [forwardKineticOperator_apply, ht, hx, hv, matrixContraction_smul_right,
    forwardKineticOperator_apply]
  simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    sum_add_distrib]
  have ha : (∑ i, P.velocity i *
      (η (P.time, P.position) * kineticPositionGradient u P i)) =
      η (P.time, P.position) * ∑ i, P.velocity i * kineticPositionGradient u P i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hb : (∑ i, P.velocity i *
      (u P * scalarSpatialGradient η (P.time, P.position) i)) =
      u P * ∑ i, P.velocity i * scalarSpatialGradient η (P.time, P.position) i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [ha, hb]
  ring

/-- The multiplier on the literal time-position carrier. -/
def localPositionMultiplier (Z₀ : KineticPoint d) (χ : Vec d → ℝ)
    (z : TimeVelocity d) : ℝ := χ (z.2 - Z₀.position - (z.1 - Z₀.time) • Z₀.velocity)

/-- The free-transport defect is the cutoff differential applied to relative velocity. -/
def localCutoffTransport (Z₀ : KineticPoint d) (χ : Vec d → ℝ)
    (P : KineticPoint d) : ℝ :=
  fderiv ℝ χ (relativePosition Z₀ P) (P.velocity - Z₀.velocity)

/-- The time-position multiplier is globally smooth. -/
theorem contDiff_localPositionMultiplier (Z₀ : KineticPoint d)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ContDiff ℝ (⊤ : ℕ∞) (localPositionMultiplier Z₀ χ) :=
  hχ.comp ((contDiff_snd.sub contDiff_const).sub
    ((contDiff_fst.sub contDiff_const).smul contDiff_const))

/-- The cutoff transport defect is continuous on the full physical carrier. -/
theorem continuous_localCutoffTransport (Z₀ : KineticPoint d)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Continuous (localCutoffTransport Z₀ χ) := by
  have hrel : Continuous (relativePosition Z₀) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  exact ((hχ.continuous_fderiv (by simp)).comp hrel).clm_apply
    (continuous_velocity.sub continuous_const)

/-- Outside the cutoff support there is no transport defect. -/
theorem localCutoffTransport_zero (Z₀ P : KineticPoint d)
    (χ : Vec d → ℝ) (hx : relativePosition Z₀ P ∉ tsupport χ) :
    localCutoffTransport Z₀ χ P = 0 := by
  rw [localCutoffTransport, fderiv_of_notMem_tsupport ℝ hx, zero_apply]

/-- The two coordinate transport terms equal the differential on relative velocity. -/
theorem localPositionMultiplier_transport (Z₀ P : KineticPoint d)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    scalarTimeDerivative (localPositionMultiplier Z₀ χ) (P.time, P.position) +
      vecDot P.velocity
        (scalarSpatialGradient (localPositionMultiplier Z₀ χ) (P.time, P.position)) =
      localCutoffTransport Z₀ χ P := by
  have hd := hχ.differentiable (by norm_num)
  have ht : HasDerivAt
      (fun t : ℝ => P.position - Z₀.position - (t - Z₀.time) • Z₀.velocity)
      (-Z₀.velocity) P.time := by
    convert (hasDerivAt_const P.time (P.position - Z₀.position)).sub
      (((hasDerivAt_id P.time).sub_const Z₀.time).smul_const Z₀.velocity) using 1
    · funext t
      rfl
    · simp only [zero_sub, one_smul]
  have htime := (hd (relativePosition Z₀ P)).hasFDerivAt.comp_hasDerivAt P.time ht
  have hspace := (hd (relativePosition Z₀ P)).hasFDerivAt.comp P.position
    (((hasFDerivAt_id P.position).sub_const Z₀.position).sub_const
      ((P.time - Z₀.time) • Z₀.velocity))
  have hte : scalarTimeDerivative (localPositionMultiplier Z₀ χ) (P.time, P.position) =
      fderiv ℝ χ (relativePosition Z₀ P) (-Z₀.velocity) := htime.deriv
  have hxe : scalarSpatialGradient (localPositionMultiplier Z₀ χ) (P.time, P.position) =
      classicalGradient χ (relativePosition Z₀ P) := by
    ext i
    change fderiv ℝ (fun x => χ (x - Z₀.position -
      (P.time - Z₀.time) • Z₀.velocity)) P.position (basisVec i) = _
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, classicalGradient_apply] using
      congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hspace.fderiv
  rw [hte, hxe, vecDot_comm]
  change fderiv ℝ χ (relativePosition Z₀ P) (-Z₀.velocity) +
    vecDot (fun i => fderiv ℝ χ (relativePosition Z₀ P) (basisVec i))
      P.velocity = _
  rw [← ContinuousLinearMap.apply_eq_vecDot_basisValues]
  simp only [localCutoffTransport, map_neg, map_sub]
  ring

/-- The exact local cutoff residual, at a point where the original solution is classical. -/
theorem localCutoffSolution_operator (Z₀ : KineticPoint d)
    (A : FullKineticCoefficient d) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {u : KineticPoint d → ℝ} {D : Set (KineticPoint d)}
    (hu : IsKineticC112On u D) {P : KineticPoint d} (hP : P ∈ D) :
    forwardKineticOperator A (localCutoffSolution Z₀ χ u) P =
      localPositionCutoff Z₀ χ P * forwardKineticOperator A u P +
        localCutoffTransport Z₀ χ P * u P := by
  have h := forward_operator_position_multiplier A (localPositionMultiplier Z₀ χ)
    (contDiff_localPositionMultiplier Z₀ hχ) hu hP
  rw [localPositionMultiplier_transport Z₀ P hχ] at h
  exact h

/-- A continuous multiplier supported inside the position face preserves closed-strip continuity. -/
theorem localRepresentation_supported_mul_continuousOn (Z₀ : KineticPoint d)
    {R a T : ℝ} (hR : 0 < R) (ha : Z₀.time ≤ a) (hT : T ≤ Z₀.time + R ^ 2)
    (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (χ : Vec d → ℝ) (hs : tsupport χ ⊆ euclideanBall 0 (R ^ 3))
    (f : KineticPoint d → ℝ) (hf : Continuous f)
    (hz : ∀ Q, relativePosition Z₀ Q ∉ tsupport χ → f Q = 0) :
    ContinuousOn (fun Q => f Q * u Q) (localClosedStrip a T Z₀.velocity R) := by
  have hrel : Continuous (relativePosition Z₀) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  intro P hP
  by_cases hx : relativePosition Z₀ P ∈ tsupport χ
  · have hp := local_closed_strip_mem_outer Z₀ P hR ha hT hP (hs hx)
    have hmem : closure (forwardCylinder Z₀ R hR) ∈
        𝓝[localClosedStrip a T Z₀.velocity R] P := by
      have hpos := hrel.continuousAt.preimage_mem_nhds
        ((isOpen_euclideanBall 0 (R ^ 3)).mem_nhds (hs hx))
      apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hpos)
        self_mem_nhdsWithin)
      intro Q hQ
      exact local_closed_strip_mem_outer Z₀ Q hR ha hT hQ.2 hQ.1
    exact hf.continuousAt.continuousWithinAt.mul
      ((hu P hp).mono_of_mem_nhdsWithin hmem)
  · have hzero : (fun Q => f Q * u Q) =ᶠ[𝓝 P] (fun _ => (0 : ℝ)) := by
      have hmem := hrel.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)
      filter_upwards [hmem] with Q hQ
      rw [hz Q hQ, zero_mul]
    exact (continuousAt_const.congr_of_eventuallyEq hzero).continuousWithinAt

/-- Compact outer-cylinder data bound every position-supported strip multiplier. -/
theorem localRepresentation_supported_mul_bounded (Z₀ : KineticPoint d)
    {R a T : ℝ} (hR : 0 < R) (ha : Z₀.time ≤ a) (hT : T ≤ Z₀.time + R ^ 2)
    (u : KineticPoint d → ℝ)
    (hu : ContinuousOn u (closure (forwardCylinder Z₀ R hR)))
    (χ : Vec d → ℝ) (hs : tsupport χ ⊆ euclideanBall 0 (R ^ 3))
    (f : KineticPoint d → ℝ) (hf : Continuous f)
    (hz : ∀ Q, relativePosition Z₀ Q ∉ tsupport χ → f Q = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Q ∈ localClosedStrip a T Z₀.velocity R, |f Q * u Q| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closure_forwardCylinder Z₀ R hR).bddAbove_image
    (hf.continuousOn.mul hu).abs
  refine ⟨max M 0, le_max_right _ _, fun Q hQ => ?_⟩
  by_cases hx : relativePosition Z₀ Q ∈ tsupport χ
  · exact (hM ⟨Q, local_closed_strip_mem_outer Z₀ Q hR ha hT hQ (hs hx), rfl⟩).trans
      (le_max_left _ _)
  · rw [hz Q hx, zero_mul, abs_zero]
    exact le_max_right _ _

/-- A continuous strip residual has a measurable literal zero extension. -/
theorem localRepresentation_indicator_measurable (a T : ℝ)
    (v₀ : Vec d) (R : ℝ) (F : KineticPoint d → ℝ)
    (hF : ContinuousOn F (localStrip a T v₀ R)) :
    Measurable ((localStrip a T v₀ R).indicator F) := by
  classical
  exact hF.measurable_piecewise continuousOn_const (measurableSet_localStrip a T v₀ R)

end

section
open MeasureTheory SectionTwo TheoremA Evolution
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- The actual ambient exit measure has mass one, by representation of the constant solution. -/
theorem ballExitRaw_mass :
    ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T univ = 1 := by
  have hs : IsKineticC112On (fun _ : KineticPoint d => (1 : ℝ))
      (localStrip P.1.time T.1 v₀ R) :=
    isKineticC112On_of_contDiffOn (isOpen_localStrip _ _ _ _)
      contDiffOn_const
  have he : ∀ Q ∈ localStrip P.1.time T.1 v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B)
        (fun _ : KineticPoint d => (1 : ℝ)) Q = 0 := by
    intro Q _
    have hg : (fun v : Vec d => classicalGradient (fun _ => (1 : ℝ)) v) =
        fun _ => 0 := funext (classicalGradient_const 1)
    have hv : kineticVelocityHessian (fun _ : KineticPoint d => (1 : ℝ)) Q = 0 := by
      unfold kineticVelocityHessian
      change (fun i j =>
        (fderiv ℝ (fun v => classicalGradient (fun _ => (1 : ℝ)) v)
          Q.velocity (basisVec i)) j) = 0
      rw [hg]
      have hf : fderiv ℝ (fun _ : Vec d => (0 : Vec d)) Q.velocity = 0 :=
        congrFun (fderiv_const (0 : Vec d)) Q.velocity
      rw [hf]
      rfl
    rw [forwardKineticOperator_apply, hv, matrixContraction_zero_right]
    simp [kineticTimeDerivative, kineticPositionGradient, vecDot]
  have hi := ballExit_represents hH hLE hd hlam hLam B hB v₀ hR P T
    (fun _ => (1 : ℝ)) continuousOn_const hs
    ⟨1, fun _ _ => by simp⟩ he
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at hi
  exact (ENNReal.toReal_eq_one_iff _).mp hi.symm

/-- Centering preserves the unit mass of the actual exit measure. -/
theorem ballExit_mass :
    ballExit hH hLE hd hlam hLam B hB v₀ hR P T univ = 1 := by
  unfold ballExit
  rw [Measure.map_apply (continuous_exitCoordinates _ _).measurable
    MeasurableSet.univ, preimage_univ]
  exact ballExitRaw_mass hH hLE hd hlam hLam B hB v₀ hR P T
end

end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
