module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionPointwise
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalPointValue
import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import Mathlib.Topology.TietzeExtension
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open Evolution HypoellipticAleksandrov SectionTwo Set TheoremA

variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ) (g : BoundedBorel Point)

section
open MeasureTheory Filter
open scoped Topology
/-- The source potential is zero at every invalid open-strip pole. -/
theorem reconstruction_potential_zero_outside (p : Point) (hp : p ∉ stripPast H T) :
    stripSourcePotential H K T g p = 0 := by
  by_cases ht : p.time < T
  · apply duhamelPotential_eq_zero_of_not_mem
    rw [movingDomain, mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
      mem_oneDimensionalAxisBox_iff]
    exact fun hv => hp ⟨ht, hv⟩
  · exact duhamelPotential_eq_zero_of_terminal_le K T (nativeStripSource g)
      (sectionTwoPoint p) (le_of_not_gt ht)

/-- The time barrier extends continuously to all ambient points. -/
theorem reconstruction_potential_abs_le_time (C : ℝ) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) (p : Point) :
    |stripSourcePotential H K T g p| ≤ C * max (T - p.time) 0 := by
  by_cases hp : p ∈ stripPast H T
  · let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
    rw [stripSourcePotential_eq_green H K T g e,
      max_eq_left (sub_nonneg.mpr hp.1.le)]
    exact stripPotentialOfKernel_abs_le H K T g e C hC hg
  · rw [reconstruction_potential_zero_outside H K T g p hp, abs_zero]
    exact mul_nonneg hC (le_max_right _ _)

/-- The quadratic face barrier extends continuously to all ambient points. -/
theorem reconstruction_potential_abs_le_face
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ)
    (g : BoundedBorel Point) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) (p : Point) :
    |stripSourcePotential H E.2 T g p| ≤
      C * max ((p.velocity 0 - H.lo) * (H.hi - p.velocity 0) / (2 * lam)) 0 := by
  by_cases hp : p ∈ stripPast H T
  · let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
    have hq : 0 ≤ (p.velocity 0 - H.lo) * (H.hi - p.velocity 0) / (2 * lam) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.1.le) (sub_nonneg.mpr hp.2.2.le))
        (by positivity)
    rw [stripSourcePotential_eq_green H E.2 T g e, max_eq_left hq]
    exact stripPotentialOfRealization_abs_le_quadratic hH hlam hLam A H E hE T e g C hC hg
  · rw [reconstruction_potential_zero_outside H E.2 T g p hp, abs_zero]
    exact mul_nonneg hC (le_max_right _ _)

/-- Bounded-source potentials are ambient continuous at the terminal face. -/
theorem reconstruction_potential_continuousAt_terminal (p : Point) (hp : p.time = T) :
    ContinuousAt (stripSourcePotential H K T g) p := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  have hc : Continuous (fun q : Point => C * max (T - q.time) 0) :=
    continuous_const.mul ((continuous_const.sub continuous_time).max continuous_const)
  have hb : Tendsto (fun q : Point => C * max (T - q.time) 0) (𝓝 p) (𝓝 0) := by
    simpa only [hp, sub_self, max_self, mul_zero] using! (hc.continuousAt (x := p)).tendsto
  have ht := squeeze_zero_norm (f := stripSourcePotential H K T g)
    (fun q => by simpa only [Real.norm_eq_abs] using
      reconstruction_potential_abs_le_time H K T g C hC hg q) hb
  change Tendsto (stripSourcePotential H K T g) (𝓝 p)
    (𝓝 (stripSourcePotential H K T g p))
  rw [reconstruction_potential_zero_outside H K T g p
    (fun h => (by simpa only [hp] using h.1 : T < T).false)]
  exact ht

/-- Bounded-source potentials are ambient continuous at either velocity face. -/
theorem reconstruction_potential_continuousAt_face
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (g : BoundedBorel Point)
    (p : Point) (hp : p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi) :
    ContinuousAt (stripSourcePotential H E.2 T g) p := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  have hv : Continuous (fun q : Point => q.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  have hc : Continuous (fun q : Point => C *
      max ((q.velocity 0 - H.lo) * (H.hi - q.velocity 0) / (2 * lam)) 0) :=
    continuous_const.mul
    ((((hv.sub continuous_const).mul (continuous_const.sub hv)).div_const (2 * lam)).max
      continuous_const)
  have hb : Tendsto (fun q : Point => C *
      max ((q.velocity 0 - H.lo) * (H.hi - q.velocity 0) / (2 * lam)) 0)
      (𝓝 p) (𝓝 0) := by
    rcases hp with hp | hp <;>
      simpa only [hp, sub_self, zero_mul, mul_zero, zero_div, max_self] using!
        (hc.continuousAt (x := p)).tendsto
  have ht := squeeze_zero_norm (f := stripSourcePotential H E.2 T g)
    (fun q => by simpa only [Real.norm_eq_abs] using
      reconstruction_potential_abs_le_face hH hlam hLam A H E hE T g C hC hg q) hb
  change Tendsto (stripSourcePotential H E.2 T g) (𝓝 p)
    (𝓝 (stripSourcePotential H E.2 T g p))
  have hn : p ∉ stripPast H T := by
    intro h
    rcases hp with hp | hp
    · exact (lt_irrefl _ : ¬H.lo < H.lo) (hp ▸ h.2.1)
    · exact (lt_irrefl _ : ¬H.hi < H.hi) (hp ▸ h.2.2)
  rw [reconstruction_potential_zero_outside H E.2 T g p hn]
  exact ht

/-- Actual reconstruction is continuous on the interior together with its prescribed exit. -/
theorem reconstruction_candidate_continuousOn_exit
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : Parabolic.IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (g : BoundedBorel Point)
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) :
    ContinuousOn (stripReconstructionCandidate H E.2 T phi g)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  apply hc.sub
  apply ContinuousOn.union_continuousAt (isOpen_reconstructionStrip H sMinus T)
    (reconstruction_source_potential_continuousOn hH hlam hLam A H E hE sMinus T g
      (reconstruction_source_continuousOn A H sMinus T phi hphi g hg))
  intro p hp
  rcases hp with ht | hv
  · exact reconstruction_potential_continuousAt_terminal H E.2 T g p ht.1
  · exact reconstruction_potential_continuousAt_face hH hlam hLam A H E hE T g p hv.2.2
end

section
open MeasureTheory Filter Parabolic
open scoped Topology
/-- The physical scalar operator is the native transported operator after coordinate exchange. -/
theorem reconstruction_scalar_operator_swap (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (u ∘ sectionTwoPoint) p = forwardScalarOperator a u (sectionTwoPoint p) := by
  rw [transportedForwardOperator_apply, forwardScalarOperator]
  simp only [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt,
    evolutionCoefficient, vecDot, identityDrift]
  change kineticTimeDerivative u (sectionTwoPoint p) +
      a (p.velocity 0) (p.position 0) * kineticVelocityHessian u (sectionTwoPoint p) 0 0 +
      p.position 0 * kineticPositionGradient u (sectionTwoPoint p) 0 = _
  dsimp only [sectionTwoPoint]
  ring

/-- The packed operator depends only on the function germ, including its second derivatives. -/
theorem reconstruction_transportedOperator_congr
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1)
    {u f : EvolutionVec 1 → ℝ} {x : EvolutionVec 1} (h : u =ᶠ[𝓝 x] f) :
    transportedOperator B b u x = transportedOperator B b f x := by
  have hd := h.fderiv_eq (𝕜 := ℝ)
  have hh (j : Fin 1) :
      (fun y => fderiv ℝ u y (basisV j)) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ f y (basisV j)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  unfold transportedOperator
  rw [hd]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hh j).fderiv_eq (𝕜 := ℝ)]

/-- A bounded C112 test has an actual smooth homogeneous reconstruction, with the prescribed
exit values and the literal Green integral at every strictly interior pole. -/
theorem strip_bounded_source_reconstruction
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ u : Point → ℝ,
      (∀ e : StripPole H (T : WithTop ℝ), sMinus < e.1.time →
        u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p
          ∂stripGreenOfKernel H E.2 T e) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
        (KineticPoint.equivProd 1 '' reconstructionStrip H sMinus T) ∧
      (∀ p ∈ reconstructionStrip H sMinus T, forwardScalarOperator A.a u p = 0) ∧
      ContinuousOn u (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) ∧
      EqOn u phi (reconstructionExit H sMinus T) := by
  obtain ⟨g, f, hg, hg0, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise hH hlam hLam A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hU := (isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint
  have hus :=
    hf.congr (fun x hx => heq hx)
  have huop : ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = 0 := by
    intro x hx
    have hh :=
      mem_of_superset (hU.mem_nhds hx) (fun y hy => heq hy)
    rw [reconstruction_transportedOperator_congr _ _ hh]
    exact hop x hx
  refine ⟨u, ?_, ?_, ?_,
    reconstruction_candidate_continuousOn_exit hH hlam hLam A H E hE sMinus T phi hphi hc g hg,
    stripReconstructionCandidate_eqOn_exit H E.2 sMinus T phi g⟩
  · intro e he
    have hgAE : g =ᵐ[stripGreenOfKernel H E.2 T e] fun p => -forwardScalarOperator A.a phi p := by
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
        reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
      exact hg p ⟨he.trans ht, hp⟩
    change phi e.1 - stripSourcePotential H E.2 T g e.1 = _
    rw [stripSourcePotential_eq_green H E.2 T g e]
    exact congrArg (fun z => phi e.1 - z) (integral_congr_ae hgAE)
  · let c : (ℝ × Vec 1 × Vec 1) → EvolutionVec 1 :=
      fun q => (evolutionProdCLE 1).symm (q.1, q.2.2, q.2.1)
    have hcs : ContDiff ℝ (⊤ : ℕ∞) c :=
      (evolutionProdCLE 1).symm.contDiff.comp
        (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
    have hec : (fun q => reconstructionPhysicalPoint (c q)) =
        (KineticPoint.equivProd 1).symm := by
      funext q
      simp [c, reconstructionPhysicalPoint, KineticPoint.equivProd]
    have hmaps : MapsTo c (KineticPoint.equivProd 1 '' reconstructionStrip H sMinus T) U := by
      rintro q ⟨p, hp, rfl⟩
      change reconstructionPhysicalPoint (c (KineticPoint.equivProd 1 p)) ∈
        reconstructionStrip H sMinus T
      rw [congrFun hec, Equiv.symm_apply_apply]
      exact hp
    have hh := hus.comp hcs.contDiffOn hmaps
    have heqf : (u ∘ reconstructionPhysicalPoint) ∘ c = u ∘ (KineticPoint.equivProd 1).symm := by grind
    rwa [heqf] at hh
  · intro p hp
    let x := (evolutionHomeomorph 1).symm (sectionTwoPoint p)
    have hxp : reconstructionPhysicalPoint x = p := by
      change sectionTwoPoint (evolutionHomeomorph 1 x) = p
      rw [Homeomorph.apply_symm_apply, sectionTwoPoint_involutive]
    have hx : x ∈ U := by grind
    have hsm : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hus.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hsm
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x =
        transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
          (u ∘ sectionTwoPoint) (evolutionHomeomorph 1 x) at hh
    rw [huop x hx] at hh
    rw [Homeomorph.apply_symm_apply, reconstruction_scalar_operator_swap,
      sectionTwoPoint_involutive] at hh
    exact hh.symm
end

/-- The closed exit carrier contains the whole past lateral faces and the terminal face.
The actual measure's future-time support is a separate theorem. -/
def stripClosedExit (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∪
    {p | p.time ≤ T ∧ (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}

/-- The full exit carrier is closed in physical kinetic spacetime. -/
theorem isClosed_stripClosedExit (H : Interval) (T : ℝ) : IsClosed (stripClosedExit H T) :=
  ((isClosed_eq continuous_time continuous_const).inter
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity))).union
    ((isClosed_le continuous_time continuous_const).inter
      ((isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const).union
        (isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const)))

/-- Swapping a native closed slab gives interior or prescribed exit points on any lower strip. -/
theorem reconstruction_closedSlab_mapsTo (H : Interval) {sMinus a T : ℝ}
    (ha : sMinus < a) :
    MapsTo sectionTwoPoint (movingClosedSlab (intervalDomain H) (fun _ => 0) a T)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  intro p hp
  have hv := intervalDomain_closure_bounds H (by
    simpa only [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hv⟩)
  · have htl : sMinus < p.time := ha.trans_le hp.1
    have htu := lt_of_le_of_ne hp.2.1 ht
    by_cases hl : p.position 0 = H.lo
    · exact Or.inr (Or.inr ⟨htl, htu, Or.inl hl⟩)
    · by_cases hh : p.position 0 = H.hi
      · exact Or.inr (Or.inr ⟨htl, htu, Or.inr hh⟩)
      · exact Or.inl ⟨htl, htu, lt_of_le_of_ne hv.1 (Ne.symm hl), lt_of_le_of_ne hv.2 hh⟩

/-- The native interval frontier consists of exactly the two scalar endpoints. -/
theorem reconstruction_interval_frontier_eq (H : Interval) {v : Vec 1}
    (hv : v ∈ frontier (intervalDomain H)) : v 0 = H.lo ∨ v 0 = H.hi := by
  have hb := intervalDomain_closure_bounds H (frontier_subset_closure hv)
  change v ∈ closure (intervalDomain H) ∧ v ∉ interior (intervalDomain H) at hv
  have hn := hv.2
  rw [(isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq] at hn
  by_cases hl : v 0 = H.lo
  · exact Or.inl hl
  · right
    by_contra hh
    apply hn
    apply mem_oneDimensionalAxisBox_iff.mpr
    exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hl), lt_of_le_of_ne hb.2 hh⟩

section
open MeasureTheory Filter Parabolic
open scoped Topology
/-- Bounded regular tests with ordered exit values have the same order at the actual
homogeneous reconstruction value. This uses the proved pointwise reconstruction. -/
theorem reconstruction_boundary_comparison
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (sMinus T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : Continuous phi)
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (M : ℝ) (hM : ∀ p, |phi p| ≤ M) (c : ℝ)
    (hbd : ∀ p ∈ stripClosedExit H T, phi p ≤ c) :
    phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e ≤ c := by
  obtain ⟨g, f, hg, hg0, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise hH hlam hLam A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let D := sectionTwoPoint ⁻¹' reconstructionStrip H sMinus T
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hD : IsOpen D := (isOpen_reconstructionStrip H sMinus T).preimage
    (continuous_sectionTwoPoint 1)
  have hU := (isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D) := hf.congr (fun x hx => heq hx)
  have hreg (p : Point) (hp : p ∈ D) : IsSliceRegularAt (u ∘ sectionTwoPoint) p :=
    reconstruction_slice_regular_of_contDiffOn hD hsm p hp
  have huop (p : Point) (hp : p ∈ D) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
        (u ∘ sectionTwoPoint) p = 0 := by
    let x := (evolutionHomeomorph 1).symm p
    have hx : x ∈ U := by
      change sectionTwoPoint (evolutionHomeomorph 1 x) ∈ reconstructionStrip H sMinus T
      rwa [Homeomorph.apply_symm_apply]
    have hh :=
      mem_of_superset (hU.mem_nhds hx) (fun y hy => heq hy)
    have hj : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hsm.contDiffAt ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)).of_le
        (by simp)
    have ht := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hj
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = _ at ht
    rw [reconstruction_transportedOperator_congr _ _ hh, hop x hx] at ht
    simpa only [x, Homeomorph.apply_symm_apply] using ht.symm
  let a := e.1.time
  have hactive : movingActiveSlab (intervalDomain H) (fun _ => 0) a T ⊆ D := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
      intervalDomain, mem_oneDimensionalAxisBox_iff, vecOneCoordinate,
        Interval.carrier, sectionTwoPoint]
        using hp.2.2
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  have hcand := reconstruction_candidate_continuousOn_exit hH hlam hLam A H E hE
    sMinus T phi hphi hc.continuousOn g hg
  have hcslab :=
    hcand.comp (continuous_sectionTwoPoint 1).continuousOn (reconstruction_closedSlab_mapsTo H he)
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one (a := a) (T := T)
    (u := fun p => u (sectionTwoPoint p) - c)
    ⟨M + C * (T - a) + |c|, fun p hp => by
      have hv := reconstruction_potential_abs_le_time H E.2 T g C hC hgb (sectionTwoPoint p)
      have ht := max_le
        (sub_le_sub_left hp.1 T) (sub_nonneg.mpr (WithTop.coe_lt_coe.mp e.2.1).le)
      have hb' := mul_le_mul_of_nonneg_left ht hC
      have hφ := (le_abs_self (phi (sectionTwoPoint p))).trans (hM _)
      have hw := neg_le_abs (stripSourcePotential H E.2 T g (sectionTwoPoint p))
      have hcc := neg_le_abs c
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ _
      change |stripSourcePotential H E.2 T g (sectionTwoPoint p)| ≤ C * max (T - p.time) 0 at hv
      linarith only [hv, hb', hφ, hw, hcc]⟩
    (hcslab.sub continuousOn_const)
    (fun p hp => (hreg p (hactive hp)).sub (IsSliceRegularAt.const c p))
    (fun p hp => by
      change 0 ≤ viscousTransportedOperator (evolutionCoefficient A.a) (identityDrift 1) 0
        (fun q => (u ∘ sectionTwoPoint) q - (fun _ : Point => c) q) p
      rw [viscousTransportedOperator_sub (hreg p (hactive hp)) (IsSliceRegularAt.const c p),
        viscousTransportedOperator_zero, huop p (hactive hp), viscousTransportedOperator_const]
      norm_num)
    (fun p hp hpt => by
      have hv := intervalDomain_closure_bounds H (by
        simpa only [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
      have hn : sectionTwoPoint p ∉ stripPast H T := fun hh =>
        (by simpa only [sectionTwoPoint, hpt] using hh.1 : T < T).false
      have hz := reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) hn
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ 0
      rw [hz, sub_zero]
      exact sub_nonpos.mpr (hbd _ (Or.inl ⟨hpt, hv⟩)))
    (fun p hp hpf => by
      have hf : p.position ∈ frontier (intervalDomain H) := by
        simpa only [movingDomain, translateSet_zero] using hpf
      have hv := reconstruction_interval_frontier_eq H hf
      have hn : sectionTwoPoint p ∉ stripPast H T := by
        intro h
        rcases hv with hv | hv
        · exact (lt_irrefl H.lo) (hv ▸ h.2.1)
        · exact (lt_irrefl H.hi) (hv ▸ h.2.2)
      have hz := reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) hn
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ 0
      rw [hz, sub_zero]
      exact sub_nonpos.mpr (hbd _ (Or.inr ⟨hp.2.1, hv⟩)))
  have hp : sectionTwoPoint e.1 ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T :=
    ⟨le_rfl, (WithTop.coe_lt_coe.mp e.2.1).le, subset_closure (stripPoleState H T e).2.1⟩
  have hres := sub_nonpos.mp (hmax _ hp)
  have hgAE : g =ᵐ[stripGreenOfKernel H E.2 T e] fun p => -forwardScalarOperator A.a phi p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact hg p ⟨he.trans ht, hp⟩
  change phi e.1 - stripSourcePotential H E.2 T g e.1 ≤ c at hres
  rw [stripSourcePotential_eq_green H E.2 T g e, stripPotentialOfKernel,
    integral_congr_ae hgAE] at hres
  exact hres
end

section
open MeasureTheory Parabolic
open scoped CompactlySupported Topology
/-- The physical coordinate homeomorphism associated to the native Euclidean packing. -/
def reconstructionPhysicalHomeomorph : EvolutionVec 1 ≃ₜ Point :=
  (evolutionHomeomorph 1).trans (sectionTwoHomeomorph 1)

/-- The inverse map packs physical velocity before physical position. -/
@[simp] theorem reconstructionPhysicalHomeomorph_symm_apply (p : Point) :
    reconstructionPhysicalHomeomorph.symm p = packPoint p.time p.velocity p.position := rfl

/-- Ambient smooth compact scalar functions form the exit probe vector space. -/
def exitProbeSubmodule : Submodule ℝ (EvolutionVec 1 → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun _c _f hf => ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- The physical test supplied by an ambient exit probe. -/
def exitProbePhysical (f : exitProbeSubmodule) : Point → ℝ :=
  f.1 ∘ reconstructionPhysicalHomeomorph.symm

/-- A physical probe is globally continuous and compactly supported. -/
theorem exitProbePhysical_continuous_compact (f : exitProbeSubmodule) :
    Continuous (exitProbePhysical f) ∧ HasCompactSupport (exitProbePhysical f) :=
  ⟨f.2.1.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous,
    f.2.2.comp_homeomorph reconstructionPhysicalHomeomorph.symm⟩

private theorem probe_native_smooth (f : exitProbeSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (exitProbePhysical f ∘ evolutionHomeomorph 1) := by
  have h := f.2.1.comp ((evolutionProdCLE 1).symm.contDiff.comp
    ((contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)).comp
      (evolutionProdCLE 1).contDiff))
  have heq : exitProbePhysical f ∘ evolutionHomeomorph 1 =
      (f.1 ∘ (evolutionProdCLE 1).symm) ∘
        (fun q : ℝ × Vec 1 × Vec 1 => (q.1, q.2.2, q.2.1)) ∘ evolutionProdCLE 1 := by rfl
  rwa [heq]

/-- Smooth ambient probes supply genuine global physical C112 tests. -/
theorem exitProbePhysical_isKineticC112On (f : exitProbeSubmodule) (D : Set Point)
    (hD : IsOpen D) : IsKineticC112On (exitProbePhysical f) D :=
  isKineticC112On_of_contDiffOn hD (probe_native_smooth f).contDiffOn

private theorem probe_derivative_smooth {f : EvolutionVec 1 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : EvolutionVec 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x v) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem probe_operator_formula {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) :
    transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1 =
      fun x => fderiv ℝ f.1 x basisT +
        A.a (transportedCoord 1 x 0) (diffusedCoord 1 x 0) *
          fderiv ℝ (fun y => fderiv ℝ f.1 y (basisV (0 : Fin 1))) x (basisV (0 : Fin 1)) +
        diffusedCoord 1 x 0 * fderiv ℝ f.1 x (basisZ (0 : Fin 1)) := by
  funext x
  simp only [transportedOperator, Fin.sum_univ_one, evolutionCoefficient, identityDrift, id_eq]

/-- The actual packed kinetic operator of a smooth compact probe is smooth and compact. -/
theorem exitProbe_operator_smooth_compact {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (f : exitProbeSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) ∧
    HasCompactSupport (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) := by
  have ht := probe_derivative_smooth f.2.1 basisT
  have hv := probe_derivative_smooth f.2.1 (basisV (0 : Fin 1))
  have hz := probe_derivative_smooth f.2.1 (basisZ (0 : Fin 1))
  have hh := probe_derivative_smooth hv (basisV (0 : Fin 1))
  have hvc : HasCompactSupport (fun x => fderiv ℝ f.1 x (basisV (0 : Fin 1))) :=
    f.2.2.fderiv_apply ℝ _
  have hhc := hvc.fderiv_apply ℝ (basisV (0 : Fin 1))
  have haa :=
    A.smooth.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (transportedCoord 1).contDiff).prodMk
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (diffusedCoord 1).contDiff))
  rw [probe_operator_formula A f]
  constructor
  · simpa only [Function.comp_def] using! (ht.add (haa.mul hh)).add
      (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (diffusedCoord 1).contDiff).mul hz)
  · exact ((f.2.2.fderiv_apply ℝ basisT).add hhc.mul_left).add
      (f.2.2.fderiv_apply ℝ (basisZ (0 : Fin 1))).mul_left

/-- The scalar physical operator is exactly the packed probe operator under the fixed map. -/
theorem exitProbePhysical_operator {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) (p : Point) :
    forwardScalarOperator A.a (exitProbePhysical f) p =
      transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1
        (reconstructionPhysicalHomeomorph.symm p) := by
  let x := reconstructionPhysicalHomeomorph.symm p
  have heq : (exitProbePhysical f ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 = f.1 := by
    funext y
    exact congrArg f.1 (reconstructionPhysicalHomeomorph.symm_apply_apply y)
  have hs : ContDiffAt ℝ 2 ((exitProbePhysical f ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x := by
    rw [heq]
    exact (f.2.1.of_le (by simp)).contDiffAt
  have hop := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hs
  rw [heq, reconstruction_scalar_operator_swap] at hop
  have hx : sectionTwoPoint (evolutionHomeomorph 1 x) = p :=
    reconstructionPhysicalHomeomorph.apply_symm_apply p
  rw [hx] at hop
  exact hop.symm

/-- A compact probe and its actual kinetic operator satisfy the bounded source hypotheses. -/
theorem exitProbePhysical_bounded_source {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) :
    ∃ M : ℝ, ∀ p, |exitProbePhysical f p| ≤ M ∧
      |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := by
  obtain ⟨B, hB⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  obtain ⟨C, hC⟩ := (exitProbe_operator_smooth_compact A f).2.exists_bound_of_continuous
    (exitProbe_operator_smooth_compact A f).1.continuous
  refine ⟨max B C, fun p => ⟨(hB _).trans (le_max_left _ _), ?_⟩⟩
  rw [exitProbePhysical_operator A f p]
  exact (hC _).trans (le_max_right _ _)
end

section
open MeasureTheory Topology
open scoped CompactlySupported Topology
/-- Restriction of an ambient smooth probe to the closed physical exit carrier. -/
def exitProbeCc (H : Interval) (T : ℝ) (f : exitProbeSubmodule) :
    C_c(stripClosedExit H T, ℝ) where
  toFun p := exitProbePhysical f p.1
  continuous_toFun := (exitProbePhysical_continuous_compact f).1.comp continuous_subtype_val
  hasCompactSupport' := (exitProbePhysical_continuous_compact f).2.comp_isClosedEmbedding
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal

/-- Exit restriction is a linear map on the ambient probe vector space. -/
def exitProbeCcLinear (H : Interval) (T : ℝ) :
    exitProbeSubmodule →ₗ[ℝ] C_c(stripClosedExit H T, ℝ) where
  toFun := exitProbeCc H T
  map_add' f g := by ext p; rfl
  map_smul' c f := by ext p; rfl

/-- The dense restriction family is closed under squaring. -/
theorem exitProbeCc_sq (H : Interval) (T : ℝ) (f : exitProbeSubmodule) :
    ∃ g : exitProbeSubmodule,
      exitProbeCcLinear H T g = exitProbeCcLinear H T f * exitProbeCcLinear H T f := by
  refine ⟨⟨fun x => f.1 x * f.1 x, f.2.1.mul f.2.1, f.2.2.mul_left⟩, ?_⟩
  ext p
  rfl

/-- Smooth compact ambient restrictions uniformly approximate every compact exit datum. -/
theorem exitProbeCc_dense (H : Interval) (T : ℝ) (g : C_c(stripClosedExit H T, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : exitProbeSubmodule, ∀ p, |exitProbeCcLinear H T f p - g p| ≤ ε := by
  let j : stripClosedExit H T → EvolutionVec 1 :=
    fun p => reconstructionPhysicalHomeomorph.symm p.1
  have hj := reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    g.toBoundedContinuousFunction hj
  have hK : IsCompact (j '' tsupport (g : stripClosedExit H T → ℝ)) :=
    g.hasCompactSupport.isCompact.image hj.continuous
  obtain ⟨χ, hχ, hc, -, -, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let F : C_c(EvolutionVec 1, ℝ) :=
    ⟨⟨fun x => χ x * G x, hχ.continuous.mul G.continuous⟩, hc.mul_right⟩
  have hFg (p : stripClosedExit H T) : F (j p) = g p := by
    have hh : G (j p) = g p := congrFun hG p
    by_cases hp : g p = 0
    · change χ (j p) * G (j p) = g p
      rw [hh, hp, mul_zero]
    · change χ (j p) * G (j p) = g p
      rw [hone _ ⟨p, subset_tsupport _ hp, rfl⟩, one_mul, hh]
  obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close F ε hε
  refine ⟨⟨f, hf, f.hasCompactSupport⟩, fun p => ?_⟩
  have hh := hclose (j p)
  rw [hFg p] at hh
  exact hh
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
