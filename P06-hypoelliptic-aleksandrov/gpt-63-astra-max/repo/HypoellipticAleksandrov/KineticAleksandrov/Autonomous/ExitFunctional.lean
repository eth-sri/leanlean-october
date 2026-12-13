module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionPointwise
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsRegularity
import Mathlib.Topology.TietzeExtension

/-! # Continuous boundary values for the actual homogeneous reconstruction -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov Filter
open SectionTwo TheoremA Evolution
open scoped Topology

/-- The source potential is zero at every invalid open-strip pole. -/
theorem reconstruction_potential_zero_outside H
    K T
    g p (hp : p ∉ stripPast H T) :
    stripSourcePotential H K T g p = 0 := by
  by_cases ht : p.time < T
  · apply duhamelPotential_eq_zero_of_not_mem
    rw [movingDomain, PDE.mem_translateSet_iff_sub_mem, sub_zero, intervalDomain,
      PDE.mem_oneDimensionalAxisBox_iff]
    exact fun hv => hp ⟨ht, hv⟩
  · exact duhamelPotential_eq_zero_of_terminal_le K T (nativeStripSource g)
      (sectionTwoPoint p) (le_of_not_gt ht)

/-- The time barrier extends continuously to all ambient points. -/
theorem reconstruction_potential_abs_le_time H
    K T
    g C (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) p :
    |stripSourcePotential H K T g p| ≤ C * max (T - p.time) 0 := by
  by_cases hp : p ∈ stripPast H T
  · let e : StripPole H T := ⟨p, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
    rw [stripSourcePotential_eq_green H K T g e,
      max_eq_left (sub_nonneg.mpr hp.1.le)]
    have hb := norm_integral_le_of_norm_le_const (f := (g : Point → ℝ))
      (μ := stripGreenOfKernel H K T e)
      (Eventually.of_forall hg)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa [Measure.real, ENNReal.toReal_ofReal (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (stripGreenOfKernel_finite_time_mass H K T e)
  · rw [reconstruction_potential_zero_outside H K T g p hp, abs_zero]
    bound

/-- The quadratic face barrier extends continuously to all ambient points. -/
theorem reconstruction_potential_abs_le_face
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T
    g C (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) p :
    |stripSourcePotential H E.2 T g p| ≤
      C * max ((p.velocity 0 - H.lo) * (H.hi - p.velocity 0) / (2 * lam)) 0 := by
  by_cases hp : p ∈ stripPast H T
  · let e : StripPole H T := ⟨p, WithTop.coe_lt_coe.mpr hp.1, hp.2⟩
    rw [stripSourcePotential_eq_green H E.2 T g e, max_eq_left
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.1.le) (sub_nonneg.mpr hp.2.2.le))
        (by positivity))]
    refine (norm_integral_le_of_norm_le_const (f := (g : Point → ℝ)) (C := C)
      (μ := stripGreenOfKernel H E.2 T e)
      (Eventually.of_forall hg)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (stripGreenOfRealization_quadratic_mass hlam hLam A H E hE T e)).trans_eq
      (ENNReal.toReal_ofReal
        (div_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2.1.le) (sub_nonneg.mpr e.2.2.2.le))
          (by positivity)))
  · rw [reconstruction_potential_zero_outside H E.2 T g p hp, abs_zero]
    bound

/-- Bounded-source potentials are ambient continuous at the terminal face. -/
theorem reconstruction_potential_continuousAt_terminal H
    K T
    g p (hp : p.time = T) :
    ContinuousAt (stripSourcePotential H K T g) p := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  have hc : Continuous (fun q : Point => C * max (T - q.time) 0) :=
    continuous_const.mul ((continuous_const.sub continuous_time).max continuous_const)
  have ht := squeeze_zero_norm (f := stripSourcePotential H K T g)
    (reconstruction_potential_abs_le_time H K T g C hC hg) (by
        simpa only [hp, sub_self, max_self, mul_zero] using! (hc.continuousAt (x := p)).tendsto)
  change Tendsto (stripSourcePotential H K T g) (𝓝 p)
    _
  rw [reconstruction_potential_zero_outside H K T g p
    (fun h => (by simpa [hp] using h.1 : T < T).false)]
  exact ht

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hlam hLam

/-- Bounded-source potentials are ambient continuous at either velocity face. -/
theorem reconstruction_potential_continuousAt_face H E
    (hE : IsStripEvolution A H E) T g
    p (hp : p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi) :
    ContinuousAt (stripSourcePotential H E.2 T g) p := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  have hv : Continuous (fun q : Point => q.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  have hc : Continuous (fun q : Point => C *
      max ((q.velocity 0 - H.lo) * (H.hi - q.velocity 0) / (2 * lam)) 0) :=
    continuous_const.mul
    ((((hv.sub continuous_const).mul (continuous_const.sub hv)).div_const (2 * lam)).max
      continuous_const)
  have ht := squeeze_zero_norm (f := stripSourcePotential H E.2 T g)
    (fun q => reconstruction_potential_abs_le_face hlam hLam A H E hE T g C hC hg q) (by
        rcases hp with hp | hp <;>
          simpa only [hp, sub_self, zero_mul, mul_zero, zero_div, max_self] using!
            (hc.continuousAt (x := p)).tendsto)
  change Tendsto (stripSourcePotential H E.2 T g) (𝓝 p)
    (𝓝 (stripSourcePotential H E.2 T g p))
  have hn : p ∉ stripPast H T := by
    intro h
    rcases hp with hp | hp
    · exact (lt_irrefl _) (hp ▸ h.2.1)
    · exact (lt_irrefl _) (hp ▸ h.2.2)
  rw [reconstruction_potential_zero_outside H E.2 T g p hn]
  exact ht

/-- Actual reconstruction is continuous on the interior together with its prescribed exit. -/
theorem reconstruction_candidate_continuousOn_exit H E
    (hE : IsStripEvolution A H E) sMinus T (phi : Point → ℝ)
    (hphi : Parabolic.IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    g
    (hg : ∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) :
    ContinuousOn (stripReconstructionCandidate H E.2 T phi g)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  apply hc.sub
  apply ContinuousOn.union_continuousAt (isOpen_reconstructionStrip H sMinus T)
    (reconstruction_source_potential_continuousOn hlam hLam A H E hE sMinus T g
      (reconstruction_source_continuousOn A H sMinus T phi hphi g hg))
  intro p hp
  rcases hp with ht | hv
  · exact reconstruction_potential_continuousAt_terminal H E.2 T g p ht.1
  · exact reconstruction_potential_continuousAt_face hlam hLam A H E hE T g p hv.2.2

end

open Parabolic

/-! # Actual bounded-source homogeneous reconstruction on a finite strip -/

/-- The physical scalar operator is the native transported operator after coordinate exchange. -/
theorem reconstruction_scalar_operator_swap a (u : Point → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (u ∘ sectionTwoPoint) p = forwardScalarOperator a u (sectionTwoPoint p) := by
  rw [transportedForwardOperator_apply, forwardScalarOperator]
  simp [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt, evolutionCoefficient,
    PDE.vecDot, identityDrift]
  change kineticTimeDerivative u (sectionTwoPoint p) +
      a (p.velocity 0) (p.position 0) * kineticVelocityHessian u (sectionTwoPoint p) 0 0 +
      p.position 0 * kineticPositionGradient u (sectionTwoPoint p) 0 = _
  dsimp only [sectionTwoPoint]
  ring

/-- The packed operator depends only on the function germ, including its second derivatives. -/
theorem reconstruction_transportedOperator_congr
    (B : FullKineticCoefficient 1) b
    {u f} {x} (h : u =ᶠ[𝓝 x] f) :
    transportedOperator B b u x = transportedOperator B b f x := by
  have hh (j : Fin 1) :
      (fderiv ℝ u · (basisV j)) =ᶠ[𝓝 x]
        (fderiv ℝ f · (basisV j)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  unfold transportedOperator
  rw [h.fderiv_eq (𝕜 := ℝ)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hh j).fderiv_eq]

/-- A bounded C112 test has an actual smooth homogeneous reconstruction, with the prescribed
exit values and the literal Green integral at every strictly interior pole. -/
theorem strip_bounded_source_reconstruction
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) sMinus T (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ u : Point → ℝ,
      (∀ e, sMinus < e.1.time →
        u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p
          ∂stripGreenOfKernel H E.2 T e) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
        (KineticPoint.equivProd 1 '' reconstructionStrip H sMinus T) ∧
      (∀ p ∈ reconstructionStrip H sMinus T, forwardScalarOperator A.a u p = 0) ∧
      ContinuousOn u (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) ∧
      EqOn u phi (reconstructionExit H sMinus T) := by
  obtain ⟨g, f, hg, hg0, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise hlam hLam A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hU := (isOpen_reconstructionStrip H sMinus T).preimage
    continuous_reconstructionPhysicalPoint
  have hus :=
    hf.congr (fun x hx => heq hx)
  have huop : ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = 0 := by
    intro x hx
    rw [reconstruction_transportedOperator_congr _ _
      (Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => heq hy))]
    exact hop x hx
  refine ⟨u, ?_, ?_, ?_,
    reconstruction_candidate_continuousOn_exit hlam hLam A H E hE sMinus T phi hphi hc g hg,
    by
      intro p hp
      have hz : stripSourcePotential H E.2 T g p = 0 := by
        rcases hp with ht | hv
        · exact duhamelPotential_eq_zero_of_terminal_le E.2 T (nativeStripSource g)
            (sectionTwoPoint p) ht.1.ge
        · apply duhamelPotential_eq_zero_of_not_mem E.2 T (nativeStripSource g)
            (sectionTwoPoint p)
          rw [movingDomain, PDE.mem_translateSet_iff_sub_mem, sub_zero]
          rw [intervalDomain, PDE.mem_oneDimensionalAxisBox_iff]
          change p.velocity 0 ∉ Set.Ioo H.lo H.hi
          rcases hv.2.2 with hl | hh
          · simp [*]
          · simp [*]
      change phi p - stripSourcePotential H E.2 T g p = phi p
      rw [hz, sub_zero]⟩
  · intro e he
    change phi e.1 - stripSourcePotential H E.2 T g e.1 = _
    rw [stripSourcePotential_eq_green]
    refine congrArg (phi e.1 - ·) (integral_congr_ae ?_)
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact hg p ⟨he.trans ht, hp⟩
  · let c : ℝ × PDE.Vec 1 × PDE.Vec 1 → EvolutionVec 1 :=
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
      assumption
    have hh := hus.comp hcs.contDiffOn hmaps
    have heqf : (u ∘ reconstructionPhysicalPoint) ∘ c = u ∘ (KineticPoint.equivProd 1).symm := by
      grind
    rwa [heqf] at hh
  · intro p hp
    let x := (evolutionHomeomorph 1).symm (sectionTwoPoint p)
    have hxp : reconstructionPhysicalPoint x = p := by
      change sectionTwoPoint (evolutionHomeomorph 1 x) = p
      rw [Homeomorph.apply_symm_apply, sectionTwoPoint_involutive]
    have hx : x ∈ U := by
      change reconstructionPhysicalPoint x ∈ reconstructionStrip H sMinus T
      rwa [hxp]
    have hsm : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hus.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hh := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hsm
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x =
        _ at hh
    rw [huop x hx] at hh
    rw [Homeomorph.apply_symm_apply, reconstruction_scalar_operator_swap,
      sectionTwoPoint_involutive] at hh
    exact hh.symm

/-! # The closed terminal/lateral boundary used for Riesz representation -/

/-- The closed exit carrier contains the whole past lateral faces and the terminal face.
The actual measure's future-time support is a separate theorem. -/
def stripClosedExit (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∪
    {p | p.time ≤ T ∧ (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}

/-- The full exit carrier is closed in physical kinetic spacetime. -/
theorem isClosed_stripClosedExit H T : IsClosed (stripClosedExit H T) :=
  ((isClosed_eq continuous_time continuous_const).inter
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity))).union
    ((isClosed_le continuous_time continuous_const).inter
      ((isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const).union
        (isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const)))

/-- Swapping a native closed slab gives interior or prescribed exit points on any lower strip. -/
theorem reconstruction_closedSlab_mapsTo H {sMinus a T}
    (ha : sMinus < a) :
    MapsTo sectionTwoPoint (movingClosedSlab (intervalDomain H) (fun _ => 0) a T)
      (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T) := by
  intro p hp
  have hv := intervalDomain_closure_bounds H (by
    simpa [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hv⟩)
  · have htl := ha.trans_le hp.1
    have htu := lt_of_le_of_ne hp.2.1 ht
    by_cases hl : p.position 0 = H.lo
    · exact Or.inr (Or.inr ⟨htl, htu, Or.inl hl⟩)
    · by_cases hh : p.position 0 = H.hi
      · exact Or.inr (Or.inr ⟨htl, htu, Or.inr hh⟩)
      · exact Or.inl ⟨htl, htu, lt_of_le_of_ne hv.1 (Ne.symm hl), lt_of_le_of_ne hv.2 hh⟩

/-- The native interval frontier consists of exactly the two scalar endpoints. -/
theorem reconstruction_interval_frontier_eq H {v}
    (hv : v ∈ frontier (intervalDomain H)) : v 0 = H.lo ∨ v 0 = H.hi := by
  have hb := intervalDomain_closure_bounds H (frontier_subset_closure hv)
  have hn := hv.2
  rw [(isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq] at hn
  by_cases hl : v 0 = H.lo
  · exact Or.inl hl
  · right
    by_contra hh
    apply hn
    apply PDE.mem_oneDimensionalAxisBox_iff.mpr
    exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hl), lt_of_le_of_ne hb.2 hh⟩

/-! # Boundary comparison for actual homogeneous Green reconstructions -/

/-- Bounded regular tests with ordered exit values have the same order at the actual
homogeneous reconstruction value. This uses the proved pointwise reconstruction. -/
theorem reconstruction_boundary_comparison
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) sMinus T e
    (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : Continuous phi)
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    M (hM : ∀ p, |phi p| ≤ M) c
    (hbd : ∀ p ∈ stripClosedExit H T, phi p ≤ c) :
    phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e ≤ c := by
  obtain ⟨g, f, hg, hg0, hf, heq, hop⟩ :=
    exists_reconstruction_smooth_pointwise hlam hLam A H E hE sMinus T phi hphi hb
  let u := stripReconstructionCandidate H E.2 T phi g
  let D := sectionTwoPoint ⁻¹' reconstructionStrip H sMinus T
  let U := reconstructionPhysicalPoint ⁻¹' reconstructionStrip H sMinus T
  have hD := (isOpen_reconstructionStrip H sMinus T).preimage
    (continuous_sectionTwoPoint 1)
  have hsm := hf.congr (fun x hx => heq hx)
  have hreg p hp : IsSliceRegularAt (u ∘ sectionTwoPoint) p :=
    reconstruction_slice_regular_of_contDiffOn hD hsm p hp
  have huop (p : Point) (hp : p ∈ D) := by
    let x := (evolutionHomeomorph 1).symm p
    have hx : x ∈ U := by
      change sectionTwoPoint (evolutionHomeomorph 1 x) ∈ reconstructionStrip H sMinus T
      rwa [Homeomorph.apply_symm_apply]
    have hj : ContDiffAt ℝ 2 ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x :=
      (hsm.contDiffAt ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)).of_le
        (by simp)
    have ht := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hj
    change transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
      (u ∘ reconstructionPhysicalPoint) x = _ at ht
    rw [reconstruction_transportedOperator_congr _ _
      (Filter.mem_of_superset (((isOpen_reconstructionStrip H sMinus T).preimage
        continuous_reconstructionPhysicalPoint).mem_nhds hx) (fun y hy => heq hy)), hop x hx] at ht
    simpa only [x, Homeomorph.apply_symm_apply] using ht.symm
  let a := e.1.time
  have hactive : movingActiveSlab (intervalDomain H) (fun _ => 0) a T ⊆ D := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa only [mem_movingDomain_iff, PDE.mem_translateSet_iff_sub_mem, sub_zero,
      intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        Interval.carrier, sectionTwoPoint]
        using hp.2.2
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  have hcslab :=
    (reconstruction_candidate_continuousOn_exit hlam hLam A H E hE
      sMinus T phi hphi hc.continuousOn g hg).comp (continuous_sectionTwoPoint 1).continuousOn (reconstruction_closedSlab_mapsTo H he)
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one (a := a) (T := T)
    (u := fun p => u (sectionTwoPoint p) - c)
    ⟨M + C * (T - a) + |c|, fun p hp => by
      have hv := reconstruction_potential_abs_le_time H E.2 T g C hC hgb (sectionTwoPoint p)
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ _
      change |stripSourcePotential H E.2 T g (sectionTwoPoint p)| ≤ C * max (T - p.time) 0 at hv
      linarith only [hv, mul_le_mul_of_nonneg_left (max_le
        (sub_le_sub_left hp.1 T) (sub_nonneg.mpr (WithTop.coe_lt_coe.mp e.2.1).le)) hC, (le_abs_self (phi (sectionTwoPoint p))).trans (hM _), neg_le_abs (stripSourcePotential H E.2 T g (sectionTwoPoint p)), neg_le_abs c]⟩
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
      have hz := reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) (fun hh =>
        (by simpa [sectionTwoPoint, hpt] using hh.1 : T < T).false)
      change phi (sectionTwoPoint p) - stripSourcePotential H E.2 T g (sectionTwoPoint p) - c ≤ 0
      rw [hz, sub_zero]
      exact sub_nonpos.mpr (hbd _ (Or.inl ⟨hpt, hv⟩)))
    (fun p hp hpf => by
      have hv := reconstruction_interval_frontier_eq H (by
        simpa [movingDomain] using hpf)
      have hz := reconstruction_potential_zero_outside H E.2 T g (sectionTwoPoint p) (by
        intro h
        rcases hv with hv | hv
        · exact (lt_irrefl H.lo) (hv ▸ h.2.1)
        · exact (lt_irrefl H.hi) (hv ▸ h.2.2))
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
  rw [stripSourcePotential_eq_green, stripPotentialOfKernel,
    integral_congr_ae hgAE] at hres
  exact hres

open scoped CompactlySupported

/-! # Smooth ambient exit probes and their actual compact kinetic sources -/

/-- The physical coordinate homeomorphism associated to the native Euclidean packing. -/
def reconstructionPhysicalHomeomorph : EvolutionVec 1 ≃ₜ Point :=
  (evolutionHomeomorph 1).trans (sectionTwoHomeomorph 1)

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
theorem exitProbePhysical_continuous_compact f :
    Continuous (exitProbePhysical f) ∧ HasCompactSupport (exitProbePhysical f) :=
  ⟨f.2.1.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous,
    f.2.2.comp_homeomorph reconstructionPhysicalHomeomorph.symm⟩

private theorem probe_native_smooth f :
    ContDiff ℝ (⊤ : ℕ∞) (exitProbePhysical f ∘ evolutionHomeomorph 1) := by
  have h := f.2.1.comp ((evolutionProdCLE 1).symm.contDiff.comp
    ((contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)).comp
      (evolutionProdCLE 1).contDiff))
  exact h

/-- Smooth ambient probes supply genuine global physical C112 tests. -/
theorem exitProbePhysical_isKineticC112On f (D : Set Point)
    (hD : IsOpen D) : IsKineticC112On (exitProbePhysical f) D :=
  isKineticC112On_of_contDiffOn hD (probe_native_smooth f).contDiffOn

private theorem probe_derivative_smooth {f : EvolutionVec 1 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) v :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x v) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (f : exitProbeSubmodule)

private theorem probe_operator_formula :
    transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1 =
      fun x => fderiv ℝ f.1 x basisT +
        A.a (transportedCoord 1 x 0) (diffusedCoord 1 x 0) *
          fderiv ℝ (fun y => fderiv ℝ f.1 y (basisV 0)) x (basisV 0) +
        diffusedCoord 1 x 0 * fderiv ℝ f.1 x (basisZ 0) := by
  funext x
  simp [transportedOperator, evolutionCoefficient, identityDrift]

/-- The actual packed kinetic operator of a smooth compact probe is smooth and compact. -/
theorem exitProbe_operator_smooth_compact :
    ContDiff ℝ (⊤ : ℕ∞) (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) ∧
    HasCompactSupport (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) := by
  have ht := probe_derivative_smooth f.2.1 basisT
  have hz := probe_derivative_smooth f.2.1 (basisZ 0)
  have hh := probe_derivative_smooth (probe_derivative_smooth f.2.1 (basisV 0)) (basisV 0)
  have haa :=
    A.smooth.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (transportedCoord 1).contDiff).prodMk
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (diffusedCoord 1).contDiff))
  rw [probe_operator_formula]
  constructor
  · fun_prop
  · exact ((f.2.2.fderiv_apply ℝ basisT).add ((f.2.2.fderiv_apply ℝ _).fderiv_apply ℝ (basisV 0)).mul_left).add
      (f.2.2.fderiv_apply ℝ (basisZ 0)).mul_left

/-- The scalar physical operator is exactly the packed probe operator under the fixed map. -/
theorem exitProbePhysical_operator p :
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
theorem exitProbePhysical_bounded_source :
    ∃ M, ∀ p, |exitProbePhysical f p| ≤ M ∧
      |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := by
  obtain ⟨B, hB⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  obtain ⟨C, hC⟩ := (exitProbe_operator_smooth_compact A f).2.exists_bound_of_continuous
    (exitProbe_operator_smooth_compact A f).1.continuous
  refine ⟨max B C, fun p => ⟨(hB _).trans (le_max_left _ _), ?_⟩⟩
  rw [exitProbePhysical_operator]
  exact (hC _).trans (le_max_right _ _)

end

/-! # Linear homogeneous values of smooth exit probes -/

section
variable {lam Lam : ℝ}

/-- The actual scalar kinetic source of a probe, as bounded Borel data. -/
def exitProbeOperatorDatum (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) : BoundedBorel Point :=
  ⟨forwardScalarOperator A.a (exitProbePhysical f), by
    have hm := (exitProbe_operator_smooth_compact A f).1.continuous.measurable.comp
      reconstructionPhysicalHomeomorph.symm.continuous.measurable
    have heq : forwardScalarOperator A.a (exitProbePhysical f) =
        transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1 ∘
          reconstructionPhysicalHomeomorph.symm := funext (exitProbePhysical_operator A f)
    rw [heq]
    exact hm, by
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    exact ⟨max M 0, le_max_right _ _, fun p => (hM p).2.trans (le_max_left _ _)⟩⟩

/-- The homogeneous value is the actual test value plus its actual kinetic-source integral. -/
def exitProbeValue (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (f : exitProbeSubmodule) : ℝ :=
  exitProbePhysical f e.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
    ∂stripGreenOfKernel H E.2 T e

section
variable (A : SmoothAutonomous lam Lam)

private theorem probe_operator_add
    f g :
    forwardScalarOperator A.a (exitProbePhysical (f + g)) =
      fun p => forwardScalarOperator A.a (exitProbePhysical f) p +
        forwardScalarOperator A.a (exitProbePhysical g) p := by
  funext p
  have h := comparison_forwardOperator_add
    (exitProbePhysical_isKineticC112On f univ isOpen_univ)
    (exitProbePhysical_isKineticC112On g univ isOpen_univ) (autonomousCoefficient A.a) (mem_univ p)
  simp only [forwardOperator_autonomous] at h
  exact h

private theorem probe_operator_smul
    c f :
    forwardScalarOperator A.a (exitProbePhysical (c • f)) =
      fun p => c * forwardScalarOperator A.a (exitProbePhysical f) p := by
  funext p
  have h := comparison_forwardOperator_const_mul
    (exitProbePhysical_isKineticC112On f univ isOpen_univ) c (autonomousCoefficient A.a)
      (mem_univ p)
  simp only [forwardOperator_autonomous] at h
  exact h

end

/-- Homogeneous probe values form a linear functional before boundary restriction. -/
def exitProbeValueLinear (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    exitProbeSubmodule →ₗ[ℝ] ℝ where
  toFun := exitProbeValue A H E T e
  map_add' f g := by
    unfold exitProbeValue
    rw [probe_operator_add]
    have hf : Integrable (forwardScalarOperator A.a (exitProbePhysical f))
        (stripGreenOfKernel H E.2 T e) :=
      stripGreen_integrable_boundedBorel H E.2 T e (exitProbeOperatorDatum A f)
    have hg : Integrable (forwardScalarOperator A.a (exitProbePhysical g))
        (stripGreenOfKernel H E.2 T e) :=
      stripGreen_integrable_boundedBorel H E.2 T e (exitProbeOperatorDatum A g)
    rw [integral_add hf hg]
    change exitProbePhysical f e.1 + exitProbePhysical g e.1 + _ = _
    ring
  map_smul' c f := by
    unfold exitProbeValue
    rw [probe_operator_smul, integral_const_mul]
    change c * exitProbePhysical f e.1 + _ = c * _
    ring

/-- Boundary order bounds the actual homogeneous value of each smooth compact probe. -/
theorem exitProbeValue_le_of_boundary (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T e
    f c
    (hbd : ∀ p ∈ stripClosedExit H T, exitProbePhysical f p ≤ c) :
    exitProbeValue A H E T e f ≤ c := by
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have h := reconstruction_boundary_comparison hlam hLam A H E hE
    (e.1.time - 1) T e (by linarith) (exitProbePhysical f)
    (exitProbePhysical_isKineticC112On f _ (isOpen_reconstructionStrip H _ T))
    (exitProbePhysical_continuous_compact f).1
    ⟨M, fun p _ => hM p⟩ M (fun p => (hM p).1) c hbd
  simpa [exitProbeValue, integral_neg, sub_neg_eq_add] using h

end

open Topology

/-! # Uniform density of smooth ambient restrictions on the closed exit carrier -/

section
variable (H : Interval) (T : ℝ)

/-- Restriction of an ambient smooth probe to the closed physical exit carrier. -/
def exitProbeCc (f : exitProbeSubmodule) :
    C_c(stripClosedExit H T, ℝ) where
  toFun p := exitProbePhysical f p.1
  continuous_toFun := (exitProbePhysical_continuous_compact f).1.comp continuous_subtype_val
  hasCompactSupport' := (exitProbePhysical_continuous_compact f).2.comp_isClosedEmbedding
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal

/-- Exit restriction is a linear map on the ambient probe vector space. -/
def exitProbeCcLinear :
    exitProbeSubmodule →ₗ[ℝ] C_c(stripClosedExit H T, ℝ) where
  toFun := exitProbeCc H T
  map_add' f g := by ext p; rfl
  map_smul' c f := by ext p; rfl

/-- The dense restriction family is closed under squaring. -/
theorem exitProbeCc_sq f :
    ∃ g,
      exitProbeCcLinear H T g = exitProbeCcLinear H T f * exitProbeCcLinear H T f := by
  refine ⟨⟨fun x => f.1 x * f.1 x, f.2.1.mul f.2.1, f.2.2.mul_left⟩, ?_⟩
  ext p
  rfl

/-- Smooth compact ambient restrictions uniformly approximate every compact exit datum. -/
theorem exitProbeCc_dense (g : C_c(stripClosedExit H T, ℝ))
    ε (hε : 0 < ε) :
    ∃ f, ∀ p, |exitProbeCcLinear H T f p - g p| ≤ ε := by
  let j : stripClosedExit H T → EvolutionVec 1 :=
    fun p => reconstructionPhysicalHomeomorph.symm p.1
  have hj : IsClosedEmbedding j := reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    g.toBoundedContinuousFunction hj
  obtain ⟨χ, hχ, hc, -, -, hone⟩ :=
    HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff (g.hasCompactSupport.isCompact.image hj.continuous) isOpen_univ (subset_univ _)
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
  rw [hFg] at hh
  exact hh

end

/-! # The unique positive contraction functional on the closed exit carrier -/

section
variable {lam Lam : ℝ}

section
variable (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval)
  (E : StripEvolution H) (hE : IsStripEvolution A H E)
include hlam hLam hE

/-- The actual homogeneous probe value is bounded by its boundary supremum. -/
theorem exitProbeValueLinear_bound T e
    f c (_hc : 0 ≤ c)
    (hbd : ∀ p, |exitProbeCcLinear H T f p| ≤ c) :
    |exitProbeValueLinear A H E T e f| ≤ c := by
  have hu := exitProbeValue_le_of_boundary hlam hLam A H E hE T e f c
    (fun p hp => (le_abs_self _).trans (hbd ⟨p, hp⟩))
  have hn := exitProbeValue_le_of_boundary hlam hLam A H E hE T e (-f) c
    (fun p hp => (neg_le_abs _).trans (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = _ at heq
  rw [heq] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hu⟩

/-- Nonnegative exit probes have nonnegative actual homogeneous values. -/
theorem exitProbeValueLinear_nonneg T e
    f (hbd : ∀ p, 0 ≤ exitProbeCcLinear H T f p) :
    0 ≤ exitProbeValueLinear A H E T e f := by
  have hn := exitProbeValue_le_of_boundary hlam hLam A H E hE T e (-f) 0
    (fun p hp => neg_nonpos.mpr (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = _ at heq
  rw [heq] at hn
  exact neg_nonpos.mp hn

/-- The actual homogeneous values extend to exactly one positive contraction functional
on all compactly supported continuous exit data. -/
theorem existsUnique_stripBoundaryFunctional T e :
    ∃! ℓ : C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c →
        (∀ p, |f p| ≤ c) → |ℓ f| ≤ c) ∧
      ∀ f, ℓ (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f := by
  obtain ⟨ℓ, hbd, hagree⟩ := exists_positive_extension_of_dense (exitProbeCcLinear H T)
    (exitProbeValueLinear A H E T e)
    (exitProbeValueLinear_bound hlam hLam A H E hE T e)
    (exitProbeValueLinear_nonneg hlam hLam A H E hE T e)
    (exitProbeCc_sq H T) (exitProbeCc_dense H T)
  refine ⟨ℓ, ⟨hbd, hagree⟩, fun k hk => ?_⟩
  exact PositiveLinearMap.ext (fun f => LinearMap.congr_fun
    (eq_of_bounded_of_dense (exitProbeCcLinear H T) k.toLinearMap ℓ.toLinearMap
      hk.1 hbd (fun f => (hk.2 f).trans (hagree f).symm) (exitProbeCc_dense H T)) f)

end

/-- The strip boundary functional is chosen only from its proved unique characterization. -/
def stripBoundaryFunctional (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ :=
  (existsUnique_stripBoundaryFunctional hlam hLam A H E hE T e).exists.choose

/-- Full contraction and smooth-probe characterization of the unique boundary functional. -/
theorem stripBoundaryFunctional_spec hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e :
    (∀ f c, 0 ≤ c → (∀ p, |f p| ≤ c) →
      |stripBoundaryFunctional hlam hLam A H E hE T e f| ≤ c) ∧
    ∀ f, stripBoundaryFunctional hlam hLam A H E hE T e
      (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f :=
  (existsUnique_stripBoundaryFunctional hlam hLam A H E hE T e).exists.choose_spec

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
