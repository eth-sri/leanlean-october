module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.GreenTestExtensionSpatialTail
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EarlyExit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionApproximation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)

section
open Parabolic SectionTwo TheoremA Evolution
/-- A bounded homogeneous solution is approximated at its pole by actual compact exit
integrals, with a proved exponentially vanishing spatial-tail error. -/
theorem reconstruction_homogeneous_probe_error (lower T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (he : lower < e.1.time) (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (hop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ M)
    (R eps : ℝ) (heps : 0 < eps) :
    ∃ F : exitProbeSubmodule,
      (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
      (∀ p ∈ reconstructionClosedSlab H e.1.time T, |p.position 0| ≤ R →
        |exitProbePhysical F p - u p| ≤ eps) ∧
      |u e.1 - ∫ p, exitProbePhysical F p ∂stripExitOfRealization hH hlam hLam A H E hE T e| ≤
        eps + (2 * M + eps) * Real.exp (-R) *
          reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1) := by
  have hT := WithTop.coe_lt_coe.mp e.2.1
  obtain ⟨F, hFb, hclose⟩ := exists_reconstruction_smooth_trace_probe H e.1.time T hT u
    (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H he)) M hM hb R eps heps
  have hFc := (exitProbePhysical_continuous_compact F).1
  have hFr := exitProbePhysical_isKineticC112On F (reconstructionStrip H lower T)
    (isOpen_reconstructionStrip H lower T)
  obtain ⟨C, hC⟩ := exitProbePhysical_bounded_source A F
  have hFs : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H lower T,
      |exitProbePhysical F p| ≤ M ∧ |forwardScalarOperator A.a (exitProbePhysical F) p| ≤ M :=
    ⟨C, fun p _ => hC p⟩
  obtain ⟨v, hvform, hvs, hvop, hvc, hvexit⟩ := strip_bounded_source_reconstruction
    hH hlam hLam A H E hE lower T (exitProbePhysical F) hFr hFc.continuousOn hFs
  obtain ⟨Mv, _, hvb⟩ := reconstruction_uniform_bound H E A lower T e he
    (exitProbePhysical F) v hFr hFs hvform hvc
  let k := (2 * M + eps) * Real.exp (-R)
  let q := fun p => k * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p
  have hk : 0 ≤ k := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hqn (p : Point) : 0 ≤ q p := mul_nonneg hk
    (mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hqc : Continuous q := continuous_const.mul (reconstructionSpatialBarrier_continuous _ _)
  have hqr (p : Point) : IsSliceRegularAt q p :=
    (reconstructionSpatialBarrier_regular _ _ p).const_mul k
  have hqo (p : Point) (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ 0 :=
    reconstructionSpatialBarrier_scaled_operator A H T k hk p hp
  have hbd (p : Point) (hp : p ∈ stripClosedExit H T) (ht : e.1.time ≤ p.time) :
      |u p - v p| ≤ eps + q (sectionTwoPoint p) := by
    have hslab : p ∈ reconstructionClosedSlab H e.1.time T := by
      rcases hp with hp | hp
      · exact ⟨ht, hp.1.le, hp.2⟩
      · refine ⟨ht, hp.1, ?_⟩
        rcases hp.2 with hv | hv <;> rw [hv]
        · exact ⟨le_rfl, H.ordered.le⟩
        · exact ⟨H.ordered.le, le_rfl⟩
    have hexit : p ∈ reconstructionExit H lower T := by
      rcases hp with hp | hp
      · exact Or.inl hp
      · by_cases hpt : p.time = T
        · exact Or.inl ⟨hpt, hslab.2.2⟩
        · exact Or.inr ⟨he.trans_le ht, lt_of_le_of_ne hp.1 hpt, hp.2⟩
    rw [hvexit hexit]
    by_cases hx : |p.position 0| ≤ R
    · have hh := hclose p hslab hx
      rw [abs_sub_comm] at hh
      exact hh.trans (le_add_of_nonneg_right (hqn _))
    · have hh := (abs_sub _ _).trans (add_le_add (hb p hslab) (hFb p))
      have htail := reconstructionSpatialBarrier_tail H T R (2 * M + eps)
        (by linarith) (sectionTwoPoint p) hslab.2.1 (not_le.mp hx).le
      change 2 * M + eps ≤ q (sectionTwoPoint p) at htail
      exact hh.trans ((by linarith : M + (M + eps) ≤ 2 * M + eps).trans
        (htail.trans (le_add_of_nonneg_left heps.le)))
  have hupper := reconstruction_homogeneous_gap_le_barrier hlam A H lower T e he
    u v hu hvs hop hvop hc hvc M Mv hb hvb eps q hqc hqr hqn hqo
    (fun p hp ht => (le_abs_self _).trans (hbd p hp ht))
  have hlower := reconstruction_homogeneous_gap_le_barrier hlam A H lower T e he
    v u hvs hu hvop hop hvc hc Mv M hvb hb eps q hqc hqr hqn hqo
    (fun p hp ht => by
      have hh := hbd p hp ht
      rw [abs_sub_comm] at hh
      exact (le_abs_self _).trans hh)
  have hval : v e.1 = ∫ p, exitProbePhysical F p
      ∂stripExitOfRealization hH hlam hLam A H E hE T e := by
    have hh := hvform e he
    rw [integral_neg] at hh
    have hi := stripExitOfRealization_probe_integral hH hlam hLam A H E hE T e F
    unfold exitProbeValue at hi
    linarith
  refine ⟨F, hFb, hclose, ?_⟩
  rw [← hval]
  exact abs_le.mpr ⟨by linarith, hupper⟩
end

section
open Filter Parabolic SectionTwo TheoremA Evolution
open scoped Topology
/-- The uniquely characterized actual exit measure represents every bounded homogeneous
solution with the prescribed continuous future traces. -/
theorem reconstruction_homogeneous_exit_representation (lower T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (he : lower < e.1.time) (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (hop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ M) :
    u e.1 = ∫ p, u p ∂stripExitOfRealization hH hlam hLam A H E hE T e := by
  obtain ⟨M, hM, hb⟩ := hb
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    simp only [one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose F hFb hclose herr using fun n : ℕ => reconstruction_homogeneous_probe_error
    hH hlam hLam A H E hE lower T e he u hu hop hc M hM hb ((n : ℝ) + 1) (r n) (hr n)
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  have hΩ := stripExitOfRealization_ae_closed_future hH hlam hLam A H E hE T e
  have hlim : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop (𝓝 (∫ p, u p ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + 1)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Filter.Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs]
        exact (hFb n p).trans (add_le_add (le_refl M) (hr1 n)))
    · filter_upwards [hΩ] with p hp
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      have hnr := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds heps)
      have hnx := tendsto_natCast_atTop_atTop.eventually_ge_atTop (|p.position 0| : ℝ)
      filter_upwards [hnr, hnx] with n hn hx
      rw [Real.dist_eq]
      exact (hclose n p hp (hx.trans (by linarith))).trans_lt hn
  let Q := reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1)
  let b (n : ℕ) := r n + (2 * M + r n) * Real.exp (-((n : ℝ) + 1)) * Q
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop))
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, zero_mul, add_zero] using
      hr0.add (((tendsto_const_nhds.add hr0).mul hexp).mul_const Q)
  have hpole : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop (𝓝 (u e.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [hb0.eventually (gt_mem_nhds heps)] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (herr n).trans_lt hn
  exact tendsto_nhds_unique hpole hlim
end

section
open Filter Parabolic SectionTwo TheoremA Evolution
/-- The original bounded C112 class has the full actual identity at every strictly interior
starting time, with no extra regularity or boundary-solution premise. -/
theorem strip_identity_C112_of_realization (sMinus T : ℝ) (_hT : sMinus < T)
    (e : StripPole H (T : WithTop ℝ)) (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hH hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  obtain ⟨u, hform, hu, hop, huc, hexit⟩ := strip_bounded_source_reconstruction
    hH hlam hLam A H E hE sMinus T phi hphi hc hb
  have hub := reconstruction_uniform_bound H E A sMinus T e he phi u hphi hb hform huc
  have hrep := reconstruction_homogeneous_exit_representation hH hlam hLam A H E hE
    sMinus T e he u hu hop huc hub
  have hclosed : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      p ∈ stripClosedExit H T := by
    rw [ae_iff]
    exact stripExitOfRealization_compl_closedExit hH hlam hLam A H E hE T e
  have hAE : u =ᵐ[stripExitOfRealization hH hlam hLam A H E hE T e] phi := by
    filter_upwards [hclosed,
      stripExitOfRealization_ae_closed_future hH hlam hLam A H E hE T e] with p hp ht
    apply hexit
    rcases hp with hp | hp
    · exact Or.inl hp
    · by_cases hpt : p.time = T
      · exact Or.inl ⟨hpt, ht.2.2⟩
      · exact Or.inr ⟨he.trans_le ht.1, lt_of_le_of_ne hp.1 hpt, hp.2⟩
  rw [integral_congr_ae hAE] at hrep
  have hh := hform e he
  rw [integral_neg] at hh
  linarith

/-- The canonical autonomous families satisfy the full C112 identity at an interior pole. -/
theorem strip_identity_C112
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (sMinus T : ℝ) (hT : sMinus < T)
    (e : StripPole H (T : WithTop ℝ)) (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExit hH hLE hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen hH hLE hlam hLam A H T e :=
  strip_identity_C112_of_realization hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) sMinus T hT e he phi hphi hc hb
end

section
open SectionTwo TheoremA Evolution
/-- Global physical smoothness transfers to the fixed packed Euclidean carrier. -/
theorem reconstruction_raw_smooth_to_packed (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm)) :
    ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph) := by
  let c : EvolutionVec 1 → ℝ × PDE.Vec 1 × PDE.Vec 1 := fun x =>
    ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
    (evolutionProdCLE 1).contDiff.fst.prodMk
      ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst)
  exact hphi.comp hc

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H (T : WithTop ℝ))

/-- The source's canonical bounded smooth identity in raw physical coordinates. -/
theorem strip_identity_bounded_smooth (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm))
    (hb : ∃ M : ℝ, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExit hH hLE hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen hH hLE hlam hLam A H T e :=
  strip_identity_bounded_smooth_of_realization hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) T e phi
    (reconstruction_raw_smooth_to_packed phi hphi) hb

/-- The canonical finite-horizon exit measure has total mass one. -/
theorem stripExit_mass_one : stripExit hH hLE hlam hLam A H T e univ = 1 :=
  stripExitOfRealization_mass_one hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) T e

end

/-- The canonical exit family consists of probability measures. -/
instance stripExit_isProbabilityMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : IsProbabilityMeasure (stripExit hH hLE hlam hLam A H T e) :=
  ⟨stripExit_mass_one hH hLE hlam hLam A H T e⟩
end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The integral of a velocity diffusion test is bounded by its oscillation on the strip. -/
theorem capacity_diffusion_integral_le (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (Phi chi : ℝ → ℝ)
    (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi) (_hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hn : ∀ v, 0 ≤ chi v ∧ chi v ≤ 1)
    (hsecond : ∀ v, deriv (deriv Phi) v = 2 * chi v)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ v, |deriv Phi v| ≤ D) :
    (∫ p, 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
      ∂stripGreen hH hLE hlam hLam A H T e) ≤ D * (H.hi - H.lo) := by
  let phi : Point → ℝ := fun p => Phi (p.velocity 0)
  let Ω := stripExit hH hLE hlam hLam A H T e
  have hp : e.1.velocity 0 ∈ Icc H.lo H.hi := ⟨e.2.2.1.le, e.2.2.2.le⟩
  have hdiff (v : ℝ) (hv : v ∈ Icc H.lo H.hi) :=
    capacity_test_difference hPhi hD hd H hp hv
  have hbound (v : ℝ) (hv : v ∈ Icc H.lo H.hi) :
      |Phi v| ≤ |Phi (e.1.velocity 0)| + D * (H.hi - H.lo) := by grind
  have hop (p : Point) : forwardScalarOperator A.a phi p =
      2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0) := by
    rw [capacity_velocity_operator, hsecond]
    ring
  have hLam0 := (hlam.trans_le hLam).le
  have hsrc (p : Point) :
      |forwardScalarOperator A.a phi p| ≤ 2 * Lam := by
    rw [hop, abs_of_nonneg]
    · nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2,
        (A.bounds (p.position 0) (p.velocity 0)).1, (hn (p.velocity 0)).1,
        (hn (p.velocity 0)).2]
    · exact mul_nonneg (mul_nonneg (by norm_num)
        (hlam.trans_le (A.bounds (p.position 0) (p.velocity 0)).1).le)
        (hn (p.velocity 0)).1
  have hid := strip_identity_bounded_smooth hH hLE hlam hLam A H T e phi
    (capacity_velocity_smooth hPhi) (by
      refine ⟨|Phi (e.1.velocity 0)| + D * (H.hi - H.lo) + 2 * Lam, ?_⟩
      intro p hv
      have hv' : p.velocity 0 ∈ Icc H.lo H.hi := ⟨hv.1.le, hv.2.le⟩
      exact ⟨by dsimp only [phi]; linarith [hbound _ hv'],
        by linarith [hsrc p, abs_nonneg (Phi (e.1.velocity 0)),
          mul_nonneg hD (sub_pos.mpr H.ordered).le]⟩)
  have hΩ : ∀ᵐ p ∂Ω, p.velocity 0 ∈ Icc H.lo H.hi := by
    filter_upwards [stripExitOfRealization_ae_closed_future hH hlam hLam A H _
      (stripEvolution_spec hH hLE hlam hLam A H) T e] with p hp'
    exact hp'.2.2
  have hpc : Continuous phi :=
    hPhi.continuous.comp ((continuous_apply 0).comp continuous_velocity)
  have hi : Integrable phi Ω := by
    apply Integrable.mono' (integrable_const
      (|Phi (e.1.velocity 0)| + D * (H.hi - H.lo)))
      hpc.measurable.aestronglyMeasurable
    filter_upwards [hΩ] with p hp'
    simpa using hbound _ hp'
  have hupper : (∫ p, phi p ∂Ω) ≤ Phi (e.1.velocity 0) + D * (H.hi - H.lo) := by
    calc
      _ ≤ ∫ _p, Phi (e.1.velocity 0) + D * (H.hi - H.lo) ∂Ω :=
        integral_mono_ae hi (integrable_const _) (by
          filter_upwards [hΩ] with p hp'
          linarith [le_abs_self (Phi (p.velocity 0) - Phi (e.1.velocity 0)), hdiff _ hp'])
      _ = _ := by simp
  have hopeq := funext hop
  rw [hopeq] at hid
  change Phi (e.1.velocity 0) = _ at hid
  change (∫ p, phi p ∂Ω) ≤ _ at hupper
  linarith

/-- Velocity occupation is bounded by strip width times interval length over ellipticity. -/
theorem strip_capacity (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (E : Interval) :
    stripGreen hH hLE hlam hLam A H T e {p | p.velocity 0 ∈ E.carrier} ≤
      ENNReal.ofReal ((H.hi - H.lo) / lam * (E.hi - E.lo)) := by
  obtain ⟨chi, Phi, hchi, _hc, hn, h1, _hm, hPhi, hsecond, hd⟩ :=
    exists_capacity_test E
  let Γ := stripGreen hH hLE hlam hLam A H T e
  let U : Set Point := {p | p.velocity 0 ∈ E.carrier}
  have hU : MeasurableSet U :=
    isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  have hfin : IsFiniteMeasure Γ := by dsimp only [Γ, stripGreen]; infer_instance
  let g : Point → ℝ := fun p => 2 * A.a (p.position 0) (p.velocity 0) * chi (p.velocity 0)
  have hgc : Continuous g :=
    (continuous_const.mul (A.smooth.continuous.comp
      (((continuous_apply 0).comp continuous_position).prodMk
        ((continuous_apply 0).comp continuous_velocity)))).mul
      (hchi.continuous.comp ((continuous_apply 0).comp continuous_velocity))
  have hgn (p : Point) : 0 ≤ g p :=
    mul_nonneg (mul_nonneg (by norm_num)
      (hlam.trans_le (A.bounds _ _).1).le) (hn _).1
  have hgb (p : Point) : |g p| ≤ 2 * Lam := by
    rw [abs_of_nonneg (hgn p)]
    nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1,
      (A.bounds (p.position 0) (p.velocity 0)).2, (hn (p.velocity 0)).1,
      (hn (p.velocity 0)).2]
  have hi : Integrable g Γ := by
    apply Integrable.mono' (integrable_const (2 * Lam)) hgc.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hgb p
  have hind : Integrable (U.indicator (fun _p => (2 * lam))) Γ :=
    (integrable_const _).indicator hU
  have hlow : 2 * lam * (Γ U).toReal ≤ ∫ p, g p ∂Γ := by
    calc
      _ = ∫ p, U.indicator (fun _p => (2 * lam)) p ∂Γ := by
        rw [integral_indicator_const _ hU, Measure.real, smul_eq_mul]
        ring
      _ ≤ _ := integral_mono hind hi (fun p => by
        by_cases hp : p ∈ U
        · dsimp only [g]
          rw [indicator_of_mem hp, h1 _ ⟨hp.1.le, hp.2.le⟩]
          nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1]
        · rw [indicator_of_notMem hp]
          exact hgn p)
  have hD : 0 ≤ 2 * (E.hi - E.lo) := by linarith [E.ordered]
  have hupper := capacity_diffusion_integral_le hH hLE hlam hLam A H T e Phi chi
    hPhi hchi hn hsecond hD hd
  have hr : (Γ U).toReal ≤ (H.hi - H.lo) / lam * (E.hi - E.lo) := by
    have heq : ((H.hi - H.lo) / lam * (E.hi - E.lo)) * lam =
        (H.hi - H.lo) * (E.hi - E.lo) := by field_simp
    have hmul : (Γ U).toReal * lam ≤
        ((H.hi - H.lo) / lam * (E.hi - E.lo)) * lam := by
      rw [heq]
      change (∫ p, g p ∂Γ) ≤ _ at hupper
      nlinarith
    nlinarith
  have hnon :=
    mul_nonneg (div_nonneg (sub_pos.mpr H.ordered).le hlam.le)
      (sub_pos.mpr E.ordered).le
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Γ U) hnon).mpr hr

/-- The union Green measure is the actual Green measure of the pole's unique component. -/
def finiteUnionGreen (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (e : FiniteUnionPole H T) : Measure Point :=
  stripGreen hH hLE hlam hLam A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- The finite-horizon union exit measure uses the same unique component. -/
def finiteUnionExit (H : FiniteIntervalUnion) (T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) : Measure Point :=
  stripExit hH hLE hlam hLam A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- Green measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionGreen_component (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : WithTop ℝ) (e : StripPole (H.component i) T) :
    finiteUnionGreen hH hLE hlam hLam A H T (componentPoleInclusion H i T e) =
      stripGreen hH hLE hlam hLam A (H.component i) T e := by
  unfold finiteUnionGreen
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

/-- Exit measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionExit_component (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : ℝ) (e : StripPole (H.component i) (T : WithTop ℝ)) :
    finiteUnionExit hH hLE hlam hLam A H T (componentPoleInclusion H i T e) =
      stripExit hH hLE hlam hLam A (H.component i) T e := by
  unfold finiteUnionExit
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

end

/-- Every componentwise union Green measure is finite, including at infinite time. -/
instance finiteUnionGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (e : FiniteUnionPole H T) : IsFiniteMeasure (finiteUnionGreen hH hLE hlam hLam A H T e) := by
  unfold finiteUnionGreen
  infer_instance

/-- Every finite-horizon componentwise union exit measure has mass one. -/
instance finiteUnionExit_isProbabilityMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) :
    IsProbabilityMeasure (finiteUnionExit hH hLE hlam hLam A H T e) := by
  unfold finiteUnionExit
  infer_instance

section
open scoped ENNReal
/-- A measurable family on each certified component is measurable on the physical union. -/
theorem finiteUnion_component_family_measurable
    (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (f : ∀ i : Fin H.count, StripPole (H.component i) T → Measure Point)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun e : FiniteUnionPole H T =>
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e)) := by
  classical
  apply Measure.measurable_measure.mpr
  intro B hB
  let D (i : Fin H.count) : Set (FiniteUnionPole H T) :=
    {e | e.1.velocity 0 ∈ (H.component i).carrier}
  have hD (i : Fin H.count) : MeasurableSet (D i) :=
    isOpen_Ioo.measurableSet.preimage
      (((continuous_apply 0).comp continuous_velocity).measurable.comp measurable_subtype_coe)
  let g (i : Fin H.count) (e : FiniteUnionPole H T) : ℝ≥0∞ :=
    if h : e ∈ D i then f i ⟨e.1, e.2.1, h⟩ B else 0
  have hg (i : Fin H.count) : Measurable (g i) := by
    have hp : Measurable (fun e : D i => (⟨e.1.1, e.1.2.1, e.2⟩ :
        StripPole (H.component i) T)) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite
      (((Measure.measurable_measure.mp (hf i)) B hB).comp hp) measurable_const (hD i)
  have heq (e : FiniteUnionPole H T) :
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e) B =
        ∑ i : Fin H.count, g i e := by
    symm
    rw [Finset.sum_eq_single (finiteUnionPoleIndex H T e)]
    · dsimp only [g]
      have hmem : e ∈ D (finiteUnionPoleIndex H T e) := H.mem_componentIndex _ e.2.2
      rw [dite_eq_left hmem]
      rfl
    · intro j _ hji
      dsimp only [g]
      rw [dite_eq_right]
      intro hj
      exact hji (H.componentIndex_eq e.2.2 j hj).symm
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  have hm : Measurable (fun e => ∑ i : Fin H.count, g i e) :=
    Finset.measurable_sum _ (fun i _ => hg i)
  have hfun := funext heq
  rw [hfun]
  exact hm

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion)

/-- The actual Green family of a finite union has Borel pole dependence. -/
theorem finiteUnionGreen_measurable (T : WithTop ℝ) :
    Measurable (finiteUnionGreen hH hLE hlam hLam A H T) := by
  unfold finiteUnionGreen
  exact finiteUnion_component_family_measurable H T
    (fun i => stripGreen hH hLE hlam hLam A (H.component i) T)
    (fun i => Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hH hLE hlam hLam A (H.component i) T))

/-- The actual finite-horizon exit family of a finite union has Borel pole dependence. -/
theorem finiteUnionExit_measurable (T : ℝ) :
    Measurable (finiteUnionExit hH hLE hlam hLam A H T) := by
  unfold finiteUnionExit
  exact finiteUnion_component_family_measurable H T
    (fun i => stripExit hH hLE hlam hLam A (H.component i) T)
    (fun i => stripExit_measurable hH hLE hlam hLam A (H.component i) T)
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
