module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionUniformBound
import Mathlib.Topology.TietzeExtension

/-! # Actual exit-mass estimates from classical supersolutions -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov Filter
open SectionTwo TheoremA Evolution
open scoped ENNReal

/-- A nonnegative smooth supersolution bounds the actual exit mass of any boundary set
on which it is at least one. The identity used here is proved for the actual measures. -/
theorem stripExitOfRealization_le_supersolution
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE T e
    phi
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (hb : ∃ M, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier → |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (hop : ∀ p, e.1.time ≤ p.time → p ∈ stripPast H T →
      forwardScalarOperator A.a phi p ≤ 0)
    (hn : ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ Icc H.lo H.hi → 0 ≤ phi p)
    B (hB : MeasurableSet B)
    (hbd : ∀ p ∈ B, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ Icc H.lo H.hi → 1 ≤ phi p) :
    stripExitOfRealization hlam hLam A H E hE T e B ≤ ENNReal.ofReal (phi e.1) := by
  let Ω := stripExitOfRealization hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  have hi := strip_identity_bounded_smooth_future_of_realization hlam hLam A H E hE T e
    phi hphi hb
  have hnonpos : (∫ p, forwardScalarOperator A.a phi p ∂Γ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact hop p ht.le hp
  have hΩ := stripExitOfRealization_ae_closed_future hlam hLam A H E hE T e
  have hc := reconstruction_smooth_physical_continuous phi hphi
  obtain ⟨M, hM⟩ := hb
  have hint : Integrable phi Ω := by
    apply Integrable.mono' (integrable_const (max M 0)) hc.measurable.aestronglyMeasurable
    filter_upwards [hΩ] with p hp
    exact (reconstruction_closed_velocity_slice_bound H phi hc M p hp.2.2
      (fun v hv => (hM ⟨p.time, p.position, fun _ => v⟩ hp.1 hp.2.1 hv).1)).trans
        (le_max_left _ _)
  have hnn : 0 ≤ᵐ[Ω] phi := by
    filter_upwards [hΩ] with p hp
    exact hn p hp.1 hp.2.1 hp.2.2
  calc Ω B = ∫⁻ p, B.indicator 1 p ∂Ω := (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal (phi p) ∂Ω := by
      apply lintegral_mono_ae
      filter_upwards [hΩ] with p hp
      by_cases hpb : p ∈ B
      · simp [*]
      · simp [indicator_of_notMem hpb, zero_le]
    _ = ENNReal.ofReal (∫ p, phi p ∂Ω) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (phi e.1) := ENNReal.ofReal_le_ofReal (by
      linarith)

open Parabolic

/-! # Exact kinetic calculus of the two exponential early-face barriers -/

/-- An exponential plane depending only on time and physical velocity. -/
def reconstructionExponentialPlane (alpha beta gamma : ℝ) (p : Point) : ℝ :=
  Real.exp (alpha * p.time + beta * p.velocity 0 + gamma)

private theorem exponentialPlane_second_deriv c beta v :
    deriv (deriv (fun w => Real.exp (c + beta * w))) v =
      beta ^ 2 * Real.exp (c + beta * v) := by
  have hd w :=
    by simpa using
      (((hasDerivAt_id w).const_mul beta).const_add c).exp
  rw [funext (fun w => (hd w).deriv), (hd v |>.mul_const beta).deriv]
  ring

/-- No coefficient derivative occurs in the exponential plane operator. -/
theorem reconstructionExponentialPlane_operator a
    alpha beta gamma p :
    forwardScalarOperator a (reconstructionExponentialPlane alpha beta gamma) p =
      (alpha + a (p.position 0) (p.velocity 0) * beta ^ 2) *
        reconstructionExponentialPlane alpha beta gamma p := by
  have ht : kineticTimeDerivative (reconstructionExponentialPlane alpha beta gamma) p =
      alpha * reconstructionExponentialPlane alpha beta gamma p := by
    change deriv (fun t => Real.exp (alpha * t + beta * p.velocity 0 + gamma)) p.time = _
    simpa [id_eq, mul_one, reconstructionExponentialPlane, mul_comm] using
      ((((hasDerivAt_id p.time).const_mul alpha).add_const
        (beta * p.velocity 0)).add_const gamma).exp.deriv
  have hx : kineticPositionGradient (reconstructionExponentialPlane alpha beta gamma) p 0 = 0 := by
    rw [kineticPositionGradient_scalar]
    change deriv (fun _ => Real.exp (alpha * p.time + beta * p.velocity 0 + gamma))
      (p.position 0) = 0
    simp
  have hv : kineticVelocityHessian (reconstructionExponentialPlane alpha beta gamma) p 0 0 =
      beta ^ 2 * reconstructionExponentialPlane alpha beta gamma p := by
    rw [kineticVelocityHessian_scalar]
    have heq : (fun v => reconstructionExponentialPlane alpha beta gamma
        ⟨p.time, p.position, fun _ => v⟩) =
        fun v => Real.exp (alpha * p.time + gamma + beta * v) := by
      funext v
      dsimp [reconstructionExponentialPlane]
      congr 1
      ring
    rw [heq, exponentialPlane_second_deriv]
    congr 2
    ring
  unfold forwardScalarOperator
  rw [ht, hx, hv]
  ring

/-! # A single exponential velocity-face estimate without coefficient derivatives -/

/-- One velocity face has the exponential early-exit estimate supplied by its literal
classical supersolution. Parameters are internal algebraic data, not analytic inputs. -/
theorem reconstruction_early_face_exponential_bound
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE sMinus T e
    (he : sMinus ≤ e.1.time) theta k beta face d (_hk : 0 ≤ k)
    (hbeta : beta ^ 2 = k ^ 2)
    (hface : ∀ v ∈ Icc H.lo H.hi, beta * (v - face) ≤ 0)
    (hd : beta * (e.1.velocity 0 - face) ≤ -k * d) :
    stripExitOfRealization hlam hLam A H E hE T e
      {p | p.velocity 0 = face ∧ p.time ≤ sMinus + theta} ≤
        ENNReal.ofReal (Real.exp (Lam * k ^ 2 * theta - k * d)) := by
  let c := Lam * k ^ 2
  let b := sMinus + theta
  let phi := reconstructionExponentialPlane (-c) beta (c * b - beta * face)
  have hc := mul_nonneg (hlam.trans_le hLam).le (sq_nonneg k)
  have hp p : phi p = Real.exp (c * (b - p.time) + beta * (p.velocity 0 - face)) := by
    dsimp [phi, reconstructionExponentialPlane]
    congr 1
    ring
  have hpos p : 0 < phi p := Real.exp_pos _
  have hop p : forwardScalarOperator A.a phi p =
      (A.a (p.position 0) (p.velocity 0) - Lam) * k ^ 2 * phi p := by
    rw [reconstructionExponentialPlane_operator, hbeta]
    ring
  have hpn p (ht : e.1.time ≤ p.time) (hv : p.velocity 0 ∈ Icc H.lo H.hi) :
      phi p ≤ Real.exp (c * theta) := by
    rw [hp]
    apply Real.exp_le_exp.mpr
    have hf := hface (p.velocity 0) hv
    have hh : b - p.time ≤ theta := by linarith
    have hh' := mul_le_mul_of_nonneg_left hh hc
    linarith
  have hbound : ∃ M, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier → |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M := by
    refine ⟨(1 + c) * Real.exp (c * theta), fun p ht _ hv => ?_⟩
    have hv' : p.velocity 0 ∈ Icc H.lo H.hi := ⟨hv.1.le, hv.2.le⟩
    have hpb := hpn p ht hv'
    have ha := A.bounds (p.position 0) (p.velocity 0)
    have ha0 := hlam.le.trans ha.1
    have hpb0 := (hpos p).le
    constructor
    · rw [abs_of_nonneg hpb0]
      nlinarith [Real.exp_pos (c * theta)]
    · rw [hop, abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr ha.2),
        abs_of_nonneg (sq_nonneg k), abs_of_nonneg hpb0]
      have h1 : -(A.a (p.position 0) (p.velocity 0) - Lam) * k ^ 2 ≤ c := by nlinarith [sq_nonneg k]
      have hh := mul_le_mul h1 hpb hpb0 hc
      linarith
  have hB : MeasurableSet {p : Point | p.velocity 0 = face ∧ p.time ≤ b} :=
    (isClosed_eq ((continuous_apply 0).comp continuous_velocity)
      continuous_const).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hmass := stripExitOfRealization_le_supersolution hlam hLam A H E hE T e phi
    (by
      exact ((contDiff_const.mul (Evolution.timeCoord 1).contDiff).add
        (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
          (diffusedCoord 1).contDiff)) |>.add contDiff_const).exp) hbound
    (fun p _ _ => by
      rw [hop]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (A.bounds _ _).2) (sq_nonneg k))
        (hpos p).le)
    (fun p _ _ _ => (hpos p).le) _ hB
    (fun p hp' _ _ _ => by
      rw [hp, hp'.1, sub_self, mul_zero, add_zero]
      exact Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr hp'.2)))
  apply hmass.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hp]
  apply Real.exp_le_exp.mpr
  have ht : b - e.1.time ≤ theta := by linarith
  have hh := mul_le_mul_of_nonneg_left ht hc
  linarith

/-! # The source's quantitative early velocity-face exit estimate -/

open scoped Topology

/-! # Strict lateral exit support, including a pole at the lower time -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- No velocity-face exit occurs at or before the pole time. -/
theorem stripExitOfRealization_face_at_pole_zero H E
    hE T e :
    stripExitOfRealization hlam hLam A H E hE T e
      {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} = 0 := by
  let d := min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)
  let c := d ^ 2 / (4 * Lam)
  have hn (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  exact le_antisymm (ge_of_tendsto (by
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * c)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
            (div_pos (sq_pos_of_pos (lt_min (sub_pos.mpr e.2.2.1) (sub_pos.mpr e.2.2.2)))
              (mul_pos (by norm_num) (hlam.trans_le hLam)))))
    have hr : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) + 1) * c))
        atTop (𝓝 0) := by simpa using hexp.const_mul 2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr) (Eventually.of_forall (fun (n : ℕ) => by
    have h := by
      let theta := (1 / ((n : ℝ) + 1))
      let d := min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)
      have hLam0 := hlam.trans_le hLam
      let k := d / (2 * Lam * theta)
      have hk : 0 < k := div_pos (lt_min (sub_pos.mpr e.2.2.1) (sub_pos.mpr e.2.2.2)) (by positivity)
      have hl := reconstruction_early_face_exponential_bound hlam hLam A H E hE e.1.time T e le_rfl
        theta k (-k) H.lo d hk.le (by ring)
        (fun v hv => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
          (sub_nonneg.mpr hv.1))
        (by
          have hh := mul_le_mul_of_nonneg_left (min_le_left
            (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)) hk.le
          nlinarith)
      have hr := reconstruction_early_face_exponential_bound hlam hLam A H E hE e.1.time T e le_rfl
        theta k k H.hi d hk.le rfl
        (fun v hv => mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hv.2))
        (by
          have hh := mul_le_mul_of_nonneg_left (min_le_right
            (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)) hk.le
          nlinarith)
      have hfront v (hv : v ∈ frontier H.carrier) : v = H.lo ∨ v = H.hi := by
        change v ∈ frontier (Ioo H.lo H.hi) at hv
        rw [frontier_Ioo H.ordered] at hv
        exact hv
      let Ω := stripExitOfRealization hlam hLam A H E hE T e
      have hsub : {p : Point | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time + theta} ⊆
          {p | p.velocity 0 = H.lo ∧ p.time ≤ e.1.time + theta} ∪
            {p | p.velocity 0 = H.hi ∧ p.time ≤ e.1.time + theta} := by
        intro p hp
        rcases hfront _ hp.1 with hv | hv
        · exact Or.inl ⟨hv, hp.2⟩
        · exact Or.inr ⟨hv, hp.2⟩
      have hexp : Lam * k ^ 2 * theta - k * d = -d ^ 2 / (4 * Lam * theta) := by
        dsimp [k]
        field_simp
        ring
      calc Ω {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time + theta}
          ≤ Ω {p | p.velocity 0 = H.lo ∧ p.time ≤ e.1.time + theta} +
            Ω {p | p.velocity 0 = H.hi ∧ p.time ≤ e.1.time + theta} :=
              (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (Real.exp (Lam * k ^ 2 * theta - k * d)) +
            ENNReal.ofReal (Real.exp (Lam * k ^ 2 * theta - k * d)) := add_le_add hl hr
        _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hexp, ← two_mul]
    have heq : -d ^ 2 / (4 * Lam * (1 / ((n : ℝ) + 1))) = -((n : ℝ) + 1) * c := by
      dsimp [c]
      field_simp
    refine (measure_mono ?_).trans (by simpa only [← heq, d] using h)
    intro p hp
    exact ⟨hp.1, hp.2.trans (le_add_of_nonneg_right (by positivity))⟩))) (zero_le)

/-- Canonical probability normalization and exact terminal/lateral exit support. -/
theorem strip_exit_probability H sMinus T
    e (he : sMinus ≤ e.1.time) :
    stripExit hlam hLam A H T e univ = 1 ∧
      stripExit hlam hLam A H T e (reconstructionExit H sMinus T)ᶜ = 0 ∧
      stripExit hlam hLam A H T e {p | p.time < e.1.time} = 0 :=
  by
    let E := stripEvolution hlam hLam A H
    let hE := stripEvolution_spec hlam hLam A H
    refine ⟨stripExitOfRealization_mass_one hlam hLam A H E hE T e, ?_,
      stripExitOfRealization_before_pole hlam hLam A H E hE T e⟩
    have hf : ∀ᵐ p ∂stripExitOfRealization hlam hLam A H E hE T e,
        ¬ (p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time) := by
      rw [ae_iff]
      simpa using stripExitOfRealization_face_at_pole_zero hlam hLam A H E hE T e
    have hb := stripExitOfRealization_compl_closedExit hlam hLam A H E hE T e
    filter_upwards [hb, hf] with p hp hpf
    rcases hp with hp | hp
    · exact Or.inl hp
    · by_cases ht : p.time = T
      · refine Or.inl ⟨ht, ?_⟩
        rcases hp.2 with hv | hv <;> rw [hv]
        · exact ⟨le_rfl, H.ordered.le⟩
        · exact ⟨H.ordered.le, le_rfl⟩
      · exact Or.inr ⟨he.trans_lt (lt_of_not_ge (fun h => hpf ⟨by
          change p.velocity 0 ∈ frontier (Ioo H.lo H.hi)
          rw [frontier_Ioo H.ordered]
          exact hp.2, h⟩)), lt_of_le_of_ne hp.1 ht, hp.2⟩

end

open Topology
open scoped CompactlySupported

/-! # Genuine smooth compact approximation of bounded continuous future slab traces -/

/-! # Genuine exponential control of discarded spatial boundary values -/

/-- The proper spatial weight dominates the exponential of absolute position. -/
theorem reconstructionSpatialWeight_exp_abs_le x :
    Real.exp |x| ≤ reconstructionSpatialWeight x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos (not_le.mp hx).le]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-! # Actual exit-probe approximation of a bounded smooth homogeneous solution -/

/-- A bounded homogeneous solution is approximated at its pole by actual compact exit
integrals, with a proved exponentially vanishing spatial-tail error. -/
theorem reconstruction_homogeneous_probe_error
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE lower T e
    (he : lower < e.1.time) (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (hop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    M (hM : 0 ≤ M)
    (hb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ M)
    R eps (heps : 0 < eps) :
    ∃ F,
      (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
      (∀ p ∈ reconstructionClosedSlab H e.1.time T, |p.position 0| ≤ R →
        |exitProbePhysical F p - u p| ≤ eps) ∧
      |u e.1 - ∫ p, exitProbePhysical F p ∂stripExitOfRealization hlam hLam A H E hE T e| ≤
        eps + (2 * M + eps) * Real.exp (-R) *
          reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1) := by
  obtain ⟨F, hFb, hclose⟩ :
    ∃ F,
    (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
    ∀ p ∈ reconstructionClosedSlab H e.1.time T, |p.position 0| ≤ R →
      |exitProbePhysical F p - u p| ≤ eps := by
    let D := reconstructionClosedSlab H e.1.time T
    have hD : IsClosed D := by
      change IsClosed (reconstructionClosedSlab H e.1.time T)
      rw [← closure_reconstructionStrip H e.1.time T (WithTop.coe_lt_coe.mp e.2.1)]
      exact isClosed_closure
    let j : D → EvolutionVec 1 := fun p => reconstructionPhysicalHomeomorph.symm p.1
    obtain ⟨G, hGb, hG⟩ :=
      BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
        (BoundedContinuousFunction.ofNormedAddCommGroup
          (u ·.1) (continuousOn_iff_continuous_domRestrict.mp (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H he))) M
          (fun p => hb p.1 p.2))
        (fun p => abs_le.mp (hb p.1 p.2)) (by linarith)
          (reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
            hD.isClosedEmbedding_subtypeVal)
    let pack (q : ℝ × ℝ × ℝ) : EvolutionVec 1 :=
      packPoint q.1 (fun _ => q.2.2) (fun _ => q.2.1)
    let K := pack '' (Icc e.1.time T ×ˢ (Icc (-R) R ×ˢ Icc H.lo H.hi))
    obtain ⟨chi, hchi, hcc, _, hcb, hone⟩ :=
      HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff
        ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
          ((evolutionProdCLE 1).symm.continuous.comp
            (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.snd).prodMk
              (continuous_pi fun _ => continuous_snd.fst))))) isOpen_univ (subset_univ _)
    let g : C_c(EvolutionVec 1, ℝ) :=
      ⟨⟨fun x => chi x * G x, hchi.continuous.mul G.continuous⟩, hcc.mul_right⟩
    obtain ⟨s, hs, hclose⟩ := exists_smooth_compact_probe_close g eps heps
    have hg x : |g x| ≤ M := by
      change |chi x * G x| ≤ M
      rw [abs_mul, abs_of_nonneg (hcb x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hcb x).2).trans (abs_le.mpr (hGb x))
    refine ⟨⟨s, hs, s.hasCompactSupport⟩, ?_, ?_⟩
    · intro p
      have hh := (abs_add_le (s (reconstructionPhysicalHomeomorph.symm p) -
        g (reconstructionPhysicalHomeomorph.symm p)) (g (reconstructionPhysicalHomeomorph.symm
          p))).trans
          (add_le_add (hclose _) (hg _))
      rw [sub_add_cancel] at hh
      exact hh.trans_eq (add_comm eps M)
    · intro p hpd hpr
      have hpk : reconstructionPhysicalHomeomorph.symm p ∈ K := by
        refine ⟨(p.time, p.position 0, p.velocity 0),
          ⟨⟨hpd.1, hpd.2.1⟩, abs_le.mp hpr, hpd.2.2⟩, ?_⟩
        ext i
        fin_cases i <;> rfl
      have hGp : G (reconstructionPhysicalHomeomorph.symm p) = u p :=
        congrFun hG ⟨p, hpd⟩
      have hgp : g (reconstructionPhysicalHomeomorph.symm p) = u p := by
        change chi _ * G _ = _
        rw [hone _ hpk, one_mul, hGp]
      change |s (reconstructionPhysicalHomeomorph.symm p) - u p| ≤ _
      rw [← hgp]
      exact hclose _
  have hFr := exitProbePhysical_isKineticC112On F (reconstructionStrip H lower T)
    (isOpen_reconstructionStrip H lower T)
  obtain ⟨C, hC⟩ := exitProbePhysical_bounded_source A F
  have hFs : ∃ M, ∀ p ∈ reconstructionStrip H lower T,
      |exitProbePhysical F p| ≤ M ∧ |forwardScalarOperator A.a (exitProbePhysical F) p| ≤ M :=
    ⟨C, fun p _ => hC p⟩
  obtain ⟨v, hvform, hvs, hvop, hvc, hvexit⟩ := strip_bounded_source_reconstruction
    hlam hLam A H E hE lower T (exitProbePhysical F) hFr (exitProbePhysical_continuous_compact F).1.continuousOn hFs
  obtain ⟨Mv, _, hvb⟩ := reconstruction_uniform_bound H E A lower T e he
    (exitProbePhysical F) v hFr hFs hvform hvc
  let k := (2 * M + eps) * Real.exp (-R)
  let q := fun p => k * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p
  have hk : 0 ≤ k := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hqn p : 0 ≤ q p := mul_nonneg hk
    (mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hqc : Continuous q := continuous_const.mul (reconstructionSpatialBarrier_continuous _ _)
  have hqr p : IsSliceRegularAt q p :=
    (reconstructionSpatialBarrier_regular _ _ p).const_mul k
  have hqo p (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
    (k * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T ·) p ≤ 0 := by
    rw [← viscousTransportedOperator_zero,
      viscousTransportedOperator_const_mul k (reconstructionSpatialBarrier_regular _ _ p),
      viscousTransportedOperator_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hk ((reconstructionSpatialBarrier_operator_le A.a H T p hp).trans (neg_nonpos.mpr
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))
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
    · have htail :
        2 * M + eps ≤ (2 * M + eps) * Real.exp (-R) * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint p) := by
        have hC : 0 ≤ 2 * M + eps := by linarith
        have ht' : 1 ≤ Real.exp ((max |H.lo| |H.hi| + 1) * (T - (sectionTwoPoint p).time)) :=
          Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hslab.2.1))
        have hq : Real.exp R ≤ reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint p) := by
          unfold reconstructionSpatialBarrier
          exact by simpa using
            mul_le_mul ht' ((Real.exp_le_exp.mpr (not_le.mp hx).le).trans
              (reconstructionSpatialWeight_exp_abs_le ((sectionTwoPoint p).velocity 0))) (Real.exp_pos R).le (le_trans zero_le_one ht')
        have he : Real.exp (-R) * Real.exp R = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        simpa [mul_assoc, he, mul_one] using
          mul_le_mul_of_nonneg_left hq (mul_nonneg hC (Real.exp_pos (-R)).le)
      exact ((abs_sub _ _).trans (add_le_add (hb p hslab) (hFb p))).trans ((by linarith : M + (M + eps) ≤ 2 * M + eps).trans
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
      ∂stripExitOfRealization hlam hLam A H E hE T e := by
    have hh := hvform e he
    rw [integral_neg] at hh
    have hi := stripExitOfRealization_probe_integral hlam hLam A H E hE T e F
    unfold exitProbeValue at hi
    linarith
  refine ⟨F, hFb, hclose, ?_⟩
  rw [← hval]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-! # Actual exit representation of bounded smooth homogeneous solutions -/

/-! # The full actual finite-strip Green identity for the original bounded C112 class -/

/-- The original bounded C112 class has the full actual identity at every strictly interior
starting time, with no extra regularity or boundary-solution premise. -/
theorem strip_identity_C112_of_realization
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H E
    hE sMinus T (_hT : sMinus < T)
    e (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  obtain ⟨u, hform, hu, hop, huc, hexit⟩ := strip_bounded_source_reconstruction
    hlam hLam A H E hE sMinus T phi hphi hc hb
  have hrep : u e.1 = ∫ p, u p ∂stripExitOfRealization hlam hLam A H E hE T e := by
    have hb₀ := reconstruction_uniform_bound H E A sMinus T e he phi u hphi hb hform huc
    obtain ⟨M, hM, hb₀⟩ := hb₀
    let r (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hr n : 0 < r n := by positivity
    have hr1 n : r n ≤ 1 := by
      bound
    choose F hFb hclose herr using fun n : ℕ => reconstruction_homogeneous_probe_error
      hlam hLam A H E hE sMinus T e he u hu hop huc M hM hb₀ (n + 1) (r n) (hr n)
    let Ω := stripExitOfRealization hlam hLam A H E hE T e
    let Q := reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T (sectionTwoPoint e.1)
    let b n := r n + (2 * M + r n) * Real.exp (-((n : ℝ) + 1)) * Q
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hb0 : Tendsto b atTop (𝓝 0) := by
      simpa [b] using
        hr0.add (((tendsto_const_nhds.add hr0).mul (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop 1
            tendsto_natCast_atTop_atTop)))).mul_const Q)
    refine tendsto_nhds_unique (by
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      filter_upwards [hb0.eventually (gt_mem_nhds heps)] with n hn
      rw [Real.dist_eq, abs_sub_comm]
      exact (herr n).trans_lt hn) ?_
    apply tendsto_integral_of_dominated_convergence (fun _ => M + 1)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Filter.Eventually.of_forall (fun p => (hFb n p).trans (add_le_add (le_refl M) (hr1 n)))
    · filter_upwards [stripExitOfRealization_ae_closed_future hlam hLam A H E hE T e] with p hp
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds heps), tendsto_natCast_atTop_atTop.eventually_ge_atTop (|p.position 0|)] with n hn hx
      exact (hclose n p hp (hx.trans (by linarith))).trans_lt hn
  have hAE : u =ᵐ[stripExitOfRealization hlam hLam A H E hE T e] phi := by
    filter_upwards [(stripExitOfRealization_compl_closedExit hlam hLam A H E hE T e),
      stripExitOfRealization_ae_closed_future hlam hLam A H E hE T e] with p hp ht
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
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H sMinus T (hT : sMinus < T)
    e (he : sMinus < e.1.time) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hc : ContinuousOn phi (reconstructionStrip H sMinus T ∪ reconstructionExit H sMinus T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExit hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen hlam hLam A H T e :=
  strip_identity_C112_of_realization hlam hLam A H _
    (stripEvolution_spec hlam hLam A H) sMinus T hT e he phi hphi hc hb

/-! # Canonical bounded smooth tests and finite-horizon probability normalization -/

/-- The source's canonical bounded smooth identity in raw physical coordinates. -/
theorem strip_identity_bounded_smooth
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    e (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm))
    (hb : ∃ M, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExit hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreen hlam hLam A H T e :=
  strip_identity_bounded_smooth_of_realization hlam hLam A H _
    (stripEvolution_spec hlam hLam A H) T e phi
    (by
      exact hphi.comp ((evolutionProdCLE 1).contDiff.fst.prodMk
        ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst))) hb

/-- The canonical finite-horizon exit measure has total mass one. -/
theorem stripExit_mass_one
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    e : stripExit hlam hLam A H T e univ = 1 :=
  stripExitOfRealization_mass_one hlam hLam A H _
    (stripEvolution_spec hlam hLam A H) T e

/-- The canonical exit family consists of probability measures. -/
instance stripExit_isProbabilityMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : IsProbabilityMeasure (stripExit hlam hLam A H T e) :=
  ⟨stripExit_mass_one hlam hLam A H T e⟩

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
