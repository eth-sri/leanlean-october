module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantMassComparison
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Retention for the original globally piecewise-C1 curve

The supplied families and kernels remain indexed by the original curve. Only
the finite interval enters the barrier comparison and the final mass bound.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter MeasureTheory
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped Topology MatrixOrder

theorem master_mass_eq_marginal_mass {d} {Ω}
    {γ} hΩ K
    σ τ hστ (v z : PDE.Vec d) hv
    (hfirst : (parabolicMarginalKernel K hΩ σ τ hστ) ⟨v, hv⟩ =
      (K.fiberFirstMarginal hΩ σ τ hστ) (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)) :
    (parabolicMarginalKernel K hΩ σ τ hστ ⟨v, hv⟩) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  have hmap := K.map_fiberFirstMarginal_eq_firstMarginal hΩ σ τ hστ
    (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)
  rw [← hfirst] at hmap
  have hq : evolutionQueryOfState Ω γ σ τ hστ
      (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z) = movingQuery σ τ hστ v z hv := rfl
  rw [hq] at hmap
  have h := congrArg (· univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ] at h
  exact h

private theorem prelimit_of_partition {d N} (hN : 3 ≤ N)
    lam Lam s H ρ (hs : 0 < s) (hsρ : s < ρ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc : 0 < barrierC d N lam Lam)
    B (hB : IsSectionTwoCoefficient lam Lam B)
    γ (hγ : Continuous γ)
    n (r : Fin (n + 2) → ℝ) (hr : StrictMono r)
    (hγpieces : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 γ (Icc (r i.castSucc) (r i.succ)))
    (hspd : HasCurveSpeedOn H γ (r 0) (r (Fin.last (n + 1))))
    K
    (hpar : HasParabolicMarginalBundle (PDE.euclideanBall 0 ρ) γ
      (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K)
    (z : PDE.Vec d)
    hv :
    ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam s H *
      (r (Fin.last (n + 1)) - r 0))) ≤
      K.master (movingQuery (r 0) (r (Fin.last (n + 1)))
        (hr.monotone (Fin.zero_le _)) (γ (r 0)) z hv) univ := by
  let τ := r (Fin.last (n + 1))
  obtain ⟨φ, hφ, hφc, hφsupp, hφbound, hφone⟩ := exists_smooth_cutoff
    (PDE.isCompact_euclideanClosedBall (γ τ) hs.le)
    (isOpen_movingDomain (PDE.isOpen_euclideanBall 0 ρ) τ) (by
    intro y hy
    rw [mem_movingDomain_euclideanBall_iff]
    simpa [add_zero, PDE.euclideanBall, PDE.euclideanSqDist, Set.mem_ofPred_eq] using PDE.euclideanClosedBall_subset_euclideanBall hs.le hsρ hy)
  let F : BoundedBorel (PDE.Vec d) :=
    ⟨φ, hφ.continuous.measurable, ⟨1, zero_le_one, fun y => by
      rw [abs_of_nonneg (hφbound y).1]
      exact (hφbound y).2⟩⟩
  obtain ⟨Q, hfirst, _hQid, _hQpos, _hQsub, _hQcomp, hrepr,
    _hmeas, _hend, _hcomp, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  obtain ⟨V, hV, hVeval, _hunique⟩ := hsolve τ F ⟨hφ, hφc, hφsupp⟩
  have hcenter := comparison_at_center hN lam Lam s H ρ hs hsρ hlam hlamLam hc
    B hB γ hγ n r hr hγpieces hspd F V hV (by
      intro y
      by_cases hy : y - γ τ ∈ PDE.euclideanBall 0 s
      · have hc : y ∈ PDE.euclideanClosedBall (γ τ) s := by
          change PDE.vecNormSq (y - γ τ) ≤ s ^ 2
          change PDE.vecNormSq (y - γ τ - 0) < _ at hy
          simpa using hy.le
        change _ ≤ φ y
        rw [hφone y hc]
        exact ((retention_polynomial_barrier (d := d) hN s hs).2.1 _).2
      · rw [(retention_polynomial_barrier hN s hs).2.2.2.2 _ hy |>.1]
        exact (hφbound y).1)
  have heval := hVeval (r 0) (hr.monotone (Fin.zero_le _)) ⟨γ (r 0), hv⟩
  rw [hrepr] at heval
  rw [heval] at hcenter
  apply (ENNReal.ofReal_le_ofReal hcenter).trans
  have hint := integral_le_measure (μ := parabolicMarginalKernel K
      (PDE.isOpen_euclideanBall 0 ρ).measurableSet (r 0) τ
        (hr.monotone (Fin.zero_le _)) ⟨γ (r 0), hv⟩)
    (fun y _ => (hφbound y.1).2) (fun y hy => (hy (mem_univ y)).elim)
  rw [master_mass_eq_marginal_mass (PDE.isOpen_euclideanBall 0 ρ).measurableSet
    K (r 0) τ (hr.monotone (Fin.zero_le _)) (γ (r 0)) z hv
      (hfirst _ _ _ _ z)] at hint
  exact hint

section
variable (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
include hd hlam hlamLam

/-- The source prelimit retention bound for the original supplied curve. -/
theorem moving_ball_retention_prelimit_of_curve :
      ∀ m Lb D (B : CoefficientField d)
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ γ, σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, PDE.euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
      ∀ N, 3 ≤ N → 2 * (N - 1 : ℕ) * lam > d * Lam →
      ∀ s, 0 < s → s < ρ →
        ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam s H * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv) univ := by
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice s hs hsρ
  by_cases heq : σ = τ
  · subst τ
    rw [show K.master (movingQuery σ σ le_rfl (γ σ) z hv) univ = 1 from by
        obtain ⟨_Q, hfirst, _hQid, _hQpos, _hQsub, _hQcomp, _hrepr,
          _hmeas, hend, _hcomp, _hsolve⟩ := hpar (fun _ _ _ _ => rfl)
        rw [← master_mass_eq_marginal_mass (PDE.isOpen_euclideanBall 0 ρ).measurableSet K σ σ le_rfl (γ σ) z hv
          (hfirst σ σ le_rfl ⟨γ σ, hv⟩ z), hend]
        simp]
    simp
  · obtain ⟨n, r, hr, hr0, hrlast, hpieces⟩ := hpc.2 σ τ (lt_of_le_of_ne hστ heq)
    have hbound := prelimit_of_partition hN lam Lam s H ρ hs hsρ hlam hlamLam
      (by
        have hNp : 0 < (N : ℝ) := by exact_mod_cast show 0 < N by omega
        unfold barrierC
        nlinarith [(mul_pos hNp
          (sub_pos.mpr hchoice))]) B hsetting.1 γ hpc.1 n r hr
      hpieces (by
        simpa [hr0, hrlast] using hspd) K hpar z (by
        simpa [hr0] using hv)
    simpa only [hr0, hrlast] using hbound

/-- Passing the interior radius to the tube radius gives the exact source limiting rate. -/
theorem moving_ball_retention_at_radius_of_curve :
      ∀ m Lb D (B : CoefficientField d)
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ γ, σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, PDE.euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
      ∀ N, 3 ≤ N → 2 * (N - 1 : ℕ) * lam > d * Lam →
        ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam ρ H * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv) univ := by
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice
  have hpre := moving_ball_retention_prelimit_of_curve d hd lam Lam hlam hlamLam
    m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice
  have hcont : ContinuousAt
      (fun s => Real.exp (-barrierRate d N lam Lam s H * (τ - σ))) ρ := by
    unfold barrierRate
    fun_prop (disch := positivity)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hcont.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] ρ ≤ 𝓝 ρ)))
  filter_upwards [(lt_mem_nhds hρ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsρ
  exact hpre s hs hsρ

end

/-- The source moving-ball retention estimate for the supplied joint evolution. -/
theorem moving_ball_retention_of_curve d (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C, 0 < C ∧
      ∀ m Lb D (B : CoefficientField d)
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ γ, σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, PDE.euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (PDE.euclideanBall 0 ρ) γ
          (PDE.isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
        ENNReal.ofReal (Real.exp (-C * (ρ⁻¹ ^ 2 + H ^ 2) * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv)
            (PDE.euclideanBall (γ τ) ρ ×ˢ univ) := by
  obtain ⟨N, hN, hchoice, hc⟩ := exists_retention_barrier_order d hd lam Lam hlam hlamLam
  have hLam := hlam.trans_le hlamLam
  refine ⟨(2 * N * d * Lam + (N : ℝ) ^ 2 / barrierC d N lam Lam), by positivity, ?_⟩
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar z hστ' hv
  have hlimit := moving_ball_retention_at_radius_of_curve d hd lam Lam hlam hlamLam
    m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar z hστ' hv
    N hN hchoice
  have hmass := by
    have h := congrArg (· univ)
      (K.terminal_support (movingQuery σ τ hστ' (γ σ) z hv))
    rw [Measure.restrict_apply MeasurableSet.univ] at h
    simpa only [univ_inter] using h
  have hdomain : movingDomain (PDE.euclideanBall 0 ρ) γ τ =
      PDE.euclideanBall (γ τ) ρ := by
    ext v
    rw [mem_movingDomain_euclideanBall_iff]
    simp [add_zero, PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq]
  change K.master (movingQuery σ τ hστ' (γ σ) z hv)
    (movingDomain (PDE.euclideanBall 0 ρ) γ τ ×ˢ univ) = _ at hmass
  rw [hdomain] at hmass
  rw [hmass]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hlimit
  apply Real.exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right (show barrierRate d N lam Lam ρ H ≤ (2 * N * d * Lam + N ^ 2 / barrierC d N lam Lam) * (ρ⁻¹ ^ 2 + H ^ 2) from by
      have h1 : 0 ≤ 2 * (N : ℝ) * d * Lam * H ^ 2 := mul_nonneg (by positivity) (sq_nonneg H)
      have h2 : 0 ≤ (N : ℝ) ^ 2 / barrierC d N lam Lam * ρ⁻¹ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      unfold barrierRate
      simp only [div_eq_mul_inv, inv_pow] at h1 h2 ⊢
      linarith) (sub_nonneg.mpr hστ)
  convert neg_le_neg ht using 1 <;> ring

/-! # Retained corridor measures and their full-domain domination -/

private theorem normalized_half_mass {d}
    (μ : Measure (EvolutionAmbientState d)) [IsFiniteMeasure μ]
    a (ha : 0 < a) (hμ : a ≤ μ.real univ) :
    (ENNReal.ofReal (a / (2 * μ.real univ)) • μ).real univ = a / 2 ∧
    ENNReal.ofReal (a / (2 * μ.real univ)) • μ ≤ ENNReal.ofReal (1 / 2) • μ := by
  have hp := ha.trans_le hμ
  have hc : 0 ≤ a / (2 * μ.real univ) := by positivity
  constructor
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc]
    field_simp
  · intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    refine mul_le_mul_left ?_ _
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity : 0 < 2 * μ.real univ)).mpr
    linarith only [hμ]

/-- The retained source corridors normalize to half the uniform mass floor and
are jointly dominated by the supplied full-domain evolution. -/
theorem corridors_retained_dominated d (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ Cstar, 0 < Cstar ∧
      ∀ m Lb σ D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ SD KD
        hD,
        RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b SD KD →
        IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b KD →
      ∀ γ1 γ2 (v0 z0 : PDE.Vec d),
        IsContinuousPiecewiseC1 γ1 → IsContinuousPiecewiseC1 γ2 →
        γ1 σ = v0 → γ2 σ = v0 → γ1 (σ + blockL0 m) = v0 → γ2 (σ + blockL0 m) = v0 →
        HasCurveSpeedOn (1 / 2) γ1 σ (σ + blockL0 m) →
        HasCurveSpeedOn (1 / 2) γ2 σ (σ + blockL0 m) →
        (∀ r, PDE.euclideanBall (γ1 r) (blockEta m Lb) ⊆ D) →
        (∀ r, PDE.euclideanBall (γ2 r) (blockEta m Lb) ⊆ D) →
      ∀ S1
        K1
        S2
        K2,
        RealizesTerminalEvolution (PDE.euclideanBall 0 (blockEta m Lb)) γ1
          (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) b S1 K1 →
        RealizesTerminalEvolution (PDE.euclideanBall 0 (blockEta m Lb)) γ2
          (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) b S2 K2 →
        HasParabolicMarginalBundle (PDE.euclideanBall 0 (blockEta m Lb)) γ1
          (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) K1 →
        HasParabolicMarginalBundle (PDE.euclideanBall 0 (blockEta m Lb)) γ2
          (PDE.isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) K2 →
      ∀ (q1 : EvolutionQuery (PDE.euclideanBall 0 (blockEta m Lb)) γ1)
        (q2 : EvolutionQuery (PDE.euclideanBall 0 (blockEta m Lb)) γ2)
        (qD : EvolutionQuery D stationary),
        q1.1 = (σ, σ + blockL0 m, v0, z0) →
        q2.1 = (σ, σ + blockL0 m, v0, z0) → qD.1 = (σ, σ + blockL0 m, v0, z0) →
        let μ1 := K1.master q1
        let μ2 := K2.master q2
        let m0 := blockMass Cstar m Lb
        let R1 := ENNReal.ofReal (m0 / (2 * μ1.real univ)) • μ1
        let R2 := ENNReal.ofReal (m0 / (2 * μ2.real univ)) • μ2
        m0 ≤ μ1.real univ ∧ μ1.real univ ≤ 1 ∧
        m0 ≤ μ2.real univ ∧ μ2.real univ ≤ 1 ∧
        μ1 ((PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ) = 0 ∧
        μ2 ((PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ) = 0 ∧
        R1.real univ = m0 / 2 ∧ R2.real univ = m0 / 2 ∧ R1 + R2 ≤ KD.master qD := by
  obtain ⟨Cstar, hCstar, hret⟩ := moving_ball_retention_of_curve d hd lam Lam hlam hlamLam
  refine ⟨Cstar, hCstar, ?_⟩
  intro m Lb σ D B b hsetting SD KD hD hrealD hmono γ1 γ2 v0 z0
    hγ1 hγ2 hstart1 hstart2 hend1 hend2 hspeed1 hspeed2 hfit1 hfit2
    S1 K1 S2 K2 hreal1 hreal2 hpar1 hpar2 q1 q2 qD hq1 hq2 hqD
  have hm := hsetting.2.2.1
  have hη := blockEta_pos hm (hm.trans_le hsetting.2.2.2.1)
  have htime : σ ≤ σ + blockL0 m := le_add_of_nonneg_right (blockL0_pos hm).le
  have hball γ (hs : γ σ = v0) :
      v0 ∈ movingDomain (PDE.euclideanBall 0 (blockEta m Lb)) γ σ := by
    rw [mem_movingDomain_euclideanBall_iff, hs]
    simp [add_zero, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  have hq1' : q1 = movingQuery σ (σ + blockL0 m) htime v0 z0 (hball γ1 hstart1) :=
    Subtype.ext hq1
  have hq2' : q2 = movingQuery σ (σ + blockL0 m) htime v0 z0 (hball γ2 hstart2) :=
    Subtype.ext hq2
  have hmass1 := hret m Lb D B b hsetting σ (σ + blockL0 m) (1 / 2)
    (blockEta m Lb) γ1 htime hη hγ1 hspeed1 (fun r _ => hfit1 r)
    S1 K1 hreal1 hpar1 z0 htime (by simpa [hstart1] using hball γ1 hstart1)
  have hmass2 := hret m Lb D B b hsetting σ (σ + blockL0 m) (1 / 2)
    (blockEta m Lb) γ2 htime hη hγ2 hspeed2 (fun r _ => hfit2 r)
    S2 K2 hreal2 hpar2 z0 htime (by simpa [hstart2] using hball γ2 hstart2)
  have hfloor1 : blockMass Cstar m Lb ≤ (K1.master q1).real univ := by
    have hmass : ENNReal.ofReal (Real.exp (-Cstar *
        ((blockEta m Lb)⁻¹ ^ 2 + (1 / 2) ^ 2) * (σ + blockL0 m - σ))) ≤
        K1.master q1 (PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ) := by
      simpa [hq1', hstart1, hend1] using hmass1
    simpa only [measureReal_def, blockMass, add_sub_cancel_left, one_div, div_pow,
      one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono (measure_ne_top _ _) (hmass.trans (measure_mono (subset_univ _)))
  have hfloor2 : blockMass Cstar m Lb ≤ (K2.master q2).real univ := by
    have hmass : ENNReal.ofReal (Real.exp (-Cstar *
        ((blockEta m Lb)⁻¹ ^ 2 + (1 / 2) ^ 2) * (σ + blockL0 m - σ))) ≤
        K2.master q2 (PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ) := by
      simpa [hq2', hstart2, hend2] using hmass2
    simpa only [measureReal_def, blockMass, add_sub_cancel_left, one_div, div_pow,
      one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono (measure_ne_top _ _) (hmass.trans (measure_mono (subset_univ _)))
  have hsub γ
      (hfit : ∀ r, PDE.euclideanBall (γ r) (blockEta m Lb) ⊆ D) :
      ∀ r, movingDomain (PDE.euclideanBall 0 (blockEta m Lb)) γ r ⊆
        movingDomain D stationary r := by
    intro r v hv
    rw [mem_movingDomain_euclideanBall_iff] at hv
    apply (mem_movingDomain_iff).mpr
    simpa [stationary] using hfit r (by
      simpa [add_zero, PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq] using hv)
  have hadm : IsAdmissibleEvolutionDomain (PDE.euclideanBall (0 : PDE.Vec d)
      (blockEta m Lb)) := Or.inr (Or.inl ⟨0, blockEta m Lb, hη, rfl⟩)
  have hdom1 := domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
    _ γ1 hadm hγ1 (hsub γ1 hfit1) S1 K1 hreal1 q1
  have hdom2 := domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
    _ γ2 hadm hγ2 (hsub γ2 hfit2) S2 K2 hreal2 q2
  have hlarge1 : largeQueryOfSmall (hsub γ1 hfit1) q1 = qD :=
    Subtype.ext (hq1.trans hqD.symm)
  have hlarge2 : largeQueryOfSmall (hsub γ2 hfit2) q2 = qD :=
    Subtype.ext (hq2.trans hqD.symm)
  rw [hlarge1] at hdom1
  rw [hlarge2] at hdom2
  have hnorm1 := normalized_half_mass (K1.master q1) (blockMass Cstar m Lb)
    (Real.exp_pos _) hfloor1
  have hnorm2 := normalized_half_mass (K2.master q2) (blockMass Cstar m Lb)
    (Real.exp_pos _) hfloor2
  have hsupp (γ : ℝ → PDE.Vec d) (K : MovingFiberKernel
      (PDE.euclideanBall 0 (blockEta m Lb)) γ) (q : EvolutionQuery
      (PDE.euclideanBall 0 (blockEta m Lb)) γ)
      (hq : q.1 = (σ, σ + blockL0 m, v0, z0)) (hend : γ (σ + blockL0 m) = v0) :
      K.master q (PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ = 0 := by
    have he : evolutionStateSet (PDE.euclideanBall 0 (blockEta m Lb)) γ q.1.2.1 =
        PDE.euclideanBall v0 (blockEta m Lb) ×ˢ univ := by
      simp only [evolutionStateSet, hq]
      congr 1
      ext v
      rw [mem_movingDomain_euclideanBall_iff, hend]
      simp [add_zero, PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq]
    have hr := K.terminal_support q
    rw [he] at hr
    rw [← hr, Measure.restrict_apply
      ((PDE.isOpen_euclideanBall v0 (blockEta m Lb)).measurableSet.prod
        MeasurableSet.univ).compl, compl_inter_self, measure_empty]
  refine ⟨hfloor1, ?_, hfloor2, ?_, hsupp γ1 K1 q1 hq1 hend1,
    hsupp γ2 K2 q2 hq2 hend2, hnorm1.1, hnorm2.1, ?_⟩
  · exact ENNReal.toReal_mono ENNReal.one_ne_top (K1.mass_le_one q1)
  · exact ENNReal.toReal_mono ENNReal.one_ne_top (K2.mass_le_one q2)
  · calc
      _ ≤ ENNReal.ofReal (1 / 2) • KD.master qD +
          ENNReal.ofReal (1 / 2) • KD.master qD :=
        add_le_add (hnorm1.2.trans (fun A => mul_le_mul_right (hdom1 A) (ENNReal.ofReal (1 / 2))))
          (hnorm2.2.trans (fun A => mul_le_mul_right (hdom2 A) (ENNReal.ofReal (1 / 2))))
      _ = KD.master qD := by
        rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end HypoellipticAleksandrov.KineticAleksandrov.Decay
