module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingTests

/-! # From smooth endpoint tests to killed interval mass -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

/-- Smooth compact tests bounded by one determine an upper bound for supported mass. -/
theorem mass_le_of_interval_smooth_tests {U} (hU : IsOpen U)
    (μ : Measure (PDE.Vec 1)) [IsFiniteMeasure μ] (hμ : μ.restrict U = μ)
    {C} (hC : 0 ≤ C)
    (htest : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ w, 0 ≤ φ w ∧ φ w ≤ 1) → ∫ w, φ w ∂μ ≤ C) :
    μ.real univ ≤ C := by
  have he : μ univ = μ U := by
    conv_lhs => rw [← hμ]
    simp
  rw [Measure.real, he]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal hC)
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup_le fun A => iSup_le fun hAU => iSup_le fun hA => ?_
  obtain ⟨φ, hφ, hφc, hφU, hφr, hφA⟩ := SectionTwo.exists_smooth_cutoff hA hU hAU
  have hle : μ.real A ≤ ∫ w, φ w ∂μ := by
    rw [← integral_indicator_one hA.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hA.measurableSet)
      (hφ.continuous.integrable_of_hasCompactSupport hφc)
    intro w
    by_cases hw : w ∈ A
    · simp [indicator_of_mem hw, hφA w hw, le_refl]
    · simp_all
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (hle.trans (htest φ hφ hφc hφU hφr))

/-- The endpoint test bound gives the total positive parabolic mass bound. -/
theorem interval_endpoint_mass_bound {a c lam Lam σ τ s e : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam) (hs : s ^ 2 = 1)
    B (hB : IsSectionTwoCoefficient lam Lam B)
    hJ
    K
    (hpar : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (hdpos : ∀ w ∈ PDE.oneDimensionalAxisBox a c, 0 < s * (w 0 - e))
    (hdnonneg : ∀ w ∈ closure (PDE.oneDimensionalAxisBox a c), 0 ≤ s * (w 0 - e))
    v hv :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalHeat lam (τ - σ) (s * (v 0 - e)) := by
  apply mass_le_of_interval_smooth_tests
    (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
    (P K hJ (scalarQuery σ τ hστ.le v hv))
  · apply Measure.restrict_eq_self_of_ae_mem
    exact P_compl_eq_zero_stationary K hJ _
  · exact intervalErf_nonneg (div_nonneg (hdpos v (by
      simpa using hv)).le (by positivity))
  · intro φ hφs hφc hφJ hφ
    exact interval_endpoint_test_bound hac hστ hlam hs B hB hJ K hpar
      hdpos hdnonneg v hv φ hφs hφc hφJ hφ

/-! # The error-function killing estimate on a bounded interval

Both endpoint comparisons are proved from smooth terminal data. Evolution clauses
for a supplied kernel are obtained from the two analytic hypotheses by uniqueness.
-/

/-- Scalar marginal mass equals the ambient master mass of the same query. -/
theorem interval_parabolic_mass_eq_master {a c}
    hJ
    K
    B
    (hp : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    σ τ hστ v z
    hv :
    P K hJ (scalarQuery σ τ hστ v hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  obtain ⟨Q, hfirst, _⟩ := hp (fun _ _ _ _ => rfl)
  unfold P parabolicMarginalAmbientMeasure
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  exact HypoellipticAleksandrov.KineticAleksandrov.Decay.master_mass_eq_marginal_mass hJ K σ τ hστ v z hv (hfirst σ τ hστ ⟨v, hv⟩ z)

/-- The positive marginal is bounded by the half-line barrier at the nearer endpoint. -/
theorem interval_killing
    {lam Lam m Lb a c} (hac : a < c)
    B b
    (hsetting : SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b)
    hJ
    S
    K
    (hr : RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    (σ τ : ℝ) (hστ : σ < τ) v
    hv :
    (P K hJ (scalarQuery σ τ hστ.le v hv)).real univ ≤
      intervalErf (min (v 0 - a) (c - v 0) / (2 * Real.sqrt (lam * (τ - σ)))) := by
  have hp := (interval_evolution_clauses hac B b hsetting hJ S K hr).2.1
  have hleft := interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := 1) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      simpa [one_mul, PDE.vecOneCoordinate] using sub_pos.mpr
        (PDE.mem_oneDimensionalAxisBox_iff.mp hw).1)
    (fun w hw => by
      simpa using sub_nonneg.mpr (interval_coordinate_closure hw).1) v hv
  have hright := interval_endpoint_mass_bound hac hστ hsetting.1.1
    (s := -1) (e := c) (by norm_num) B hsetting.1 hJ K hp
    (fun w hw => by
      have h := PDE.mem_oneDimensionalAxisBox_iff.mp hw
      have hc : w 0 < c := h.2
      linarith)
    (fun w hw => by
      have h := (interval_coordinate_closure hw).2
      linarith) v hv
  rcases le_total (v 0 - a) (c - v 0) with hl | hr
  · rw [min_eq_left hl]
    simpa [intervalHeat] using hleft
  · rw [min_eq_right hr]
    convert hright using 1
    congr 2
    ring

/-- Fourier total variation is bounded by scalar marginal mass on the same kernel. -/
theorem interval_fourier_tv_le_mass {a c}
    hJ
    K
    B
    (hp : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    σ τ hστ v z ξ
    hv
    ν
    (hν : IsFourierProjection K (movingQuery σ τ hστ v z hv) ξ ν) :
    TV ν ≤ (P K hJ (scalarQuery σ τ hστ v hv)).real univ := by
  have h := (Measure.le_iff.mp (fourierProjection_variation_le K _ ξ ν hν))
    univ MeasurableSet.univ
  have hm : K.firstMarginal (movingQuery σ τ hστ v z hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
    rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  rw [hm, ← interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v z hv] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-! # The source unit-frequency block at interior points of case I -/

/-- Interior cancellation is uniform over interval location and length. -/
theorem interval_interior_block
    lam Lam m Lb (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∀ a c B b,
      SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
      ∀ hD
      S
      K,
      RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hD
        (zIndependentCoefficient B) b S K →
      IsDomainMonotoneEvolution (PDE.oneDimensionalAxisBox a c) stationary
        (zIndependentCoefficient B) b K →
      HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hD
        (zIndependentCoefficient B) K →
      ∀ ξ, PDE.vecNormSq ξ = 1 →
      ∀ σ v
      hv,
      PDE.euclideanBall v (blockOuter Lb) ⊆ PDE.oneDimensionalAxisBox a c →
      ∀ hL ν,
      IsFourierProjection K (movingQuery σ (σ + blockTime m Lb) hL v 0 hv) ξ ν →
      TV ν ≤ 1 - δ := by
  let hEvol := exists_terminalEvolution_of_classical
  have hd : 1 ≤ (1 : ℕ) := by norm_num
  have hLb := hm.trans_le hmLb
  obtain ⟨Cstar, hC, hcorr⟩ := corridors_retained_dominated 1 hd lam Lam hlam hlamLam
  obtain ⟨h, q0, hh, hq0, hcommon⟩ :=
    continued_common_minorant_trimming 1 hd lam Lam hlam hlamLam
  let δ0 := 3 / 4 * blockMass Cstar m Lb * h * q0
  let δ := min δ0 (1 / 2)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, lt_min (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4)
    (Real.exp_pos _)) hh) hq0) (by norm_num), hδ1, ?_⟩
  intro a c B b hsetting hD S K hreal hmono hpar ξ hξ σ v hv hfit hL ν hν
  let J := PDE.oneDimensionalAxisBox a c
  let ρ := blockRho Lb
  let η := blockEta m Lb
  let s := σ + blockL0 m
  let T := σ + blockTime m Lb
  let Ω := PDE.euclideanBall v (4 * ρ)
  have hρ := blockRho_pos hLb
  have hη := blockEta_pos hm hLb
  have hηρ : η < ρ := blockEta_lt_rho hLb
  have hστ : σ ≤ s := le_add_of_nonneg_right (blockL0_pos hm).le
  have hsT : s ≤ T := by
    dsimp [s, T, blockTime]
    nlinarith only [sq_nonneg ρ]
  have hsmallfit :=
    (PDE.euclideanBall_mono (by positivity : 0 ≤ 4 * ρ)
      (by dsimp [blockOuter]; linarith : 4 * ρ ≤ blockOuter Lb)).trans hfit
  have hvJ := by simpa only [movingDomain_stationary] using hv
  obtain ⟨α, -, -, hpaths⟩ := exists_opposite_paths m Lb σ hm hmLb
    J b hsetting.2.1 hsetting.2.2.2.2.1 ξ v hξ hfit
  let γ1 : ℝ → PDE.Vec 1 := fun _ => v
  let γ2 := fun r =>
    v + (α * tent (blockL0 m) (max 0 (min (blockL0 m) (r - σ)))) • ξ
  obtain ⟨hγ1, hγ2, hstart1, hstart2, hend1, hend2,
    hspeed1, hspeed2, htube, hphase⟩ := hpaths
  change γ1 σ = v at hstart1
  change γ2 σ = v at hstart2
  have hadm : IsAdmissibleEvolutionDomain (PDE.euclideanBall (0 : PDE.Vec 1) η) :=
    Or.inr (Or.inl ⟨0, η, hη, rfl⟩)
  have hΩadm : IsAdmissibleEvolutionDomain Ω :=
    Or.inr (Or.inl ⟨v, 4 * ρ, mul_pos (by norm_num) hρ, rfl⟩)
  obtain ⟨S1, K1, hreal1, -, hpar1, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam m Lb J B b hsetting _ γ1 hadm hγ1
  obtain ⟨S2, K2, hreal2, -, hpar2, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam m Lb J B b hsetting _ γ2 hadm hγ2
  obtain ⟨S0, K0, hreal0, hmono0, hpar0, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam m Lb J B b hsetting Ω stationary
      hΩadm (zeroCurve_piecewiseC1 1)
  have hv1 : v ∈ movingDomain (PDE.euclideanBall 0 η) γ1 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart1]
    simp [add_zero, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  have hv2 : v ∈ movingDomain (PDE.euclideanBall 0 η) γ2 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart2]
    simp [add_zero, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  let q1 := movingQuery σ s hστ v 0 hv1
  let q2 := movingQuery σ s hστ v 0 hv2
  let qD := movingQuery σ s hστ v 0 hv
  let qT := movingQuery σ T hL v 0 hv
  obtain ⟨-, -, -, -, hsupp1, hsupp2, hmass1, hmass2, hdom⟩ :=
    hcorr m Lb σ J B b hsetting S K hD hreal hmono γ1 γ2 v 0
      hγ1 hγ2 hstart1 hstart2 hend1 hend2 hspeed1 hspeed2
      (fun r => (htube r).1) (fun r => (htube r).2)
      S1 K1 S2 K2 hreal1 hreal2 hpar1 hpar2 q1 q2 qD rfl rfl rfl
  let μ1 := K1.master q1
  let μ2 := K2.master q2
  have hfμ1 : IsFiniteMeasure μ1 := ⟨(K1.mass_le_one q1).trans_lt ENNReal.one_lt_top⟩
  have hfμ2 : IsFiniteMeasure μ2 := ⟨(K2.mass_le_one q2).trans_lt ENNReal.one_lt_top⟩
  let N1 := ENNReal.ofReal (blockMass Cstar m Lb / (2 * μ1.real univ)) • μ1
  let N2 := ENNReal.ofReal (blockMass Cstar m Lb / (2 * μ2.real univ)) • μ2
  have hfN1 : IsFiniteMeasure N1 := by
    refine ⟨?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ1 univ)
  have hfN2 : IsFiniteMeasure N2 := by
    refine ⟨?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ2 univ)
  let R1 := N1.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState 1)
  let R2 := N2.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState 1)
  have hη4ρ : η ≤ 4 * ρ := by linarith
  obtain ⟨hR1, hmR1, hsupport1⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N1 (by
      rw [Measure.smul_apply, hsupp1, smul_zero])
  obtain ⟨hR2, hmR2, hsupport2⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N2 (by
      rw [Measure.smul_apply, hsupp2, smul_zero])
  have hfR1 : IsFiniteMeasure R1 := inferInstance
  have hfR2 : IsFiniteMeasure R2 := inferInstance
  let E1 := continuedMeasure K0 hsT R1
  let E2 := continuedMeasure K0 hsT R2
  have hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1 :=
    fun A ↦ continuedMeasure_apply K0 hsT R1
  have hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2 :=
    fun A ↦ continuedMeasure_apply K0 hsT R2
  let M := K.master qT
  have hfM : IsFiniteMeasure M := ⟨(K.mass_le_one qT).trans_lt ENNReal.one_lt_top⟩
  have hcontinued : E1 + E2 ≤ M := by
    apply continued_measures_dominated J Ω hD (PDE.isOpen_euclideanBall v (4 * ρ)).measurableSet
      B b S K S0 K0 hreal hreal0 hmono hΩadm hsmallfit σ s T hστ hsT qD qT
      ⟨rfl, rfl⟩ rfl R1 R2 _ E1 E2 hE1 hE2
    rw [hR1, hR2]
    exact hdom
  have hvΩ : v ∈ movingDomain Ω stationary (T - ρ ^ 2) := by
    rw [movingDomain_stationary]
    change PDE.vecNormSq (v - v) < _
    simpa [sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using sq_pos_of_pos (mul_pos (by norm_num) hρ)
  let qlate := scalarQuery (T - ρ ^ 2) T (sub_le_self _ (sq_nonneg ρ)) v hvΩ
  obtain ⟨-, -, hfloor, F1, F2, hF1, hF2, hFsum, hmap1, hmap2⟩ :=
    hcommon m Lb J B b hsetting v ρ T hvJ hρ hsmallfit
      S0 K0 hreal0 hpar0 hmono0 s (blockMass Cstar m Lb / 2) η (by dsimp [s, T, blockTime]; ring) hsT
        (div_pos (Real.exp_pos _) (by norm_num)) hη hηρ
      R1 R2 hfR1 hfR2 (hmR1.trans hmass1) (hmR2.trans hmass2) hsupport1 hsupport2
      E1 E2 M hfM hE1 hE2 hcontinued qlate rfl
  let Θ := ENNReal.ofReal (blockMass Cstar m Lb / 2 * h) •
    P K0 (PDE.isOpen_euclideanBall v (4 * ρ)).measurableSet qlate
  have hfE1 : IsFiniteMeasure E1 := inferInstance
  have hfE2 : IsFiniteMeasure E2 := inferInstance
  have hfF1 := isFiniteMeasure_of_le _ hF1
  have hfF2 := isFiniteMeasure_of_le _ hF2
  obtain ⟨hΦ, -, -, hf1, hf2⟩ := block_continued_phase_error hd lam Lam m Lb Cstar σ
    J B b hsetting hC ξ v 0 hξ hfit γ1 γ2 hγ1 hγ2 hstart1 hstart2 hend1 hend2
    (fun r => (htube r).1) (fun r => (htube r).2) hphase
    S1 K1 S2 K2 S0 K0 hreal1 hreal2 hreal0 hpar1 hpar2 hpar0 q1 q2 rfl rfl
    R1 R2 hR1 hR2 hsT E1 E2 F1 F2 hE1 hE2 hF1 hF2
  have hmass : blockMass Cstar m Lb * h * q0 / 2 ≤ Θ.real univ := by
    convert hfloor using 1
    ring
  have hphaseν : IsPhaseProjection (phaseCoordinate ξ 0) M ν := by
    intro A hA
    exact hν A hA
  have hcancel := (block_interior_cancellation ξ 0 M F1 F2 Θ (blockMass Cstar m Lb)
    h q0 _ _ (ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one qT)) hFsum hmap1 hmap2 hmass hΦ hf1 hf2 ν hphaseν).2
  exact hcancel.trans (sub_le_sub_left (min_le_left δ0 (1 / 2)) 1)

/-! # The uniform unit-frequency block on arbitrary bounded intervals -/

/-- A ball fits whenever both endpoint distances exceed its radius. -/
theorem interval_ball_subset_of_distance {a c R} (hR : 0 < R) v
    (hd : R < min (v 0 - a) (c - v 0)) :
    PDE.euclideanBall v R ⊆ PDE.oneDimensionalAxisBox a c := by
  intro w hw
  rw [PDE.mem_oneDimensionalAxisBox_iff]
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR,
    vecEuclideanNorm_vec_one] at hw
  have hh := abs_lt.mp hw
  have hl := (lt_min_iff.mp hd).1
  have hr := (lt_min_iff.mp hd).2
  simp [PDE.vecOneCoordinate]
  simp only [Pi.sub_apply] at hh
  constructor <;> linarith only [hh.1, hh.2, hl, hr]

open HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-! # Kinetic scaling of the length-independent interval unit block -/

/-- Arbitrary nonzero frequencies conditions on their kinetic time scale. -/
theorem interval_frequency_blocks
    lam Lam m Lb (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ L δ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      ∀ ξ, ξ ≠ 0 → ∀ σ v,
      ∀ ht,
      TV (intervalFourierKernel K σ
        (σ + L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht ξ v) ≤ 1 - δ := by
  obtain ⟨L, δ, hL, hδ, hδ1, hunit⟩ :
    ∃ L δ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
    S
    K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    ∀ ξ, PDE.vecNormSq ξ = 1 →
    ∀ σ v
    hv
    hL ν,
    IsFourierProjection K (movingQuery σ (σ + L) hL v 0 hv) ξ ν → TV ν ≤ 1 - δ := by
    obtain ⟨δ₁, hδ₁, hδ₁one, hi⟩ := interval_interior_block lam Lam m Lb
      hlam hlamLam hm hmLb
    have hR : 0 < blockOuter Lb := by
      unfold blockOuter
      have h := blockRho_pos (hm.trans_le hmLb)
      positivity
    let δ₂ := 1 - intervalHeat lam (blockTime m Lb) (blockOuter Lb)
    let δ := min δ₁ (min δ₂ (1 / 2))
    refine ⟨blockTime m Lb, δ, by
      unfold blockTime
      have h := blockL0_pos hm
      positivity, lt_min hδ₁ (lt_min (sub_pos.mpr (intervalErf_lt_one (by positivity))) (by norm_num)),
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), ?_⟩
    intro a c hac B b hs hJ S K hr ξ hξ σ v hv hL ν hν
    obtain ⟨hmono, hpar, _hcov⟩ := interval_evolution_clauses hac B b hs hJ S K hr
    by_cases hfit : PDE.euclideanBall v (blockOuter Lb) ⊆ PDE.oneDimensionalAxisBox a c
    · exact (hi a c B b hs hJ S K hr hmono hpar ξ hξ σ v hv hfit hL ν hν).trans
        (sub_le_sub_left (min_le_left _ _) 1)
    · have hbound := by
        have hb : min (v 0 - a) (c - v 0) ≤ blockOuter Lb := by
          by_contra hn
          exact hfit (interval_ball_subset_of_distance hR v (lt_of_not_ge hn))
        have ht : 0 < blockTime m Lb := by
          unfold blockTime
          have h := blockL0_pos hs.2.2.1
          positivity
        have hkill := interval_killing hac B b hs hJ S K hr
          σ (σ + blockTime m Lb) (lt_add_of_pos_right σ ht) v hv
        have htv := interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 σ (σ + blockTime m Lb) hL
          v 0 ξ hv ν hν
        have hnorm : σ + blockTime m Lb - σ = blockTime m Lb := by ring
        rw [hnorm] at hkill
        exact htv.trans (hkill.trans (intervalHeat_mono_distance hs.1.1 ht hb))
      have hδle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      linarith
  refine ⟨L, δ, hL, hδ, hδ1, ?_⟩
  intro a c hac B b hs hJ S K hr ξ hξ σ v ht
  obtain ⟨hrpos, hr2, hrunit⟩ := frequency_radius_identities hξ
  let r : {r : ℝ // 0 < r} := ⟨PDE.vecEuclideanNorm ξ ^ (-(1 / 3 : ℝ)), hrpos⟩
  let hmap := mapsDomain_interval a c σ v.1 0 b r
  let hDr := measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v.1 r)
  let K' := KineticAffineScaling.pushKernel hmap K
  have hr' := by
    have h := KineticAffineScaling.realizes_pushKernel
      (mapsDomain_interval a c σ v.1 0 b r)
      (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac)) continuous_const
      (measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v.1 r)) hr
    rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift] at h
    exact h
  have hv' : 0 ∈ movingDomain (scaledDomain (PDE.oneDimensionalAxisBox a c) v.1 r) stationary 0 := by
    rw [movingDomain_stationary]
    change _ ∈ PDE.oneDimensionalAxisBox a c
    simp
  let q' := movingQuery 0 L hL.le 0 0 hv'
  let ν' := fourierProjection K' q' (r.1 ^ 3 • ξ)
  have hν' := fourierProjection_spec K' q' (r.1 ^ 3 • ξ)
  have hunit' := hunit ((a - v.1 0) / r.1) ((c - v.1 0) / r.1)
    (scaled_interval_endpoints hac v.1 r) (scaledCoefficient B σ v.1 r) (scaledDrift b v.1 r)
  rw [← scaledDomain_interval] at hunit'
  have hbound := hunit' (by
      rw [scaledDomain_interval]
      exact ⟨scaledCoefficient_sectionTwo lam Lam B hs.1 σ v.1 r, scaledDrift_smooth b v.1 r hs.2.1, hs.2.2.1, hs.2.2.2.1, scaledDrift_transportBounds b v.1 r hs.2.2.2.2.1, Or.inr ⟨rfl, (a - v.1 0) / ↑r, (c - v.1 0) / ↑r, scaled_interval_endpoints hac v.1 r, rfl⟩⟩) hDr (fiberOperator K' hDr) K' hr' (r.1 ^ 3 • ξ) hrunit
    0 0 hv' (by positivity) ν' (by
      simpa using hν')
  let ν := intervalFourierKernel K σ
    (σ + L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht ξ v
  have hquery : KineticAffineScaling.queryMap hmap q' =
      movingQuery σ (σ + L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))) ht v.1 0
        (by simp) := by
    apply Subtype.ext
    change (σ + r.1 ^ 2 * 0, σ + r.1 ^ 2 * L,
      v.1 + r.1 • (0 : PDE.Vec 1), 0 +
        (r.1 ^ 2 * 0) • b v.1 + r.1 ^ 3 • (0 : PDE.Vec 1)) = _
    change (σ + r.1 ^ 2 * 0, σ + r.1 ^ 2 * L,
      v.1 + r.1 • (0 : PDE.Vec 1), 0 +
        (r.1 ^ 2 * 0) • b v.1 + r.1 ^ 3 • (0 : PDE.Vec 1)) =
      (σ, σ + L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ)), v.1, 0)
    simp only [mul_zero, add_zero, smul_zero, zero_smul]
    rw [hr2, mul_comm]
  have htv := (realizes_ofRadius_interval_fourier_tv a c σ hac v.1 0 b r hr hr'
    q' ξ ν ν' (by
      rw [hquery]
      exact intervalFourierKernel_spec K _ _ ht ξ v) hν').2
  change (totalVariationNorm ν).toReal ≤ _
  rw [htv]
  exact hbound

open scoped ENNReal

/-! # Natural block iteration of the Fourier composition bound -/

/-- Each full block contributes its contraction; the leftover interval contributes at most one. -/
theorem interval_natural_block_iteration {a b}
    K
    hJ
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a b) stationary hJ K)
    ξ {T c : ℝ} (hT : 0 < T) (_hc : 0 ≤ c)
    (hstep : ∀ s v,
      totalVariationNorm (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤
        ENNReal.ofReal c) (k : ℕ) σ τ hστ
    (hk : k * T ≤ τ - σ) v :
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ ENNReal.ofReal c ^ k := by
  induction k generalizing σ τ v with
  | zero => exact intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ v
  | succ k ih =>
    let r := σ + T
    have hσr : σ ≤ r := le_add_of_nonneg_right hT.le
    have hrτ : r ≤ τ := by
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Nat.cast_succ] at hk
      nlinarith only [hk, hT, hn]
    have htail :=
      iSup_le (ih r τ hrτ (by
        rw [Nat.cast_succ] at hk
        linarith only [hk]))
    calc
      _ ≤ totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
          ⨆ w : PDE.oneDimensionalAxisBox a b,
            totalVariationNorm (intervalFourierKernel K r τ hrτ ξ w) :=
        intervalFourierKernel_totalVariation_composition K hJ hcomp hcov σ r τ hσr hrτ ξ v
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal c ^ k := mul_le_mul' (hstep σ v) htail
      _ = ENNReal.ofReal c ^ (k + 1) := by rw [pow_succ, mul_comm]

/-! # Exponential iteration and the fixed-length killing block -/

/-- Full-block contractions imply exponential decay, including durations shorter than a block. -/
theorem interval_exponential_of_blocks {a c T q : ℝ}
    K
    hJ
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ K)
    (hT : 0 < T) (hq : 0 < q) (hq1 : q ≤ 1) ξ
    (hsteps : ∀ s v,
      TV (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤ q)
    σ τ hστ v :
    TV (intervalFourierKernel K σ τ hστ ξ v) ≤
      q⁻¹ * Real.exp (-(-Real.log q / T) * (τ - σ)) := by
  let x := (τ - σ) / T
  have hx := div_nonneg (sub_nonneg.mpr hστ) hT.le
  have hn := interval_natural_block_iteration K hJ hcomp hcov ξ hT hq.le (by
    intro s w
    rw [← ENNReal.ofReal_toReal
      (ne_of_lt ((intervalFourierKernel_totalVariation_le_one K _ _ _ ξ w).trans_lt
        ENNReal.one_lt_top))]
    exact ENNReal.ofReal_le_ofReal (hsteps s w))
    (Nat.floor x) σ τ hστ (by
      calc (Nat.floor x) * T ≤ x * T :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hx) hT.le
        _ = τ - σ := div_mul_cancel₀ _ hT.ne') v
  have hr := ENNReal.toReal_mono (by simp) hn
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le] at hr
  have he := decay_power_exponential hq hT (τ - σ) 1
  simp only [mul_one] at he
  exact hr.trans ((decay_floor_power hq hq1).trans_eq he)

/-- Every Fourier mode contracts over one squared-length killing block. -/
theorem interval_killing_block
    {lam Lam m Lb a c} (hac : a < c)
    B b
    (hs : SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b)
    hJ
    S
    K
    (hr : RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K)
    σ ξ v
    ht :
    TV (intervalFourierKernel K σ (σ + (c - a) ^ 2) ht ξ v) ≤
      intervalErf (1 / (4 * Real.sqrt lam)) := by
  have hlen := sub_pos.mpr hac
  have hT := sq_pos_of_pos hlen
  have hv : v.1 ∈ movingDomain (PDE.oneDimensionalAxisBox a c) stationary σ := by simp
  have htv := interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 σ (σ + (c - a) ^ 2) ht
    v.1 0 ξ hv _ (intervalFourierKernel_spec K _ _ ht ξ v)
  have hkill := interval_killing hac B b hs hJ S K hr σ (σ + (c - a) ^ 2)
    (lt_add_of_pos_right σ hT) v.1 hv
  have he : σ + (c - a) ^ 2 - σ = (c - a) ^ 2 := by ring
  rw [he] at hkill
  have hd : min (v.1 0 - a) (c - v.1 0) ≤ (c - a) / 2 := by
    grind
  have hm := intervalHeat_mono_distance hs.1.1 hT hd
  rw [show intervalHeat lam ((c - a) ^ 2) ((c - a) / 2) = intervalErf (1 / (4 * Real.sqrt lam)) from by
      unfold intervalHeat
      rw [Real.sqrt_mul hs.1.1.le, Real.sqrt_sq_eq_abs, abs_of_pos hlen]
      congr 1
      field_simp
      ring] at hm
  exact htv.trans (hkill.trans hm)

/-! # Exponential loss of mass through the interval boundary -/

section
variable (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length)
include hlam hlength

/-- The scalar mass has the source killing decay with the exact squared-length rate. -/
theorem interval_mass_decay :
    ∃ C k, 0 < C ∧ 0 < k ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ τ hστ (v : PDE.oneDimensionalAxisBox a c),
      (P K hJ (scalarQuery σ τ hστ v.1
        (by simpa only [movingDomain_stationary] using v.2))).real univ ≤
        C * Real.exp (-k * (τ - σ)) := by
  let q := intervalErf (1 / (4 * Real.sqrt lam))
  have hx : 0 < 1 / (4 * Real.sqrt lam) := by positivity
  have hq : 0 < intervalErf (1 / (4 * Real.sqrt lam)) := by
    rw [← intervalErf_zero]
    exact strictMono_intervalErf hx
  have hq1 := intervalErf_lt_one hx.le
  have hT := sq_pos_of_pos hlength
  refine ⟨q⁻¹, -Real.log q / length ^ 2, inv_pos.mpr hq,
    div_pos (neg_pos.mpr (Real.log_neg hq hq1)) hT, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v
  obtain ⟨_hm, hp, hc⟩ := interval_evolution_clauses hac B b hs hJ S K hr
  have interval_zero_tv_eq_mass :
    TV (intervalFourierKernel K σ τ hστ 0 v) =
    (P K hJ (scalarQuery σ τ hστ v.1
      (by simpa only [movingDomain_stationary] using v.2))).real univ := by
    let q : EvolutionQuery (PDE.oneDimensionalAxisBox a c) stationary := movingQuery σ τ hστ v.1 0
      (by simp)
    have hm : K.firstMarginal q univ = K.master q univ := by
      rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
        Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    have : IsFiniteMeasure (K.firstMarginal q) :=
      ⟨by simp⟩
    rw [(fourierProjection_zero_measure K _ _ (intervalFourierKernel_spec K σ τ hστ 0 v))]
    change (((K.firstMarginal q).withDensityᵥ (fun _ => (1 : ℂ))).variation univ).toReal = _
    rw [Measure.variation_withDensityᵥ (integrable_const 1)]
    simp only [enorm_one]
    change (((K.firstMarginal q).withDensity 1) univ).toReal = _
    rw [withDensity_one, hm]
    unfold Measure.real
    rw [interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v.1 0]
  rw [← interval_zero_tv_eq_mass]
  apply interval_exponential_of_blocks K hJ hr.2.2.2 hc hT hq hq1.le 0
  intro s w
  simpa [hlen] using (interval_killing_block hac B b hs hJ S K hr s 0 w
    (le_add_of_nonneg_right (sq_nonneg (c - a))))

end

/-! # Frequency decay uniformly over interval location and length -/

/-! # Combined kinetic Fourier decay on bounded intervals

Frequency decay on the first half and killing decay on the second half give the
source rate `1 + |ξ|^(2/3)`. Constants are chosen before the interval position,
coefficients, query times, starting velocity, and frequency.
-/

/-- Real bounds for the two factors imply a real product bound for composition. -/
theorem interval_composition_real_bound {a c F G}
    K
    hJ
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ K)
    σ r τ hσr hrτ ξ
    v (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hhead : TV (intervalFourierKernel K σ r hσr ξ v) ≤ F)
    (htail : ∀ w,
      TV (intervalFourierKernel K r τ hrτ ξ w) ≤ G) :
    TV (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤ F * G := by
  have hfinite :=
    fun s t hst w => ne_of_lt
      ((intervalFourierKernel_totalVariation_le_one K s t hst ξ w).trans_lt
        ENNReal.one_lt_top)
  have hhead' := ENNReal.ofReal_le_ofReal hhead
  rw [ENNReal.ofReal_toReal (hfinite σ r hσr v)] at hhead'
  have h := (intervalFourierKernel_totalVariation_composition K hJ hcomp hcov
    σ r τ hσr hrτ ξ v).trans (mul_le_mul' hhead' (by
      apply iSup_le
      intro w
      rw [← ENNReal.ofReal_toReal (hfinite r τ hrτ w)]
      exact ENNReal.ofReal_le_ofReal (htail w)))
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF, ENNReal.toReal_ofReal hG] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h

/-- The case-I decay estimate, conditional only on Hörmander's theorem and Lieberman's Theorem 5.14.
-/
theorem interval_fourier_decay
    lam Lam m Lb length (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C k, 0 < C ∧ 0 < k ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ τ hστ v ξ
      hv
      ν,
      IsFourierProjection K (movingQuery σ τ hστ v 0 hv) ξ ν →
      TV ν ≤ C * Real.exp (-k * (τ - σ) *
        (1 + PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) := by
  obtain ⟨L, δ, hL, hδ, hδ1, hsteps⟩ := interval_frequency_blocks
    lam Lam m Lb hlam hlamLam hm hmLb
  obtain ⟨hC, hk₁⟩ := decay_constants hδ hδ1 hL
  let C₁ := (1 - δ)⁻¹
  let k₁ := -Real.log (1 - δ) / L
  have hC₁ := zero_lt_one.trans_le hC
  have hfreq : ∀ a c (_hac : a < c) B b, SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b → ∀ hJ S K, RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ (zIndependentCoefficient B) b S K → ∀ σ τ hστ ξ v, TV (intervalFourierKernel K σ τ hστ ξ v) ≤ C₁ * Real.exp (-k₁ * (τ - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
    intro a c hac B b hs hJ S K hr σ τ hστ ξ v
    by_cases hξ : ξ = 0
    · subst ξ
      simpa [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Real.sqrt_zero, Real.zero_rpow, mul_zero, Real.exp_zero,
        mul_one] using (ENNReal.toReal_mono ENNReal.one_ne_top
          (intervalFourierKernel_totalVariation_le_one K σ τ hστ 0 v)).trans hC
    · have hN := frequency_norm_pos hξ
      let N := PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
      let T := L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))
      have hTdef : T = L / N := by
        dsimp [T, N]
        rw [Real.rpow_neg hN.le]
        rfl
      have hT : 0 < T := by bound
      have hb := interval_exponential_of_blocks K hJ hr.2.2.2
        (interval_evolution_clauses hac B b hs hJ S K hr).2.2 hT (sub_pos.mpr hδ1)
        (by linarith only [hδ] : 1 - δ ≤ 1) ξ
        (fun s w => hsteps a c hac B b hs hJ S K hr ξ hξ s w
          (le_add_of_nonneg_right hT.le)) σ τ hστ v
      have he : -(-Real.log (1 - δ) / T) * (τ - σ) =
          -(-Real.log (1 - δ) / L) * (τ - σ) * N := by
        rw [hTdef]
        field_simp
      rw [he] at hb
      exact hb
  obtain ⟨C, k, hC₂, hk₂, hmass⟩ := interval_mass_decay
    lam Lam m Lb length hlam hlength
  let C₂ := C
  let k₂ := k
  have hkill : ∀ a c (_hac : a < c) B b, SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b → ∀ hJ S K, RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ (zIndependentCoefficient B) b S K → c - a = length → ∀ σ τ hστ ξ v, TV (intervalFourierKernel K σ τ hστ ξ v) ≤ C₂ * Real.exp (-k₂ * (τ - σ)) := by
    intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
    exact (interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 σ τ hστ v.1 0 ξ
      (by simp) _
      (intervalFourierKernel_spec K σ τ hστ ξ v)).trans
      (hmass a c hac B b hs hJ S K hr hlen σ τ hστ v)
  let k := min k₁ k₂ / 2
  refine ⟨C₁ * C₂, k, mul_pos hC₁ hC₂, div_pos (lt_min hk₁ hk₂) (by norm_num), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ v ξ hv ν hν
  let w : PDE.oneDimensionalAxisBox a c :=
    ⟨v, by simpa using hv⟩
  have heq : ν = intervalFourierKernel K σ τ hστ ξ w := by
    apply VectorMeasure.ext
    intro E hE
    exact (hν E hE).trans (intervalFourierKernel_spec K σ τ hστ ξ w E hE).symm
  rw [heq]
  let r := (σ + τ) / 2
  have hσr : σ ≤ r := by dsimp [r]; linarith only [hστ]
  have hrτ : r ≤ τ := by dsimp [r]; linarith only [hστ]
  have hb := interval_composition_real_bound K hJ hr.2.2.2
    (interval_evolution_clauses hac B b hs hJ S K hr).2.2 σ r τ hσr hrτ ξ w
    (mul_pos hC₁ (Real.exp_pos _)).le (mul_pos hC₂ (Real.exp_pos _)).le
    (hfreq a c hac B b hs hJ S K hr σ r hσr ξ w)
    (hkill a c hac B b hs hJ S K hr hlen r τ hrτ ξ)
  have hmul :
      C₁ * Real.exp (-k₁ * (r - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) *
        (C₂ * Real.exp (-k₂ * (τ - r))) =
      C₁ * C₂ * Real.exp (-k₁ * (r - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ) +
        -k₂ * (τ - r)) := by rw [Real.exp_add]; ring
  rw [hmul] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_pos hC₁ hC₂).le)
  have hN : 0 ≤ PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ) := Real.rpow_nonneg
    (Real.sqrt_nonneg _) _
  have htime := sub_nonneg.mpr hστ
  dsimp [r, k]
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_left k₁ k₂)
    (mul_nonneg htime hN), mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) htime]

end HypoellipticAleksandrov.KineticAleksandrov.Interval
