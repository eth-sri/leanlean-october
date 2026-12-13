module

public import PottsDiscontinuity.CorrLength.RotatedFreeLimit
public import PottsDiscontinuity.Duality.Discontinuity
public import PottsDiscontinuity.Potts.FreeSpinFormula

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.PottsThm

open MeasureTheory Filter Topology FK Potts CorrLength Classical Duality

theorem free_spin_rate_of_rc_rate (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 0 < β)
    (φ : ProbabilityMeasure LatticeConfiguration)
    (hφ : Tendsto (boxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 φ))
    (hφrc : IsRCInfiniteVolumeLimit (fkParameters q hq β hβ).toP
      (fkParameters q hq β hβ).toQ 0 φ.toMeasure)
    (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : IsPottsInfiniteVolumeLimit q β 0 μ.toMeasure)
    (L : ℝ)
    (hL : Tendsto
      (fun n : ℕ => -(1 / n) * Real.log
        (φ.toMeasure.real {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}))
      atTop (𝓝 L)) :
    Tendsto
      (fun n : ℕ => -(1 / n) * Real.log
        (μ.toMeasure.real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q))
      atTop (𝓝 L) := by
  let c := 1 - 1 / (q : ℝ)
  have hc : 0 < c := by
    rw [sub_pos]; exact (div_lt_one (by positivity)).2 (by simpa)
  have hconn (n : ℕ) : 0 < φ.toMeasure.real
      {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)} := by
    have hevent : CorrLength.connectionEvent (0, 0) (diagonalSite n) =
        {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)} := by
      ext ω
      exact connectionEvent_iff_rcInfiniteReachable ..
    rw [← hevent]
    apply isRCInfiniteVolumeLimit_connection_positive <;> assumption
  have hfactor (n : ℕ) :
      μ.toMeasure.real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q =
        c * φ.toMeasure.real
          {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)} := by
    simp [free_spin_correlation q hq β hβ φ hφ μ hμ, c]
  have hlog (n : ℕ) :
      Real.log (μ.toMeasure.real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q) =
        Real.log c + Real.log
          (φ.toMeasure.real
            {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}) := by
    rw [hfactor]
    exact Real.log_mul hc.ne' (hconn n).ne'
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => -(1 / n) * Real.log c) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ => (-Real.log c) * (n : ℝ)⁻¹) atTop
        (𝓝 ((-Real.log c) * 0)) := tendsto_const_nhds.mul hinv
    have heq : (fun n : ℕ => -(1 / n) * Real.log c) =
        (fun n : ℕ => (-Real.log c) * (n : ℝ)⁻¹) := by
      funext n
      ring
    rw [heq]
    simpa using hprod
  have hseq :
      (fun n : ℕ => -(1 / n) * Real.log
        (μ.toMeasure.real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q)) =
      (fun n : ℕ =>
        -(1 / n) * Real.log
            (φ.toMeasure.real
              {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}) +
          -(1 / n) * Real.log c) := by
    funext n
    rw [hlog]
    ring
  rw [hseq]
  simpa using hL.add hsmall

private lemma optionUnit_setoid_bot (R : Setoid (Option PUnit))
    (h : ¬ R (some PUnit.unit) none) : R = ⊥ := by
  apply bot_unique
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => solve_by_elim
  | some a =>
    cases a
    cases b with
    | none => solve_by_elim
    | some b => rfl

private lemma card_optionUnit_quotient_bot :
    Nat.card (Quotient (⊥ : Setoid (Option PUnit))) = 2 := by
  calc
    _ = Nat.card (Option PUnit) :=
      Nat.card_congr Setoid.quotientBotEquiv
    _ = 2 := by norm_num

private lemma wired_one_point_kernel_off_pin (q : ℕ)
    (R : Setoid (Option PUnit)) (pin color : Set.Icc 1 q) (hcolor : color ≠ pin) :
    pinnedClusterCylinderProbability R some (fun _ : PUnit => color) none pin =
      if R (some PUnit.unit) none then 0 else (q : ℝ)⁻¹ := by
  have hid : markedMap some none = (id : Option PUnit → Option PUnit) := by
    funext a
    cases a <;> rfl
  have hcount : observedClassCount R (markedMap some none) = Nat.card (Quotient R) := by
    rw [hid]
    rfl
  by_cases h : R (some PUnit.unit) none
  · have hcompat : ¬ R.comap (markedMap some none) ≤
        Setoid.ker (markedMap (fun _ : PUnit => color) pin) := by
      intro hle
      have hrel : R.comap (markedMap some none) (some PUnit.unit) none := h
      have heq := hle hrel
      contradiction
    unfold pinnedClusterCylinderProbability
    rw [ite_eq_right hcompat, ite_eq_left h]
  · have hbot := optionUnit_setoid_bot R h
    have hcount' : observedClassCount R (markedMap some none) = 2 := by
      rw [hcount, hbot, card_optionUnit_quotient_bot]
    rw [pinnedClusterCylinderProbability, ite_eq_left (by
      simp_all), hcount', card_pottsColors]
    grind

/-- At a wired Potts limit, a non-pinned colour at one site has probability at
most `1/q`. -/
theorem wired_off_color_probability_le_uniform (q : ℕ) (hq : 2 ≤ q)
    (β : ℝ) (hβ : 0 < β) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure LatticeConfiguration)
    (hφ : Tendsto (wiredBoxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure)
    (x : ℤ × ℤ) (color : Set.Icc 1 q)
    (hcolor : color ≠ boundaryColor q i hi) :
    μ.toMeasure.real {σ | σ x = color} ≤ 1 / q := by
  let v : Unit → ℤ × ℤ := fun _ => x
  let ξ : Unit → Set.Icc 1 q := fun _ => color
  have hevent : {σ : SpinSpace q | σ x = color} =
      spinObservationEvent q v ξ := by
    simp [spinObservationEvent, v, ξ]
  rw [hevent, wired_spin_observation_formula q hq β hβ i hi φ hφ μ hμ v ξ]
  let r := infiniteWiredPartition (Option.map v)
  have hkernel (R : Setoid (Option Unit)) :
      pinnedClusterCylinderProbability R some ξ none (boundaryColor q i hi) =
        if R (some PUnit.unit) none then 0 else (q : ℝ)⁻¹ := by
    apply wired_one_point_kernel_off_pin <;> assumption
  rw [funext hkernel]
  have hkernel_affine :
      (fun R : Setoid (Option Unit) => if R (some PUnit.unit) none then 0 else (q : ℝ)⁻¹) =
        fun R => 0 + (1 / (q : ℝ)) * (if ¬ R (some PUnit.unit) none then 1 else 0) := by
    simp
  have hprob : φ.toMeasure.real {ω | ¬ r ω (some PUnit.unit) none} ≤ 1 := by
    simp
  calc
    _ =
        (1 / q) * φ.toMeasure.real {ω | ¬ r ω (some PUnit.unit) none} := by
      rw [hkernel_affine]
      simpa using partitionExpectation_affine_indicator φ.toMeasure r
        (infiniteWiredPartition_measurableSet (Option.map v))
        (fun R => ¬ R (some PUnit.unit) none) 0 (1 / q)
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hprob (by positivity)

/-- A free Edwards--Sokal limit has a uniform one site marginal. -/
theorem free_one_site_probability (q : ℕ) (hq : 2 ≤ q)
    (β : ℝ) (hβ : 0 < β)
    (φ : ProbabilityMeasure LatticeConfiguration)
    (hφ : Tendsto (boxProbabilityMeasure (fkParameters q hq β hβ) (0, 0))
      atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : IsPottsInfiniteVolumeLimit q β 0 μ.toMeasure)
    (x : ℤ × ℤ) (color : Set.Icc 1 q) :
    μ.toMeasure.real {σ | σ x = color} = 1 / q := by
  let v : Unit → ℤ × ℤ := fun _ => x
  let ξ : Unit → Set.Icc 1 q := fun _ => color
  have hevent : {σ : SpinSpace q | σ x = color} =
      spinObservationEvent q v ξ := by
    simp [spinObservationEvent, v, ξ]
  rw [hevent, free_spin_observation_formula q hq β hβ φ hφ μ hμ v ξ]
  let r := infiniteFreePartition v
  have hkernel (R : Setoid Unit) :
      clusterCylinderProbability R id ξ = 1 / q := by
    have hcount : observedClassCount R id = 1 := Nat.card_unique
    rw [clusterCylinderProbability, ite_eq_left (by
      intro a b _
      simp), hcount, card_pottsColors, pow_one, one_div]
  have hexpect : partitionExpectation φ.toMeasure r
      (fun R => clusterCylinderProbability R id ξ) =
        1 / q := by
    rw [funext hkernel]
    unfold partitionExpectation
    rw [← Finset.sum_mul, sum_partition_mass φ.toMeasure r (infiniteFreePartition_measurableSet v), one_mul]
  assumption

/-- Positive wired percolation makes the pinned one site colour strictly more
likely than a uniform colour. -/
theorem wired_pinned_one_site_probability_gt (q : ℕ) (hq : 2 ≤ q)
    (β : ℝ) (hβ : 0 < β) (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ))
    (φ : ProbabilityMeasure LatticeConfiguration)
    (hφ : Tendsto (wiredBoxProbabilityMeasure (fkParameters q hq β hβ)
      (0, 0)) atTop (𝓝 φ))
    (μ : ProbabilityMeasure (SpinSpace q))
    (hμ : IsPottsInfiniteVolumeLimit q β i μ.toMeasure)
    (hpos : 0 < φ.toMeasure.real
      {ω | clusterIsInfinite (rcInfiniteOpenGraph ω) (0, 0)}) :
    1 / q < μ.toMeasure.real
      {σ | (σ (0, 0) : ℕ) = i} := by
  rw [wired_origin_spin_probability q hq β hβ i hi φ hφ μ hμ]
  have hqpos : (0 : ℝ) < q := by positivity
  have hc : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos]
    exact (div_lt_one hqpos).2 (by simpa)
  nlinarith [mul_pos hc hpos]

theorem pottsCriticalBeta_pos (q : ℕ) (hq : 4 < q) : 0 < pottsCriticalBeta q := by
  apply Real.log_pos
  have hqreal : (4 : ℝ) < q := by exact_mod_cast hq
  have hs := Real.sqrt_pos.2 (by linarith)
  linarith

def criticalFKParameters (q : ℕ) (hq : 4 < q) : FK.Parameters :=
  fkParameters q (by omega) (pottsCriticalBeta q) (pottsCriticalBeta_pos q hq)

theorem fkCritical_toP_toQ (q : ℕ) (hq : 4 < q) :
    (criticalFKParameters q hq).toP =
        (PottsDiscontinuity.FK.criticalParameters
          ⟨q, by
            change _ ≤ _
            exact_mod_cast (show 1 ≤ q by omega)⟩).toP ∧
    (criticalFKParameters q hq).toQ =
        (PottsDiscontinuity.FK.criticalParameters
          ⟨q, by
            change _ ≤ _
            exact_mod_cast (show 1 ≤ q by omega)⟩).toQ := by
  constructor
  · apply Subtype.ext
    exact bondProbability_pottsCriticalBeta q (by omega)
  · rfl

/-- Select the free limit and all `q` positively pinned limits at the frozen
critical inverse temperature, retaining their Edwards--Sokal colorings. -/
theorem exists_critical_coloured_limits (q : ℕ) (hq : 4 < q) :
    ∃ (μ : Fin (q + 1) → ProbabilityMeasure (SpinSpace q))
      (φ₀ : ProbabilityMeasure LatticeConfiguration)
      (φp : Fin q → ProbabilityMeasure LatticeConfiguration),
      IsRCInfiniteVolumeLimit (criticalFKParameters q hq).toP
        (criticalFKParameters q hq).toQ 0 φ₀.toMeasure ∧
      IsPottsInfiniteVolumeLimit q (pottsCriticalBeta q) 0 (μ 0).toMeasure ∧
      IsFreeEdwardsSokalColouring q φ₀.toMeasure (μ 0).toMeasure ∧
      (∀ i : Fin q,
        IsRCInfiniteVolumeLimit (criticalFKParameters q hq).toP
          (criticalFKParameters q hq).toQ 1 (φp i).toMeasure ∧
        IsPottsInfiniteVolumeLimit q (pottsCriticalBeta q) i.succ
          (μ i.succ).toMeasure ∧
        IsWiredEdwardsSokalColouring q (φp i).toMeasure i.succ
          (by simp) (μ i.succ).toMeasure) := by
  have hβ := pottsCriticalBeta_pos q hq
  obtain ⟨φ₀, μ₀, hRC₀, hμ₀, hES₀⟩ :=
    exists_free_potts_limit_with_colouring q (by omega) (pottsCriticalBeta q) hβ
  have hpos (i : Fin q) :
      ∃ (φ : ProbabilityMeasure LatticeConfiguration)
        (μ : ProbabilityMeasure (SpinSpace q)),
        IsRCInfiniteVolumeLimit (criticalFKParameters q hq).toP
          (criticalFKParameters q hq).toQ 1 φ.toMeasure ∧
        IsPottsInfiniteVolumeLimit q (pottsCriticalBeta q) i.succ μ.toMeasure ∧
        IsWiredEdwardsSokalColouring q φ.toMeasure i.succ
          (by simp) μ.toMeasure := by
    obtain ⟨φ, μ, hRC, hμ, hES⟩ :=
      exists_wired_potts_limit_with_colouring q (by omega) (pottsCriticalBeta q) hβ
        i.succ (by simp)
    refine ⟨φ, μ, ?_, hμ, hES⟩
    assumption
  choose φp μp hRCp hμp hESp using hpos
  refine ⟨Fin.cases μ₀ μp, φ₀, φp, ?_, ?_, ?_, ?_⟩
  · assumption
  · assumption
  · assumption
  · aesop

end PottsDiscontinuity.PottsThm
