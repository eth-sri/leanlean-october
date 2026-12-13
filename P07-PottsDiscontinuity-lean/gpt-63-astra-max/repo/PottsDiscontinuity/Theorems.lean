module

public import PottsDiscontinuity.Analysis.Asymptotic13
public import PottsDiscontinuity.PottsThm.ColoringPushforward
public import PottsDiscontinuity.PottsThm.MixtureSeparation
public import PottsDiscontinuity.RCMProof.Item3

@[expose] public section

/-!
# Discontinuity of the phase transition for q > 4

Theorems 1.1 and 1.2 of Duminil-Copin, Gagnebin, Harel, Manolescu and Tassion.
Both proofs use the positive diagonal rate `RCMProof.critical_rate`.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace PottsDiscontinuity

/-- **Theorem 1.2**, the final assertions: positivity of the right side of (1.2) and (1.3)
(arXiv:1611.09877v2, p. 4). Here `λ = arcosh(√q / 2)` is the `λ > 0` with `cosh λ = √q / 2`. -/
theorem rc_theorem_1_2_positivity_eq_1_3 :
    (∀ q : ℝ, 4 < q → ∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
      ∃ S T : ℝ,
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
            (-1) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
        HasSum (fun k : ℕ => 4 / ((2 * k + 1) * Real.sinh (π ^ 2 * (2 * k + 1) / (2 * lam)))) T ∧
        0 < lam + 2 * S ∧ lam + 2 * S = T) ∧
    Asymptotics.IsEquivalent (𝓝[>] 4)
      (fun q => ∑' k : ℕ, 4 / ((2 * k + 1) *
        Real.sinh (π ^ 2 * (2 * k + 1) / (2 * Real.arcosh (Real.sqrt q / 2)))))
      (fun q => 8 * Real.exp (-(π ^ 2 / Real.sqrt (q - 4)))) :=
  ⟨fun _ _ lam hlam _ => identity44 lam hlam, asymptotic13⟩

/-- **Theorem 1.2**, items 1–3 including (1.2) (arXiv:1611.09877v2, p. 4). -/
theorem rc_theorem_1_2 (q : ℝ) (hq : 4 < q) :
    ∃ φ : Fin 2 → Measure (squareLattice.edgeSet → Bool),
      (∀ i, IsRCInfiniteVolumeLimit (rcCriticalParameter ⟨q, Set.mem_Ici.2 (by linarith)⟩)
        ⟨q, Set.mem_Ioi.2 (by linarith)⟩ i
        (φ i)) ∧
      φ 1 ≠ φ 0 ∧
      (φ 1).real {ω | ∃ x, {y | (rcInfiniteOpenGraph ω).Reachable x y}.Infinite} = 1 ∧
      (∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
        ∃ S : ℝ,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
              (-1) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
          Tendsto (fun n : ℕ => -(1 / n) *
              Real.log ((φ 0).real {ω | (rcInfiniteOpenGraph ω).Reachable (0, 0) (diagonalSite n)}))
            atTop (𝓝 (lam + 2 * S))) := by
  let Q : Set.Ici (1 : ℝ) := ⟨q, Set.mem_Ici.mpr (by linarith)⟩
  choose φ hφ using FK.exists_isRCInfiniteVolumeLimit_interior (FK.criticalParameters Q)
  have rate := RCMProof.critical_rate q hq (φ 0) (hφ 0)
  obtain ⟨hl, hc⟩ := arcosh_pos_of_gt4 q hq
  obtain ⟨_, _, hr, hp⟩ := rate _ hl hc
  obtain ⟨hz, _, ho⟩ := Duality.critical_discontinuity_of_pos_diagonal_rate Q _ _ (hφ 0) (hφ 1) _ hp hr
  refine ⟨φ, hφ, fun e => zero_ne_one (hz.symm.trans (e ▸ ho)), ?_, fun l hl h => ?_⟩
  · exact (congrArg ENNReal.toReal ho).trans ENNReal.toReal_one
  obtain ⟨S, hs, hrate, _⟩ := rate l hl h
  exact ⟨S, hs, hrate⟩

open FK Potts PottsThm

/-- Transfer ergodicity of the sampled colouring to a limit law by cylinder uniqueness. -/
private theorem ergodic_of_cylinders {q : ℕ} (hq : 2 ≤ q)
    {ν : Measure (SpinSpace q)} {μ : ProbabilityMeasure (SpinSpace q)}
    (hp : IsProbabilityMeasure ν) (he : IsTranslationErgodic ν)
    (h : ∀ A ξ, ν.real (spinCylinder q A ξ) = μ.toMeasure.real (spinCylinder q A ξ)) :
    IsTranslationErgodic μ.toMeasure := by
  have e : ν = μ.toMeasure := by
    apply ext_of_cylinders _ _ (fun _ => ⟨1, le_rfl, by omega⟩)
    intro A ξ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h A ξ)
  exact e ▸ he

/-- **Theorem 1.1** (arXiv:1611.09877v2, p. 2). -/
theorem potts_theorem_1_1 (q : ℕ) (hq : 4 < q) :
    ∃ μ : Fin (q + 1) → Measure (ℤ × ℤ → Set.Icc 1 q),
      (∀ i, IsPottsInfiniteVolumeLimit q (pottsCriticalBeta q) i (μ i)) ∧
      ((∀ i j, i ≠ j → μ i ≠ μ j) ∧ (∀ i, IsTranslationErgodic (μ i)) ∧
        μ 0 ≠ (q : ℝ≥0∞)⁻¹ • ∑ i : Fin q, μ i.succ) ∧
      (∀ i : Fin q, 1 / q < (μ i.succ).real {σ | (σ (0, 0) : ℕ) = i.succ}) ∧
      (∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
        ∃ S : ℝ,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
              (-1) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
          Tendsto (fun n : ℕ => -(1 / n) *
              Real.log ((μ 0).real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q))
            atTop (𝓝 (lam + 2 * S)) ∧
          0 < lam + 2 * S) := by
  have hq2 : 2 ≤ q := by omega
  have hqR : (4 : ℝ) < q := by exact_mod_cast hq
  have hβ := pottsCriticalBeta_pos q hq
  let c : Set.Icc 1 q := ⟨1, le_rfl, by omega⟩
  have : Nonempty (Set.Icc 1 q) := ⟨c⟩
  obtain ⟨μ, φ, ψ, hφ, hμ, hes, hw⟩ := exists_critical_coloured_limits q hq
  let θ := criticalFKParameters q hq
  have hψ (k : Fin q) := (hw k).1
  have hν (k : Fin q) := (hw k).2.1
  have hfree := RCInfinite.boxMeasure_tendsto θ 0 φ.toMeasure hφ
  have hwired (k : Fin q) := RCInfinite.boxMeasure_tendsto θ 1 (ψ k).toMeasure (hψ k)
  have hφ' := hφ
  obtain ⟨hP, hQ⟩ := fkCritical_toP_toQ q hq
  rw [hP, hQ] at hφ'
  have rate := RCMProof.critical_rate q hqR φ.toMeasure hφ'
  obtain ⟨hl, hc⟩ := arcosh_pos_of_gt4 q hqR
  obtain ⟨_, _, hr, hp⟩ := rate _ hl hc
  have disc (k : Fin q) := Duality.critical_discontinuity_of_pos_diagonal_rate
    ⟨q, Set.mem_Ici.mpr (by linarith)⟩ _ (ψ k).toMeasure hφ'
    (by rw [← hP, ← hQ]; exact hψ k) _ hp hr
  have hi (k : Fin q) : 1 ≤ (k.succ : ℕ) := by simp
  have pin (k : Fin q) := wired_pinned_one_site_probability_gt q hq2 _ hβ k.succ (hi k)
    (ψ k) (hwired k) _ (hν k) (ENNReal.toReal_pos (disc k).2.1.ne' (measure_ne_top _ _))
  have sep (k : Fin q) (i : Fin (q + 1)) (hne : k.succ ≠ i) :
      (μ k.succ).toMeasure ≠ (μ i).toMeasure := by
    intro he
    have h := pin k
    rw [he] at h
    apply h.not_ge
    let a := boundaryColor q k.succ (hi k)
    cases i using Fin.cases with
    | zero =>
      simpa [a, boundaryColor, Subtype.ext_iff] using
        (free_one_site_probability q hq2 _ hβ φ hfree _ hμ (0, 0) a).le
    | succ j =>
      simpa [a, boundaryColor, Subtype.ext_iff] using wired_off_color_probability_le_uniform
        q hq2 _ hβ _ (hi j) _ (hwired j) _ (hν j) (0, 0) a (fun e => hne (Fin.ext (congrArg Subtype.val e)))
  have he (i) : IsTranslationErgodic (μ i).toMeasure := by
    cases i using Fin.cases with
    | zero =>
      have hs := freeColoringMap_isFreeESC q hq φ
        (disc ⟨0, by omega⟩).1
      exact ergodic_of_cylinders hq2 hs.1 (clusterColoring_map_ergodic_of_RCmixing θ 0 _ hφ c)
        fun A ξ => (hs.2 A ξ).trans (hes.2 A ξ).symm
    | succ k =>
      have hs := wiredColoringMap_isWiredESC q hq (ψ k) _ (hi k)
      exact ergodic_of_cylinders hq2 hs.1 (clusterColoring_map_ergodic_of_RCmixing θ 1 _
        (hψ k) (boundaryColor q k.succ (hi k))) fun A ξ =>
          (hs.2 A ξ).trans ((hw k).2.2.2 A ξ).symm
  refine ⟨fun i => (μ i).toMeasure, by intro i; cases i using Fin.cases; exact hμ; exact hν _,
    ⟨?_, he, ?_⟩, pin, ?_⟩
  · intro i j h
    cases i using Fin.cases with
    | succ k => exact sep k _ h
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ k => exact (sep k _ h.symm).symm
  · intro hm
    let k : Fin q := ⟨0, by omega⟩
    apply sep k 0 (Fin.succ_ne_zero _)
    apply eq_of_ergodic (he 0) (he _)
    dsimp at hm
    rw [hm]
    apply Measure.AbsolutelyContinuous.smul_right _ (by simp)
    apply Measure.absolutelyContinuous_of_le
    exact Finset.single_le_sum (f := fun j : Fin q => (μ j.succ).toMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ k)
  · intro l hl hc
    obtain ⟨S, hs, hrate, hpos⟩ := rate l hl hc
    exact ⟨S, hs, free_spin_rate_of_rc_rate q hq2 _ hβ _ hfree hφ _ hμ _ hrate, hpos⟩

end PottsDiscontinuity
