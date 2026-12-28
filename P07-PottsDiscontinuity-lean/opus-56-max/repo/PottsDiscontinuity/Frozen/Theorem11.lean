module

public import PottsDiscontinuity.Duality.Discontinuity
public import PottsDiscontinuity.Frozen.Defs.IsTranslationErgodic
public import PottsDiscontinuity.Frozen.Defs.PottsCriticalBeta
public import PottsDiscontinuity.Infra.Lambda
public import PottsDiscontinuity.RC.Potts
public import PottsDiscontinuity.RCMProof.Rate

/-!
# Theorem statement `potts_theorem_1_1` (arXiv:1611.09877v2)

This declaration is reproduced verbatim in `Challenge.lean`; Comparator checks that the two agree.
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace PottsDiscontinuity

open RC

theorem pottsCriticalBeta_pos {q : ℕ} (hq : 4 < q) : 0 < pottsCriticalBeta q :=
  Real.log_pos (lt_add_of_pos_right _ (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))))

/-- **Theorem 1.1** (arXiv:1611.09877v2, p. 2). -/
theorem potts_theorem_1_1 (q : ℕ) (hq : 4 < q) :
    ∃ μ : Fin (q + 1) → Measure (ℤ × ℤ → Set.Icc 1 q),
      (∀ i, IsPottsInfiniteVolumeLimit q (pottsCriticalBeta q) i (μ i)) ∧
      ((∀ i j, i ≠ j → μ i ≠ μ j) ∧ (∀ i, IsTranslationErgodic (μ i)) ∧
        μ 0 ≠ (q : ℝ≥0∞)⁻¹ • ∑ i : Fin q, μ i.succ) ∧
      (∀ i : Fin q, (1 : ℝ) / q < (μ i.succ).real {σ | ((σ (0, 0) : ℕ)) = (i.succ : ℕ)}) ∧
      (∀ lam : ℝ, 0 < lam → Real.cosh lam = Real.sqrt q / 2 →
        ∃ S : ℝ,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
              (-1 : ℝ) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧
          Tendsto (fun n : ℕ => -(1 / (n : ℝ)) *
              Real.log ((μ 0).real {σ | σ (0, 0) = σ (diagonalSite n)} - 1 / q))
            atTop (𝓝 (lam + 2 * S)) ∧
          0 < lam + 2 * S) := by
  have hq' : 1 ≤ q := by omega
  have hqR : (4 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < 1 - (q : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
  have hβ := pottsCriticalBeta_pos hq
  let P := pottsParam hq' hβ
  let φ (b : Bool) := (state P lat b).toMeasure
  have hP : ofFK (FK.criticalParameters ⟨q, Set.mem_Ici.2 (by linarith)⟩) = P := by
    have h : √q / (1 + √q) = 1 - Real.exp (-pottsCriticalBeta q) := by
      rw [pottsCriticalBeta, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
      ring
    simp only [P, pottsParam, ← h]
    rfl
  have hrate lam (hlam : 0 < lam) (hcosh : Real.cosh lam = √q / 2) := RCMProof.rc_rate hqR hlam hcosh
  simp only [hP] at hrate
  obtain ⟨S₀, -, hS₀, hr₀⟩ := hrate _ (arcosh_pos_of_gt4 q hqR).1 (arcosh_pos_of_gt4 q hqR).2
  obtain ⟨hno, h1, -⟩ := hP ▸ Duality.discontinuity ⟨q, Set.mem_Ici.2 (by linarith)⟩ hS₀ (hP ▸ hr₀)
  choose μ hμ hc using fun i => exists_potts' hq' hβ i hno
  have hμ' i := (hμ i).1
  have hmix i := (hc i).mixing
  have hcol (j : Fin q) : (col hq' j.succ : ℕ) = j.succ := by simp [col]
  have hc₀ : IsColouring P false (col hq' 0) (μ 0) := by simpa using hc 0
  have h₀ d : (μ 0).real {σ | σ (0, 0) = d} = (q : ℝ)⁻¹ := by
    rw [hc₀.one_site, show (state P lat false).toMeasure.real {ω | label lat ω (0, 0) = none} = 0 from
      congrArg ENNReal.toReal (measure_mono_null (t := {ω | ∃ x, label lat ω x = none}) (fun ω h => ⟨_, h⟩) hno), zero_mul, add_zero]
  have h₁ (i : Fin q) : (q : ℝ)⁻¹ < (μ i.succ).real {σ | σ (0, 0) = col hq' i.succ} := by
    rw [(hc _).one_site, ite_eq_left rfl]
    exact lt_add_of_pos_right _ (mul_pos (ENNReal.toReal_pos (by simpa using h1.ne') (measure_ne_top _ _)) hq1)
  have hd (i j : Fin q) (h : i ≠ j) : (μ i.succ).real {σ | σ (0, 0) = col hq' j.succ} ≤ (q : ℝ)⁻¹ := by
    rw [(hc _).one_site, ite_eq_right fun h' => h (Fin.succ_injective _ (Fin.ext ((hcol i).symm.trans ((congrArg Subtype.val h').symm.trans (hcol j)))))]
    refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg ?_)
    simp
  refine ⟨μ, hμ, ⟨fun i j => ?_, fun i => ⟨(hmix i).1, fun s hs h => (hmix i).2.zero_one hs h⟩, fun h => ?_⟩, fun i => ?_, fun lam hlam hcosh => ?_⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ h => (h₁ _).ne ((h₀ _).symm.trans (congrArg (Measure.real · _) h))
    · exact fun _ h => (h₁ _).ne ((h₀ _).symm.trans (congrArg (Measure.real · _) h.symm))
    · exact fun hij h => ((hd _ _ fun h => hij (congrArg Fin.succ h)).trans_lt (h₁ _)).ne (congrArg (Measure.real · _) h)
  · let A := {σ : ℤ × ℤ → Set.Icc 1 q | σ (0, 0) = col hq' (Fin.succ ⟨0, by omega⟩)}
    have hA : MeasurableSet A := measurable_pi_apply _ (measurableSet_singleton _)
    have hq0 : (q : ℝ)⁻¹ ≠ 0 := by positivity
    have e B : (μ 0).real B = (q : ℝ)⁻¹ * ∑ i : Fin q, (μ i.succ).real B := by
      simpa [measureReal_def, ENNReal.toReal_sum] using congrArg (Measure.real · B) h
    have hl := tendsto_nhds_unique ((hmix 0).2 hA hA)
      (by simp only [e (_ ∩ _)]; exact (tendsto_finsetSum _ fun (i : Fin q) _ => (hmix i.succ).2 hA hA).const_mul _)
    have e₁ : ∑ i : Fin q, (μ i.succ).real A = 1 := mul_left_cancel₀ hq0 ((e A).symm.trans ((h₀ _).trans (mul_one _).symm))
    have e₂ : ∑ i : Fin q, (μ i.succ).real A * (μ i.succ).real A = (q : ℝ)⁻¹ := mul_left_cancel₀ hq0 (hl.symm.trans (by rw [h₀]))
    have h' : ∑ i : Fin q, ((μ i.succ).real A - (q : ℝ)⁻¹) ^ 2 = 0 := by
      simp only [sub_sq, sq ((μ _).real A), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e₁, e₂]
      simp
      field_simp
      ring
    exact (h₁ _).ne' (by simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h' ⟨0, by omega⟩ (Finset.mem_univ _))
  · have := h₁ i
    simp only [Subtype.ext_iff, hcol] at this
    simpa using this
  · obtain ⟨S, hS, hpos, hr⟩ := hrate lam hlam hcosh
    refine ⟨S, hS, ?_, hpos⟩
    have h := hr.add (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg.mul_const (Real.log (1 - (q : ℝ)⁻¹)))
    rw [neg_zero, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually_ne hpos.ne'] with n hn
    rw [hc₀.two_point hno, one_div (q : ℝ), add_sub_cancel_left]
    change _ = -(1 / (n : ℝ)) * Real.log (_ * pr P (0, 0) (diagonalSite n))
    rw [Real.log_mul hq1.ne' fun h => hn (by rw [h, Real.log_zero, neg_zero, zero_div])]
    ring

end PottsDiscontinuity
