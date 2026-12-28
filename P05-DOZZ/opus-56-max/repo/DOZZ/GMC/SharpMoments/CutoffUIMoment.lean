module

public import DOZZ.GMC.SharpMoments.CutoffUIBound
public import DOZZ.GMC.SharpMoments.InverseGamma
import DOZZ.GMC.FieldChaosConvexPower
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.SharpMoments.CoulombCutoffBounds
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
import DOZZ.GMC.SharpMoments.InverseLimit
import DOZZ.GMC.SharpMoments.ExteriorScale
import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.Analysis.Complex.ExponentialBounds
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.SeibergUniform
public import DOZZ.GMC.SharpMoments.WeightedCutoffCompact
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (partition : GMCChartPartition) {N : ℕ}

include hX hXc

/-- Nonpositive moments of regularized Coulomb masses, uniformly over couplings in a compact
subset of `(0, 2)`, bounded roots and charges, cutoffs, and orders in `[tmin, 0]`. -/
theorem regularizedCoulombMass_moment_uniform_nonpos (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2) {Zs E tmin : ℝ} (hZs : 0 ≤ Zs) (htmin : tmin ≤ 0) :
    ∃ K , K < ⊤ ∧ ∀ γ ∈ Γ, ∀ (α : Fin N → ℝ) z αinf t r,
      ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → tmin ≤ t → t ≤ 0 → 0 ≤ r →
      ∫⁻ ω, ENNReal.rpow (regularizedCoulombMass P Xc γ partition α z αinf r ω) t ∂P ≤ K := by
  let _  := hX.1
  set R0 : ℝ := 2 * Zs + 2 with hR0
  obtain ⟨c, hc, hcb⟩ :=  show ∃ c , 0 < c ∧ ∀ (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf r : ℝ) (x : ℂ), 0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → x ∈ Metric.ball ( (R0 + 1 : ℝ)  : ℂ) (1 / 8) → ENNReal.ofReal c ≤ coulombCutoffWeight partition γ α z αinf r x by
      refine ⟨(R0 + 2) ^ (-(N * E + E)), by positivity, ?_⟩
      intro γ α z αinf r x hr hz hα hαinf hx
      obtain ⟨ht1, -⟩ := coulombCutoffBound_ball_norm (by linarith) hx
      have h :  partition.finiteWeight x  + (partition.infinityWeight x⁻¹ : ℝ≥0∞) = 1 := by
        exact_mod_cast partition.sum_one x (norm_pos_iff.mp (by linarith))
      calc _ = ((partition.finiteWeight x : ℝ≥0∞) + (partition.infinityWeight x⁻¹ : ℝ≥0∞)) *  ENNReal.ofReal ((R0 + 2) ^ (-(↑N * E + E)))  := by
            grind
        _ ≤ _ := (add_mul _ _ _).trans_le (add_le_add (mul_le_mul' le_rfl (by
                 have hzj := coulombCutoffBound_norm_le hz
                 obtain ⟨ht1, ht2⟩ := coulombCutoffBound_ball_norm (by linarith) hx
                 have hnp : normPlus x = _ := max_eq_right (by linarith)
                 obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
                 unfold coulombCutoffFiniteWeight
                 rw [hnp]
                 exact coulombCutoffBound_form_ge _ _ (by linarith) (by
                     intro j
                     have h1 := norm_sub_norm_le x (z j)
                     have h2 := norm_sub_le x (z j)
                     exact coulombCutoffBound_mem_mono two_pos (by linarith)
                       (coulombWeight_exterior_quot_bounds (w := Zs + 1) (by positivity)
                         (by linarith)
                         (by grind)
                         (by grind))) (coulombCutoffBound_mem_of_one_le (by linarith) (by linarith)
                                                              (by linarith)) hα hαinf)) (mul_le_mul' le_rfl (by
                 have hzj := coulombCutoffBound_norm_le hz
                 obtain ⟨ht1, ht2⟩ := coulombCutoffBound_ball_norm (by linarith) hx
                 have ht0 : 0 < ‖x‖ := by linarith
                 have hnp : normPlus x = _ := max_eq_right (by linarith)
                 obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
                 have hδt  := mul_le_of_le_one_left ht0.le hδ1
                 have hδt0  := mul_pos hδ ht0
                 rw [coulombCutoffBound_infinityWeight_inv (r := r) α γ z αinf (norm_pos_iff.mp ht0), hnp]
                 exact coulombCutoffBound_form_ge _ _ (by linarith) (by
                     intro j
                     have h1 := norm_sub_norm_le x (z j)
                     have h2 := norm_sub_le x (z j)
                     exact coulombCutoffBound_mem_mono (L := 5 / 2) (by norm_num) (by linarith)
                       (coulombCutoffBound_ext_quot (Zs := Zs) (by linarith) ht0
                         (by grind)
                         (by grind))) (by
                     obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem (by linarith) le_rfl hδ hδ1 ht0.le
                     exact ⟨(inv_anti₀ two_pos (by linarith)).trans hg1,
                       by linarith⟩) hα hαinf))) 
  set B : Set ℂ := Metric.ball _ _ with hB
  set q : ℝ := -tmin + 1 with hq
  obtain ⟨Ci, hCi, hCib⟩ :=  show ∃ C , 0 < C ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r →  ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω B) (-q) ∂P  ≤ ENNReal.ofReal C by
      have hOne : B.Nonempty := ⟨_, Metric.mem_ball_self (by norm_num)⟩
      have hq : 0 < q :=  by linarith 
      obtain ⟨z, hz⟩ := hOne
      obtain ⟨ρ₀, hρ₀, hballO⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball : IsOpen B) z hz
      set ρ : ℝ := min ρ₀ (1 / 8) with hρdef
      obtain ⟨K, hK⟩ := regularizedGMC_ball_inverse_moment_uniform_gamma hX hXc q (lt_min hρ₀ (by norm_num)) hq hΓ hΓ2 (min_le_right _ _)
      set R : ℝ := ‖z‖ + ρ with hRdef
      set E : ℝ := Real.exp (4 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 * (q ^ 2 + q)) *
        ((1 + R) ^ 4) ^ q with hEdef
      refine ⟨E * max K 1, by positivity,
        fun γ hγ r hr => ?_⟩
      have hγ' := hΓ2 hγ
      -- shrink `O` to the ball
      have htr := cutoff_translate_moment_le γ hX hXc hr 0 z (by positivity) ρ measurable_const (-q) le_rfl (by simp [hRdef]) 1 fun _ => le_rfl
      simp only [show ∀ (c : ℂ) (ω : Ω),  ∫⁻ x in Metric.ball c ρ, ((fun _ : ℂ => (1 : ℝ≥0)) (x - c) :
          ℝ≥0∞) ∂regularizedGMC P Xc γ r ω  = regularizedGMC P Xc γ r ω (Metric.ball c ρ) by simp] at htr
      rw [show |(-q) ^ 2 - -q| = q ^ 2 + q by
          rw [show (-q) ^ 2 - -q = q ^ 2 + q by ring]
          exact abs_of_nonneg (by positivity), show |-q| = q by grind] at htr
      have hfactor : ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          (q ^ 2 + q))) * ENNReal.ofReal ((1 + R) ^ 4) ^ q ≤ ENNReal.ofReal E := by
        have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ'.1.le hγ'.2.le 2).trans (by norm_num)
        rw [hEdef, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
        bound
      exact ((show  ∫⁻ ω, ENNReal.rpow _ _ ∂P  ≤
          ∫⁻ ω,  regularizedGMC P Xc γ r ω _  ^ (-q) ∂P by
          apply lintegral_mono
          intro ω
          exact ennreal_rpow_antitone_of_nonpos (measure_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hballO)) (by linarith)).trans htr).trans (LE.le.trans_eq (by
    gcongr
    exact (hK γ hγ r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (ENNReal.ofReal_mul (show 0 < E by positivity).le).symm) 
  set cm : ℝ≥0∞ := ENNReal.ofReal (min c 1) with hcm
  have hcm0 : cm ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨cm ^ (-q) * (1 + ENNReal.ofReal Ci), ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_ne_zero hcm0 ENNReal.ofReal_ne_top).lt_top
    (by simp), ?_⟩
  intro γ hγ α z αinf t r hZ hEα hEinf htt ht0 hr
  calc _
      ≤ ∫⁻ ω, cm ^ (-q) * (1 + regularizedGMC P Xc γ r ω B ^ (-q)) ∂P := by
        apply lintegral_mono
        intro ω
        exact (ennreal_rpow_antitone_of_nonpos ((show ∀ ω, cm * regularizedGMC P Xc γ r ω B ≤
      regularizedCoulombMass P Xc γ partition α z αinf r ω by
            intro ω
            rw [ fun γ partition α z αinf r => regularizedCoulombMass_eq_lintegral γ hX partition α z hXc αinf r ]
            exact (setLIntegral_const _ _).symm.trans_le (LE.le.trans (by
               refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx => ?_
               simp_all) (setLIntegral_le_lintegral _ _))) ω) ht0).trans ((ennreal_mul_rpow_of_ne_zero_ne_top hcm0 ENNReal.ofReal_ne_top t).trans_le (by
refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (by simp)) (by linarith)) ?_
rcases le_total 1 (regularizedGMC P Xc γ r ω B) with h1 | h1
· exact ((ennreal_rpow_antitone_of_nonpos h1 ht0).trans_eq
(ENNReal.one_rpow t)).trans le_self_add
· exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 (by linarith)).trans le_add_self))
    _ = cm ^ (-q) * (1 + ∫⁻ ω, regularizedGMC P Xc γ r ω B ^ (-q) ∂P) := by
        have h1m : AEMeasurable (fun ω => 1 + regularizedGMC P Xc γ r ω B ^ (-q)) P :=
          aemeasurable_const.add (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                    (regularizedGMC_measurable γ r hX hXc)).aemeasurable.pow_const _)
        simp [lintegral_const_mul'' _ h1m]
    _ ≤ _ := by
        gcongr
        exact hCib γ hγ r hr

/-- Uniform higher moments of regularized Coulomb masses on compact admissible parameter sets: the
moment half of the extended-Seiberg cutoff uniform integrability. -/
theorem regularizedCoulombMass_higher_moment_uniform {S : Set (ℝ ×  (Fin N → ℂ) × (Fin N → ℝ) × ℝ )} (hS : IsCompact S) (hadm : ∀ c ∈ S,
      0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 < 4 / c.1 ^ 2 ∧
      (∀ k, (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 <
        2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 <
        2 / c.1 * (Q c.1 - c.2.2.2)) :
    ∃ η , 0 < η ∧ ∃ B , B < ⊤ ∧ ∀ c ∈ S, ∀ r , 0 ≤ r →
      ∫⁻ ω, ENNReal.rpow
        (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω)
        ((1 + η) * ((2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1)) ∂P ≤ B := by
  classical
  let _  := hX.1
  set sf : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ := fun c =>
    (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1 with hsf
  have hne : ∀ c ∈ S, c.1 ≠ 0 := fun c hc => (hadm c hc).1.ne'
  have hconton : ∀ f : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ,
      (∀ c ∈ S, ContinuousAt f c) → ContinuousOn f S := fun f hf c hc =>
    (hf c hc).continuousWithinAt
  have hsfc : ContinuousOn sf S := hconton _ fun c hc => by
    have h := hne c hc
    fun_prop [Q]
  -- uniform sizes
  obtain ⟨σ0, hσ0⟩ := hS.exists_bound_of_continuousOn hsfc
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  set σ : ℝ := max σ0 0 with hσdef
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  have hσ : 0 ≤ σ := le_max_right _ _
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hsσ : ∀ c ∈ S, |sf c| ≤ σ := fun c hc =>
    (by grind [Real.norm_eq_abs] : |sf c| ≤ σ0).trans (le_max_left _ _)
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    grind [Real.norm_eq_abs, abs_of_nonneg]
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    grind [Real.norm_eq_abs, abs_of_nonneg]
  have hEα : ∀ c ∈ S, ∀ j, |c.1 * c.2.2.1 j| ≤ E := fun c hc j => by
    have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    grind
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j)
    grind
  -- uniform slack, threshold size and root separation
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 4 / c.1 ^ 2 - sf c :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      simp only [hsf, Q]
      fun_prop (disch := first | exact h | exact pow_ne_zero _ h)) fun c hc => sub_pos.mpr (hadm c hc).2.2.2.2.2.1
  have e2 : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.1 k) - sf c :=
    fun k => eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop [Q]) fun c hc => sub_pos.mpr ((hadm c hc).2.2.2.2.2.2.1 k)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.2) - sf c :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop [Q]) fun c hc => sub_pos.mpr (hadm c hc).2.2.2.2.2.2.2
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 4 / c.1 ^ 2 :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop (disch := grind)) fun c hc => by
        have := (hadm c hc).1
        positivity
  have e5 : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.1 k) :=
    fun k => eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop [Q]) fun c hc =>
        mul_pos (div_pos two_pos (hadm c hc).1) (sub_pos.mpr ((hadm c hc).2.2.2.1 k))
  have e6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ S, ε ≤ 2 / c.1 * (Q c.1 - c.2.2.2) :=
    eventually_le_of_isCompact_of_pos hS (hconton _ fun c hc => by
      have h := hne c hc
      fun_prop [Q]) fun c hc =>
        mul_pos (div_pos two_pos (hadm c hc).1) (sub_pos.mpr (hadm c hc).2.2.2.2.1)
  have e7 : ∀ j k : Fin N, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      j ≠ k → ∀ c ∈ S, 2 * ε ≤ ‖c.2.1 j - c.2.1 k‖ := by
    intro j k
    by_cases hjk : j = k
    · apply Eventually.of_forall <;> grind
    · filter_upwards [eventually_le_of_isCompact_of_pos hS
        (f := fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => ‖c.2.1 j - c.2.1 k‖ / 2)
        (by fun_prop)
        fun c hc => half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
          ((hadm c hc).2.2.1.ne hjk)))] with ε hε _ c hc
      linarith [hε c hc]
  obtain ⟨ε, h1, h2, h3, h4, h5, h6, h7, hε0, hε8⟩ := (e1.and ((eventually_all.mpr e2).and
    (e3.and (e4.and ((eventually_all.mpr e5).and (e6.and ((eventually_all.mpr fun j =>
      eventually_all.mpr (e7 j)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by
        norm_num))))))))).exists
  -- the common exponent and the raised order
  set η : ℝ := min 1 (ε / (2 * (σ + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηg : η * σ ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * (σ + 1))))
      (by positivity : (0 : ℝ) ≤ σ + 1)
    rw [← hη] at h
    have h' : ε / (2 * (σ + 1)) * (σ + 1) = ε / 2 := by field_simp
    linarith only [h, h', hη0]
  set tstar : ℝ := ε / 4 with htstar
  set τ : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ := fun c => max ((1 + η) * sf c) tstar
    with hτ
  have hτc : ContinuousOn τ S := ContinuousOn.sup (continuousOn_const.mul hsfc) continuousOn_const
  -- the raised order is admissible
  have hτth : ∀ c ∈ S, ∀ th : ℝ, ε ≤ th → ε ≤ th - sf c → τ c < th := by
    intro c hc th hth hths
    rcases le_total ((1 + η) * sf c) tstar with h | h
    · grind
    · rw [hτ]
      simp only [max_eq_left h]
      have hs0 : 0 < sf c := by
        by_contra hneg
        push Not at hneg
        have : (1 + η) * sf c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
        linarith
      have hηs : η * sf c ≤ ε / 2 := le_trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hsσ c hc)) hη0.le) hηg
      linarith only [hths, hηs, hε0]
  have hτpos : ∀ c ∈ S, 0 < τ c := fun c hc =>
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hroot : ∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, c.2.2.1 k, τ c) := by
    intro c hc k
    obtain ⟨hγ0, hγ2, -, hαQ, -⟩ := hadm c hc
    exact (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, hαQ k, by positivity,
      lt_min (hτth c hc _ (h4 c hc) (h1 c hc)) (hτth c hc _ (h5 k c hc) (h2 k c hc))⟩
  have hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, τ c) := by
    intro c hc
    obtain ⟨hγ0, hγ2, -, -, hαinfQ, -⟩ := hadm c hc
    have hQ0 : 0 < Q c.1 := by rw [Q]; positivity
    have hb := hτth c hc _ (h4 c hc) (h1 c hc)
    refine (weightedCutoffSlack_pos_iff).mpr ⟨hγ0, hγ2, max_lt hαinfQ hQ0, by positivity,
      lt_min hb ?_⟩
    rcases le_total c.2.2.2 0 with h0 | h0
    · rw [max_eq_right h0, sub_zero]
      have : 4 / c.1 ^ 2 < 2 / c.1 * Q c.1 := by
        rw [Q]
        field_simp
        linarith only [sq_pos_of_pos hγ0]
      linarith
    · rw [max_eq_left h0]
      exact hτth c hc _ (h6 c hc) (h3 c hc)
  obtain ⟨Kp, hKp, hKpb⟩ := regularizedCoulombMass_moment_uniform_pos partition hX hXc N hS hτc hroot hinf hε0 (hε8.le.trans (by norm_num)) fun c hc j k hjk => h7 j k hjk c hc
  have hΓ  :=
    hS.image continuous_fst
  have hΓ2 : (fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => c.1) '' S ⊆ Set.Ioo 0 2 := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(hadm c hc).1, (hadm c hc).2.1⟩
  obtain ⟨Kn, hKn, hKnb⟩ := regularizedCoulombMass_moment_uniform_nonpos (N := N) (E := E) hX hXc partition _ hΓ hΓ2 hZs (by linarith : -2 * σ ≤ 0)
  refine ⟨η, hη0, 1 + Kp + Kn, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, hKp⟩, hKn⟩, fun c hc r hr => ?_⟩
  rcases le_or_gt (sf c) 0 with hs | hs
  · -- nonpositive Seiberg exponent
    have ht0 : (1 + η) * sf c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs
    have htmin : -2 * σ ≤ (1 + η) * sf c := by
      have := (abs_le.mp (hsσ c hc)).1
      linarith only [this, mul_nonneg (sub_nonneg.2 hη1) (neg_nonneg.2 hs)]
    exact (hKnb c.1 ⟨c, hc, rfl⟩ c.2.2.1 c.2.1 c.2.2.2 _ r (hZc c hc) (hEα c hc) (hEinf c hc)
      htmin ht0 hr).trans le_add_self
  · -- positive Seiberg exponent: raise the order
    have ht : 0 < (1 + η) * sf c := mul_pos (by linarith) hs
    have hle : (1 + η) * sf c ≤ τ c := le_max_left _ _
    exact (lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ ht hle).trans (Eq.trans_le (by rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]) (LE.le.trans (by gcongr; exact hKpb c hc r hr) le_self_add))

end DOZZ.Proofs
