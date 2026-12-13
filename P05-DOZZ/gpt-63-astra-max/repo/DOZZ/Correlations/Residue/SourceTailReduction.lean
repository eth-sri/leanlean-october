/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.SumTail.Reduction

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Globally bounded local weights agreeing with the Coulomb density on insertion balls. -/

/-- Only the real weight outside the insertion ball is truncated. The local insertion mass
uses its exact Coulomb density on the whole unit ball. -/
def residueLocalWeight (γ S α : ℝ) (w x : ℂ) : ℝ :=
  (min (max 1 ‖x‖) 10) ^ (γ * S) / (max 1 ‖x - w‖) ^ (γ * α)

/-- The truncations are inactive throughout each admissible insertion ball. -/
theorem residue_localWeight_eq (γ S α : ℝ) (z w x : ℂ)
    (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖)
    (hx : x ∈ Metric.ball z 1) :
    residueLocalWeight γ S α w x = ‖x‖ ^ (γ * S) / ‖x - w‖ ^ (γ * α) := by
  have hd := hx
  simp [Metric.mem_ball, dist_eq_norm] at hd
  have hzx : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
    have hh := norm_add_le (z - x) x
    simpa only [norm_sub_rev, sub_add_cancel] using hh
  have hxx : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
    simpa using norm_add_le (x - z) z
  have hsep : ‖z - w‖ ≤ ‖x - z‖ + ‖x - w‖ := by
    have hh := norm_add_le (z - x) (x - w)
    rw [sub_add_sub_cancel] at hh
    rwa [norm_sub_rev z x] at hh
  have hx1 : 1 ≤ ‖x‖ := by linarith
  have hx10 : ‖x‖ ≤ 10 := by linarith
  have hxw1 : 1 ≤ ‖x - w‖ := by linarith
  unfold residueLocalWeight
  rw [max_eq_right hx1, min_eq_left hx10, max_eq_right hxw1]

/-- A local weight is positive, including its globally truncated values. -/
theorem residue_localWeight_pos (γ S α : ℝ) (w x : ℂ) :
    0 < residueLocalWeight γ S α w x := by
  exact div_pos (Real.rpow_pos_of_pos (lt_min (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by norm_num)) _) (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)

/-- Jointly smooth untruncated local density, away from zero and the other insertion. -/
theorem residue_localDensity_contDiffAt (γ S α : ℝ) (w : ℂ) (t : ℝ × ℂ)
    (h0 : t.2 ≠ 0) (hw : t.2 ≠ w) :
    ContDiffAt ℝ 1 (fun u => ‖u.2‖ ^ (γ * (S + u.1)) /
      ‖u.2 - w‖ ^ (γ * α)) t := by
  exact ((contDiffAt_snd.norm ℂ h0).rpow (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_fst)) (norm_ne_zero_iff.mpr h0)).div
    (((contDiffAt_snd.sub contDiffAt_const).norm ℂ (sub_ne_zero.mpr hw)).rpow_const_of_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) _).ne'

/-! Uniform positive C1 families for the actual residue-chart insertion weights. -/

/-- All hypotheses of the local-tail weight class `DOZZ.UniformPositiveC1Family` are verified,
uniformly over epsilon in a compact interval. The derivative bound comes from joint smoothness on
a neighborhood. -/
theorem residue_localWeight_uniform_family (γ S α d₀ : ℝ) (hγ : 0 ≤ γ)
    (hS : 0 ≤ S) (hα : 0 ≤ α) (z w : ℂ)
    (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖) :
    ∃ supBound derivBound lowerBound : ℝ,
      UniformPositiveC1Family {z}
        (fun _ => {F | ∃ ε ∈ Icc 0 d₀, F = residueLocalWeight γ (S + ε) α w})
        (1 / 2) supBound derivBound lowerBound := by
  let H : ℝ × ℂ → ℝ := fun t => ‖t.2‖ ^ (γ * (S + t.1)) / ‖t.2 - w‖ ^ (γ * α)
  let U : Set (ℝ × ℂ) := univ ×ˢ Metric.ball z 1
  have hgeo (x : ℂ) (hx : x ∈ Metric.ball z 1) : x ≠ 0 ∧ x ≠ w := by
    have hd : ‖x - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    constructor
    · intro hh; rw [hh, zero_sub, norm_neg] at hd; linarith
    · intro hh; rw [hh, norm_sub_rev] at hd; linarith
  have hU : IsOpen U := isOpen_univ.prod Metric.isOpen_ball
  have hH : ContDiffOn ℝ 1 H U := by
    intro t ht
    exact (residue_localDensity_contDiffAt γ S α w t (hgeo _ ht.2).1
      (hgeo _ ht.2).2).contDiffWithinAt
  let K : Set (ℝ × ℂ) := Icc 0 d₀ ×ˢ Metric.closedBall z (1 / 2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z _)
  have hKU : K ⊆ U := by
    intro t ht
    refine ⟨mem_univ _, ?_⟩
    have hd : dist t.2 z ≤ 1 / 2 := ht.2
    exact lt_of_le_of_lt hd (by norm_num)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  let L : ℝ := ‖z‖ ^ (γ * S) / ‖z - w‖ ^ (γ * α)
  have hL : 0 < L := div_pos
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hz) _)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hzw) _)
  refine ⟨10 ^ (γ * (S + d₀)), max D 0, L, by norm_num, by positivity,
    le_max_right _ _, hL, ?_⟩
  intro z' hz' F hF
  have hzz : z' = z := hz'
  subst z'
  obtain ⟨ε, hε, rfl⟩ := hF
  have heq (x : ℂ) (hx : x ∈ Metric.ball z 1) :
      residueLocalWeight γ (S + ε) α w =ᶠ[𝓝 x] fun y => H (ε, y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact residue_localWeight_eq γ _ α z w y hz hz8 hzw hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold residueLocalWeight
    fun_prop
  · intro x
    refine ⟨(residue_localWeight_pos γ _ α w x).le, ?_⟩
    rw [abs_of_pos (residue_localWeight_pos γ (S + ε) α w x)]
    /- Uniform global bound over a bounded nonnegative total-charge interval. -/
    have hn : 0 ≤ min (max 1 ‖x‖) 10 := le_min (by positivity) (by norm_num)
    refine le_trans (div_le_self (Real.rpow_nonneg hn _) (Real.one_le_rpow (le_max_left _ _) (mul_nonneg hγ hα))) ?_
    exact le_trans (Real.rpow_le_rpow hn (min_le_right _ _) (mul_nonneg hγ (add_nonneg hS hε.1))) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε.2) hγ))
  · exact residue_localWeight_eq γ (S + ε) α z w z hz hz8 hzw (Metric.mem_ball_self (by norm_num)) ▸ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith only [hε.1]) hγ))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · conv => arg 4; rhs; norm_num
    intro x hx
    have hh : ContDiffAt ℝ 1 (fun y => H (ε, y)) x :=
      (residue_localDensity_contDiffAt γ S α w _ (hgeo x hx).1 (hgeo x hx).2).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.congr_of_eventuallyEq (heq x hx)).contDiffWithinAt
  · intro x hx
    have hxball : x ∈ Metric.ball z 1 :=
      lt_of_le_of_lt (show dist x z ≤ (1 / 2) from hx) (by norm_num)
    have hh : DifferentiableAt ℝ H (ε, x) := (residue_localDensity_contDiffAt γ S α w _
      (hgeo x hxball).1 (hgeo x hxball).2).differentiableAt one_ne_zero
    have hder : HasFDerivAt (fun y => H (ε, y))
        ((fderiv ℝ H (ε, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) x := by
      exact hh.hasFDerivAt.comp x (hasFDerivAt_prodMk_right ε x)
    rw [(heq x hxball).fderiv_eq, hder.fderiv]
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)) ?_
    exact (hD _ ⟨hε, hx⟩).trans (le_max_left _ _)

/-! Exact cancellation of the insertion-position factor in the residue chart. -/

/-- The background norm cancels the zero-mode power at the critical total charge. The
remaining epsilon-dependent factor tends to one; the insertion separation remains explicit. -/
theorem residue_chart_tail_coefficient (γ α β ε Rbar : ℝ) (hγ : γ ≠ 0)
    (z w : ℂ) (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖) :
    oneInsertionTailCoefficient γ α z
      (residueLocalWeight γ (2 * α + ε) β w z) Rbar =
      ‖z‖ ^ (γ * ε * reflectionExponent γ α) *
        ‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)) * Rbar := by
  have hn := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hz
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hzw
  rw [residue_localWeight_eq γ (2 * α + ε) β z w z hz hz8 hzw
    (Metric.mem_ball_self (by norm_num))]
  unfold oneInsertionTailCoefficient
  change ‖z‖ ^ (-4 * α * (Q γ - α)) *
    (‖z‖ ^ (γ * (2 * α + ε)) / ‖z - w‖ ^ (γ * β)) ^ (reflectionExponent γ α) * Rbar = _
  rw [Real.div_rpow (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul hn.le, ← Real.rpow_mul hd.le, div_eq_mul_inv,
    ← Real.rpow_neg hd.le]
  conv_rhs => lhs; lhs; rhs; equals -4 * α * (Q γ - α) + γ * (2 * α + ε) * reflectionExponent γ α =>
    symm
    unfold reflectionExponent
    field_simp [hγ]
    ring
  rw [Real.rpow_add hn]
  ring

/-- Exact limiting coefficient for any of the admissible chart insertion points. -/
theorem residue_chart_tail_coefficient_limit (γ α β Rbar : ℝ) (hγ : γ ≠ 0)
    (z w : ℂ) (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖) :
    Tendsto (fun ε => oneInsertionTailCoefficient γ α z
      (residueLocalWeight γ (2 * α + ε) β w z) Rbar) (𝓝[>] 0)
      (𝓝 (‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)) * Rbar)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [residue_chart_tail_coefficient γ α β _ Rbar hγ z w hz hz8 hzw,
    mul_zero, zero_mul, Real.rpow_zero, one_mul, Function.comp_def] using
    (((Real.continuous_const_rpow (by linarith)).continuousAt.tendsto.comp
      ((he.const_mul γ).mul_const (reflectionExponent γ α))).mul_const (‖z - w‖ ^ (-(γ * β * reflectionExponent γ α)))).mul_const Rbar

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-! Exact local insertion and complement decomposition of the residue-chart GMC mass. -/

/-- The actual Coulomb density is the local singular density of `DOZZ.localSingularMass` on the
unit ball. Only the atomless roots themselves are excluded. -/
theorem residue_local_coulomb_integrand (γ a b c : ℝ) (z w x : ℂ)
    (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖)
    (hx : x ∈ Metric.ball z 1) (hxz : x ≠ z) (hxw : x ≠ w) :
    ENNReal.ofReal (residueLocalWeight γ (a + b + c) b w x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) =
        coulombWeight γ ![a, b] ![z, w] c x := by
  have hd := hx
  simp [Metric.mem_ball, dist_eq_norm] at hd
  have hzbound : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
    simpa [norm_sub_rev, sub_add_cancel] using norm_add_le (z - x) x
  have hn1 : 1 ≤ ‖x‖ := by linarith
  have hn := lt_of_lt_of_le zero_lt_one hn1
  have hnp : normPlus x = ‖x‖ := max_eq_right hn1
  have hzpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hwpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
  rw [residue_localWeight_eq γ (a + b + c) b z w x hz hz8 hzw hx]
  unfold coulombWeight
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ENNReal.rpow_eq_pow, hnp]
  rw [ENNReal.ofReal_rpow_of_pos hzpos, ENNReal.ofReal_rpow_of_pos (div_pos hn hzpos),
    ENNReal.ofReal_rpow_of_pos (div_pos hn hwpos), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn hzpos).le _), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hn hzpos).le _)
    (Real.rpow_nonneg (div_pos hn hwpos).le _)),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hwpos.le _)),
    Real.div_rpow hn.le hzpos.le, Real.div_rpow hn.le hwpos.le]
  conv_lhs => rhs; rhs; rhs; ring
  rw [Real.rpow_neg hzpos.le]
  congr 1
  conv_lhs => lhs; lhs; rhs; ring
  rw [Real.rpow_add hn, Real.rpow_add hn]
  ring

/-- Exact decomposition, including the entire noncritical root and infinity region in the
complement. Root atomlessness makes the integrand convention of `DOZZ.coulombMass` at the roots
irrelevant. -/
theorem residue_mass_decomposition (γ a b c : ℝ) (z w : ℂ)
    (hz : 2 ≤ ‖z‖) (hz8 : ‖z‖ ≤ 8) (hzw : 3 ≤ ‖z - w‖)
    (μ : Measure ℂ) (hμz : μ {z} = 0) (hμw : μ {w} = 0) :
    coulombMass γ μ ![a, b] ![z, w] c =
      (∫⁻ x, if x ∈ Metric.ball z 1 then
          ENNReal.ofReal (residueLocalWeight γ (a + b + c) b w x) *
            ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) else 0 ∂μ) +
      ∫⁻ x, if x ∉ Metric.ball z 1 then coulombWeight γ ![a, b] ![z, w] c x else 0 ∂μ := by
  have hF : Measurable (residueLocalWeight γ (a + b + c) b w) := by
    unfold residueLocalWeight
    fun_prop
  have hloc : Measurable (fun x => if x ∈ Metric.ball z 1 then
      ENNReal.ofReal (residueLocalWeight γ (a + b + c) b w x) *
        ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * a) else 0) :=
    Measurable.ite Metric.isOpen_ball.measurableSet
      ((ENNReal.measurable_ofReal.comp hF).mul
        (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (by fun_prop))))
      measurable_const
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_add_left hloc]
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμz, measure_eq_zero_iff_ae_notMem.mp hμw]
    with x hxz hxw
  by_cases hx : x ∈ Metric.ball z 1
  · simp only [hx, ite_true, not_true_eq_false, ite_false, add_zero]
    exact (residue_local_coulomb_integrand γ a b c z w x hz hz8 hzw hx hxz hxw).symm
  · simp [hx, not_false_eq_true, zero_add]

/-! Both equal critical insertion balls and their full noncritical complement. -/

/-- Exact decomposition into the two equal critical insertions and the nonsingular remainder.
The disjoint unit balls are at 3,7; their complement includes infinity. -/
theorem residue_equal_mass_decomposition {Ω : Type*} (M : Ω → Measure ℂ) (ω : Ω)
    (γ α ε : ℝ) (h3 : M ω {3} = 0) (h7 : M ω {7} = 0) :
    coulombMass γ (M ω) ![α, α] ![3, 7] ε =
      (localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
       localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω) +
      ∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then
        coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω := by
  have hloc (z w : ℂ) : Measurable (fun x => if x ∈ Metric.ball z 1 then
      ENNReal.ofReal (residueLocalWeight γ (2 * α + ε) α w x) *
        ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) else 0) := by
    have hF : Measurable (residueLocalWeight γ (2 * α + ε) α w) := by
      unfold residueLocalWeight; fun_prop
    exact Measurable.ite Metric.isOpen_ball.measurableSet
      ((ENNReal.measurable_ofReal.comp hF).mul
        (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (by fun_prop))))
      measurable_const
  have hdisj : Disjoint (Metric.ball (3 : ℂ) 1) (Metric.ball 7 1) :=
    Metric.ball_disjoint_ball (by norm_num [dist_eq_norm])
  have hS : α + α + ε = 2 * α + ε := by ring
  unfold localSingularMass
  have hsum : Measurable (fun x =>
      (if x ∈ Metric.ball 3 1 then ENNReal.ofReal (residueLocalWeight γ (2 * α + ε) α 7 x) *
        ENNReal.rpow (ENNReal.ofReal ‖x - 3‖) (-γ * α) else 0) +
      (if x ∈ Metric.ball 7 1 then ENNReal.ofReal (residueLocalWeight γ (2 * α + ε) α 3 x) *
        ENNReal.rpow (ENNReal.ofReal ‖x - 7‖) (-γ * α) else 0)) := (hloc 3 7).add (hloc 7 3)
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_add_left (hloc 3 7),
    ← lintegral_add_left hsum]
  apply lintegral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h3, measure_eq_zero_iff_ae_notMem.mp h7]
    with x hx3 hx7
  have hswap : coulombWeight γ ![α, α] ![3, 7] ε x = coulombWeight γ ![α, α] ![7, 3] ε x := by
    unfold coulombWeight
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hxb3 : x ∈ Metric.ball 3 1
  · have hxb7 := Set.disjoint_left.mp hdisj hxb3
    simp only [hxb3, hxb7, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
      false_and, add_zero]
    have hh := residue_local_coulomb_integrand γ α α ε 3 7 x (by norm_num) (by norm_num) (by norm_num) hxb3 hx3 hx7
    rw [hS] at hh
    exact hh.symm
  · by_cases hxb7 : x ∈ Metric.ball 7 1
    · simp only [hxb3, hxb7, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
        and_false, zero_add, add_zero]
      have hh := residue_local_coulomb_integrand γ α α ε 7 3 x (by norm_num) (by norm_num) (by norm_num) hxb7 hx7 hx3
      grind
    · simp [hxb3, hxb7, not_false_eq_true, and_self, zero_add]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Common bounds for the two exact weight classes supplied to the two-insertion tail theorem
`DOZZ.twoInsertion_tail_sum_uniform`. -/

/-- Enlarge common upper bounds and decrease the positive center lower bound. -/
theorem residue_uniformFamily_mono_bounds
    (K : Set ℂ) (F : ℂ → Set (ℂ → ℝ)) (r s d l s' d' l' : ℝ)
    (hF : UniformPositiveC1Family K F r s d l)
    (hs : s ≤ s') (hd : d ≤ d') (hl : l' ≤ l) (hl' : 0 < l') :
    UniformPositiveC1Family K F r s' d' l' := by
  rcases hF with ⟨hr, hs0, hd0, _, hF⟩
  refine ⟨hr, hs0.trans hs, hd0.trans hd, hl', ?_⟩
  intro z hz f hf
  rcases hF z hz f hf with ⟨hm, hb, hlz, hc, hder⟩
  grind

/-- Two separately constructed positive C1 classes admit the shared bounds required by the
exact two-insertion tail statement. -/
theorem residue_uniformFamilies_common_bounds
    (K1 K2 : Set ℂ) (F1 F2 : ℂ → Set (ℂ → ℝ)) (r s1 d1 l1 s2 d2 l2 : ℝ)
    (h1 : UniformPositiveC1Family K1 F1 r s1 d1 l1)
    (h2 : UniformPositiveC1Family K2 F2 r s2 d2 l2) :
    ∃ s d l : ℝ, UniformPositiveC1Family K1 F1 r s d l ∧
      UniformPositiveC1Family K2 F2 r s d l := by
  refine ⟨max s1 s2, max d1 d2, min l1 l2, ?_, ?_⟩
  · exact residue_uniformFamily_mono_bounds K1 F1 r s1 d1 l1 _ _ _ h1
      (le_max_left _ _) (le_max_left _ _) (min_le_left _ _) (lt_min h1.2.2.2.1 h2.2.2.2.1)
  · exact residue_uniformFamily_mono_bounds K2 F2 r s2 d2 l2 _ _ _ h2
      (le_max_right _ _) (le_max_right _ _) (min_le_right _ _) (lt_min h1.2.2.2.1 h2.2.2.2.1)

/-! Source-specific local moment reductions for the unequal and equal branches of the
three-to-two residue bridge. -/

/-- The equal-charge two-insertion estimate is coalesced before taking the moment limit.
The strict tail ceiling supplies a positive error; the leading coefficient is the sum. -/
theorem residue_twoInsertion_equal_local_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α Rbar d₀ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hα : γ / 2 < α) (hαQ : α < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hd₀ : 0 < d₀)
    (htail : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε, 0 < ε → ε < d₀ → ∀ t : ℝ, 1 ≤ t →
        |(P {ω | ENNReal.ofReal t <
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω}).toReal -
          (oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar * t ^ (-reflectionExponent γ α) +
           oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar * t ^ (-reflectionExponent γ α))| ≤
          C * t ^ (-(twoInsertionTailCeiling γ α α - θ))) :
    Tendsto (fun ε => ε * ∫ ω,
      (localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
       localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω).toReal ^
         (reflectionExponent γ α - ε / γ) ∂P) (𝓝[>] 0)
      (𝓝 (2 * γ * reflectionExponent γ α * 4 ^
        (-(γ * α * reflectionExponent γ α)) * Rbar)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let p := reflectionExponent γ α
  let θ := (twoInsertionTailCeiling γ α α - p) / 2
  have hθ : 0 < θ := div_pos (sub_pos.mpr (residue_equal_twoInsertionTailCeiling_gt γ α hγ hα hαQ)) (by norm_num)
  obtain ⟨C, hC, hCb⟩ := htail θ hθ
  have hc1 := residue_chart_tail_coefficient_limit γ α α Rbar hγ.ne' 3 7 (by norm_num) (by norm_num) (by norm_num)
  have hc2 := residue_chart_tail_coefficient_limit γ α α Rbar hγ.ne' 7 3 (by norm_num) (by norm_num) (by norm_num)
  conv at hc1 => arg 3; rhs; lhs; lhs; norm_num
  conv at hc2 => arg 3; rhs; lhs; lhs; norm_num
  have hh := residue_extended_uniform_tail_limit P
    (fun ε ω => localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
      localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω)
    (fun ε => oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar +
      oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar)
    (4 ^ (-(γ * α * p)) * Rbar + 4 ^ (-(γ * α * p)) * Rbar)
    p θ γ d₀ C (residue_critical_order_bounds γ α hγ hα hαQ).1 hθ hγ hd₀ hC
    (fun ε _ _ =>
      (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
        (by unfold residueLocalWeight; fun_prop) _ _).add
      (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
        (by unfold residueLocalWeight; fun_prop) _ _))
    (hc1.add hc2) (by
      grind)
  convert hh using 1
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-! The full unequal-charge unit-volume residue (erratum K30, see docs/ERRATA-AND-DEVIATIONS.md),
reduced solely to the exact insertion tail. -/

/-- All moment, complement, chart and normalization steps of the unequal-charge residue are
proved. The remaining input is the one-insertion estimate, uniform in the actual epsilon family. -/
theorem residue_unit_unequal_of_oneInsertion_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α2 α3 Rbar η dT C : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hα2 : 0 < α2) (hα23 : α2 < α3)
    (hα3 : γ / 2 < α3) (hα3Q : α3 < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hη : 0 < η) (hdT : 0 < dT) (hC : 0 ≤ C)
    (htail : ∀ ε, 0 < ε → ε < dT → ∀ t : ℝ, 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < localSingularMass M
        (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3 ω}).toReal -
        oneInsertionTailCoefficient γ α3 3 (residueLocalWeight γ (2 * α3 + ε) α2 7 3) Rbar *
          t ^ (-reflectionExponent γ α3)| ≤ C * t ^ (-reflectionExponent γ α3 - η)) :
    Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
      (α3 - α2 + ε) α2 α3) (𝓝[>] 0) (𝓝 (2 * reflectionExponent γ α3 * Rbar)) := by
  /- In the three-to-two residue bridge, the actual critical-ball complement has a uniform moment
above the critical order, including when the smaller charge is at or below gamma/2. -/
  have residue_unequal_complement_moment_uniform :
      ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
        ∀ ε : ℝ, 0 < ε → ε < d₀ →
          ∫⁻ ω, ENNReal.rpow (∫⁻ x, if x ∉ Metric.ball 3 1 then
            coulombWeight γ ![α3, α2] ![3, 7] (α3 - α2 + ε) x else 0 ∂M ω)
            (reflectionExponent γ α3 + ρ) ∂P ≤ K := by
    obtain ⟨d₀, ρ, hd₀, hρ, K, hK, hKb⟩ := residue_unequal_competitor_coulomb_moment
      P X M γ α2 α3 hγ hγ2 hX hM hα2 hα23 hα3 hα3Q
    let t := reflectionExponent γ α3 + ρ
    have ht := (add_pos (residue_critical_order_bounds γ α3 hγ hα3 hα3Q).1 hρ).le
    refine ⟨d₀, ρ, hd₀, hρ, (ENNReal.ofReal ((5 : ℝ) ^ (γ * α3))) ^ t * K,
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht ENNReal.ofReal_ne_top) hK, ?_⟩
    intro ε hε hεd
    have hh := residue_complement_moment_le P M γ α3 α2 (α3 - α2 + ε) t
      (mul_nonneg hγ.le (lt_trans (by positivity) hα3).le) ht 3 7
    norm_num only [Complex.norm_ofNat] at hh
    exact hh.trans (mul_le_mul_right (hKb ε hε hεd) _)
  let _ : IsProbabilityMeasure P := hX.1
  let p := reflectionExponent γ α3
  have hp := (residue_critical_order_bounds γ α3 hγ hα3 hα3Q).1
  obtain ⟨dR, ρ, hdR, hρ, K, hK, hKb⟩ := residue_unequal_complement_moment_uniform
  let d₀ := min dT (min dR (γ * p))
  have hd₀ : 0 < d₀ := lt_min hdT (lt_min hdR (mul_pos hγ hp))
  have hdT' : d₀ ≤ dT := min_le_left _ _
  have hdR' : d₀ ≤ dR := (min_le_right _ _).trans (min_le_left _ _)
  have hdβ : d₀ ≤ γ * p := (min_le_right _ _).trans (min_le_right _ _)
  let A : ℝ → Ω → ℝ≥0∞ := fun ε =>
    localSingularMass M (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3
  let R : ℝ → Ω → ℝ≥0∞ := fun ε ω => ∫⁻ x, if x ∉ Metric.ball 3 1 then
    coulombWeight γ ![α3, α2] ![3, 7] (α3 - α2 + ε) x else 0 ∂M ω
  have hA (ε : ℝ) : AEMeasurable (A ε) P :=
    localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
      (by unfold residueLocalWeight; fun_prop) _ _
  have hR (ε : ℝ) : AEMeasurable (R ε) P := by
    exact (Measure.measurable_lintegral (Measurable.ite Metric.isOpen_ball.measurableSet.compl (measurable_coulombWeight _ _ _ _) measurable_const)).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
  /- The exact one-insertion tail estimate gives the critical local moment residue. -/
  have hlimA :
      Tendsto (fun ε => ε * ∫ ω,
        (localSingularMass M (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3 ω).toReal ^
          (reflectionExponent γ α3 - ε / γ) ∂P) (𝓝[>] 0)
        (𝓝 (γ * reflectionExponent γ α3 * 4 ^
          (-(γ * α2 * reflectionExponent γ α3)) * Rbar)) := by
    let _ : IsProbabilityMeasure P := hX.1
    have hcoef := residue_chart_tail_coefficient_limit γ α3 α2 Rbar hγ.ne' 3 7
      (by norm_num) (by norm_num) (by norm_num)
    have hn : ‖(3 : ℂ) - 7‖ = 4 := by norm_num
    have hh := residue_extended_uniform_tail_limit P
      (fun ε => localSingularMass M (residueLocalWeight γ (2 * α3 + ε) α2 7) 3 γ α3)
      (fun ε => oneInsertionTailCoefficient γ α3 3
        (residueLocalWeight γ (2 * α3 + ε) α2 7 3) Rbar)
      (4 ^ (-(γ * α2 * reflectionExponent γ α3)) * Rbar)
      (reflectionExponent γ α3) η γ d₀ C
      (residue_critical_order_bounds γ α3 hγ hα3 hα3Q).1 hη hγ hd₀ hC
      (fun ε _ _ => localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
        (by unfold residueLocalWeight; fun_prop) _ _)
      (by simpa [hn] using hcoef) (fun ε hε hεd => htail ε hε (hεd.trans_le hdT'))
    convert hh using 1
    congr 1
    ring
  have hq (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) : 0 < p - ε / γ ∧ p - ε / γ < p := by
    have hh : ε / γ < p := (div_lt_iff₀ hγ).mpr (by bound)
    exact ⟨sub_pos.mpr hh, sub_lt_self _ (div_pos hε hγ)⟩
  have htail' (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) := htail ε hε (hεd.trans_le hdT')
  have hAfin (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) : ∀ᵐ ω ∂P, A ε ω ≠ ⊤ :=
    residue_ae_finite_of_tail P (A ε)
      (oneInsertionTailCoefficient γ α3 3 (residueLocalWeight γ (2 * α3 + ε) α2 7 3) Rbar)
      p η C hp hη (htail' ε hε hεd)
  have hiA (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) :
      Integrable (fun ω => (A ε ω).toReal ^ (p - ε / γ)) P :=
    residue_real_power_integrable_of_extended_tail P (A ε) (hA ε)
      (oneInsertionTailCoefficient γ α3 3 (residueLocalWeight γ (2 * α3 + ε) α2 7 3) Rbar)
      p η C (p - ε / γ) hp hη hC (hq ε hε hεd).1 (hq ε hε hεd).2 (htail' ε hε hεd)
  have hsum := residue_extended_addition_preserves_limit P A R p γ d₀ (p + ρ)
    (γ * p * (4 : ℝ) ^ (-(γ * α2 * p)) * Rbar) K hp hγ hd₀ hdβ
    (lt_add_of_pos_right _ hρ) hK (fun ε _ _ => hA ε) (fun ε _ _ => hR ε)
    hAfin hiA (fun ε hε hεd => hKb ε hε (hεd.trans_le hdR')) hlimA
  have hdecomp (ε : ℝ) : ∀ᵐ ω ∂P,
      coulombMass γ (M ω) ![α3, α2] ![3, 7] (α3 - α2 + ε) = A ε ω + R ε ω := by
    filter_upwards [((gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 3).and
      (gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 7))] with ω hω
    rw [residue_mass_decomposition γ α3 α2 (α3 - α2 + ε) 3 7 (by norm_num) (by norm_num) (by norm_num)
      (M ω) hω.1 hω.2]
    rw [show α3 + α2 + (α3 - α2 + ε) = 2 * α3 + ε by ring]
    rfl
  have hh : Tendsto (fun ε => ε *
      (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α3, α2] ![3, 7] (α3 - α2 + ε)) (p - ε / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 (γ * p * 4 ^ (-(γ * α2 * p)) * Rbar)) := by
    apply hsum.congr'
    filter_upwards [] with ε
    congr 2
    exact lintegral_congr_ae ((hdecomp ε).mono fun ω hω => congrArg (ENNReal.rpow · (p - ε / γ)) hω.symm)
  simpa only [mul_one] using residue_unit_limit_from_chart_limit P X M γ α2 α3 1 Rbar
    hγ hγ2 hX hM (by simpa using hh)

/-! The equal-charge unit-volume residue of the three-to-two residue bridge, reduced solely to the
exact two-insertion tail. -/

/-- The coalesced two-insertion estimate gives the factor-four unit-volume residue. All
remaining moment, complement and chart obligations are supplied by proved source helpers. -/
theorem residue_unit_equal_of_twoInsertion_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α Rbar dT : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hα : γ / 2 < α) (hαQ : α < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (hdT : 0 < dT)
    (htail : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε, 0 < ε → ε < dT → ∀ t : ℝ, 1 ≤ t →
        |(P {ω | ENNReal.ofReal t <
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
            localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω}).toReal -
          (oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar * t ^ (-reflectionExponent γ α) +
           oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar * t ^ (-reflectionExponent γ α))| ≤
          C * t ^ (-(twoInsertionTailCeiling γ α α - θ))) :
    Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ ε α α)
      (𝓝[>] 0) (𝓝 (4 * reflectionExponent γ α * Rbar)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let p := reflectionExponent γ α
  have hp := (residue_critical_order_bounds γ α hγ hα hαQ).1
  let θ := (twoInsertionTailCeiling γ α α - p) / 2
  have hθ : 0 < θ := div_pos (sub_pos.mpr (residue_equal_twoInsertionTailCeiling_gt γ α hγ hα hαQ)) (by norm_num)
  obtain ⟨C, hC, hCb⟩ := htail θ hθ
  obtain ⟨dR, ρ, hdR, hρ, K, hK, hKb⟩ := residue_equal_complement_moment_uniform
    P X M γ α hγ hγ2 hX hM hα hαQ
  let d₀ := min dT (min dR (γ * p))
  have hd₀ : 0 < d₀ := lt_min hdT (lt_min hdR (mul_pos hγ hp))
  have hdT' : d₀ ≤ dT := min_le_left _ _
  have hdR' : d₀ ≤ dR := (min_le_right _ _).trans (min_le_left _ _)
  have hdβ : d₀ ≤ γ * p := (min_le_right _ _).trans (min_le_right _ _)
  let A : ℝ → Ω → ℝ≥0∞ := fun ε ω =>
    localSingularMass M (residueLocalWeight γ (2 * α + ε) α 7) 3 γ α ω +
    localSingularMass M (residueLocalWeight γ (2 * α + ε) α 3) 7 γ α ω
  let R : ℝ → Ω → ℝ≥0∞ := fun ε ω => ∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then
    coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω
  let c : ℝ → ℝ := fun ε =>
    oneInsertionTailCoefficient γ α 3 (residueLocalWeight γ (2 * α + ε) α 7 3) Rbar +
    oneInsertionTailCoefficient γ α 7 (residueLocalWeight γ (2 * α + ε) α 3 7) Rbar
  have hA (ε : ℝ) : AEMeasurable (A ε) P :=
    (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
      (by unfold residueLocalWeight; fun_prop) _ _).add
    (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM _
      (by unfold residueLocalWeight; fun_prop) _ _)
  have hR (ε : ℝ) : AEMeasurable (R ε) P := by
    have hset : MeasurableSet {x : ℂ | ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1} := by
      have hs : {x : ℂ | ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1} =
          (Metric.ball 3 1)ᶜ ∩ (Metric.ball 7 1)ᶜ := by
        ext x
        simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      exact hs ▸ Metric.isOpen_ball.measurableSet.compl.inter Metric.isOpen_ball.measurableSet.compl
    exact (Measure.measurable_lintegral (Measurable.ite hset (measurable_coulombWeight _ _ _ _) measurable_const)).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
  have hlimA := residue_twoInsertion_equal_local_moment P X M γ α Rbar d₀
    hγ hγ2 hα hαQ hX hM hd₀ (by
      intro θ hθ
      obtain ⟨C, hC, hh⟩ := htail θ hθ
      grind)
  have hq (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) : 0 < p - ε / γ ∧ p - ε / γ < p := by
    have hh : ε / γ < p := (div_lt_iff₀ hγ).mpr (by bound)
    exact ⟨sub_pos.mpr hh, sub_lt_self _ (div_pos hε hγ)⟩
  have htail' (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) (t : ℝ) (ht : 1 ≤ t) :
      |(P {ω | ENNReal.ofReal t < A ε ω}).toReal - c ε * t ^ (-p)| ≤ C * t ^ (-p - θ) := by
    have hh := hCb ε hε (hεd.trans_le hdT') t ht
    conv at hh => rhs; rhs; rhs; equals -p - θ => ring
    rw [← add_mul] at hh
    exact hh
  have hAfin (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) : ∀ᵐ ω ∂P, A ε ω ≠ ⊤ :=
    residue_ae_finite_of_tail P (A ε) (c ε) p θ C hp hθ (htail' ε hε hεd)
  have hiA (ε : ℝ) (hε : 0 < ε) (hεd : ε < d₀) :
      Integrable (fun ω => (A ε ω).toReal ^ (p - ε / γ)) P :=
    residue_real_power_integrable_of_extended_tail P (A ε) (hA ε) (c ε)
      p θ C (p - ε / γ) hp hθ hC (hq ε hε hεd).1 (hq ε hε hεd).2 (htail' ε hε hεd)
  have hsum := residue_extended_addition_preserves_limit P A R p γ d₀ (p + ρ)
    (2 * γ * p * (4 : ℝ) ^ (-(γ * α * p)) * Rbar) K hp hγ hd₀ hdβ
    (lt_add_of_pos_right _ hρ) hK (fun ε _ _ => hA ε) (fun ε _ _ => hR ε)
    hAfin hiA (fun ε hε hεd => hKb ε hε (hεd.trans_le hdR')) hlimA
  have hatoms : ∀ᵐ ω ∂P, M ω {3} = 0 ∧ M ω {7} = 0 :=
    (gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 3).and
      (gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 7)
  have hdecomp (ε : ℝ) : ∀ᵐ ω ∂P,
      coulombMass γ (M ω) ![α, α] ![3, 7] ε = A ε ω + R ε ω := by
    filter_upwards [hatoms] with ω hω
    exact residue_equal_mass_decomposition M ω γ α ε hω.1 hω.2
  have hh : Tendsto (fun ε => ε *
      (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α, α] ![3, 7] ε) (p - ε / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 (2 * γ * p * 4 ^ (-(γ * α * p)) * Rbar)) := by
    apply hsum.congr'
    filter_upwards [] with ε
    congr 2
    exact lintegral_congr_ae ((hdecomp ε).mono fun ω hω => congrArg (ENNReal.rpow · (p - ε / γ)) hω.symm)
  have hunit := residue_unit_limit_from_chart_limit P X M γ α α 2 Rbar hγ hγ2 hX hM
    (by simpa using hh)
  simpa [sub_self, zero_add, show (2 : ℝ) * 2 = 4 by norm_num] using hunit

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Reduction of the complete residue bridge (erratum K30, see docs/ERRATA-AND-DEVIATIONS.md) to
the two exact tail theorems `DOZZ.oneInsertion_tail_uniform` and
`DOZZ.twoInsertion_tail_sum_uniform`. The hypotheses `hone` and `htwo` below have the types of
these two statements, with the common probability/GFF/GMC arguments already fixed. Unused
proof-binder names are prefixed by an underscore; their premises and quantifier order are
unchanged.
-/

/-- The complete unit-volume residue follows from the exact uniform insertion-tail inputs.
Both witness obligations and the full smaller-charge domain (erratum K30, see
docs/ERRATA-AND-DEVIATIONS.md) are retained. -/
theorem residue_unitVolume_bridge_of_insertion_tails
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α2 α3 : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα : 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hone : ∀
    (Kz : Set ℂ) (_hKz : IsCompact Kz) (_hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (_hKα : IsCompact Kα)
    (_hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (_hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound),
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η : ℝ, 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η) )
    (htwo : ∀
    (K2 K3 : Set ℂ) (_hK2 : IsCompact K2) (_hK3 : IsCompact K3)
    (_hpos2 : ∀ z ∈ K2, 2 ≤ ‖z‖) (_hpos3 : ∀ z ∈ K3, 2 ≤ ‖z‖)
    (_hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
    (A2 A3 : Set ℝ) (_hA2 : IsCompact A2) (_hA3 : IsCompact A3)
    (_hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
    (_hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
    (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (_hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
    (_hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
        ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
          ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
            ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x <
                  localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                    Real.rpow x (-reflectionExponent γ α2) +
                  oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                    Real.rpow x (-reflectionExponent γ α3))| ≤
                C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ)) )
    : ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
          (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 * reflectionBarR P γ α3 (B α3) Z)) := by
  have hα3pos := lt_trans (by positivity) hα.2.2.1
  have hcharge : ∀ α ∈ ({α3} : Set ℝ), γ / 2 < α ∧ α < Q γ := by
    intro α hαs
    have hh := hαs
    exact hh ▸ ⟨hα.2.2.1, hα.2.2.2⟩
  have hpos3 : ∀ z ∈ ({3} : Set ℂ), 2 ≤ ‖z‖ := by
    intro z hz
    have hh := hz
    rw [hh]
    norm_num
  by_cases heq : α2 = α3
  · subst α2
    let F3s : ℂ → Set (ℂ → ℝ) := fun _ => {F | ∃ ε ∈ Icc 0 1, F = residueLocalWeight γ (2 * α3 + ε) α3 7}
    let F7s : ℂ → Set (ℂ → ℝ) := fun _ => {F | ∃ ε ∈ Icc 0 1, F = residueLocalWeight γ (2 * α3 + ε) α3 3}
    obtain ⟨s3, d3, l3, hF3⟩ := residue_localWeight_uniform_family γ (2 * α3) α3 1 hγ.le
      (by positivity) hα3pos.le 3 7 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨s7, d7, l7, hF7⟩ := residue_localWeight_uniform_family γ (2 * α3) α3 1 hγ.le
      (by positivity) hα3pos.le 7 3 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨s, d, l, hF3', hF7'⟩ := residue_uniformFamilies_common_bounds
      _ _ F3s F7s _ s3 d3 l3 s7 d7 l7 hF3 hF7
    obtain ⟨B, Z, hZ, hB, htail⟩ := htwo _ _ isCompact_singleton isCompact_singleton
      hpos3 (by
        intro z hz
        have hh := hz
        rw [hh]
        norm_num) (by
        intro z2 hz2 z3 hz3
        rw [hz2, hz3]
        norm_num) _ _ isCompact_singleton isCompact_singleton hcharge hcharge
      F3s F7s _ s d l hF3' hF7'
    have hlim := residue_unit_equal_of_twoInsertion_estimate P X M γ α3 (reflectionBarR P γ α3 (B α3) Z) 1
      hγ hγ2 hα.2.2.1 hα.2.2.2 hX hM zero_lt_one (by
        intro θ hθ
        obtain ⟨C, hC, hCb⟩ := htail θ hθ
        refine ⟨C, hC, ?_⟩
        intro ε hε hε1 t ht
        exact hCb 3 rfl 7 rfl α3 rfl α3 rfl _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩
          _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩ t ht)
    refine ⟨B, Z, hZ, hB α3 (Or.inl rfl), ?_⟩
    simpa [bridgeMultiplicity, ite_true, sub_self, zero_add] using hlim
  · let Fs : ℂ → Set (ℂ → ℝ) := fun _ => {F | ∃ ε ∈ Icc 0 1, F = residueLocalWeight γ (2 * α3 + ε) α2 7}
    obtain ⟨s, d, l, hF⟩ := residue_localWeight_uniform_family γ (2 * α3) α2 1 hγ.le
      (by positivity) hα.1.le 3 7 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨B, Z, hZ, hB, htail⟩ := hone _ isCompact_singleton hpos3 _
      isCompact_singleton hcharge Fs _ s d l hF
    let η := oneInsertionErrorCeiling γ α3 / 2
    have he := residue_oneInsertionErrorCeiling_pos γ α3 hγ hα.2.2.1 hα.2.2.2
    have hη : 0 < η := by positivity
    obtain ⟨C, hC, hCb⟩ := htail η hη (by
      intro α hαs
      have hh : α = α3 := hαs
      simp only [hh, η]
      linarith only [he])
    have hlim := residue_unit_unequal_of_oneInsertion_estimate P X M γ α2 α3
      (reflectionBarR P γ α3 (B α3) Z) η 1 C hγ hγ2 hα.1 (lt_of_le_of_ne hα.2.1 heq) hα.2.2.1 hα.2.2.2 hX hM hη zero_lt_one hC (by
        intro ε hε hε1 t ht
        exact hCb 3 rfl α3 rfl _ ⟨ε, ⟨hε.le, hε1.le⟩, rfl⟩ t ht)
    refine ⟨B, Z, hZ, hB α3 rfl, ?_⟩
    simpa [bridgeMultiplicity, ite_eq_right heq] using hlim

/-! The joint-tail inequality `DOZZ.separatedSingularMass_joint_tail` and the two-insertion tail
`DOZZ.twoInsertion_tail_sum_uniform` supply the two-insertion hypothesis in both complete
residue-bridge reductions. -/

/-! Both three-to-two residue bridges, `DOZZ.structureConstant_threeToTwo_residue_bridge`
([KRV, Proposition 8.1]) and `DOZZ.unitVolumeStructureConstant_threeToTwo_residue_bridge`
([KRV, Remark 8.2]), on their full domain (erratum K30, see docs/ERRATA-AND-DEVIATIONS.md). -/

theorem unitVolumeStructureConstant_threeToTwo_residue_bridge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α2 α3 : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα : 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
      Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
          (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
        (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
          reflectionBarR P γ α3 (B α3) Z)) := by
  /- The unit-volume residue bridge on its full domain (erratum K30, see
  docs/ERRATA-AND-DEVIATIONS.md), with its literal one-insertion input as the only remaining tail
  premise. -/
  apply residue_unitVolume_bridge_of_insertion_tails P X M γ α2 α3 hγ hγ2 hα hX hM
  · exact (DOZZ.oneInsertion_tail_uniform P X M γ hγ hγ2 hX hM)
  · intro K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3
      F2s F3s radius supBound derivBound lowerBound hF2 hF3
    exact sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail P X M γ hγ hγ2 hX hM
      K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3
      F2s F3s radius supBound derivBound lowerBound hF2 hF3 (DOZZ.oneInsertion_tail_uniform P X M γ hγ hγ2 hX hM)

end DOZZ.Proofs
