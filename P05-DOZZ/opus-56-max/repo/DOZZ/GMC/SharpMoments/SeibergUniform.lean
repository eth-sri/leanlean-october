module

public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.SharpMoments.SeibergMomentBound
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.SharpMoments.WeightedTransfer
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A continuous function positive on a compact set dominates every small positive constant
there. -/
theorem eventually_le_of_isCompact_of_pos {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f : X → ℝ} (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ S, ε ≤ f x := by
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · simp_all
  · obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn hSne hf
    filter_upwards [Ioo_mem_nhdsGT (hpos x0 hx0)] with ε hε x hx
    exact hε.2.le.trans (isMinOn_iff.mp hmin x hx)

/-- A real power with base at least one is monotone in both the base and the exponent. -/
theorem real_rpow_le_rpow_of_le_of_le {a b e f : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (he : 0 ≤ e)
    (hef : e ≤ f) : a ^ e ≤ b ^ f :=
  (Real.rpow_le_rpow (by linarith) hab he).trans
    (Real.rpow_le_rpow_of_exponent_le (ha.trans hab) hef)

/-- Positive moments of the Coulomb mass, uniformly over separated roots of bounded size, bounded
charges and orders with a fixed slack below every threshold. -/
theorem coulombMass_moment_uniform_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {Rr : ℝ} (hRr1 : 1 ≤ Rr) {Zs A g : ℝ} (hZs : 0 ≤ Zs) (hg : 0 < g) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (z : Fin N → ℂ) (α : Fin N → ℝ) (αinf t : ℝ),
      (∀ j k, j ≠ k → 2 * δ ≤ ‖z j - z k‖) → ∑ j, ‖z j‖ ≤ Zs → (∀ j, 2 * ‖z j‖ ≤ Rr) →
      (∀ j, |α j| ≤ A) → |αinf| ≤ A → 0 < t → t + g ≤ 4 / γ ^ 2 →
      (∀ k, t + g ≤ 2 / γ * (Q γ - α k)) → t + g ≤ 2 / γ * (Q γ - αinf) →
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) α z αinf) t ∂P ≤ K := by
  let _ : IsProbabilityMeasure P := hX.1
  have hδ1 : δ ≤ 1 := hδ8.trans (by norm_num)
  have hRr0 : 0 < Rr := by linarith
  have h4 : 0 < 4 / γ ^ 2 := by positivity
  set tm : ℝ := max (4 / γ ^ 2 - g) 0 with htm
  have htm0 : 0 ≤ tm := le_max_right _ _
  have htm4 : tm < 4 / γ ^ 2 := max_lt (by linarith) h4
  obtain ⟨K1, hK1, hK1b⟩ := weightedGmcBallMoment_uniform_center γ hX hγ hδ1 hg hγ2 hM hδ A
  obtain ⟨K2, hK2, hK2b⟩ := weightedGmcBallMoment_uniform_center γ hX hγ ((div_le_one hRr0).mpr hRr1) hg hγ2 hM (by positivity) A
  set R : ℝ := Zs + 1 with hR
  set Tm : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * (tm ^ 2 + tm))) * ENNReal.ofReal ((1 + R) ^ 4) ^ tm with hTm
  set E : ℝ := (N + 1) * (γ * A) with hE
  set cRm : ℝ≥0∞ := ENNReal.ofReal (((2 + 2 * Zs) / δ) ^ E) with hcRm
  set cBm : ℝ≥0∞ := ENNReal.ofReal (((1 + Rr + Zs) / δ) ^ E) with hcBm
  set cEm : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (N * (γ * A))) with hcEm
  set MBm : ℝ≥0∞ := 1 + gmcMassMoment P M (Metric.closedBall 0 Rr) tm with hMBm
  have hMBmtop : MBm < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    gmc_bounded_moment_lt_top hX hγ hγ2 hM tm htm4 Metric.isBounded_closedBall htm0⟩
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tm < ⊤ := fun x hx =>
    ENNReal.rpow_lt_top_of_nonneg htm0 hx
  refine ⟨2 ^ tm * (2 ^ tm * (((N : ℝ≥0∞) + 1) ^ tm * (N * (cRm ^ tm * (Tm * K1))) +
      cBm ^ tm * MBm) + cEm ^ tm * K2), ?_, ?_⟩
  · have hTmtop : Tm < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hfin _ ENNReal.ofReal_ne_top)
    refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · refine ENNReal.mul_lt_top (hfin _ (by simp)) (ENNReal.mul_lt_top (by simp) ?_)
        exact ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) (ENNReal.mul_lt_top hTmtop hK1)
      · exact ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) hMBmtop
    · exact ENNReal.mul_lt_top (hfin _ ENNReal.ofReal_ne_top) hK2
  intro z α αinf t hsep hZsum hzRr hαA hαinfA ht htb hti htinf
  have htle : t ≤ tm := (by linarith : t ≤ 4 / γ ^ 2 - g).trans (le_max_left _ _)
  have htlt4 : t < 4 / γ ^ 2 := by linarith
  -- size of the charges
  have hsumα : ∑ j, |γ * α j| ≤ N * (γ * A) := by
    calc ∑ j, |γ * α j| ≤ ∑ _j : Fin N, γ * A := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_pos hγ]
          exact mul_le_mul_of_nonneg_left (hαA j) hγ.le
      _ = N * (γ * A) := by simp
  have hinf : |γ * αinf| ≤ γ * A := by
    rw [abs_mul, abs_of_pos hγ]
    gcongr
  have hS : ∑ j, |γ * α j| + |γ * αinf| ≤ E := by
    linarith
  have hS0 : 0 ≤ ∑ j, |γ * α j| + |γ * αinf| :=
    add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (abs_nonneg _)
  have hzsum0 : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hδinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  -- the constants
  have hpow_le : ∀ {x y : ℝ≥0∞}, x ≤ y → 1 ≤ y → x ^ t ≤ y ^ tm := fun hxy hy =>
    (ENNReal.rpow_le_rpow hxy ht.le).trans (ENNReal.rpow_le_rpow_of_exponent_le hy htle)
  have hone_le : ∀ {r : ℝ}, 1 ≤ r → (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := fun hr => by
    simp_all
  have hcR : ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) ^ t ≤
      cRm ^ tm := by
    refine hpow_le (ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hS))
      (hone_le (Real.one_le_rpow ?_ (hS0.trans hS)))
    · rw [le_div_iff₀ hδ]
      linarith
    · gcongr
    · rw [le_div_iff₀ hδ]
      linarith
  have hcB : ENNReal.ofReal (((1 + Rr + ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) ^ t ≤
      cBm ^ tm := by
    refine hpow_le (ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hS))
      (hone_le (Real.one_le_rpow ?_ (hS0.trans hS)))
    · rw [le_div_iff₀ hδ]
      linarith
    · gcongr
    · rw [le_div_iff₀ hδ]
      linarith
  have hcE : ENNReal.ofReal ((2 : ℝ) ^ (∑ j, |γ * α j|)) ^ t ≤ cEm ^ tm :=
    hpow_le (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsumα))
      (hone_le (Real.one_le_rpow (by norm_num) (hsumα.trans' (Finset.sum_nonneg fun j _ =>
        abs_nonneg _))))
  -- the root moments
  have hW : ∀ k, weightedGmcBallMoment P M γ (α k) (z k) δ t ≤ Tm * K1 := by
    intro k
    have hzk : ‖z k‖ ≤ Zs := (Finset.single_le_sum (f := fun j => ‖z j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ k)).trans hZsum
    refine (show weightedGmcBallMoment P M γ (α k) (z k) δ t ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 * |t ^ 2 - t|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |t| * weightedGmcBallMoment P M γ (α k) (0 : ℂ) δ t by
        set T : ℝ≥0∞ := ENNReal.ofReal _ * ENNReal.ofReal _ ^ |t| with hT
        have hmono : ∀ᵐ ω ∂P, Monotone fun N  => (∫⁻ x in Metric.ball (z k) δ,
            (insertionTruncWeight γ (α k) N (x - (z k))) ∂M ω) ^ t := by
          refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ ht.le
          apply lintegral_mono
          intro x
          simp only [coe_insertionTruncWeight]
          exact insertionTruncWeightE_mono γ (α k) hmn
        exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N =>
                (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight γ (α k) N).comp
                    (measurable_id.sub_const (z k)))) Metric.isOpen_ball.measurableSet).pow_const t) hmono (Eventually.of_forall fun ω =>
                                                                                      ((ENNReal.continuous_rpow_const ).tendsto _).comp
                                                                                        (insertionTrunc_mass_tendsto γ (α k) (M ω) (z k) δ))) (by
            intro N
            refine (gmc_weighted_ball_moment_transfer hX hγ hγ2 (z k) hM δ hδ hδ8 R (measurable_insertionTruncWeight γ (α k) N) (insertionTruncWeight_le γ (α k) N) ht htlt4 (0 : ℂ) (by linarith) (by linarith) (by rw [norm_zero, zero_add]; linarith)).trans (mul_le_mul' le_rfl ?_)
            apply lintegral_mono
            intro ω
            refine ENNReal.rpow_le_rpow ?_ ht.le
            apply lintegral_mono
            intro x
            dsimp only
            rw [coe_insertionTruncWeight]
            exact insertionTruncWeightE_le_weight γ (α k) N)).trans ?_
    exact mul_le_mul' (by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by
            calc |t ^ 2 - t| ≤ t ^ 2 + t := (abs_sub _ _).trans_eq (by grind)
              _ ≤ tm ^ 2 + tm := by gcongr) (by bound)))) ?_
        rw [abs_of_pos ht]
        refine ENNReal.rpow_le_rpow_of_exponent_le ?_ htle
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith)))
      (hK1b (α k) t (hαA k) ht htb (hti k))
  -- the bulk moment
  have hMB : gmcMassMoment P M (Metric.closedBall 0 Rr) t ≤ MBm := by
    have hm : AEMeasurable (fun ω => M ω (Metric.closedBall 0 Rr) ^ tm) P :=
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
        Metric.isClosed_closedBall.measurableSet).pow_const tm
    exact (lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ ht htle).trans_eq (by
            rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
            rfl)
  -- assemble
  refine (coulombMass_moment_le_pieces hX hγ hγ2 hM hRr1 α αinf hδ hδ1 hsep hzRr ht).trans ?_
  have h2 : (2 : ℝ≥0∞) ^ t ≤ 2 ^ tm := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) htle
  have hN : (N : ℝ≥0∞) ^ t ≤ ((N : ℝ≥0∞) + 1) ^ tm :=
    hpow_le le_self_add le_add_self
  have hsumW : ∑ k, ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^
      (∑ j, |γ * α j| + |γ * αinf|)) ^ t * weightedGmcBallMoment P M γ (α k) (z k) δ t ≤
        N * (cRm ^ tm * (Tm * K1)) := by
    exact (Finset.sum_le_sum fun k _ => mul_le_mul' hcR (hW k)).trans_eq (by simp)
  exact mul_le_mul' h2 (add_le_add (mul_le_mul' h2 (add_le_add (mul_le_mul' hN hsumW)
    (mul_le_mul' hcB hMB))) (mul_le_mul' hcE (hK2b αinf t hαinfA ht htb htinf)))

end DOZZ.Proofs
