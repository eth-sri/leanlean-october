/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.ExteriorMoment
public import DOZZ.GMC.WeightedCutoff.LargeBound

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Uniform higher moments of the Coulomb mass on compact parameter sets

On a compact admissible set of roots and charges, the root separation, the root sizes, the charges
and the slack below every threshold are uniformly controlled. A common exponent `(1 + η) s` keeps
half of the slack, and the explicit piece bounds, the location transfer of weighted moments to the
chart center and the finite charge grid give one bound for all parameters; nonpositive orders use
one fixed exterior disk. -/

/-- A continuous function positive on a compact set dominates every small positive constant
there. -/
theorem eventually_le_of_isCompact_of_pos {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f : X → ℝ} (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ S, ε ≤ f x := by
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · exact Eventually.of_forall fun ε x hx => by simp [hS0] at hx
  · obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn hSne hf
    filter_upwards [Ioo_mem_nhdsGT (hpos x0 hx0)] with ε hε x hx
    exact hε.2.le.trans (isMinOn_iff.mp hmin x hx)

/-- The transfer constant is monotone in the order on a bounded range of positive orders. -/
theorem transferConstant_le {γ R t tm : ℝ} (hR : 0 ≤ R) (ht : 0 < t) (htm : t ≤ tm) :
    ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
        |t ^ 2 - t|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |t| ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
        (tm ^ 2 + tm))) * ENNReal.ofReal ((1 + R) ^ 4) ^ tm := by
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by
      trans t ^ 2 + t
      · refine le_of_le_of_eq (abs_sub _ _) ?_
        grind
      gcongr) (by
      have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
      positivity)))) ?_
  rw [abs_of_pos ht]
  refine ENNReal.rpow_le_rpow_of_exponent_le ?_ htm
  rw [← ENNReal.ofReal_one]
  bound

/-- A real power with base at least one is monotone in both the base and the exponent. -/
theorem real_rpow_le_rpow_of_le_of_le {a b e f : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (he : 0 ≤ e)
    (hef : e ≤ f) : a ^ e ≤ b ^ f :=
  (Real.rpow_le_rpow (by linarith) hab he).trans
    (Real.rpow_le_rpow_of_exponent_le (ha.trans hab) hef)

/-- Positive moments of the Coulomb mass, uniformly over separated roots of bounded size, bounded
charges and orders with a fixed slack below every threshold. -/
theorem coulombMass_moment_uniform_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {Rr : ℝ} (hRr1 : 1 ≤ Rr) {Zs A g : ℝ}
    (hZs : 0 ≤ Zs) (hg : 0 < g) :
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
  obtain ⟨K1, hK1, hK1b⟩ := weightedGmcBallMoment_uniform_center P X hX γ hγ hγ2 M hM δ hδ hδ1 A
    g hg
  obtain ⟨K2, hK2, hK2b⟩ := weightedGmcBallMoment_uniform_center P X hX γ hγ hγ2 M hM (1 / Rr)
    (by positivity) ((div_le_one hRr0).mpr hRr1) A g hg
  set R : ℝ := Zs + 1 with hR
  set Tm : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * (tm ^ 2 + tm))) * ENNReal.ofReal ((1 + R) ^ 4) ^ tm with hTm
  set E : ℝ := (N + 1) * (γ * A) with hE
  set cRm : ℝ≥0∞ := ENNReal.ofReal (((2 + 2 * Zs) / δ) ^ E) with hcRm
  set cBm : ℝ≥0∞ := ENNReal.ofReal (((1 + Rr + Zs) / δ) ^ E) with hcBm
  set cEm : ℝ≥0∞ := ENNReal.ofReal (2 ^ (N * (γ * A))) with hcEm
  set MBm : ℝ≥0∞ := 1 + gmcMassMoment P M (Metric.closedBall 0 Rr) tm with hMBm
  have hMBmtop : MBm < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM _ Metric.isBounded_closedBall tm htm0 htm4⟩
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tm < ⊤ := fun x => ENNReal.rpow_lt_top_of_nonneg htm0
  refine ⟨2 ^ tm * (2 ^ tm * ((N + 1) ^ tm * (N * (cRm ^ tm * (Tm * K1))) +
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
    refine le_of_le_of_eq (b := ∑ _j : Fin N, γ * A) ?_ ?_
    · exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_pos hγ]
        bound
    simp
  have hinf : |γ * αinf| ≤ γ * A := by
    rw [abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left hαinfA hγ.le
  have hS : ∑ j, |γ * α j| + |γ * αinf| ≤ E := by
    linarith only [hsumα, hinf]
  have hS0 : 0 ≤ ∑ j, |γ * α j| + |γ * αinf| :=
    add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (abs_nonneg _)
  have hzsum0 : 0 ≤ ∑ j, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hδinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  -- the constants
  have hpow_le : ∀ {x y : ℝ≥0∞}, x ≤ y → 1 ≤ y → x ^ t ≤ y ^ tm := fun hxy hy =>
    (ENNReal.rpow_le_rpow hxy ht.le).trans (ENNReal.rpow_le_rpow_of_exponent_le hy htle)
  have hone_le : ∀ {r : ℝ}, 1 ≤ r → 1 ≤ ENNReal.ofReal r := fun hr => by
    rw [← ENNReal.ofReal_one]
    gcongr
  have hcR : ENNReal.ofReal (((2 + 2 * ∑ j, ‖z j‖) / δ) ^ (∑ j, |γ * α j| + |γ * αinf|)) ^ t ≤
      cRm ^ tm := by
    refine hpow_le (ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hS))
      (hone_le (Real.one_le_rpow ?_ (hS0.trans hS)))
    · rw [le_div_iff₀ hδ]
      linarith
    · gcongr
    · rw [le_div_iff₀ hδ]
      linarith
  -- the root moments
  have hW : ∀ k, weightedGmcBallMoment P M γ (α k) (z k) δ t ≤ Tm * K1 := by
    /- The weighted local moment at one center is bounded by an explicit constant times the weighted
local moment at another center, for small disks and positive subcritical orders. -/
    have weightedGmcBallMoment_le_transfer (α : ℝ) (z₁ z₂ : ℂ) (ρ R : ℝ) (hρ : 0 < ρ)
        (hρ8 : ρ ≤ 1 / 8) (hR : 0 ≤ R) (h₁ : ‖z₁‖ + ρ ≤ R) (h₂ : ‖z₂‖ + ρ ≤ R) (p : ℝ)
        (hp : 0 < p) (hp4 : p < 4 / γ ^ 2) :
        weightedGmcBallMoment P M γ α z₁ ρ p ≤
          ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
              |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
            weightedGmcBallMoment P M γ α z₂ ρ p := by
      set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 +
          2 * Real.log (1 + R))) / 2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
      -- the bounded-weight transfer, uniformly in the truncation height
      -- monotone convergence in the truncation height
      have hmono : ∀ᵐ ω ∂P, Monotone fun N => (∫⁻ x in Metric.ball z₁ ρ,
          insertionTruncWeight γ α N (x - z₁) ∂M ω) ^ p := by
        refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ hp.le
        apply lintegral_mono
        intro x
        simp only [coe_insertionTruncWeight]
        exact insertionTruncWeightE_mono γ α (x - z₁) hmn
      have hconv := lintegral_tendsto_of_tendsto_of_monotone (fun N =>
        (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
          (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight γ α N).comp
            (measurable_id.sub_const z₁))) _ Metric.isOpen_ball.measurableSet).pow_const p) hmono (Eventually.of_forall fun ω =>
        ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
          (insertionTrunc_mass_tendsto γ α (M ω) z₁ ρ))
      apply le_of_tendsto' hconv
      intro N
      refine (gmc_weighted_ball_moment_transfer P X hX γ hγ hγ2 M hM z₁ z₂ ρ R hρ hρ8 hR h₁ h₂
        (insertionTruncWeight γ α N) (measurable_insertionTruncWeight γ α N) (N : ℝ≥0)
        (insertionTruncWeight_le γ α N) p hp hp4).trans (mul_le_mul' le_rfl ?_)
      apply lintegral_mono
      intro ω
      refine ENNReal.rpow_le_rpow ?_ hp.le
      apply lintegral_mono
      intro x
      simp only [coe_insertionTruncWeight]
      exact insertionTruncWeightE_le_weight γ α N _
    intro k
    have hzk : ‖z k‖ ≤ Zs := (Finset.single_le_sum
      (fun j _ => norm_nonneg _) (Finset.mem_univ k)).trans hZsum
    refine (weightedGmcBallMoment_le_transfer (α k) (z k) 0 δ R hδ hδ8
      (by linarith) (by linarith) (by rw [norm_zero, zero_add]; linarith) t ht htlt4).trans ?_
    exact mul_le_mul' (transferConstant_le (by linarith) ht htle)
      (hK1b _ t (hαA k) ht htb (hti k))
  -- the bulk moment
  have hMB : gmcMassMoment P M (Metric.closedBall 0 Rr) t ≤ MBm := by
    have hm : AEMeasurable (M · (Metric.closedBall 0 Rr) ^ tm) P :=
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
        Metric.isClosed_closedBall.measurableSet).pow_const tm
    refine le_of_le_of_eq (lintegral_mono fun ω => weightedGrid_ennreal_rpow_le_one_add_rpow _ ht htle) ?_
    rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
    rfl
  -- assemble
  refine (coulombMass_moment_le_pieces P X hX γ hγ hγ2 M hM z α αinf hδ hδ1 hsep hRr1 hzRr t
    ht).trans ?_
  have h2 : (2 : ℝ≥0∞) ^ t ≤ 2 ^ tm := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) htle
  have hN : (N : ℝ≥0∞) ^ t ≤ (N + 1) ^ tm :=
    hpow_le le_self_add le_add_self
  exact mul_le_mul' h2 (add_le_add (mul_le_mul' h2 (add_le_add (mul_le_mul' hN (by
    refine le_of_le_of_eq (Finset.sum_le_sum fun k _ => mul_le_mul' hcR (hW k)) ?_
    simp))
    (mul_le_mul' (by
      refine hpow_le (ENNReal.ofReal_le_ofReal (real_rpow_le_rpow_of_le_of_le ?_ ?_ hS0 hS))
        (hone_le (Real.one_le_rpow ?_ (hS0.trans hS)))
      · rw [le_div_iff₀ hδ]
        linarith
      · gcongr
      · rw [le_div_iff₀ hδ]
        linarith) hMB))) (mul_le_mul' (hpow_le (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsumα))
          (hone_le (Real.one_le_rpow (by norm_num) (hsumα.trans' (Finset.sum_nonneg fun j _ =>
            abs_nonneg _))))) (hK2b αinf t hαinfA ht htb htinf)))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Convergence of bounded cutoff integrals and far exterior cutoff moments

Cutoff integrals of a bounded Borel function supported in a disk converge in probability along
the integer cutoffs, by the uniform `L¹` convergence. Exact exterior scaling moves the base
annulus of the exterior dyadic bound out to any radius, so the cutoff moments of a power weight
outside a large disk decay like a negative power of the radius. -/

/-- Cutoff integrals of a bounded Borel function with bounded support converge in probability
along the integer cutoffs. -/
theorem regularizedGMC_lintegral_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (f : ℂ → ℝ≥0) (hf : Measurable f) (b : ℝ≥0) (hfb : ∀ x, f x ≤ b) (R : ℝ)
    (hfR : ∀ x ∉ closedBall 0 R, f x = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∫⁻ x, (f x : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω).toReal)
      atTop (fun ω => (∫⁻ x, (f x : ℝ≥0∞) ∂M ω).toReal) := by
  have hfr := measurable_coe_nnreal_real.comp hf
  have hfm : Measurable fun x => (f x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hf
  have hid : ∀ μ : Measure ℂ, (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal = ∫ x, (f x : ℝ) ∂μ := by
    intro μ
    have h := integral_toReal (μ := μ) hfm.aemeasurable
      (Eventually.of_forall fun x => ENNReal.coe_lt_top)
    simp [← h, ENNReal.coe_toReal]
  have hL1 := regularizedGMC_integral_l1_tendsto P X hX γ hγ hγ2 M hM Xc hXc (fun x => (f x : ℝ))
    hfr b (fun x => by rw [NNReal.abs_eq]; exact_mod_cast hfb x) R
    (fun x hx => by simp [hfR x hx])
  refine DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (fun n =>
    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hfm).comp
      (regularizedGMC_measurable P X hX Xc hXc γ n))).aestronglyMeasurable) (ENNReal.measurable_toReal.comp_aemeasurable
    (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ hfm)).aestronglyMeasurable ?_
  refine (hL1.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [Function.comp_apply, hid]

/-- The base annulus of the exterior dyadic bound can be moved out to any radius by exact
exterior scaling. -/
theorem exteriorAnnulus_moment_le_far
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) {R0 R : ℝ} (hR0 : 2 ≤ R0)
    (hR : R0 ≤ R) {t : ℝ} {K0 : ℝ≥0∞}
    (hK0 : ∀ r' : ℝ, 0 ≤ r' →
      ∫⁻ ω, regularizedGMC P Xc γ r' ω (exteriorAnnulus R0 0) ^ t ∂P ≤ K0)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, regularizedGMC P Xc γ r ω (exteriorAnnulus R 0) ^ t ∂P ≤
      ENNReal.ofReal ((R / R0) ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2))) * K0 := by
  set c : ℝ := R / R0 with hcdef
  have hc := (one_le_div (by linarith)).mpr hR
  have hc0 : 0 < c := by linarith
  have hscale := cutoff_exterior_scale_moment_eq P X hX Xc hXc γ hr hc (exteriorAnnulus R0 0)
    (measurableSet_exteriorAnnulus R0 0) (fun x hx => by
      have := hx.1
      linarith) (fun _ => 1) measurable_const ⟨1, fun _ => le_rfl⟩ t
  have hone : ∀ (μ : Measure ℂ) (S : Set ℂ),
      (∫⁻ y in S, ((fun _ => (1 : ℝ≥0)) y : ℝ≥0∞) ∂μ) = μ S := fun μ S => by simp
  simp only [hone] at hscale
  have hset : {y : ℂ | (c : ℂ)⁻¹ * y ∈ exteriorAnnulus R0 0} = exteriorAnnulus R 0 := by
    ext y
    change (2 ^ 0 * R0 ≤ ‖(c : ℂ)⁻¹ * y‖ ∧ ‖(c : ℂ)⁻¹ * y‖ < 2 ^ (0 + 1) * R0) ↔
      (2 ^ 0 * R ≤ ‖y‖ ∧ ‖y‖ < 2 ^ (0 + 1) * R)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
      inv_mul_eq_div, pow_zero, one_mul, one_mul, zero_add, pow_one, le_div_iff₀ hc0,
      div_lt_iff₀ hc0]
    have h1 : R0 * c = R := by rw [hcdef]; field_simp
    rw [h1, mul_assoc, h1]
  rw [hset] at hscale
  rw [hscale]
  have hcoef : c ^ (-2 * t) * Real.exp (γ ^ 2 * Real.log c / 2 * (t ^ 2 - t)) =
      c ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2)) := by
    conv_lhs => arg 2; equals c ^ (γ ^ 2 * (t ^ 2 - t) / 2) =>
      rw [Real.rpow_def_of_pos hc0]; congr 1; ring
    rw [← Real.rpow_add hc0]
    congr 1
    ring
  bound

end DOZZ.Proofs

section

/-! # Weighted local moments of limiting chaos from cutoff weighted bounds

A uniform bound on the moments of the cutoff weighted masses `cutoffWeightedGmcBallMass` bounds
the weighted local moment of the limiting chaos. For a fixed softening `s > 0` of the distance
weight the weight is bounded, so the weighted cutoff masses converge in probability along the
integer cutoffs and Fatou in probability transfers the bound once `exp (-n) ≤ s`. As the softening
vanishes, the softened weighted masses increase to the weighted local mass, and monotone
convergence removes the softening. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Metric
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- Along the integer cutoffs, `Real.exp (-n)` is eventually below any positive threshold. -/
theorem limitWeightedFatou_exists_nat_exp_neg_le {s : ℝ} (hs : 0 < s) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Real.exp (-n) ≤ s := by
  exact eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hs))

/-- A larger softening gives a smaller softened distance weight when the exponent is
nonpositive. -/
theorem limitWeightedFatou_ofReal_rpow_le {a s s' e : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (hss : s ≤ s') (he : e ≤ 0) :
    ENNReal.ofReal ((a + s') ^ e) ≤ ENNReal.ofReal ((a + s) ^ e) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he)

/-- The softened distance weight is a measurable function of the displacement. -/
theorem limitWeightedFatou_weight_measurable (e s : ℝ) :
    Measurable fun y : ℂ => ((‖y‖ + s) ^ e).toNNReal :=
  measurable_real_toNNReal.comp ((measurable_norm.add_const s).pow_const e)

/-- The softened distance weight with a nonpositive exponent is bounded by its value at the
origin. -/
theorem limitWeightedFatou_weight_le {e s : ℝ} (he : e ≤ 0) (hs : 0 < s) (y : ℂ) :
    ((‖y‖ + s) ^ e).toNNReal ≤ (s ^ e).toNNReal :=
  Real.toNNReal_le_toNNReal
    (Real.rpow_le_rpow_of_nonpos hs (by linarith [norm_nonneg y]) he)

/-- The softened distance weight, shifted to the center `z`, is a measurable extended
nonnegative function. -/
theorem limitWeightedFatou_ofReal_weight_measurable (z : ℂ) (e s : ℝ) :
    Measurable fun x => ENNReal.ofReal ((‖x - z‖ + s) ^ e) :=
  ENNReal.measurable_ofReal.comp (((measurable_id.sub_const z).norm.add_const s).pow_const e)

/-- Fatou in probability for boundedly weighted cutoff masses: a bound on the `t`th moments of
the cutoff masses for all large integer cutoffs bounds the `t`th moment of the limit. -/
theorem limitWeightedFatou_bounded_weight_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : ℂ) (ρ : ℝ) (w : ℂ → ℝ≥0) (hw : Measurable w) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c)
    (t : ℝ) (C : ℝ≥0∞) (n₀ : ℕ)
    (hbound : ∀ n : ℕ, n₀ ≤ n →
      ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω) ^ t ∂P
        ≤ C) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, w (x - z) ∂M ω) ^ t ∂P ≤ C := by
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hwm :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  refine momentConv_lintegral_rpow_limit_le P
    (fun (n : ℕ) ω => ∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞)
      ∂regularizedGMC P Xc γ ((n + n₀ : ℕ) : ℝ) ω)
    (fun ω => ∫⁻ x in Metric.ball z ρ, w (x - z) ∂M ω)
    (fun n => ?_) (fun n => ?_) ?_
    ((regularizedGMC_weighted_mass_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc z ρ w hw c
      hwc).comp (tendsto_add_atTop_nat n₀))
    t C (fun n => hbound _ (Nat.le_add_left n₀ n))
  · have hm : Measurable fun ω => ∫⁻ x, (Metric.ball z ρ).indicator
        (fun x => (w (x - z) : ℝ≥0∞)) x ∂regularizedGMC P Xc γ ((n + n₀ : ℕ) : ℝ) ω :=
      (Measure.measurable_lintegral (hwm.indicator hB)).comp
        (regularizedGMC_measurable P X hX Xc hXc γ _)
    refine hm.aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp [lintegral_indicator hB]
  · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ ((n + n₀ : ℕ) : ℝ)] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul _ z ρ w c hwc)
  · refine Eventually.of_forall fun ω => ?_
    have := hM.1 ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul _ z ρ w c hwc)

/-- The softened weighted disk mass decreases as the softening increases when the exponent is
nonpositive. -/
theorem limitWeightedFatou_mass_mono (μ : Measure ℂ) (z : ℂ) (ρ e : ℝ) (he : e ≤ 0) {s s' : ℝ}
    (hs : 0 < s) (hss : s ≤ s') :
    ∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ((‖x - z‖ + s') ^ e) ∂μ ≤
      ∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ((‖x - z‖ + s) ^ e) ∂μ :=
  lintegral_mono fun _ => limitWeightedFatou_ofReal_rpow_le (norm_nonneg _) hs hss he

/-- As the softening vanishes through positive values, the softened distance weight converges
to the extended power weight, including at the origin. -/
theorem limitWeightedFatou_weight_tendsto {a : ℝ} (ha : 0 ≤ a) (e : ℝ) {ε : ℕ → ℝ}
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => ENNReal.ofReal ((a + ε m) ^ e)) atTop
      (𝓝 (ENNReal.rpow (ENNReal.ofReal a) e)) := by
  have h1 : Tendsto (fun m => ENNReal.ofReal a + ENNReal.ofReal (ε m)) atTop
      (𝓝 (ENNReal.ofReal a + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa using ENNReal.tendsto_ofReal hε0
  have h2 := h1.ennrpow_const e
  rw [add_zero] at h2
  refine h2.congr fun m => ?_
  rw [← ENNReal.ofReal_add ha (hε m).le,
    ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos ha (hε m))]

/-- The softened weighted disk masses converge to the weighted local mass as the softening
vanishes monotonically through positive values. -/
theorem limitWeightedFatou_mass_tendsto (μ : Measure ℂ) (γ α : ℝ) (hγ : 0 < γ) (hα : 0 ≤ α)
    (z : ℂ) (ρ : ℝ) {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) (hεanti : Antitone ε)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ x in Metric.ball z ρ,
      ENNReal.ofReal ((‖x - z‖ + ε m) ^ (-γ * α)) ∂μ) atTop
      (𝓝 (weightedGmcBallMass γ μ α z ρ)) := by
  unfold weightedGmcBallMass
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun m => (limitWeightedFatou_ofReal_weight_measurable z _ _).aemeasurable)
    (Eventually.of_forall fun x m m' hmm' => ?_) (Eventually.of_forall fun x => ?_)
  · exact limitWeightedFatou_ofReal_rpow_le (norm_nonneg _) (hε m') (hεanti hmm') (by linarith [mul_nonneg hγ.le hα])
  · exact limitWeightedFatou_weight_tendsto (norm_nonneg _) _ hε hε0

/-- A uniform bound on the cutoff weighted moments at a nonnegative charge bounds the weighted
local moment of the limiting chaos. -/
theorem weightedGmcBallMoment_le_of_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α : ℝ) (hα : 0 ≤ α) (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 < t) (C : ℝ≥0∞)
    (hC : ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z ρ δ ω) t ∂P ≤ C) :
    weightedGmcBallMoment P M γ α z ρ t ≤ C := by
  /- Fatou in probability for a fixed softening `s` of the distance weight: the cutoff weighted
bounds at cutoffs `δ ≤ s` bound the `t`th moment of the softened weighted mass of the limit. -/
  have limitWeightedFatou_softened_moment_le (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ)
      (hC : ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
        ∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z ρ δ ω) t ∂P ≤ C) :
      ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, ENNReal.ofReal ((‖x - z‖ + s) ^ (-γ * α)) ∂M ω) ^ t ∂P
        ≤ C := by
    have he : -γ * α ≤ 0 := by linarith [mul_nonneg hγ.le hα]
    obtain ⟨n₀, hn₀⟩ := limitWeightedFatou_exists_nat_exp_neg_le hs
    refine limitWeightedFatou_bounded_weight_moment_le P X hX γ hγ hγ2 M hM Xc hXc z ρ
      (fun y => ((‖y‖ + s) ^ (-γ * α)).toNNReal) (limitWeightedFatou_weight_measurable _ _)
      ((s ^ (-γ * α)).toNNReal) (fun y => limitWeightedFatou_weight_le he hs y) t C n₀ ?_
    intro n hn
    have hδ : 0 < Real.exp (-n) := Real.exp_pos _
    have hδs := hn₀ n hn
    refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ ht.le) (hC _ hδ (hδs.trans hsρ))
    unfold cutoffWeightedGmcBallMass
    conv_rhs => arg 1; arg 1; arg 4; simp
    exact lintegral_mono fun x => limitWeightedFatou_ofReal_rpow_le (norm_nonneg _) hδ hδs he
  set ε : ℕ → ℝ := fun m => ρ * (1 / (m + 1)) with hεdef
  have hεpos : ∀ m, 0 < ε m := fun m => mul_pos hρ (by positivity)
  have hεle : ∀ m, ε m ≤ ρ := fun m => by
    bound
  have hεanti : Antitone ε := fun m m' hmm' => by
    have hcast : (m : ℝ) ≤ m' := Nat.cast_le.mpr hmm'
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) hρ.le
  exact le_of_tendsto' (by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_)
      (Eventually.of_forall fun ω m m' hmm' => ?_) (Eventually.of_forall fun ω => ?_)
    · exact (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _
        (limitWeightedFatou_ofReal_weight_measurable z _ _) _ Metric.isOpen_ball.measurableSet).pow_const t
    · exact ENNReal.rpow_le_rpow (limitWeightedFatou_mass_mono _ z ρ _ (by linarith [mul_nonneg hγ.le hα]) (hεpos m')
        (hεanti hmm')) ht.le
    · exact (limitWeightedFatou_mass_tendsto _ γ α hγ hα z ρ hεpos hεanti (by
      simpa only [hεdef, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ρ)).ennrpow_const t) (fun m =>
    limitWeightedFatou_softened_moment_le _
      (hεpos m) (hεle m) hC)

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Exterior power moments of limiting chaos from cutoff bounds

A cutoff-uniform bound on the moments of the exterior power-weighted mass of the finite-cutoff
chaos passes to the limiting chaos. The exterior region is first truncated to the bounded annulus
`R ≤ ‖x‖ ≤ R + m`, where the cutoff integrals converge in probability and Fatou in probability
applies; the truncation is then removed by monotone convergence, first in space and then in
probability. -/

/-- The power weight `‖x‖ ^ β`, truncated to the bounded annulus `R ≤ ‖x‖ ≤ R + m`. -/
def limitExteriorFatou_trunc (R β : ℝ) (m : ℕ) : ℂ → ℝ≥0 :=
  {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}.indicator fun x => (‖x‖ ^ β).toNNReal

/-- The truncation annulus is measurable. -/
theorem limitExteriorFatou_measurableSet_annulus (R : ℝ) (m : ℕ) :
    MeasurableSet {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m} :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- The truncated weight is measurable. -/
theorem limitExteriorFatou_trunc_measurable (R β : ℝ) (m : ℕ) :
    Measurable (limitExteriorFatou_trunc R β m) :=
  (measurable_norm.pow_const β).real_toNNReal.indicator
    (limitExteriorFatou_measurableSet_annulus R m)

/-- The truncated weight is bounded. -/
theorem limitExteriorFatou_trunc_le (R : ℝ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (x : ℂ) :
    limitExteriorFatou_trunc R β m x ≤ ((R + m) ^ β).toNNReal := by
  unfold limitExteriorFatou_trunc
  by_cases hx : x ∈ {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}
  · rw [Set.indicator_of_mem hx]
    exact Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (norm_nonneg x) hx.2 hβ)
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

/-- The truncated weight vanishes outside the closed disk of radius `R + m`. -/
theorem limitExteriorFatou_trunc_eq_zero (R β : ℝ) (m : ℕ) {x : ℂ}
    (hx : x ∉ closedBall 0 (R + m)) : limitExteriorFatou_trunc R β m x = 0 := by
  unfold limitExteriorFatou_trunc
  refine Set.indicator_of_notMem (fun h => hx ?_) _
  simpa using h.2

/-- The truncated weight, viewed in `[0, ∞]`, is the indicator of the annulus times the weight. -/
theorem limitExteriorFatou_trunc_coe (R β : ℝ) (m : ℕ) (x : ℂ) :
    limitExteriorFatou_trunc R β m x =
      {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x := by
  by_cases hx : x ∈ {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m}
  · simp only [limitExteriorFatou_trunc, Set.indicator_of_mem hx]
    rfl
  · simp [limitExteriorFatou_trunc, Set.indicator_of_notMem hx]

/-- Integrating the truncated weight is at most integrating the weight over the exterior. -/
theorem limitExteriorFatou_lintegral_trunc_le (R β : ℝ) (m : ℕ) (μ : Measure ℂ) :
    ∫⁻ x, limitExteriorFatou_trunc R β m x ∂μ ≤
      ∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂μ := by
  simp [limitExteriorFatou_trunc_coe,
    lintegral_indicator (limitExteriorFatou_measurableSet_annulus R m)]
  exact lintegral_mono_set fun x hx => hx.1

/-- The truncated weights increase with the truncation level. -/
theorem limitExteriorFatou_trunc_mono (R β : ℝ) (x : ℂ) :
    Monotone fun m => (limitExteriorFatou_trunc R β m x : ℝ≥0∞) := by
  intro m n hmn
  simp only [limitExteriorFatou_trunc_coe]
  gcongr

/-- The truncated weights increase to the exterior weight. -/
theorem limitExteriorFatou_trunc_tendsto (R β : ℝ) (x : ℂ) :
    Tendsto (fun m => (limitExteriorFatou_trunc R β m x : ℝ≥0∞)) atTop
      (𝓝 ({x : ℂ | R ≤ ‖x‖}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ β)) x)) := by
  by_cases hx : R ≤ ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {x : ℂ | R ≤ ‖x‖} from hx)]
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ - R)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    rw [limitExteriorFatou_trunc_coe,
      Set.indicator_of_mem (show x ∈ {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m} from ⟨hx, by linarith⟩)]
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℂ | R ≤ ‖x‖} from hx)]
    refine tendsto_const_nhds.congr fun m => ?_
    rw [limitExteriorFatou_trunc_coe,
      Set.indicator_of_notMem (show x ∉ {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R + m} from fun h => hx h.1)]

/-- For a fixed measure, the integrals of the truncated weights increase to the exterior
integral of the weight. -/
theorem limitExteriorFatou_lintegral_trunc_tendsto (R β : ℝ) (μ : Measure ℂ) :
    Tendsto (fun m => ∫⁻ x, limitExteriorFatou_trunc R β m x ∂μ) atTop
      (𝓝 (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂μ)) := by
  rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun m => (measurable_coe_nnreal_ennreal.comp
      (limitExteriorFatou_trunc_measurable R β m)).aemeasurable)
    (Eventually.of_forall (limitExteriorFatou_trunc_mono R β))
    (Eventually.of_forall (limitExteriorFatou_trunc_tendsto R β))

/-- A bounded function has finite integral against a finite measure. -/
theorem limitExteriorFatou_lintegral_lt_top (μ : Measure ℂ) [IsFiniteMeasure μ] (f : ℂ → ℝ≥0)
    (b : ℝ≥0) (hfb : ∀ x, f x ≤ b) : ∫⁻ x, f x ∂μ < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.coe_le_coe.2 (hfb x)) ?_
  simpa using ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ Set.univ)

/-- A cutoff-uniform bound on exterior power moments bounds the exterior power moment of the
limiting chaos. -/
theorem gmc_exterior_power_moment_le_of_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {R : ℝ} {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) (C : ℝ≥0∞)
    (hC : ∀ r : ℝ, 0 ≤ r → ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
      ∂regularizedGMC P Xc γ r ω) ^ t ∂P ≤ C) :
    ∫⁻ ω, (∫⁻ x in {x : ℂ | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β) ∂M ω) ^ t ∂P ≤ C := by
  /- Fatou in probability for a fixed truncation: the cutoff bound passes to the limiting chaos. -/
  have limitExteriorFatou_trunc_moment_le (m : ℕ) :
      ∫⁻ ω, (∫⁻ x, limitExteriorFatou_trunc R β m x ∂M ω) ^ t ∂P ≤ C := by
    have hfm := limitExteriorFatou_trunc_measurable R β m
    have hb := limitExteriorFatou_trunc_le R hβ m
    refine momentConv_lintegral_rpow_limit_le P
      (fun n ω => ∫⁻ x, (limitExteriorFatou_trunc R β m x : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω)
      (fun ω => ∫⁻ x, limitExteriorFatou_trunc R β m x ∂M ω)
      (fun n => ((Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hfm)).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable) (fun n => ?_)
      (Eventually.of_forall fun ω => ?_) (regularizedGMC_lintegral_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc _ hfm _ hb
        (R + m) fun x hx => limitExteriorFatou_trunc_eq_zero R β m hx) t C (fun n => ?_)
    · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
      exact (limitExteriorFatou_lintegral_lt_top _ _ _ hb).ne
    · have := hM.1 ω
      exact (limitExteriorFatou_lintegral_lt_top _ _ _ hb).ne
    · exact le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
        (limitExteriorFatou_lintegral_trunc_le R β m _) ht.le) (hC n (Nat.cast_nonneg n))
  exact le_of_tendsto' (by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_)
      (Eventually.of_forall fun ω m n hmn => ?_) (Eventually.of_forall fun ω => ?_)
    · exact (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _
        (measurable_coe_nnreal_ennreal.comp
          (limitExteriorFatou_trunc_measurable R β m))).pow_const t
    · exact ENNReal.rpow_le_rpow (lintegral_mono (limitExteriorFatou_trunc_mono R β · hmn))
        ht.le
    · exact (ENNReal.continuous_rpow_const.tendsto _).comp
        (limitExteriorFatou_lintegral_trunc_tendsto R β _))
    (limitExteriorFatou_trunc_moment_le)

/-! # Weighted cutoff bounds over compact coupled parameter sets

The γ-uniform weighted cutoff bound is stated over product sets `Γ × T` of couplings and
(charge, order) pairs on which every combination is admissible. Admissibility is an open
condition, so every point of a compact admissible set of triples `(γ, α, t)` has a closed product
box around it that is still admissible; a finite subcover gives one constant for the whole set. -/

/-- The admissibility slack of a triple `(γ, α, t)`. -/
def weightedCutoffSlack (q : ℝ × ℝ × ℝ) : ℝ :=
  min (min q.1 (2 - q.1)) (min (min (Q q.1 - q.2.1) q.2.2)
    (min (4 / q.1 ^ 2 - q.2.2) (2 / q.1 * (Q q.1 - q.2.1) - q.2.2)))

theorem weightedCutoffSlack_pos_iff (q : ℝ × ℝ × ℝ) :
    0 < weightedCutoffSlack q ↔ 0 < q.1 ∧ q.1 < 2 ∧ q.2.1 < Q q.1 ∧ 0 < q.2.2 ∧
      q.2.2 < min (4 / q.1 ^ 2) (2 / q.1 * (Q q.1 - q.2.1)) := by
  simp only [weightedCutoffSlack, lt_min_iff, sub_pos]
  tauto

/-- Around each admissible triple there is a closed product box of admissible triples. -/
theorem exists_admissible_box {p : ℝ × ℝ × ℝ} (hp : 0 < weightedCutoffSlack p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ × ℝ × ℝ, dist q p < 2 * ε → 0 < weightedCutoffSlack q := by
  have continuousAt_weightedCutoffSlack : ContinuousAt weightedCutoffSlack p := by
    unfold weightedCutoffSlack Q
    fun_prop (disch := simp [((weightedCutoffSlack_pos_iff p).mp hp).1.ne'])
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.mp ((continuousAt_weightedCutoffSlack).eventually (lt_mem_nhds hp))
  exact ⟨ε' / 2, half_pos hε', fun q hq => hball (by linarith)⟩

/-- The γ-uniform weighted cutoff bound over a compact set of admissible triples
`(γ, α, t)`. -/
theorem weightedCutoff_bound_uniform_compact
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Sc : Set (ℝ × ℝ × ℝ)) (hSc : IsCompact Sc)
    (hadm : ∀ p ∈ Sc, 0 < weightedCutoffSlack p)
    (K : Set ℂ) (hK : IsCompact K) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Sc, ∀ z ∈ K, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ r₀ →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc p.1 p.2.1 z R δ ω) p.2.2 ∂P) ≤
        ENNReal.ofReal (C * Real.rpow R
          (p.1 * (Q p.1 - p.2.1) * p.2.2 - p.1 ^ 2 * p.2.2 ^ 2 / 2)) := by
  classical
  -- boxes and their constants
  have hbox : ∀ p : Sc, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ q : ℝ × ℝ × ℝ, dist q p.1 ≤ ε → ∀ z ∈ K, ∀ δ R : ℝ, 0 < δ → δ ≤ R → R ≤ r₀ →
        (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc q.1 q.2.1 z R δ ω) q.2.2 ∂P) ≤
          ENNReal.ofReal (C * Real.rpow R
            (q.1 * (Q q.1 - q.2.1) * q.2.2 - q.1 ^ 2 * q.2.2 ^ 2 / 2)) := by
    rintro ⟨p, hpS⟩
    obtain ⟨ε, hε, hε'⟩ := exists_admissible_box (hadm p hpS)
    have hin : ∀ γ ∈ closedBall p.1 ε, ∀ t ∈ closedBall p.2 ε,
        0 < weightedCutoffSlack (γ, t) := by
      intro γ hγ t ht
      refine hε' _ ?_
      exact lt_of_le_of_lt (max_le (mem_closedBall.mp hγ) (mem_closedBall.mp ht)) (by linarith)
    obtain ⟨C, hC, hCb⟩ := equatorGFF_GMC_weighted_cutoff_bound_uniform_gamma P X hX
      (closedBall p.1 ε) (isCompact_closedBall _ _)
      (fun γ hγ => by
        have h := (weightedCutoffSlack_pos_iff (γ, p.2)).mp (hin γ hγ _ (mem_closedBall_self
          hε.le))
        grind)
      Xc hXc (closedBall p.2 ε) (isCompact_closedBall _ _)
      (fun γ hγ t ht => by
        have h := (weightedCutoffSlack_pos_iff (γ, t)).mp (hin γ hγ t ht)
        grind)
      K hK r₀ hr₀
    refine ⟨ε, hε, C, hC, fun q hq z hz δ R hδ hδR hRr => ?_⟩
    have hq' := hq
    rw [Prod.dist_eq] at hq'
    exact hCb _ (mem_closedBall.mpr ((le_max_left _ _).trans hq')) _
      (mem_closedBall.mpr ((le_max_right _ _).trans hq')) z hz δ R hδ hδR hRr
  choose ε hε C hC hCb using hbox
  -- a finite subcover of the compact set
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun p : Sc => ball p.1 (ε p))
    (fun _ => isOpen_ball) (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hε _)⟩)
  have hsum0 : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg fun p _ => (hC p).le
  refine ⟨1 + ∑ p ∈ t, C p, by linarith, fun q hq z hz δ R hδ hδR hRr => ?_⟩
  obtain ⟨p, hpt, hqp⟩ := Set.mem_iUnion₂.mp (ht hq)
  refine (hCb p q (mem_ball.mp hqp).le z hz δ R hδ hδR hRr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (hδ.le.trans hδR) _)))
  exact le_trans (Finset.single_le_sum (fun p _ => (hC p).le) hpt) (le_add_of_nonneg_left zero_le_one)

/-! # Uniform positive moments of regularized Coulomb masses

On a compact parameter set, with an order function that is admissible at every root charge and at
the charge at infinity, the positive moments of the regularized Coulomb masses are bounded
uniformly in the parameters and the cutoff: the root pieces are cutoff weighted masses controlled
by the γ-uniform weighted cutoff bound, the bulk piece is a cutoff disk mass, and the exterior
piece is summed over dyadic annuli by exact exterior scaling. -/

/-- The supports of the partition functions are bounded. -/
theorem partition_support_bounds (partition : GMCChartPartition) :
    ∃ Rf Ri : ℝ, 1 ≤ Rf ∧ 1 ≤ Ri ∧ (∀ x, partition.finiteWeight x ≠ 0 → ‖x‖ < Rf) ∧
      ∀ u, partition.infinityWeight u ≠ 0 → ‖u‖ ≤ Ri := by
  obtain ⟨R1, hR1⟩ := partition.finite_hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := partition.infinity_hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max (R1 + 1) 1, max R2 1, le_max_right _ _, le_max_right _ _, fun x hx => ?_,
    fun u hu => ?_⟩
  · have hmem := hR1 (subset_tsupport _ (Function.mem_support.mpr hx))
    rw [mem_closedBall, dist_zero_right] at hmem
    grind
  · have hmem := hR2 (subset_tsupport _ (Function.mem_support.mpr hu))
    rw [mem_closedBall, dist_zero_right] at hmem
    bound

/-- The geometric factor of the exterior bound is monotone in the decay rate and in the order. -/
theorem geometric_factor_le {ζ ζ0 t tm : ℝ} (hζ0 : 0 < ζ0) (hζ : ζ0 ≤ ζ) (htm : t ≤ tm) :
    ((1 - ENNReal.ofReal ((1 / 2) ^ ζ) ^ (1 / max 1 t)) ^ max 1 t)⁻¹ ≤
      ((1 - ENNReal.ofReal ((1 / 2) ^ ζ0) ^ (1 / max 1 tm)) ^ max 1 tm)⁻¹ := by
  set q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ ζ) with hq
  set q0 : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ ζ0) with hq0
  set m : ℝ := max 1 t with hm
  set mm : ℝ := max 1 tm with hmm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmm1 : 1 ≤ mm := le_max_left _ _
  have hmmm : m ≤ mm := max_le_max le_rfl htm
  have hqq0 : q ≤ q0 := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hζ)
  have hq01 : q0 ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (by norm_num) (by norm_num)
    hζ0.le)
  have hroot :=
    (ENNReal.rpow_le_rpow hqq0 (by positivity)).trans
      (ENNReal.rpow_le_rpow_of_exponent_ge hq01 (one_div_le_one_div_of_le (by linarith) hmmm))
  refine ENNReal.inv_le_inv.mpr ?_
  exact le_trans (ENNReal.rpow_le_rpow_of_exponent_ge tsub_le_self hmmm) (ENNReal.rpow_le_rpow (tsub_le_tsub_left hroot 1) (by linarith))

theorem geometric_factor_lt_top {ζ0 tm : ℝ} (hζ0 : 0 < ζ0) :
    ((1 - ENNReal.ofReal ((1 / 2) ^ ζ0) ^ (1 / max 1 tm)) ^ max 1 tm)⁻¹ < ⊤ := by
  have hmm : 0 < max 1 tm := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos (tsub_pos_of_lt (ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hζ0)) (by positivity))) ?_)
  finiteness

/-- A cutoff weighted mass with zero charge is a cutoff disk mass. -/
theorem cutoffWeightedGmcBallMass_zero_charge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (z : ℂ) (R r : ℝ) (ω : Ω) :
    cutoffWeightedGmcBallMass P Xc γ 0 z R (Real.exp (-r)) ω =
      regularizedGMC P Xc γ r ω (Metric.ball z R) := by
  rw [cutoffWeightedGmcBallMass]
  conv_lhs => lhs; lhs; arg 4; simp
  simp

/-- Cutoff weighted masses are measurable in the sample. -/
theorem measurable_cutoffWeightedGmcBallMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ α : ℝ) (z : ℂ) (R δ : ℝ) :
    Measurable fun ω => cutoffWeightedGmcBallMass P Xc γ α z R δ ω := by
  have hB : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have hf : Measurable fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) :=
    ENNReal.measurable_ofReal.comp (((measurable_id.sub_const z).norm.add_const δ).pow_const _)
  convert (Measure.measurable_lintegral (hf.indicator hB)).comp
    (regularizedGMC_measurable P X hX Xc hXc γ (Real.log (1 / δ))) using 1
  funext ω
  simp [Function.comp_apply, cutoffWeightedGmcBallMass, lintegral_indicator hB]

/-- Uniform positive moments of regularized Coulomb masses over a compact parameter set. -/
theorem regularizedCoulombMass_moment_uniform_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (partition : GMCChartPartition)
    (N : ℕ) (S : Set (ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ))) (hS : IsCompact S)
    (τ : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ) (hτ : ContinuousOn τ S)
    (hroot : ∀ c ∈ S, ∀ k, 0 < weightedCutoffSlack (c.1, c.2.2.1 k, τ c))
    (hinf : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, max c.2.2.2 0, τ c))
    {ρs : ℝ} (hρs : 0 < ρs) (hρs1 : ρs ≤ 1)
    (hsep : ∀ c ∈ S, ∀ j k, j ≠ k → 2 * ρs ≤ ‖c.2.1 j - c.2.1 k‖) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ c ∈ S, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, ENNReal.rpow (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω)
        (τ c) ∂P ≤ K := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  -- admissibility facts at each parameter
  have hadmInf : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ 0 < τ c ∧ τ c < 4 / c.1 ^ 2 ∧
      τ c < 2 / c.1 * (Q c.1 - max c.2.2.2 0) := by
    intro c hc
    have h := (weightedCutoffSlack_pos_iff _).mp (hinf c hc)
    exact ⟨h.1, h.2.1, h.2.2.2.1, (lt_min_iff.mp h.2.2.2.2).1, (lt_min_iff.mp h.2.2.2.2).2⟩
  -- uniform sizes
  obtain ⟨Zs0, hZs0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c => ∑ j, ‖c.2.1 j‖) (by fun_prop)
  obtain ⟨E0, hE0⟩ := hS.exists_bound_of_continuousOn
    (f := fun c =>
      ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2|) (by fun_prop)
  obtain ⟨tm0, htm0⟩ := hS.exists_bound_of_continuousOn hτ
  set Zs : ℝ := max Zs0 0 with hZsdef
  set E : ℝ := max E0 0 with hEdef
  set tm : ℝ := max tm0 0 with htmdef
  have hZs : 0 ≤ Zs := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hZc : ∀ c ∈ S, ∑ j, ‖c.2.1 j‖ ≤ Zs := fun c hc => by
    have h := hZs0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at h
    bound
  have hEsum : ∀ c ∈ S, ∑ j, |c.1 * c.2.2.1 j| + |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have h := hE0 c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ =>
      abs_nonneg _) (abs_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  have hEα : ∀ c ∈ S, ∀ j, |c.1 * c.2.2.1 j| ≤ E := fun c hc j => by
    have := Finset.single_le_sum (f := fun j => |c.1 * c.2.2.1 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
    grind
  have hEinf : ∀ c ∈ S, |c.1 * c.2.2.2| ≤ E := fun c hc => by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c.1 * c.2.2.1 j))
    linarith [hEsum c hc]
  have hτle : ∀ c ∈ S, τ c ≤ tm := fun c hc =>
    ((le_abs_self _).trans (htm0 c hc)).trans (le_max_left _ _)
  -- the exterior decay rate is bounded below
  set ζf : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) → ℝ := fun c =>
    2 * τ c + c.1 ^ 2 * τ c / 2 - c.1 ^ 2 * τ c ^ 2 / 2 - max (c.1 * c.2.2.2) 0 * τ c with hζf
  have hζpos : ∀ c ∈ S, 0 < ζf c := by
    intro c hc
    obtain ⟨hγ0, -, ht0, -, htinf⟩ := hadmInf c hc
    have hmax : max (c.1 * c.2.2.2) 0 = c.1 * max c.2.2.2 0 := by
      rw [mul_max_of_nonneg _ _ hγ0.le, mul_zero]
    have h1 : c.1 * τ c / 2 < Q c.1 - max c.2.2.2 0 := by
      have h := mul_lt_mul_of_pos_left htinf (by positivity : (0 : ℝ) < c.1 / 2)
      conv at h => rhs; equals Q c.1 - max c.2.2.2 0 => field_simp
      linarith
    have hexp : ζf c = c.1 * τ c * ((Q c.1 - max c.2.2.2 0) - c.1 * τ c / 2) := by
      simp [hζf, hmax]
      have h2 : 2 * τ c + c.1 ^ 2 * τ c / 2 = c.1 * Q c.1 * τ c := by rw [show c.1 * Q c.1 = 2 + c.1 ^ 2 / 2 by
                                                                        rw [Q]
                                                                        field_simp]; ring
      linear_combination h2
    exact hexp ▸ mul_pos (mul_pos hγ0 ht0) (by linarith)
  have hζcont : ContinuousOn ζf S := by
    have hγc : Continuous fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) => c.1 := by fun_prop
    have hm : Continuous fun c : ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ) =>
        max (c.1 * c.2.2.2) 0 := by fun_prop
    exact (((continuousOn_const.mul hτ).add ((hγc.pow 2).continuousOn.mul hτ |>.div_const 2)).sub
      (((hγc.pow 2).continuousOn.mul (hτ.pow 2)).div_const 2)).sub (hm.continuousOn.mul hτ)
  obtain ⟨ζ0, hζ0b, hζ0⟩ := (eventually_le_of_isCompact_of_pos hS hζcont hζpos).and
    self_mem_nhdsWithin |>.exists
  -- partition supports and the exterior radius
  obtain ⟨Rf, Ri, hRf, hRi, hsuppf, hsuppi⟩ := partition_support_bounds partition
  set R0 : ℝ := max (2 * Zs + 2) Rf with hR0def
  have hR0Z : 2 * Zs + 2 ≤ R0 := le_max_left _ _
  -- pointwise bounds for the weight
  obtain ⟨CR, hCR0, hCR⟩ := coulombCutoffWeight_le_root partition N hZs hE hρs hρs1 hRi hsuppi
  obtain ⟨CB, hCB0, hCB⟩ := coulombCutoffWeight_le_bulk partition N hZs hE hρs hρs1
    (by linarith : 0 ≤ R0)
  obtain ⟨CE, hCE0, hCE⟩ := coulombCutoffWeight_le_exterior partition N hZs hE hR0Z (fun x hx =>
    lt_of_lt_of_le (hsuppf x hx) (le_max_right _ _))
  -- the uniform weighted cutoff bounds
  have hCk : ∀ k : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ c ∈ S, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc c.1 (c.2.2.1 k) (c.2.1 k) 1 δ ω)
        (τ c) ∂P) ≤ ENNReal.ofReal C := by
    intro k
    obtain ⟨C, hC, hCb⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
      (hS.image_of_continuousOn ((continuous_fst.continuousOn).prodMk ((continuous_apply k |>.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn.prodMk hτ))) (by
        rintro _ ⟨c, hc, rfl⟩
        exact hroot c hc k) (closedBall 0 Zs) (isCompact_closedBall _ _) 1 one_pos
    refine ⟨C, hC, fun c hc δ hδ hδ1 => ?_⟩
    have h := hCb _ ⟨c, hc, rfl⟩ _ (by
      simpa using (Finset.single_le_sum (fun j _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (hZc c hc)) δ 1 hδ hδ1 le_rfl
    simpa [Real.one_rpow] using h
  choose Ck hCkpos hCkb using hCk
  have hadm0 : ∀ c ∈ S, 0 < weightedCutoffSlack (c.1, 0, τ c) := by
    intro c hc
    obtain ⟨hγ0, hγ2, ht0, ht4, -⟩ := hadmInf c hc
    refine (weightedCutoffSlack_pos_iff _).mpr ⟨hγ0, hγ2, by rw [Q]; positivity, ht0, ?_⟩
    refine lt_min ht4 ?_
    have : 4 / c.1 ^ 2 < 2 / c.1 * (Q c.1 - 0) := by
      rw [sub_zero, Q]
      field_simp
      linarith only [pow_pos hγ0 2]
    linarith
  obtain ⟨C0, hC0, hC0b⟩ := weightedCutoff_bound_uniform_compact P X hX Xc hXc _
    (hS.image_of_continuousOn ((continuous_fst.continuousOn).prodMk (continuousOn_const.prodMk hτ))) (by
      rintro _ ⟨c, hc, rfl⟩
      exact hadm0 c hc) (closedBall 0 0) (isCompact_closedBall _ _) (2 * R0 + 1) (by linarith)
  -- the zero-charge bound on disks about the origin
  have hdisk : ∀ c ∈ S, ∀ R : ℝ, 1 ≤ R → R ≤ 2 * R0 + 1 → ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, regularizedGMC P Xc c.1 r ω (Metric.ball 0 R) ^ τ c ∂P ≤
        ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tm)) := by
    intro c hc R hR1 hR r hr
    obtain ⟨hγ0, hγ2, ht0, -, -⟩ := hadmInf c hc
    have h := hC0b _ ⟨c, hc, rfl⟩ 0 (mem_closedBall_self le_rfl) (Real.exp (-r)) R
      (Real.exp_pos _) ((Real.exp_le_one_iff.mpr (by linarith)).trans hR1) hR
    simp only [cutoffWeightedGmcBallMass_zero_charge] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC0.le))
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hR1 ?_) (Real.rpow_le_rpow (by linarith) hR (by positivity))
    have hQt : c.1 * (Q c.1 - 0) * τ c = (2 + c.1 ^ 2 / 2) * τ c := by rw [sub_zero]
                                                                       rw [Q]; field_simp
    have h1 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hγ2 hγ0.le two_ne_zero) ht0
    have h2 : 0 ≤ c.1 ^ 2 * τ c ^ 2 := by positivity
    linarith only [hQt, h1, h2, (hτle c hc)]
  -- the uniform constant
  have hζ0pos := hζ0
  set two : ℝ≥0∞ := 2 ^ tm with htwo
  set Nm : ℝ≥0∞ := max 1 (N : ℝ≥0∞) ^ tm with hNm
  set CRm : ℝ≥0∞ := max 1 (ENNReal.ofReal CR) ^ tm with hCRm
  set CBm : ℝ≥0∞ := max 1 (ENNReal.ofReal CB) ^ tm with hCBm
  set CEm : ℝ≥0∞ := max 1 (ENNReal.ofReal CE) ^ tm with hCEm
  set K0 : ℝ≥0∞ := ENNReal.ofReal (C0 * (2 * R0 + 1) ^ (4 * tm)) with hK0
  set Gm : ℝ≥0∞ := ((1 - ENNReal.ofReal ((1 / 2) ^ ζ0) ^ (1 / max 1 tm)) ^ max 1 tm)⁻¹
    with hGm
  set Vm : ℝ≥0∞ := ENNReal.ofReal ((2 * R0) ^ (E * tm)) * K0 * Gm with hVm
  have hfin : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ tm < ⊤ := fun x => ENNReal.rpow_lt_top_of_nonneg (le_max_right _ _)
  have hmax : ∀ x : ℝ≥0∞, x ≠ ⊤ → max 1 x ≠ ⊤ := fun x => max_ne_top ENNReal.one_ne_top
  refine ⟨two * (two * (Nm * ∑ k, CRm * ENNReal.ofReal (Ck k) + CBm * K0) + CEm * Vm), ?_, ?_⟩
  · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine ENNReal.mul_lt_top (hfin _ (by norm_num)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · refine ENNReal.mul_lt_top (hfin _ (hmax _ (ENNReal.natCast_ne_top N)))
          (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.mul_lt_top
            (hfin _ (hmax _ ENNReal.ofReal_ne_top)) ENNReal.ofReal_lt_top)
      · exact ENNReal.mul_lt_top (hfin _ (hmax _ ENNReal.ofReal_ne_top)) ENNReal.ofReal_lt_top
    · exact ENNReal.mul_lt_top (hfin _ (hmax _ ENNReal.ofReal_ne_top))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (geometric_factor_lt_top hζ0pos))
  intro c hc r hr
  obtain ⟨hγ0, hγ2, ht0, ht4, htinf⟩ := hadmInf c hc
  have htle := hτle c hc
  -- the pieces, pointwise in the sample
  set cw : Fin N → Ω → ℝ≥0∞ := fun k ω =>
    cutoffWeightedGmcBallMass P Xc c.1 (c.2.2.1 k) (c.2.1 k) 1 (Real.exp (-r)) ω with hcw
  set MB : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc c.1 r ω (closedBall 0 R0) with hMB
  set V : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in {x : ℂ | R0 ≤ ‖x‖},
    ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) ∂regularizedGMC P Xc c.1 r ω with hV
  have hpt : ∀ ω, regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω ≤
      ∑ k, ENNReal.ofReal CR * cw k ω + ENNReal.ofReal CB * MB ω + ENNReal.ofReal CE * V ω := by
    intro ω
    rw [regularizedCoulombMass_eq_lintegral P X hX Xc hXc]
    exact cutoff_weight_integral_le_pieces P Xc c.1 c.2.2.1 c.2.1 c.2.2.2 r ω _
      (measurable_coulombCutoffWeight partition _ _ _ _ r) hρs1
      (fun k x hx hx0 => hCR _ _ _ _ r k x hr (hZc c hc) (hEα c hc)
        (hEinf c hc) (fun j => hsep c hc j k) hx hx0)
      (fun x => hCB c.1 c.2.2.1 c.2.1 c.2.2.2 r x hr (hZc c hc) (hEα c hc)
        (hEinf c hc))
      (fun x hx => hCE _ _ _ _ r x hr (hZc c hc) (hEα c hc) (hEinf c hc) hx)
  have hEm : MeasurableSet {x : ℂ | R0 ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hVm' : AEMeasurable V P := by
    have hf : Measurable fun x : ℂ => ENNReal.ofReal (‖x‖ ^ max (c.1 * c.2.2.2) 0) :=
      ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
    refine Measurable.aemeasurable ?_
    convert (Measure.measurable_lintegral (hf.indicator hEm)).comp
      (regularizedGMC_measurable P X hX Xc hXc c.1 r) using 1
    funext ω
    simp only [Function.comp_apply, hV, lintegral_indicator hEm]
  have hmom := lintegral_rpow_le_of_le_pieces
    (fun ω => regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω) cw MB V
    (fun _ => ENNReal.ofReal CR) (ENNReal.ofReal CB) (ENNReal.ofReal CE) (fun k =>
      (measurable_cutoffWeightedGmcBallMass P X hX Xc hXc _ _ _ _ _).aemeasurable) ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
      (regularizedGMC_measurable P X hX Xc hXc c.1 r)).aemeasurable hVm'
    (Eventually.of_forall hpt) ht0
  refine hmom.trans ?_
  -- bound the moments of the pieces
  have hVb : ∫⁻ ω, V ω ^ τ c ∂P ≤ Vm := by
    have hK0b : ∀ r' : ℝ, 0 ≤ r' →
        ∫⁻ ω, regularizedGMC P Xc c.1 r' ω (exteriorAnnulus R0 0) ^ τ c ∂P ≤ K0 := by
      intro r' hr'
      refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) ht0.le)
        (hdisk c hc (2 * R0 + 1) (by linarith) le_rfl r' hr')
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have := hx.2
      simp only [zero_add, pow_one] at this
      linarith
    refine (cutoff_exterior_power_moment_le P X hX Xc hXc _ (le_trans (by linarith) hR0Z) (le_max_right _ _) ht0 hK0b
      hr).trans ?_
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have h1 : max (c.1 * c.2.2.2) 0 ≤ E :=
          max_le ((le_abs_self _).trans (hEinf c hc)) hE
        exact mul_le_mul h1 htle ht0.le hE))) le_rfl) ?_
    exact geometric_factor_le hζ0pos (hζ0b c hc) htle
  have h2 : 2 ^ τ c ≤ two :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) htle
  exact mul_le_mul' h2 (add_le_add (mul_le_mul' h2 (add_le_add (mul_le_mul' (ennreal_rpow_le_max_one_rpow _ ht0.le htle)
    (Finset.sum_le_sum fun k _ => mul_le_mul' (ennreal_rpow_le_max_one_rpow _ ht0.le htle) ((fun k =>
      hCkb k c hc _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))) k))) (mul_le_mul' (ennreal_rpow_le_max_one_rpow _ ht0.le htle) (by
      refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono ?_) ht0.le)
        (hdisk c hc (R0 + 1) (by linarith) (by linarith) r hr)
      intro x hx
      rw [mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      linarith))))
    (mul_le_mul' (ennreal_rpow_le_max_one_rpow _ ht0.le htle) hVb))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Elementary tools for convergence in probability of split quantities

Markov's inequality for a positive power, a triangle inequality for real parts of quantities that
split into a bad and a good part, and the three-way split of the event that such a difference is
large. -/

/-- Markov's inequality for a positive power. -/
theorem meas_ge_le_lintegral_rpow_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤) {t : ℝ}
    (ht : 0 < t) :
    P {ω | a ≤ f ω} ≤ (∫⁻ ω, f ω ^ t ∂P) / a ^ t := by
  refine le_trans (measure_mono fun ω hω => ?_) (meas_ge_le_lintegral_div (hf.pow_const t) (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha) ha').ne'
    (ENNReal.rpow_ne_top_of_nonneg ht.le ha'))
  exact ENNReal.rpow_le_rpow hω ht.le

/-- Real parts of two quantities split into bad and good parts. -/
theorem toReal_abs_sub_le_of_split {a b c a' b' c' : ℝ≥0∞} (ha : a = b + c) (ha' : a' = b' + c')
    (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hb' : b' ≠ ⊤) (hc' : c' ≠ ⊤) :
    |a.toReal - a'.toReal| ≤ b.toReal + b'.toReal + |c.toReal - c'.toReal| := by
  subst ha ha'
  rw [ENNReal.toReal_add hb hc, ENNReal.toReal_add hb' hc']
  have h1 := ENNReal.toReal_nonneg (a := b)
  have h2 := ENNReal.toReal_nonneg (a := b')
  grind

/-- If a real number is at least `e`, one of three nonnegative summands bounding it is at least
`e / 3`. -/
theorem le_of_three_le_sum {e x y z w : ℝ} (hxw : e ≤ w) (hw : w ≤ x + y + z) :
    e / 3 ≤ x ∨ e / 3 ≤ y ∨ e / 3 ≤ z := by
  by_contra h
  push Not at h
  linarith

/-- The probability that two split quantities differ by at least `ε` is controlled by the
moments of the bad parts and the `L¹` distance of the good parts. -/
theorem prob_edist_le_of_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zr Z badr badl goodr goodl : Ω → ℝ≥0∞)
    (hZr : ∀ᵐ ω ∂P, Zr ω = badr ω + goodr ω) (hZ : ∀ᵐ ω ∂P, Z ω = badl ω + goodl ω)
    (hbr : ∀ᵐ ω ∂P, badr ω ≠ ⊤) (hbl : ∀ᵐ ω ∂P, badl ω ≠ ⊤) (hgr : ∀ᵐ ω ∂P, goodr ω ≠ ⊤)
    (hgl : ∀ᵐ ω ∂P, goodl ω ≠ ⊤) (hbrm : AEMeasurable badr P) (hblm : AEMeasurable badl P)
    (hgm : AEMeasurable (fun ω => ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|) P)
    {e : ℝ} (he : 0 < e) {ε : ℝ≥0∞} (hεe : ENNReal.ofReal e ≤ ε) {t : ℝ} (ht : 0 < t) :
    P {ω | ε ≤ edist (Zr ω).toReal (Z ω).toReal} ≤
      (∫⁻ ω, badr ω ^ t ∂P) / ENNReal.ofReal (e / 3) ^ t +
        (∫⁻ ω, badl ω ^ t ∂P) / ENNReal.ofReal (e / 3) ^ t +
          (∫⁻ ω, ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal| ∂P) /
            ENNReal.ofReal (e / 3) := by
  set a : ℝ≥0∞ := ENNReal.ofReal (e / 3) with ha
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  set B1 : Set Ω := {ω | a ≤ badr ω} with hB1
  set B2 : Set Ω := {ω | a ≤ badl ω} with hB2
  set B3 : Set Ω := {ω | a ≤ ENNReal.ofReal |(goodr ω).toReal - (goodl ω).toReal|} with hB3
  have hle : {ω | ε ≤ edist (Zr ω).toReal (Z ω).toReal} ≤ᵐ[P] (B1 ∪ B2 ∪ B3) := by
    filter_upwards [hZr, hZ, hbr, hbl, hgr, hgl] with ω h1 h2 h3 h4 h5 h6 hA
    rcases le_of_three_le_sum ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (hεe.trans (by
      rw [edist_dist, Real.dist_eq] at hA
      exact hA))) (toReal_abs_sub_le_of_split h1 h2 h3 h5 h4 h6) with hx | hx | hx
    · left; left
      show a ≤ badr ω
      rw [ha, ← ENNReal.ofReal_toReal h3]
      gcongr
    · left; right
      show a ≤ badl ω
      rw [ha, ← ENNReal.ofReal_toReal h4]
      gcongr
    · right
      exact ENNReal.ofReal_le_ofReal hx
  refine le_trans (measure_mono_ae hle) ?_
  refine le_trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _)) ?_
  gcongr
  · exact meas_ge_le_lintegral_rpow_div hbrm ha0 hat ht
  · exact meas_ge_le_lintegral_rpow_div hblm ha0 hat ht
  · exact meas_ge_le_lintegral_div hgm ha0 hat

end DOZZ.Proofs
