/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosSmoothKahaneComparison
public import DOZZ.GMC.Moments.InversionAtomless
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Topology.Order.Monotone

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Sharp-domain algebra for the dyadic weighted annulus argument. -/

/-- Strict slack in the positive weighted moment range makes the annular scaling exponent
positive. -/
theorem weightedGmcMomentExponent_pos_of_sharp_range
    {γ α p : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    0 < γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 := by
  /- For a positive moment order, the weighted annular exponent is positive exactly below the
insertion threshold `2 (Q - α) / γ`. -/
  have weightedGmcMomentExponent_pos_iff :
      0 < γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 ↔
        p < 2 * (Q γ - α) / γ := by
    rw [weightedGmcMomentExponent_factorization, mul_pos_iff_of_pos_left (by positivity),
      lt_div_iff₀ hγ]
    constructor <;> intro h <;> nlinarith
  exact (weightedGmcMomentExponent_pos_iff).2 (by grind)

/-! Finite-sum Minkowski inequality for extended nonnegative random variables. -/

/-- The `Lᵖ` size of a finite sum of nonnegative extended-valued functions is bounded by the
sum of the individual `Lᵖ` sizes, for every `p ≥ 1`. -/
theorem ennreal_lintegral_rpow_finset_sum_root_le
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (p : ℝ) (hp : 1 ≤ p)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      have hp0 := lt_of_lt_of_le zero_lt_one hp
      simp_all [lintegral_const, ENNReal.zero_rpow_of_pos]
  | @insert i s his ih =>
      intro hf
      simp_rw [Finset.sum_insert his]
      exact le_trans (ENNReal.lintegral_Lp_add_le
        (hf i (Finset.mem_insert_self i s)) (Finset.aemeasurable_fun_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hp) (add_le_add le_rfl
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

/-- The finite-sum Minkowski bound extends to a countable nonnegative sum whenever the series of
the individual `Lᵖ` roots is finite. -/
theorem ennreal_lintegral_rpow_tsum_le_of_roots_summable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ≥0∞) (p : ℝ) (hp : 1 ≤ p)
    (hf : ∀ n, AEMeasurable (f n) μ) :
    ∫⁻ ω, (∑' n : ℕ, f n ω) ^ p ∂μ ≤
      (∑' n : ℕ, (∫⁻ ω, f n ω ^ p ∂μ) ^ (1 / p)) ^ p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let partialSum (N : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ n ∈ Finset.range N, f n ω
  let partialPow (N : ℕ) (ω : Ω) : ℝ≥0∞ := partialSum N ω ^ p
  let root (n : ℕ) : ℝ≥0∞ := (∫⁻ ω, f n ω ^ p ∂μ) ^ (1 / p)
  let roots : ℝ≥0∞ := ∑' n : ℕ, root n
  have hpartialMeas (N : ℕ) : AEMeasurable (partialSum N) μ := by
    fun_prop
  have hpartialPowMeas (N : ℕ) : AEMeasurable (partialPow N) μ := by
    fun_prop
  have hpartialMono : Monotone partialSum := by
    intro N M hNM ω
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
      (fun _ _ _ => bot_le)
  have hpowMono : Monotone (fun x : ℝ≥0∞ => x ^ p) := fun _ _ h =>
    ENNReal.rpow_le_rpow h hp0.le
  have hpowZero : (0 : ℝ≥0∞) ^ p = 0 := ENNReal.zero_rpow_of_pos hp0
  have hpowCont : Continuous (fun x : ℝ≥0∞ => x ^ p) :=
    ENNReal.continuous_rpow_const
  have hpoint (ω : Ω) : (∑' n : ℕ, f n ω) ^ p = ⨆ N, partialPow N ω := ENNReal.tsum_eq_iSup_nat ▸ Eq.trans (hpowMono.map_iSup_of_continuousAt hpowCont.continuousAt hpowZero) rfl
  have hmonoPow : Monotone partialPow := by
    intro N M hNM ω
    exact ENNReal.rpow_le_rpow (hpartialMono hNM ω) hp0.le
  conv_lhs => equals ⨆ N, ∫⁻ ω, partialPow N ω ∂μ =>
    refine Eq.trans ?_ (lintegral_iSup' hpartialPowMeas
      (ae_of_all μ fun ω => fun N M hNM => hmonoPow hNM ω))
    apply lintegral_congr
    exact hpoint
  apply iSup_le
  intro N
  have hrootBound := (ennreal_lintegral_rpow_finset_sum_root_le
      (Finset.range N) f p hp (fun n hn => hf n)).trans (ENNReal.sum_le_tsum _)
  conv_lhs => equals ((∫⁻ ω, partialSum N ω ^ p ∂μ) ^ (1 / p)) ^ p =>
    rw [← ENNReal.rpow_mul]
    field_simp
    rw [ENNReal.rpow_one]
  gcongr

/-! Finite-reference spatial integral laws for the inversion regularization. -/

/-- Measurable fields with equal finite-dimensional laws have equal finite vectors of spatial
integrals against a finite reference measure, whenever the transformed sections are integrable. -/
theorem spatialIntegral_vector_law_of_fdd_finite
    {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [Nonempty S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : FiniteMeasure S) {m : ℕ} (X : Ω → S → ℝ) (Y : Ω' → S → ℝ)
    (z : Fin m → S → ℝ → ℝ)
    (hX : Measurable (fun p : Ω × S => X p.1 p.2))
    (hY : Measurable (fun p : Ω' × S => Y p.1 p.2))
    (hz : ∀ j, Measurable (fun p : S × ℝ => z j p.1 p.2))
    (hintX : ∀ j, ∀ᵐ ω ∂P, Integrable (fun x => z j x (X ω x)) (ν : Measure S))
    (hintY : ∀ j, ∀ᵐ ω ∂P', Integrable (fun x => z j x (Y ω x)) (ν : Measure S))
    (hFDD : ∀ n (xs : Fin n → S), P.map (fun ω i => X ω (xs i)) =
      P'.map (fun ω i => Y ω (xs i))) :
    P.map (fun ω j => ∫ x, z j x (X ω x) ∂(ν : Measure S)) =
      P'.map (fun ω j => ∫ x, z j x (Y ω x) ∂(ν : Measure S)) := by
  classical
  let V : Ω → Fin 0 → ℝ := fun _ i => Fin.elim0 i
  let V' : Ω' → Fin 0 → ℝ := fun _ i => Fin.elim0 i
  let z' : Fin m → S → ℝ → ℝ := fun j x t => (ν.mass : ℝ) * z j x t
  have hmeasure : (ν : Measure S) = (ν.mass : ℝ≥0) • (ν.normalize : Measure S) :=
    congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize
  have hiX j : ∀ᵐ ω ∂P, Integrable (fun x => z' j x (X ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by simp only [z', hm, NNReal.coe_zero, zero_mul]; fun_prop
    · filter_upwards [hintX j] with ω hω
      rw [hmeasure] at hω
      have ht : Integrable (fun x => z j x (X ω x)) (ν.normalize : Measure S) :=
        (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω
      exact ht.const_mul _
  have hiY j : ∀ᵐ ω ∂P', Integrable (fun x => z' j x (Y ω x)) (ν.normalize : Measure S) := by
    by_cases hm : ν.mass = 0
    · exact ae_of_all _ fun ω => by simp only [z', hm, NNReal.coe_zero, zero_mul]; fun_prop
    · filter_upwards [hintY j] with ω hω
      rw [hmeasure] at hω
      exact ((integrable_smul_measure (ENNReal.coe_ne_zero.mpr hm) (by finiteness)).mp hω).const_mul _
  have hfdd : ∀ n (xs : Fin n → S),
      P.map (fun ω => (V ω, fun i => X ω (xs i))) =
      P'.map (fun ω => (V' ω, fun i => Y ω (xs i))) := by
    intro n xs
    let L : (Fin n → ℝ) → (Fin 0 → ℝ) × (Fin n → ℝ) := fun a => (Fin.elim0, a)
    have hL : Measurable L := measurable_const.prodMk measurable_id
    have hmX : Measurable (fun ω i => X ω (xs i)) :=
      measurable_pi_iff.mpr (fun i => hX.comp (measurable_id.prodMk measurable_const))
    have hmY : Measurable (fun ω i => Y ω (xs i)) :=
      measurable_pi_iff.mpr (fun i => hY.comp (measurable_id.prodMk measurable_const))
    have he := congrArg (fun μ => μ.map L) (hFDD n xs)
    simpa only [Measure.map_map hL hmX, Measure.map_map hL hmY, L, V, V', Function.comp_def] using he
  have he := (chaosLawFDD_of_integrable (ν.normalize : Measure S) X Y V V' z'
    measurable_const measurable_const hX hY
    (fun j => measurable_const.mul (hz j)) hiX hiY hfdd
    (0 : BoundedContinuousFunction ((Fin 0 → ℝ) × (Fin m → ℝ)) ℝ)).1
  have hmass (a : S → ℝ) : (∫ x, (ν.mass : ℝ) * a x ∂(ν.normalize : Measure S)) =
      ∫ x, a x ∂(ν : Measure S) := by
    rw [hmeasure, integral_smul_nnreal_measure, integral_const_mul]
    rfl
  simp only [z', hmass] at he
  have hmX : Measurable (fun ω => (V ω, fun j => ∫ x, z j x (X ω x) ∂(ν : Measure S))) := by
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro j
    exact ((hz j).comp (measurable_snd.prodMk hX)).stronglyMeasurable.integral_prod_right'.measurable
  have hmY : Measurable (fun ω => (V' ω, fun j => ∫ x, z j x (Y ω x) ∂(ν : Measure S))) := by
    apply measurable_const.prodMk
    apply measurable_pi_iff.mpr
    intro j
    exact ((hz j).comp (measurable_snd.prodMk hY)).stronglyMeasurable.integral_prod_right'.measurable
  have hsnd := congrArg (fun μ => μ.map Prod.snd) he
  simpa only [Measure.map_map measurable_snd hmX, Measure.map_map measurable_snd hmY,
    Function.comp_def] using hsnd

/-! Admissible GMC transport in the punctured inversion chart. -/

private theorem gmcReferenceMeasure_restrict_inversionChart_map :
    (gmcReferenceMeasure.restrict inversionChart).map (fun x => x⁻¹) =
      gmcReferenceMeasure.restrict inversionChart := by
  classical
  have hU : MeasurableSet inversionChart := isOpen_compl_singleton.measurableSet
  let hpres : MeasurePreserving (fun x => x⁻¹)
      gmcReferenceMeasure gmcReferenceMeasure := by
    refine ⟨by fun_prop, ?_⟩
    exact gmcReferenceMeasure_map_complexInv
  have hrestrict := hpres.restrict_preimage hU
  conv at hrestrict => arg 2; rhs; equals inversionChart =>
    ext x
    simp [inversionChart]
  exact hrestrict.map_eq

/-- The logarithmic reference measure on the punctured plane is invariant under inversion. -/
theorem logRegularizationReference_inversionChart_map :
    logRegularizationReference inversionChart (normPlus · ^ (-4 : ℝ)) =
      (logRegularizationReference inversionChart (normPlus · ^ (-4 : ℝ))).map
        complexInvOpenPartialHomeomorph := by
  rw [show logRegularizationReference inversionChart
    (normPlus · ^ (-4 : ℝ)) =
      gmcReferenceMeasure.restrict inversionChart by
    rw [logRegularizationReference_restrict_of_subset Set.univ inversionChart
      (fun x => normPlus x ^ (-4 : ℝ)) isOpen_compl_singleton.measurableSet
      (Set.subset_univ _)]
    simp [logRegularizationReference, gmcReferenceMeasure]]
  simpa [complexInvOpenPartialHomeomorph] using
    gmcReferenceMeasure_restrict_inversionChart_map.symm

/-- The finite-cutoff logarithmic chaos test mass transports exactly under inversion, with the
target test pulled back by the inverse chart map. -/
theorem regularizedLogChaosTestMass_inversion_coordinate_change
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P inversionChart
      (fun x => normPlus x ^ (-4 : ℝ)) 1 Y)
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ)
    (hfCompact : HasCompactSupport f)
    (hfSupport : tsupport f ⊆ inversionChart) :
    ∃ g : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport g ∧
      tsupport g ⊆ inversionChart ∧
      (∀ x ∈ inversionChart, g x = f (complexInvOpenPartialHomeomorph x)) ∧
      (∀ x ∉ inversionChart, g x = 0) ∧
      ∀ r ω,
        regularizedLogChaosTestMass P inversionChart
            (fun x => normPlus x ^ (-4 : ℝ)) Y γ r ω g =
          regularizedLogChaosTestMass P inversionChart
            (fun x => normPlus x ^ (-4 : ℝ))
            (fun ω ε x => Y ω ε (complexInvOpenPartialHomeomorph x)) γ r ω f := by
  let Yinv : Ω → ℝ → ℂ → ℝ := fun ω ε x => Y ω ε (complexInvOpenPartialHomeomorph x)
  obtain ⟨g, hgCompact, hgSupport, hgOn, hgOff, hmass⟩ :=
    regularizedLogChaosTestMass_coordinate_change P inversionChart inversionChart
      (fun x => normPlus x ^ (-4 : ℝ)) (fun x => normPlus x ^ (-4 : ℝ)) 1 1
      Y Yinv hY (by
        simpa [Yinv, complexInvOpenPartialHomeomorph] using
          isAdmissibleLogRegularization_complexInv P
            _ 1 Y hY) complexInvOpenPartialHomeomorph rfl rfl
      logRegularizationReference_inversionChart_map
      (by
        intro ω ε y hy
        rfl)
      γ f hfCompact hfSupport
  grind

/-! Countable subadditivity for nonnegative powers at orders at most one. -/

/-- Every positive radius strictly inside a reference disk lies in one dyadic shell. -/
theorem exists_dyadic_shell_index {R d : ℝ}
    (hd : 0 < d) (hdR : d < R) :
    ∃ n : ℕ, R / 2 ^ (n + 1) ≤ d ∧ d < R / 2 ^ n := by
  let q : ℝ := R / d
  have hq := (one_lt_div hd).2 hdR
  have hpow : Tendsto ((2 : ℝ) ^ ·) atTop atTop := by
    have h := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    exact h.congr' (Eventually.of_forall (Real.rpow_natCast 2))
  have hexists : ∃ n : ℕ, q ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hpow) q
    exact ⟨n, hn n le_rfl⟩
  let n : ℕ := Nat.find hexists
  have hqpow : q ≤ 2 ^ n := Nat.find_spec hexists
  have hnpos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [hn0, pow_zero] at hqpow
    linarith
  have hprev : 2 ^ (n - 1) < q := by
    apply lt_of_not_ge
    intro h
    have hmin := Nat.find_min' hexists h
    omega
  refine ⟨n - 1, ?_, ?_⟩
  · have hqmul : R ≤ 2 ^ n * d := by
      dsimp [q] at hqpow
      exact (div_le_iff₀ hd).mp hqpow
    have hbound : R / 2 ^ n ≤ d := (div_le_iff₀ (by positivity)).2 (by
      linarith)
    have hindex : (n - 1) + 1 = n := by omega
    simpa [hindex] using hbound
  · have hprev' : 2 ^ (n - 1) * d < R := by
      dsimp [q] at hprev
      exact (lt_div_iff₀ hd).mp hprev
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)

private theorem ennreal_ofReal_rpow_of_pos {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)]

private theorem ennreal_rpow_finset_sum_le_tsum_rpow
    {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1 |>.trans
        (add_le_add_right ih _)

/-- For `0 < p ≤ 1`, the `p`th power of a countable sum is bounded by the sum of the `p`th
powers. -/
theorem ennreal_rpow_tsum_le_tsum_rpow
    {ι : Type*} [Countable ι] (a : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑' i, a i) ^ p ≤ ∑' i, a i ^ p := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.tsum_eq_iSup_sum]
  have hmono : Monotone (fun x : ℝ≥0∞ => x ^ p) := fun _ _ h =>
    ENNReal.rpow_le_rpow h hp.le
  rw [hmono.map_iSup_of_continuousAt
    ENNReal.continuous_rpow_const.continuousAt (ENNReal.zero_rpow_of_pos hp)]
  apply iSup_le
  intro s
  exact (ennreal_rpow_finset_sum_le_tsum_rpow s a hp hp1).trans
    (le_iSup_of_le s le_rfl)

/-- Every `0 < γ < 2` admits a positive subunit order strictly below the root insertion
threshold. -/
theorem exists_subunit_order_below_gamma_insertion {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      p < min (4 / γ ^ 2) (2 / γ * (Q γ - γ)) := by
  have hQ : 0 < Q γ - γ := by
    dsimp [Q]
    have hγsq : γ ^ 2 < 4 := by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
    field_simp [ne_of_gt hγ]
    linarith only [hγsq]
  let s : ℝ := 2 / γ * (Q γ - γ)
  have hs : 0 < s := by positivity
  let b : ℝ := min 1 s
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbs : b ≤ s := min_le_right _ _
  let p : ℝ := b / 2
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hpin : p < s := by dsimp [p]; linarith
  have hbulk : 1 < 4 / γ ^ 2 := by
    have hγsq : γ ^ 2 < 4 := by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
    rw [one_lt_div (sq_pos_of_pos hγ)]
    linarith only [hγsq]
  have hpbulk := lt_of_le_of_lt hp1 hbulk
  grind

/-- A dyadic shell bound for a positive insertion charge. The coefficient is evaluated at the
inner edge of the shell, where the negative radial power is largest. -/
theorem weightedGmcBallMass_root_le_dyadic_charge
    (μ : Measure ℂ) (γ α R : ℝ) (hγ : 0 < γ) (hα : 0 < α)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    weightedGmcBallMass γ μ α 0 R ≤
      ∑' n : ℕ,
        ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
          μ (Metric.ball 0 (R / 2 ^ n)) := by
  let B : Set ℂ := Metric.ball 0 R
  let density : ℂ → ℝ≥0∞ := fun x =>
    ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * α)
  let coverTerm : ℕ → ℂ → ℝ≥0∞ := fun n x =>
    (Metric.ball 0 (R / 2 ^ n)).indicator (fun _ =>
      ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α)) x
  have hpowerNeg : -γ * α < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) hα
  have hpoint (x : ℂ) : B.indicator density x ≤ ∑' n : ℕ, coverTerm n x := by
    by_cases hx : x ∈ B
    · by_cases hzero : x = 0
      · subst x
        have hcoef (n : ℕ) : 1 ≤ ENNReal.rpow
            (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) := by
          have hradle : R / 2 ^ (n + 1) ≤ 1 := by
            refine le_trans ?_ hR1
            bound
          calc
            1 = (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) ^ 0 := by simp
            _ ≤ _ :=
              ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr hradle) (by linarith)
        rw [show B.indicator density 0 = ⊤ by
          have hball : 0 ∈ B := hx
          rw [Set.indicator_of_mem hball]
          unfold density
          simpa using (ENNReal.zero_rpow_of_neg hpowerNeg)]
        conv_rhs => equals ⊤ =>
          exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.symm ▸ (ENNReal.tsum_le_tsum fun n => by
            have hball : (0 : ℂ) ∈ Metric.ball 0 (R / 2 ^ n) := by
              simp only [Metric.mem_ball, dist_self]
              positivity
            simpa [coverTerm, hball] using hcoef n))
      · have hnorm := norm_pos_iff.mpr hzero
        obtain ⟨n, hlo, hhi⟩ := exists_dyadic_shell_index hnorm (by simpa [B, Metric.mem_ball, dist_zero_right] using hx)
        have hlowpos : 0 < R / 2 ^ (n + 1) := by positivity
        have hcover : coverTerm n x = ENNReal.rpow
            (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) := by
          simp [coverTerm, hhi]
        simp [hx]
        refine le_trans ?_ (ENNReal.le_tsum n)
        refine hcover ▸ ?_
        unfold density
        rw [ennreal_ofReal_rpow_of_pos hnorm, ennreal_ofReal_rpow_of_pos hlowpos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hlowpos hlo (by linarith))
    · simp [hx]
  refine le_of_eq_of_le (b := ∫⁻ x, B.indicator density x ∂μ) ?_ ?_
  · simp [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet, B,
      density]
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  trans ∑' n : ℕ, ∫⁻ x, coverTerm n x ∂μ
  · rw [lintegral_tsum]
    intro n
    exact (measurable_const.indicator Metric.isOpen_ball.measurableSet).aemeasurable
  congr 1
  funext n
  rw [lintegral_indicator_const (Metric.isOpen_ball.measurableSet)]

/-- Translation of the weighted ball integral to a centered ball for the pushforward measure. -/
theorem weightedGmcBallMass_translate
    (μ : Measure ℂ) (γ α R : ℝ) (z : ℂ) :
    weightedGmcBallMass γ μ α z R =
      weightedGmcBallMass γ (Measure.map (· - z) μ) α 0 R := by
  classical
  let f : ℂ → ℝ≥0∞ := fun x =>
    ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α)
  rw [weightedGmcBallMass, weightedGmcBallMass,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  change (∫⁻ x, (Metric.ball z R).indicator
      (fun y => ENNReal.rpow (ENNReal.ofReal ‖y - z‖) (-γ * α)) x ∂μ) =
    ∫⁻ x, (Metric.ball 0 R).indicator f x ∂Measure.map (· - z) μ
  rw [lintegral_map' (by
    measurability)
    (measurable_sub_const z).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Metric.ball z R
  · have hy : x - z ∈ Metric.ball 0 R := by
      simpa [Metric.mem_ball, dist_zero_right, dist_eq_norm] using hx
    simp [hx, hy, f]
  · have hy : x - z ∉ Metric.ball 0 R := by
      intro hy
      apply hx
      simpa [Metric.mem_ball, dist_zero_right, dist_eq_norm] using hy
    simp [hx, hy, f]

/-- Translation of a ball mass under the corresponding pushforward measure. -/
theorem measure_sub_pushforward_ball
    (μ : Measure ℂ) (z : ℂ) (R : ℝ) :
    Measure.map (· - z) μ (Metric.ball 0 R) = μ (Metric.ball z R) := by
  rw [Measure.map_apply (measurable_sub_const z) Metric.isOpen_ball.measurableSet]
  congr 1
  ext x
  simp [Metric.mem_ball, dist_eq_norm]

/-- Dyadic upper bound for a negative-power insertion about an arbitrary center. -/
theorem weightedGmcBallMass_le_dyadic_charge_center
    (μ : Measure ℂ) (γ α R : ℝ) (z : ℂ) (hγ : 0 < γ) (hα : 0 < α)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    weightedGmcBallMass γ μ α z R ≤
      ∑' n : ℕ,
        ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
          μ (Metric.ball z (R / 2 ^ n)) := by
  rw [weightedGmcBallMass_translate μ γ α R z]
  simpa [measure_sub_pushforward_ball] using weightedGmcBallMass_root_le_dyadic_charge
    (Measure.map (· - z) μ) γ α R hγ hα hR hR1

/-! Weighted local moment finiteness on the subunit range inside the exact logarithmic chart. -/

/-! The rest of this module uses the a.e. measurable version supplied by the GMC predicate
`DOZZ.IsGMCOf`, so weighted moment integrals can be split without changing the chosen version. -/

private theorem ennreal_ofReal_rpow_of_pos_local {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)]

/-- Localizing a negative-power insertion to a smaller disk leaves only a bounded weight on
the remainder. -/
theorem weightedGmcBallMass_le_inner_add_total
    (μ : Measure ℂ) (γ α : ℝ) (z : ℂ) (r ρ : ℝ)
    (hγα : 0 < γ * α) (hρ : 0 < ρ) :
    weightedGmcBallMass γ μ α z r ≤ weightedGmcBallMass γ μ α z ρ +
      ENNReal.ofReal (ρ ^ (-γ * α)) * μ (Metric.ball z r) := by
  let B := Metric.ball z r
  let D := Metric.ball z ρ
  let density : ℂ → ℝ≥0∞ := fun x =>
    ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α)
  let inner := D.indicator density
  let outer := B.indicator (fun _ => ENNReal.ofReal (ρ ^ (-γ * α)))
  have hq : -γ * α < 0 := by linarith
  have hdensity : Measurable density := by
    dsimp [density]
    fun_prop
  have hpoint (x : ℂ) : B.indicator density x ≤ inner x + outer x := by
    by_cases hx : x ∈ B
    · by_cases hxρ : x ∈ D
      · simp [inner, outer, hx, hxρ]
      · have hdist := le_of_not_gt (by simpa [D, Metric.mem_ball, dist_eq_norm] using hxρ)
        have hweight : density x ≤ ENNReal.ofReal (ρ ^ (-γ * α)) := by
          unfold density
          rw [ennreal_ofReal_rpow_of_pos_local (lt_of_lt_of_le hρ hdist)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ hdist hq.le)
        simpa [inner, outer, hx, hxρ] using hweight
    · simp [inner, outer, hx]
  calc
    weightedGmcBallMass γ μ α z r = ∫⁻ x, B.indicator density x ∂μ := by
      rw [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ ∫⁻ x, inner x + outer x ∂μ := lintegral_mono hpoint
    _ = ∫⁻ x, inner x ∂μ + ∫⁻ x, outer x ∂μ := lintegral_add_left (hdensity.indicator Metric.isOpen_ball.measurableSet) _
    _ = weightedGmcBallMass γ μ α z ρ +
          ENNReal.ofReal (ρ ^ (-γ * α)) * μ (Metric.ball z r) := by
      conv_lhs => arg 1; equals weightedGmcBallMass γ μ α z ρ =>
        dsimp [inner, D]
        rw [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]

/-! Transport of arbitrary limiting GMC versions through the punctured inversion chart. -/

/-- An arbitrary `IsGMCOf` version, restricted to the inversion chart and then pushed through
inversion, is an admissible version of the pulled-back regularization. The pushed chart measure
agrees almost surely with the full inversion image because the original chaos has no atom at zero.
-/
theorem isGMCOf_inversion_chart_transport
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    ∃ N : Ω → Measure ℂ,
      IsAdmissibleGMCVersion P inversionChart (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Xc ω (complexInvOpenPartialHomeomorph x)
          (Real.log (1 / ε))) γ N ∧
      ∀ᵐ ω ∂P, (M ω).map complexInvOpenPartialHomeomorph = N ω := by
  classical
  let U := inversionChart
  let dens := (normPlus · ^ (-4 : ℝ))
  let Y : Ω → ℝ → ℂ → ℝ := fun ω ε x => Xc ω x (Real.log (1 / ε))
  let φ := complexInvOpenPartialHomeomorph
  have hφ : Measurable φ := by
    change Measurable (fun x => x⁻¹)
    fun_prop
  have hY :=
    isCircleAverage_admissible P X hX Xc hXc U isOpen_compl_singleton
  obtain ⟨Mchart, hMchart, hMchartFinite, hMrestrict⟩ :=
    isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM Xc hXc U
      isOpen_compl_singleton
  let N : Ω → Measure ℂ := fun ω => (Mchart ω).map φ
  have hNfinite : ∀ ω, IsFiniteMeasure (N ω) := by
    intro ω
    exact (Measure.isFiniteMeasure_map_iff hφ.aemeasurable).2 (hMchartFinite ω)
  have hNsupport : ∀ ω, N ω Uᶜ = 0 := by
    intro ω
    apply le_antisymm
    · rw [Measure.map_apply hφ (by
        have hUmeas : MeasurableSet U := by
          exact isOpen_compl_singleton.measurableSet
        exact hUmeas.compl)]
      exact le_of_le_of_eq (measure_mono (by
        intro x hx
        by_contra hxU
        have hx0 : x ≠ 0 := by simpa [U, inversionChart] using hxU
        have hφx : φ x ≠ 0 := inv_ne_zero hx0
        exact hx (by assumption))) (hMchart.2.1 ω)
    · exact zero_le
  have hNlimit (f : BoundedContinuousFunction ℂ ℝ)
      (hfcompact : HasCompactSupport f)
      (hfU : tsupport f ⊆ U) :
      TendstoInMeasure P
        (fun r ω => regularizedLogChaosTestMass P U dens
          (fun ω ε x => Y ω ε (φ x)) γ r ω f) atTop
        (fun ω => ∫ x, f x ∂N ω) := by
    obtain ⟨g, hgcompact, hgU, hgOn, _hgOff, hmass⟩ :=
      @regularizedLogChaosTestMass_inversion_coordinate_change Ω _ P hX.1 Y hY γ f
        hfcompact hfU
    have hMlim := hMchart.2.2.2 g hgcompact hgU
    have hMapTest (ω : Ω) :
        ∫ x, f x ∂N ω = ∫ x, g x ∂Mchart ω := by
      have hUae := hMchart.2.1 ω
      trans ∫ x, f (φ x) ∂Mchart ω
      · exact integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable
      apply integral_congr_ae
      filter_upwards [hUae] with x hx
      exact (hgOn x hx).symm
    have hleft (r : ℝ) :=
      ae_of_all P (hmass r)
    exact TendstoInMeasure.congr hleft (ae_of_all P (fun ω => (hMapTest _).symm)) hMlim
  have hN : IsAdmissibleGMCVersion P U dens
      (fun ω ε x => Y ω ε (φ x)) γ N :=
    ⟨(by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      have hEq : (N · A) = (Mchart · (φ ⁻¹' A)) := by
        funext ω
        exact Measure.map_apply hφ hA
      exact hEq ▸ (Measure.measurable_coe (hA.preimage hφ)).comp hMchart.1), hNsupport, (by
      intro ω K hK hKU
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ K))
        (hNfinite ω).measure_univ_lt_top), hNlimit⟩
  have hfull : ∀ᵐ ω ∂P, (M ω).map (fun x => x⁻¹) = N ω := by
    filter_upwards [(gmc_atomless_at_zero_of_isGMCOf P X hX γ hγ hγ2 M hM), hMrestrict] with ω hωAtom hωrestrict
    have hUae : ∀ᵐ x ∂M ω, x ∈ U := by
      rw [ae_iff]
      simpa [U, inversionChart] using hωAtom
    exact congrArg (fun μ : Measure ℂ => μ.map (fun x : ℂ => x⁻¹)) (Measure.restrict_eq_self_of_ae_mem hUae).symm ▸ congrArg _ hωrestrict
  refine ⟨N, ?_, ?_⟩
  · assumption
  · assumption

/-! Gaussian law of the equator field transported through the punctured inversion chart. -/

/-- The second-moment covariance `DOZZ.gaussianCovariance` of compact field tests is
`DOZZ.gffCov`. -/
theorem equatorGFF_test_gaussianCovariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f g : TestFn) :
    gaussianCovariance P (fun ω => X ω f) (fun ω => X ω g) = gffCov f g := by
  unfold gaussianCovariance
  refine Eq.trans ?_ (equatorGFF_test_covariance X hX f g)
  simp [ProbabilityTheory.covariance, equatorGFF_test_integral X hX f,
    equatorGFF_test_integral X hX g]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal Topology

/-! Actual random L² limits of circle tests transported through inversion. -/

/-- Jacobian transport preserves the random L² distance of compact tests in the punctured chart.
-/
theorem equatorGFF_inversion_testL2_dist
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f g : TestFn)
    (hf : tsupport f ⊆ inversionChart)
    (hg : tsupport g ⊆ inversionChart) :
    dist ((equatorGFF_test_memLp X hX (inversionTest f hf)).toLp
      (fun ω => X ω (inversionTest f hf)))
      ((equatorGFF_test_memLp X hX (inversionTest g hg)).toLp
        (fun ω => X ω (inversionTest g hg))) =
      dist ((equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f))
        ((equatorGFF_test_memLp X hX g).toLp (fun ω => X ω g)) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hi := equatorGFF_testL2_sub_norm_sq X hX (inversionTest f hf) (inversionTest g hg)
  have ho := equatorGFF_testL2_sub_norm_sq X hX f g
  rw [gffCov_sub_self, gffCov_inversionTest, gffCov_inversionTest,
    gffCov_inversionTest] at hi
  rw [gffCov_sub_self] at ho
  nlinarith [norm_nonneg
    ((equatorGFF_test_memLp X hX (inversionTest f hf)).toLp
      (fun ω => X ω (inversionTest f hf)) -
      (equatorGFF_test_memLp X hX (inversionTest g hg)).toLp
        (fun ω => X ω (inversionTest g hg))),
    norm_nonneg ((equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f) -
      (equatorGFF_test_memLp X hX g).toLp (fun ω => X ω g))]

/-- Every circle has an actual L² limit of inverted local test evaluations
on the original field's probability space. -/
theorem exists_equatorGFF_inversion_circle_test_L2_limit_all
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (x : ℂ) (r : ℝ)
    :
    ∃ f : ℕ → TestFn, ∃ hf : ∀ n, tsupport (f n) ⊆ inversionChart,
      ∃ W : Lp ℝ 2 P,
        Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (equatorGFF_test_memLp X hX
          (inversionTest (f n) (hf n))).toLp
            (fun ω => X ω (inversionTest (f n) (hf n)))) atTop (𝓝 W) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨f, hf, hgap⟩ := exists_testFn_circleEnergyGap_punctured x r
  let U : ℕ → Lp ℝ 2 P := fun n =>
    (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp
      (fun ω => X ω (inversionTest (f n) (hf n)))
  have hC := equatorGFF_testL2_cauchy_of_circleEnergyGap X hX x r f hgap
  have hCU : CauchySeq U := by
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [equatorGFF_inversion_testL2_dist X hX]
    exact hN m hm n hn
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hCU
  exact ⟨f, hf, W, hgap, hW⟩

/-- The coupled inverted circle limit is independent of its chart-supported approximants. -/
theorem equatorGFF_inversion_testL2_tendsto_to_circle_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (x : ℂ) (r : ℝ)
    (f₀ : ℕ → TestFn) (hgap₀ : Tendsto (fun n => circleEnergyGap x r (f₀ n)) atTop (𝓝 0))
    (hf₀ : ∀ n, tsupport (f₀ n) ⊆ inversionChart)
    (W : Lp ℝ 2 P)
    (hW : Tendsto (fun n => (equatorGFF_test_memLp X hX (inversionTest (f₀ n) (hf₀ n))).toLp
      (fun ω => X ω (inversionTest (f₀ n) (hf₀ n)))) atTop (𝓝 W))
    (f : ℕ → TestFn) (hgap : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
    (hf : ∀ n, tsupport (f n) ⊆ inversionChart) :
    Tendsto (fun n => (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp
      (fun ω => X ω (inversionTest (f n) (hf n)))) atTop (𝓝 W) := by
  let U n := (equatorGFF_test_memLp X hX (inversionTest (f n) (hf n))).toLp (fun ω => X ω (inversionTest (f n) (hf n)))
  let V n := (equatorGFF_test_memLp X hX (inversionTest (f₀ n) (hf₀ n))).toLp (fun ω => X ω (inversionTest (f₀ n) (hf₀ n)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by positivity
  have hδ : 0 < η ^ 2 / 8 := by positivity
  have hq0 : ∀ᶠ m in atTop, circleEnergyGap x r (f₀ m) < η ^ 2 / 8 :=
    hgap₀.eventually (gt_mem_nhds hδ)
  have hnear : ∀ᶠ m in atTop, dist (V m) W < ε / 2 := by
    exact hW.eventually (Metric.ball_mem_nhds W (by positivity))
  obtain ⟨m, hm⟩ := (hq0.and hnear).exists
  have hq : ∀ᶠ n in atTop, circleEnergyGap x r (f n) < η ^ 2 / 8 :=
    hgap.eventually (gt_mem_nhds hδ)
  filter_upwards [hq] with n hqn
  have hnorm : dist (U n) (V m) < η := by
    rw [equatorGFF_inversion_testL2_dist X hX, dist_eq_norm]
    have heq := equatorGFF_testL2_sub_norm_sq X hX (f n) (f₀ m)
    have hbound := gffCov_sub_le_circleEnergyGaps x r (f n) (f₀ m)
    have hqm := hm.1
    have hnon := circleEnergyGap_nonneg x r (f n)
    have hnon0 := circleEnergyGap_nonneg x r (f₀ m)
    nlinarith
  have htriangle : dist (U n) W ≤ dist (U n) (V m) + dist (V m) W :=
    dist_triangle _ _ _
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Proofs.CirclePotential _root_.Metric Real _root_.Set

/-! Uniform mixed logarithmic bounds on annular inversion charts. -/

/-- Norm bounds on an annulus control the absolute logarithmic norm. -/
theorem inversion_log_norm_bound_on_annulus {u : ℂ} {m R : ℝ}
    (hm : 0 < m) (hR : 0 ≤ R) (hlo : m ≤ ‖u‖) (hhi : ‖u‖ ≤ R + 1) :
    |Real.log ‖u‖| ≤ |Real.log m| + Real.log (R + 1) := by
  have hloglo : Real.log m ≤ Real.log ‖u‖ := Real.log_le_log hm hlo
  have hloghi :=
    Real.log_le_log (hm.trans_le hlo) hhi
  have hRp : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  grind

/-- Fine target and pulled-source circles obey one common logarithmic covariance estimate
throughout a bounded annulus, including equal centers. -/
theorem inversion_mixed_log_bound_on_annulus
    {x y : ℂ} {m R r s : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hxlo : 2 * m ≤ ‖x‖) (hylo : 2 * m ≤ ‖y‖)
    (hxhi : ‖x‖ ≤ R) (hyhi : ‖y‖ ≤ R)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : Real.exp (-r) ≤ min m 1) :
    |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) -
      Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
      (2 * (|Real.log m| + Real.log (R + 1)) + 2) +
        (Real.log 3 + 2 * Real.log (1 + R)) := by
  apply inversion_circleAverage_mixed_log_bound hR hxhi hyhi hr hs (norm_pos_iff.mp (by linarith)) (inversion_log_norm_bound_on_annulus hm hR
    (show m ≤ ‖y‖ by linarith)
    (hyhi.trans (le_add_of_nonneg_right zero_le_one)))
  intro u hu
  have hux : ‖u - x‖ = Real.exp (-r) := by
    simpa using hu
  have hε1 := hε.trans (min_le_right _ _)
  have hulo : m ≤ ‖u‖ := by
    have ht := norm_sub_le u (u - x)
    rw [sub_sub_cancel, hux] at ht
    linarith only [ht, hxlo, (hε.trans (min_le_left _ _))]
  exact ⟨norm_pos_iff.mp (hm.trans_le hulo),
    inversion_log_norm_bound_on_annulus hm hR hulo (by
      have ht := norm_add_le x (u - x)
      rw [add_sub_cancel, hux] at ht
      linarith only [ht, hxhi, hε1])⟩

/-- The same annular bound controls a fine transformed circle against the source coarse
barrier at the same target center. -/
theorem inversion_mixed_coarse_center_bound_on_annulus
    {x : ℂ} {m R r s : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    (hxlo : 2 * m ≤ ‖x‖) (hxhi : ‖x‖ ≤ R)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : Real.exp (-s) ≤ min m 1)
    (hscales : Real.exp (-s) ≤ Real.exp (-r)) :
    |circleAverage (innerPot x⁻¹ r ·⁻¹) x (Real.exp (-s)) - r| ≤
      (2 * (|Real.log m| + Real.log (R + 1)) + 2) +
        (Real.log 3 + 2 * Real.log (1 + R)) := by
  have hlog : Real.log (1 / Real.exp (-r)) = r := by
    simp
  simpa only [sub_self, norm_zero, max_eq_right hscales,
    max_eq_right (Real.exp_pos (-r)).le, hlog] using inversion_mixed_log_bound_on_annulus hm hR hxlo hxlo hxhi hxhi hs hr hε

/-! Separated mixed and ordinary kernel comparisons for inversion compatibility. -/

/-- Under the geometric separation conditions, both mixed and ordinary target kernels
approach the pulled-source kernel with error at most twice the sum of cutoff radii. -/
theorem inversion_mixed_kernel_difference_le
    {x y : ℂ} {r s : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hsmall : Real.exp (-r) < ‖x‖)
    (hmixed : Real.exp (-s) * ((‖x‖ + Real.exp (-r)) * ‖y‖) ≤
      ‖x - y‖ - Real.exp (-r))
    (htarget : Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖)
    (hsource : Real.exp (-r) + Real.exp (-s) ≤ ‖x⁻¹ - y⁻¹‖) :
    |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) -
      circleKernel x⁻¹ r y⁻¹ s| ≤ 2 * (Real.exp (-r) + Real.exp (-s)) ∧
    |circleKernel x r y s - circleKernel x⁻¹ r y⁻¹ s| ≤
      2 * (Real.exp (-r) + Real.exp (-s)) := by
  /- Separated mixed circle covariances approach the invariant point kernel at the sum of
the target and source circle radii. -/
  have hmix :
      |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) - gffKernel x y| ≤
        Real.exp (-s) + Real.exp (-r) := by
    have hmixed := inversion_circleAverage_mixed_offDiagonal_le hy (Real.exp_pos _)
      hsmall s hmixed
    have hpoint : |circleAverage (gffKernel · y) x (Real.exp (-r)) -
        gffKernel x y| ≤ Real.exp (-r) := by
      conv_lhs => rhs; lhs; equals gffKernel x y + (regAvg x r - Real.log (normPlus x)) =>
        rw [← integral_circleMeasure_eq_circleAverage (x := x) (r := r)
          (f := fun u => gffKernel u y) (by fun_prop [gffKernel, normPlus])]
        simp_rw [gffKernel_comm]
        rw [CirclePotential.integral_gffKernel_circleMeasure]
        unfold innerPot gffKernel
        rw [norm_sub_rev, max_eq_left (le_trans (le_add_of_nonneg_right (Real.exp_pos (-s)).le) htarget)]
        ring
      simpa only [add_sub_cancel_left, regAvg] using
        abs_circleAverage_log_normPlus_sub_le x (Real.exp_pos _)
    grind
  have hsrc := abs_circleKernel_sub_gffKernel_le x⁻¹ y⁻¹ r s hsource
  rw [gffKernel_inv hx hy hxy] at hsrc
  have htgt := abs_circleKernel_sub_gffKernel_le x y r s htarget
  grind

/-- Both separated kernel differences converge uniformly on every bounded annulus. -/
theorem inversion_separated_kernel_uniform {m R d η : ℝ}
    (hm : 0 < m) (hR : 0 ≤ R) (hd : 0 < d) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℝ,
      Real.exp (-r) ≤ δ → Real.exp (-s) ≤ δ → ∀ x y : ℂ,
      2 * m ≤ ‖x‖ → 2 * m ≤ ‖y‖ → ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ ‖x - y‖ →
      |circleAverage (innerPot y⁻¹ s ·⁻¹) x (Real.exp (-r)) -
        circleKernel x⁻¹ r y⁻¹ s| < η ∧
      |circleKernel x r y s - circleKernel x⁻¹ r y⁻¹ s| < η := by
  let A := (R + 1) ^ 2 + 1
  have hA : 0 < A := by positivity
  have hA1 : 1 ≤ A := by linarith only [sq_nonneg (R + 1)]
  let δ := min (m / 2) (min 1 (min (d / (2 * A)) (η / 8)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro r s hr hs x y hxlo hylo hxhi hyhi hdist
  have hδm : δ ≤ m / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d / (2 * A) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδη : δ ≤ η / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hxy : x ≠ y := by
    intro h
    have hz : ‖x - y‖ = 0 := by simp [h, sub_self, norm_zero]
    linarith only [hdist, hd, hz]
  have hδA : 2 * δ * A ≤ d := by
    have ht := (le_div_iff₀ (by positivity)).mp hδd
    nlinarith only [ht]
  have htarget : Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖ := by
    have ht : 2 * δ ≤ 2 * δ * A := le_mul_of_one_le_right (by positivity) hA1
    linarith only [hr, hs, ht, hδA, hdist]
  have hsource : Real.exp (-r) + Real.exp (-s) ≤ ‖x⁻¹ - y⁻¹‖ := by
    rw [complexInv_distance_of_ne_zero hx hy]
    apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))).mpr
    refine le_trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) (hδA.trans hdist)
    have hp := mul_le_mul hxhi hyhi (norm_nonneg _) hR
    dsimp [A]
    nlinarith only [hp, hR]
  have hproduct : (‖x‖ + Real.exp (-r)) * ‖y‖ ≤ A - 1 := by
    have hp := mul_le_mul (add_le_add hxhi (hr.trans hδ1)) hyhi (norm_nonneg _) (by positivity)
    dsimp [A]
    nlinarith only [hp, hR]
  have ht := inversion_mixed_kernel_difference_le hx hy hxy
    (by linarith) (by
      have hp := mul_le_mul hs hproduct (by positivity) hδ.le
      have hbig : δ * A ≤ d := by linarith
      nlinarith only [hp, hbig, hr, hdist]) htarget hsource
  have hsum : 2 * (Real.exp (-r) + Real.exp (-s)) < η := by
    linarith
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions Topology

/-! Coupled Gaussian circle limits for the inverted local field. -/

/-- Inverted test limits form a measurable centered Gaussian family with the ordinary circle
covariance, on the original field probability space. -/
theorem exists_equatorGFF_inversion_circle_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn,
    ∃ hf : ∀ p n, tsupport (f p n) ⊆ inversionChart,
    ∃ Y : (ℂ × ℝ) → Ω → ℝ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ p, Measurable[equatorGFFRawDistributionSigma X] (Y p) ∧
        Measurable (Y p) ∧ MemLp (Y p) 2 P ∧
        Tendsto (fun n => eLpNorm (fun ω => X ω (inversionTest (f p n) (hf p n)) -
          Y p ω) 2 P) atTop (𝓝 0)) ∧
      IsGaussianProcess Y P ∧
      (∀ p, (∫ ω, Y p ω ∂P) = 0) ∧
      (∀ p q, covariance (Y p) (Y q) P =
        ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) := by
  let : IsProbabilityMeasure P := hX.1
  have hex (p : ℂ × ℝ) :=
    exists_equatorGFF_inversion_circle_test_L2_limit_all X hX p.1 p.2
  choose f hf W hgap hW using hex
  have hrep p := exists_measurable_equatorGFF_circle_L2_limit X hX
    (fun n => inversionTest (f p n) (hf p n)) (W p) (hW p)
  choose Y hYraw hYm hYmem hYae hYlim using hrep
  have hmean p :=
    integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX (inversionTest (f p n) (hf p n)))
      (hYmem p) (fun n => equatorGFF_test_integral X hX _) (hYlim p)
  refine ⟨f, hf, Y, hgap, fun p => ⟨hYraw p, hYm p, hYmem p, hYlim p⟩,
    (by
      apply isGaussianProcess_of_eLpNorm_sub
        (fun n p ω => X ω (inversionTest _ (hf p n))) Y
      · intro n
        exact equatorGFF_test_family_isGaussianProcess X hX
          _
      · exact hYmem
      · exact hYlim), hmean, ?_⟩
  obtain ⟨f0, W0, Y0, hgap0, _hcross0, hW0, hY0, _hproc0, _hmean0, hcov0⟩ :=
    exists_equatorGFF_circle_L2_geometry X hX
  have hlim0 p := tendsto_eLpNorm_sub_of_L2_versions P _ (W0 p)
      (fun n ω => X ω (f p n)) (Y0 p)
      (fun n => (equatorGFF_test_memLp X hX (f p n)).coeFn_toLp.symm)
      (hY0 p).2.2.2.1 (equatorGFF_testL2_tendsto_to_circle_limit X hX p.1 p.2
        (f0 p) (hgap0 p) (W0 p) (hW0 p) (f p) (hgap p))
  intro p q
  have he n : covariance (fun ω => X ω (inversionTest _ (hf p n)))
      (fun ω => X ω (inversionTest _ (hf q n))) P =
      covariance (X · (f p n)) (X · (f q n)) P := by
    rw [equatorGFF_test_covariance X hX, equatorGFF_test_covariance X hX,
      gffCov_inversionTest]
  exact (tendsto_nhds_unique ((tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (inversionTest (f p n) (hf p n)))
    (fun n => equatorGFF_test_memLp X hX (inversionTest (f q n) (hf q n)))
    (hYmem p) (hYmem q) (hYlim p) (hYlim q)).congr' (Eventually.of_forall he)) (tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (f p n))
    (fun n => equatorGFF_test_memLp X hX (f q n))
    (hY0 p).2.2.1 (hY0 q).2.2.1 (hlim0 p) (hlim0 q))).trans (hcov0 p q)

/-- The transformed circle family admits joint measurability in the sample and center at every
radius, while retaining its coupled inverted-test L² approximation. -/
theorem exists_equatorGFF_inversion_circle_joint_version
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) :
    ∃ f : (ℂ × ℝ) → ℕ → TestFn,
    ∃ hf : ∀ p n, tsupport (f p n) ⊆ inversionChart,
    ∃ Z : Ω → ℂ → ℝ → ℝ,
      (∀ p, Tendsto (fun n => circleEnergyGap p.1 p.2 (f p n)) atTop (𝓝 0)) ∧
      (∀ r, Measurable (fun p : Ω × ℂ => Z p.1 p.2 r)) ∧
      (∀ x r, MemLp (Z · x r) 2 P) ∧
      (∀ p, Tendsto (fun n => eLpNorm (fun ω =>
        X ω (inversionTest (f p n) (hf p n)) - Z ω p.1 p.2) 2 P) atTop (𝓝 0)) ∧
      IsGaussianProcess (fun p : ℂ × ℝ => (Z · p.1 p.2)) P ∧
      (∀ p : ℂ × ℝ, (∫ ω, Z ω p.1 p.2 ∂P) = 0) ∧
      (∀ p q : ℂ × ℝ, covariance (Z · p.1 p.2)
        (Z · q.1 q.2) P =
        ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨f, hf, Y, hgap, hY, hproc, hmean, hcov⟩ :=
    exists_equatorGFF_inversion_circle_family X hX
  have hmod r := exists_continuous_circleL2_modification_at_radius
    Y (fun p => (hY p).2.1) (fun p => (hY p).2.2.1) hproc hmean hcov r
  choose V hVm hVc hVeq using hmod
  have hjoint r := exists_raw_joint_continuous_modification P
    (equatorGFFRawDistributionSigma X)
    (fun ω x => V r x ω) (ae_of_all P (hVc r))
    (fun x => ⟨Y (x, r), (hY (x, r)).1, (hVeq r x).symm⟩)
  choose G hGj hGae using hjoint
  let Z : Ω → ℂ → ℝ → ℝ := fun ω x r => G r ω x
  have hm0 := (measurable_pi_iff.mpr (fun g => (hX.2 g).1)).comap_le
  have hZae (p : ℂ × ℝ) : (Z · p.1 p.2) =ᵐ[P] Y p := by
    filter_upwards [hGae _, hVeq _ _] with ω hG hV
    exact (hG p.1).trans hV
  refine ⟨f, hf, Z, hgap, fun r => (hGj r).mono (sup_le_sup (MeasurableSpace.comap_mono hm0) le_rfl) le_rfl,
    fun x r => MemLp.ae_eq (hZae (x, r)).symm (hY (x, r)).2.2.1, ?_, ?_, ?_, ?_⟩
  · intro p
    have he n : eLpNorm (fun ω => X ω (inversionTest _ (hf p n)) -
        Z ω p.1 p.2) 2 P =
        eLpNorm (fun ω => X ω (inversionTest _ (hf p n)) - Y p ω) 2 P := by
      apply eLpNorm_congr_ae
      filter_upwards [hZae p] with ω hω
      rw [hω]
    simpa [he] using (hY p).2.2.2
  · exact hproc.congr (fun p => (hZae p).symm)
  · intro p
    exact (integral_congr_ae (hZae p)).trans (hmean p)
  · intro p q
    exact (covariance_congr_ae (hZae p) (hZae q)).trans (hcov p q)

/-! Admissibility of the coupled transformed-circle regularization. -/

/-- Admissibility depends on measurability, centered Gaussian laws and the covariance kernel. -/
theorem isAdmissibleLogRegularization_of_covariance_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Set ℂ}
    {dens : ℂ → ℝ} {ε₀ : ℝ} {Y Z : Ω → ℝ → ℂ → ℝ}
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hm : ∀ ε, Measurable (fun q : Ω × ℂ => Z q.1 ε q.2))
    (hg : ∀ n (q : Fin n → ℝ × ℂ), (∀ i, 0 < (q i).1 ∧ (q i).1 ≤ ε₀) →
      IsCenteredJointlyGaussian P (fun ω i => Z ω (q i).1 (q i).2))
    (hc : ∀ ε δ x y, gaussianCovariance P (fun ω => Z ω ε x) (fun ω => Z ω δ y) =
      gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y)) :
    IsAdmissibleLogRegularization P U dens ε₀ Z := by
  refine
    { measurableAtScale := hm
      openChart := hY.openChart
      densityContinuous := hY.densityContinuous
      densityPositive := hY.densityPositive
      cutoffPositive := hY.cutoffPositive
      gaussian := hg
      covarianceBound := ?_
      coarseVarianceBound := ?_
      coarseMixedBound := ?_
      offDiagonalLimit := ?_
      fixedCoarseLimit := ?_ }
  · simpa only [hc] using hY.covarianceBound
  · simpa [gaussianVariance, hc] using hY.coarseVarianceBound
  · simpa [hc] using hY.coarseMixedBound
  · simpa only [hc] using hY.offDiagonalLimit
  · simpa only [hc] using hY.fixedCoarseLimit

/-- A jointly measurable centered Gaussian family with ordinary circle covariance is admissible
on every open chart, even when constructed by inversion on the source probability space. -/
theorem inversionCircle_admissible_of_geometry
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (Z : Ω → ℂ → ℝ → ℝ)
    (hm : ∀ r, Measurable (fun p : Ω × ℂ => Z p.1 p.2 r))
    (hg : IsGaussianProcess (fun p : ℂ × ℝ => (Z · p.1 p.2)) P)
    (hmean : ∀ p : ℂ × ℝ, (∫ ω, Z ω p.1 p.2 ∂P) = 0)
    (hcov : ∀ p q : ℂ × ℝ, covariance (Z · p.1 p.2)
        (Z · q.1 q.2) P =
      ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2)
    (U : Set ℂ) (hU : IsOpen U) :
    IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) 1
      (fun ω ε x => Z ω x (Real.log (1 / ε))) := by
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness X hX
  apply isAdmissibleLogRegularization_of_covariance_eq
    (isCircleAverage_admissible P X hX Xc hXc U hU)
    (fun ε => hm _)
  · intro n q _
    exact centeredJointlyGaussian_of_isGaussianProcess P
      (fun i ω => Z ω (q i).2 (Real.log (1 / (q i).1)))
      (hg.comp_right (fun i => ((q i).2, Real.log (1 / (q i).1))))
      (fun i => hmean ((q i).2, Real.log (1 / (q i).1)))
  · intro ε δ x y
    have hz : gaussianCovariance P (fun ω => Z ω x (Real.log (1 / ε)))
        (fun ω => Z ω y (Real.log (1 / δ))) =
        covariance (fun ω => Z ω x (Real.log (1 / ε)))
          (fun ω => Z ω y (Real.log (1 / δ))) P := by
      simp only [gaussianCovariance, covariance,
        hmean (x, Real.log (1 / ε)), hmean (y, Real.log (1 / δ)), sub_zero]
    rw [hz, hcov (x, Real.log (1 / ε)) (y, Real.log (1 / δ)),
      isCircleAverage_covariance P X hX Xc hXc]
    obtain ⟨_, _, Y0, _, _, _, _, _, _, hc0⟩ :=
      exists_equatorGFF_circle_L2_geometry X hX
    rw [← hc0,
      ← hc0 (y, Real.log (1 / δ)) (x, Real.log (1 / ε))]
    exact covariance_comm _ _

/-! Joint Gaussianity and ordinary finite-dimensional laws of coupled inversion circles. -/

/-- Any family of coupled inverted-test limits is jointly Gaussian with the source circle
family. Thus the mixed law required by regularization uniqueness uses the original coupling. -/
theorem inversionCircle_source_jointly_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (q : Fin m → Bool × ℂ × ℝ) (Z : Fin m → Ω → ℝ)
    (hmem : ∀ i, MemLp (Z i) 2 P)
    (f : Fin m → ℕ → TestFn)
    (hf : ∀ i n, tsupport (f i n : ℂ → ℝ) ⊆ inversionChart)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f i n) (hf i n)) - Z i ω) 2 P) atTop (𝓝 0)) :
    IsCenteredJointlyGaussian P (fun ω i =>
      if (q i).1 then Xc ω (q i).2.1 (q i).2.2 else Z i ω) := by
  let : IsProbabilityMeasure P := hX.1
  have hex i := exists_testFn_circleEnergyGap_tendsto_zero (q i).2.1 (q i).2.2
  choose g _hgs _hga hgap using hex
  let F : Fin m → ℕ → TestFn := fun i n =>
    if (q i).1 then g i n else inversionTest _ (hf i n)
  let V : Fin m → Ω → ℝ := fun i ω =>
    if (q i).1 then Xc ω (q i).2.1 (q i).2.2 else Z i ω
  have hv : ∀ i, MemLp (V i) 2 P := by
    intro i
    dsimp [V]
    split
    · exact hXc.2.1 _ _
    · exact hmem i
  have hl i : Tendsto (fun n => eLpNorm (fun ω => X ω (F i n) - V i ω) 2 P)
      atTop (𝓝 0) := by
    dsimp [F, V]
    split
    · exact hXc.2.2 _ _ (g i) (hgap i)
    · exact hlim i
  exact centeredJointlyGaussian_of_isGaussianProcess P V (by
    apply isGaussianProcess_of_eLpNorm_sub (fun n i ω => X ω (F i n)) V
    · intro n
      exact equatorGFF_test_family_isGaussianProcess X hX _
    · exact hv
    · exact hl) (fun i =>
    integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX (F i n)) (hv i)
      (fun n => equatorGFF_test_integral X hX (F i n)) (hl i))

/-- The measurable transformed circles have the ordinary circle law on every finite family,
with no equality assertion for the two source cutoff profiles at a fixed scale. -/
theorem inversionCircle_fdd_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {m : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (Xc' : Ω' → ℂ → ℝ → ℝ) (hXc' : IsCircleAverage P' X' Xc')
    (q : Fin m → ℂ × ℝ) (Z : Fin m → Ω → ℝ)
    (hmem : ∀ i, MemLp (Z i) 2 P)
    (f : Fin m → ℕ → TestFn)
    (hf : ∀ i n, tsupport (f i n) ⊆ inversionChart)
    (hgap : ∀ i, Tendsto (fun n => circleEnergyGap (q i).1 (q i).2 (f i n))
      atTop (𝓝 0))
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun ω =>
      X ω (inversionTest (f i n) (hf i n)) - Z i ω) 2 P) atTop (𝓝 0)) :
    P.map (fun ω i => Z i ω) = P'.map (fun ω i => Xc' ω (q i).1 (q i).2) := by
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  apply gmc_limit_test_vector_law
    (fun n ω i => X ω (inversionTest (f i n) (hf i n)))
    (fun n ω i => X' ω (f i n)) (fun ω i => Z i ω)
    (fun ω i => Xc' ω (q i).1 (q i).2)
  · intro n
    exact (measurable_pi_iff.mpr fun i => (hX.2 _).1).aemeasurable
  · intro n
    exact (measurable_pi_iff.mpr fun i => (hX'.2 _).1).aemeasurable
  · exact AEMeasurable.of_eval (fun i => (hmem i).aemeasurable)
  · exact AEMeasurable.of_eval (fun i => (hXc'.2.1 _ _).aemeasurable)
  · have equatorGFF_inversion_local_test_fdd_law (f : (Fin m) → TestFn)
        (hf : ∀ i, tsupport (f i) ⊆ inversionChart) :
        P.map (fun ω i => X ω (inversionTest (f i) (hf i))) =
          P'.map (fun ω i => X' ω (f i)) := by
      classical
      apply map_eq_of_centeredJointlyGaussian_of_covariance_eq P P'
        _ _
        (equatorGFF_finite_evaluations_jointly_gaussian P X hX
          _)
        (equatorGFF_finite_evaluations_jointly_gaussian P' X' hX' f)
      intro i j
      rw [equatorGFF_test_gaussianCovariance P X hX,
        equatorGFF_test_gaussianCovariance P' X' hX',
        gffCov_inversionTest]
    intro n
    exact equatorGFF_inversion_local_test_fdd_law
      _ _
  · intro i
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim i)
  · intro i
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (hXc'.2.2 _ _ (f i) (hgap i))

end DOZZ.Proofs
