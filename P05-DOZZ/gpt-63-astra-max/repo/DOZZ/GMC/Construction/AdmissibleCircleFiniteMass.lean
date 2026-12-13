/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTilt
public import DOZZ.Hypergeom.Planar.TaylorTail
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal Topology

/-! The equator GMC reference measure has finite total mass. -/

/-- The deterministic reference density is integrable on the whole plane. -/
theorem gmcReferenceMeasure_univ_ne_top :
    gmcReferenceMeasure Set.univ ≠ ∞ := by
  let B : Set ℂ := Metric.ball 0 1
  let f : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBallVolume : volume B ≠ ∞ := by
    have hclosed : volume (Metric.closedBall (0 : ℂ) 1) ≠ ∞ :=
      (isCompact_closedBall 0 1).measure_ne_top
    apply ne_of_lt
    exact (measure_mono (show B ⊆ Metric.closedBall 0 1 from
      Metric.ball_subset_closedBall)).trans_lt
      (lt_top_iff_ne_top.mpr hclosed)
  have htailReal : IntegrableOn (‖·‖ ^ (-4 : ℝ)) Bᶜ volume := by
    apply (DOZZ.Proofs.integrableOn_norm_rpow_ball_compl_iff _ 1 (by norm_num)).2
    norm_num
  have htailNonneg : 0 ≤ᵐ[volume.restrict Bᶜ]
      (‖·‖ ^ (-4 : ℝ)) :=
    ae_of_all _ (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  have hballBound : (∫⁻ x in B, f x ∂volume) ≤ volume B := by
    refine le_of_le_of_eq (setLIntegral_mono
        measurable_const (fun x hx => by
      have hnorm : 1 ≤ normPlus x := le_max_left _ _
      have hp : normPlus x ^ (-4 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnorm (by norm_num)
      exact ENNReal.ofReal_le_one.mpr hp)) ?_
    simp
  have htailBound : (∫⁻ x in Bᶜ, f x ∂volume) ≤
      ∫⁻ x in Bᶜ, ENNReal.ofReal (‖x‖ ^ (-4 : ℝ)) ∂volume := by
    exact setLIntegral_mono
      (by fun_prop)
      (fun x hx => by
        have hxnorm : 1 ≤ ‖x‖ := by
          change ¬ x ∈ Metric.ball 0 1 at hx
          have hdist : ¬ dist x 0 < 1 := by
            assumption
          rw [dist_zero_right] at hdist
          exact le_of_not_gt hdist
        have hmax : normPlus x = ‖x‖ := by
          simp [normPlus, max_eq_right hxnorm]
        simp [f, hmax])
  have htailFinite' : (∫⁻ x in Bᶜ, f x ∂volume) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt htailBound (lt_top_iff_ne_top.mpr (by
      change Integrable _ _ at htailReal
      rw [← ofReal_integral_eq_lintegral_ofReal htailReal htailNonneg]
      exact ENNReal.ofReal_ne_top)))
  have htotal : (∫⁻ x, f x ∂volume) ≠ ∞ := by
    rw [← lintegral_add_compl f hB]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_of_lt (lt_of_le_of_lt hballBound (lt_top_iff_ne_top.mpr hBallVolume)),
        htailFinite'⟩
  change (volume.withDensity f) Set.univ ≠ ∞
  simpa using htotal

/-! Compact cutoffs exhaust the finite equator GMC reference measure. -/

/-- The reference mass outside growing closed disks tends to zero. -/
theorem gmcReferenceMeasure_compl_closedBall_tendsto_zero :
    Tendsto (fun n : ℕ => gmcReferenceMeasure (Metric.closedBall 0 n)ᶜ)
      atTop (𝓝 0) := by
  let S : ℕ → Set ℂ := fun n => (Metric.closedBall 0 n)ᶜ
  have hmeas (n : ℕ) : NullMeasurableSet (S n) gmcReferenceMeasure := by
    measurability
  have hanti : Antitone S := by
    intro n m hnm x hx
    have hx' := hx
    intro hxclosed
    apply hx'
    apply Metric.mem_closedBall.mpr
    exact hxclosed.trans (by exact_mod_cast hnm)
  have hempty : (⋂ n, S n) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact False.elim ((Set.mem_iInter.mp hx n) (by
        apply Metric.mem_closedBall.mpr
        simpa [dist_zero_right] using hn.le))
    · grind
  simpa [Function.comp_def, S, hempty] using tendsto_measure_iInter_atTop hmeas hanti (by
    refine ⟨0, ?_⟩
    apply ne_of_lt
    exact (measure_mono (Set.subset_univ _)).trans_lt
      (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top))

/-! The expected finite-cutoff circle chaos is the deterministic reference measure. -/

/-- A finite-cutoff circle GMC is a measurable random measure. -/
theorem regularizedGMC_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    Measurable (fun ω => regularizedGMC P Xc γ r ω) := by
  classical
  let _ := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P
  have hVmeas : Measurable V := by
    let q : ℂ → Ω → ℝ := fun x ω => Xc ω x r ^ 2
    have hq : Measurable (Function.uncurry q) := by
      have hbase :=
        (hXc.1 r).comp measurable_swap
      have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
        funext p
        ring
      change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
      exact hEq ▸ hbase.mul hbase
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  have hnormPlus : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  have hdensity : Measurable density := by
    have hfield := hXc.1 r
    fun_prop
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let G : Ω × ℂ → ℝ≥0∞ := fun p => if p.2 ∈ A then density p else 0
  have hsection (ω : Ω) :
      (∫⁻ x in A, density (ω, x) ∂volume) = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A <;> simp [G, hx]
  have hEval : (fun ω => regularizedGMC P Xc γ r ω A) =
      fun ω => ∫⁻ x, G (ω, x) ∂volume := by
    funext ω
    rw [regularizedGMC, withDensity_apply _ hA]
    exact hsection ω
  exact hEval ▸ (Measurable.ite (hA.preimage measurable_snd) hdensity measurable_const).lintegral_prod_right'

/-- Integrating any nonnegative measurable spatial test against the expected cutoff chaos gives
the same integral as against the GMC reference measure. -/
theorem regularizedGMC_lintegral_test_eq_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (φ : ℂ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω, ∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω ∂P =
      ∫⁻ x, φ x ∂gmcReferenceMeasure := by
  classical
  have hμ := regularizedGMC_measurable P X hX Xc hXc γ r
  rw [← show (P.map (fun ω => regularizedGMC P Xc γ r ω)).join = gmcReferenceMeasure by
    apply Measure.ext
    intro A hA
    rw [Measure.join_apply hA, lintegral_map (Measure.measurable_coe hA) hμ]
    exact regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r A hA]
  refine Eq.trans ?_ (Measure.lintegral_join hφ.aemeasurable).symm
  symm
  exact lintegral_map (Measure.measurable_lintegral hφ) hμ

/-- The cutoff measure is finite almost surely, since its expected total mass is finite. -/
theorem regularizedGMC_finite_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (regularizedGMC P Xc γ r ω) := by
  let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
  have hfinite : ∫⁻ ω, μ ω Set.univ ∂P ≠ ∞ := by
    conv_lhs => equals gmcReferenceMeasure Set.univ =>
      simpa [μ] using regularizedGMC_lintegral_test_eq_reference
        P X hX Xc hXc γ r (fun _ => 1) measurable_const
    exact gmcReferenceMeasure_univ_ne_top
  filter_upwards [ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp (regularizedGMC_measurable P X hX Xc hXc γ r)) hfinite] with ω hω
  exact ⟨hω⟩

end DOZZ.Proofs

section

/-! Measurable versions for random measures defined by weak limits in probability. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set MeasurableSpace
open scoped Distributions _root_.ENNReal _root_.NNReal BoundedContinuousFunction

noncomputable section

namespace DOZZ.Proofs

private theorem gmc_testIntegral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (M : Ω → Measure ℂ)
    (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂M ω))
    (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  apply (hconv f).aemeasurable
  intro r
  let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
  have hμ := regularizedGMC_measurable P X hX Xc hXc γ r
  let pos : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ x, f.nnrealPart x ∂μ ω
  let neg : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ x, (-f).nnrealPart x ∂μ ω
  have hproxy : Measurable (fun ω => (pos ω).toReal - (neg ω).toReal) := by
    fun_prop
  have heq :
      (fun ω => ∫ x, f x ∂μ ω) =ᵐ[P]
        fun ω => (pos ω).toReal - (neg ω).toReal := by
    filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ r)] with ω hω
    rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := μ ω) f,
      ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f.nnrealPart (μ ω),
      ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (-f).nnrealPart (μ ω)]
  exact hproxy.aemeasurable.congr heq.symm

private def ratLowerIntervals : Set (Set ℝ) :=
  ⋃ q : ℚ, {Set.Iic (q : ℝ)}

private theorem ratLowerIntervals_spanning : IsCountablySpanning ratLowerIntervals := by
  refine ⟨fun n => Set.Iic n, ?_, ?_⟩
  · intro n
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton _⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    grind

private def ratLowerRectangles : Set (Set (ℝ × ℝ)) :=
  Set.image2 (fun s t : Set ℝ => s ×ˢ t) ratLowerIntervals ratLowerIntervals

private theorem ratLowerRectangles_generate :
    generateFrom ratLowerRectangles = borel (ℝ × ℝ) := by
  have hreal : generateFrom ratLowerIntervals = borel ℝ := by
    exact Real.borel_eq_generateFrom_Iic_rat.symm
  have hprod := generateFrom_eq_prod hreal hreal
    ratLowerIntervals_spanning ratLowerIntervals_spanning
  simpa [ratLowerRectangles, BorelSpace.measurable_eq] using hprod

private theorem ratLowerRectangles_pi : IsPiSystem ratLowerRectangles :=
  (Real.isPiSystem_Iic_rat).prod Real.isPiSystem_Iic_rat

private abbrev realProdEquiv : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd

private def lowerBox (i : ℚ × ℚ) : Set ℂ :=
  realProdEquiv ⁻¹' (Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ))

private def lowerBoxFamily : Set (Set ℂ) :=
  {s | ∃ t ∈ ratLowerRectangles, realProdEquiv ⁻¹' t = s}

private theorem lowerBoxFamily_representation {s : Set ℂ} (hs : s ∈ lowerBoxFamily) :
    ∃ i : ℚ × ℚ, lowerBox i = s := by
  rcases hs with ⟨t, ht, rfl⟩
  change t ∈ Set.image2 _
    ratLowerIntervals ratLowerIntervals at ht
  rcases Set.mem_image2.mp ht with ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_iUnion.mp ha with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hb with ⟨q, hq⟩
  simp only [Set.mem_singleton_iff] at hp hq
  subst a
  subst b
  exact ⟨(p, q), rfl⟩

private theorem lowerBoxFamily_generate : generateFrom lowerBoxFamily = borel ℂ := by
  trans MeasurableSpace.comap realProdEquiv (generateFrom ratLowerRectangles)
  · rw [MeasurableSpace.comap_generateFrom]
    rfl
  rw [ratLowerRectangles_generate]
  simpa only [BorelSpace.measurable_eq] using
    realProdEquiv.measurableEmbedding.comap_eq

private theorem lowerBoxFamily_pi : IsPiSystem lowerBoxFamily :=
  ratLowerRectangles_pi.comap realProdEquiv

private def basisSet : Option (ℚ × ℚ) → Set ℂ
  | none => Set.univ
  | some i => lowerBox i

private def basisFamily : Set (Set ℂ) := Set.range basisSet

private theorem basisFamily_eq : basisFamily = insert Set.univ lowerBoxFamily := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => simp [basisSet]
    | some i =>
        right
        refine ⟨Set.Iic (i.1 : ℝ) ×ˢ Set.Iic (i.2 : ℝ), ?_, rfl⟩
        exact Set.mem_image2_of_mem
          (Set.mem_iUnion.mpr ⟨i.1, Set.mem_singleton _⟩)
          (Set.mem_iUnion.mpr ⟨i.2, Set.mem_singleton _⟩)
  · intro hs
    rcases hs with hs | hs
    · subst s
      exact ⟨none, rfl⟩
    · obtain ⟨i, hi⟩ := lowerBoxFamily_representation hs
      exact ⟨some i, hi⟩

private theorem basisFamily_pi : IsPiSystem basisFamily := by
  exact basisFamily_eq ▸ IsPiSystem.insert_univ lowerBoxFamily_pi

private theorem basisFamily_generate : generateFrom basisFamily = borel ℂ := by
  rw [basisFamily_eq]
  apply le_antisymm
  · apply generateFrom_le
    intro s hs
    rcases hs with hs | hs
    · subst s
      exact MeasurableSet.univ
    · exact lowerBoxFamily_generate ▸ GenerateMeasurable.basic s hs
  · exact lowerBoxFamily_generate.symm ▸ generateFrom_mono (Set.subset_insert _ _)

private def lowerApprox (q : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (n : ℝ) * (x - q)))

private theorem lowerApprox_continuous (q : ℚ) (n : ℕ) :
    Continuous (lowerApprox q n) := by
  change Continuous (fun x : ℝ => max 0 (min 1 (1 - n * (x - q))))
  fun_prop

private theorem lowerApprox_bounds (q : ℚ) (n : ℕ) (x : ℝ) :
    0 ≤ lowerApprox q n x ∧ lowerApprox q n x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

private theorem lowerApprox_tendsto (q : ℚ) (x : ℝ) :
    Tendsto (lowerApprox q · x) atTop
      (𝓝 (if x ≤ q then 1 else 0)) := by
  by_cases hx : x ≤ q
  · have heq : ∀ n, lowerApprox q n x = 1 := by
      intro n
      have harg : 1 ≤ 1 - n * (x - q) := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hx)]
      simp [lowerApprox, min_eq_left harg]
    simp [hx, heq]
  · have hqx := lt_of_not_ge hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - q))
    have heventually : (fun _ => 0) =ᶠ[atTop]
        (lowerApprox q · x) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : 1 / (x - q) < n := by
        exact lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hprod : 1 ≤ n * (x - q) := by
        have := (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge hx))).mp hNn
        nlinarith
      have harg : 1 - n * (x - q) ≤ 0 := by linarith
      simp [lowerApprox, max_eq_left (le_trans (min_le_right _ _) harg)]
    convert Tendsto.congr' heventually tendsto_const_nhds using 1
    simp [not_le_of_gt hqx]

private def lowerBoxApproxFun (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ :=
  lowerApprox i.1 n z.re * lowerApprox i.2 n z.im

private theorem lowerBoxApproxFun_continuous (i : ℚ × ℚ) (n : ℕ) :
    Continuous (lowerBoxApproxFun i n) := ((lowerApprox_continuous _ n).comp Complex.continuous_re).mul
    ((lowerApprox_continuous _ n).comp Complex.continuous_im)

private theorem lowerBoxApprox_bounds (i : ℚ × ℚ) (n : ℕ) (z : ℂ) :
    0 ≤ lowerBoxApproxFun i n z ∧ lowerBoxApproxFun i n z ≤ 1 := by
  have h₁ := lowerApprox_bounds i.1 n z.re
  have h₂ := lowerApprox_bounds i.2 n z.im
  constructor
  · exact mul_nonneg h₁.1 h₂.1
  · refine le_trans (mul_le_mul_of_nonneg_right h₁.2 h₂.1) ?_
    simpa using h₂.2

private def lowerBoxApprox (i : ℚ × ℚ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨lowerBoxApproxFun i n, lowerBoxApproxFun_continuous i n⟩
    1 (by
      intro z w
      have hz := lowerBoxApprox_bounds i n z
      have hw := lowerBoxApprox_bounds i n w
      change dist (lowerBoxApproxFun i n z) (lowerBoxApproxFun i n w) ≤ 1
      rw [Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith)

private theorem lowerBoxApprox_tendsto (i : ℚ × ℚ) (z : ℂ) :
    Tendsto (fun n : ℕ => lowerBoxApprox i n z) atTop
      (𝓝 ((lowerBox i).indicator (fun _ => (1 : ℝ)) z)) := by
  convert (lowerApprox_tendsto i.1 z.re).mul (lowerApprox_tendsto i.2 z.im) using 1
  · rfl
  · by_cases hr : z.re ≤ (i.1 : ℝ) <;>
      by_cases hi : z.im ≤ (i.2 : ℝ) <;>
      simp [lowerBox, realProdEquiv, Complex.measurableEquivRealProd_apply,
        Set.indicator, hr, hi]

private theorem lowerBoxApprox_integral_tendsto (i : ℚ × ℚ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ z, lowerBoxApprox i n z ∂μ) atTop
      (𝓝 (μ.real (lowerBox i))) := by
  have hbound : Integrable (fun _ => (1 : ℝ)) μ := integrable_const 1
  rw [← integral_indicator_one (by
    apply (realProdEquiv.measurable (MeasurableSet.prod measurableSet_Iic measurableSet_Iic)))]
  exact tendsto_integral_of_dominated_convergence
    _
    (fun n => (lowerBoxApprox i n).continuous.measurable.aestronglyMeasurable)
    hbound (by
      intro n
      filter_upwards [] with z
      have hz := lowerBoxApprox_bounds i n z
      change |lowerBoxApproxFun i n z| ≤ 1
      rw [abs_le]
      exact ⟨by linarith, hz.2⟩) (ae_of_all _ (lowerBoxApprox_tendsto i))

theorem equatorGFF_GMC_measurable_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ (∀ ω, IsFiniteMeasure (N ω)) ∧
      ∀ᵐ ω ∂P, M ω = N ω := by
  classical
  have _hγrange : γ ∈ Set.Ioo 0 2 := ⟨hγ, hγ2⟩
  rcases hM with ⟨hMfinite, Xc, hXc, hconv⟩
  let coordinate : Option (ℚ × ℚ) → Ω → ℝ := fun i ω =>
    (M ω (basisSet i)).toReal
  have hcoordinate : ∀ i, AEMeasurable (coordinate i) P := by
    intro i
    cases i with
    | none =>
        simpa [coordinate, basisSet] using
          (by
              have hInt :=
                gmc_testIntegral_aemeasurable P X hX γ Xc hXc M hconv
                  (1 : BoundedContinuousFunction ℂ ℝ)
              measurability)
    | some i =>
        have lowerBox_realMass_aemeasurable : AEMeasurable (fun ω => (M ω (lowerBox i)).toReal) P := aemeasurable_of_tendsto_metrizable_ae' (by
          intro n
          exact gmc_testIntegral_aemeasurable P X hX γ Xc hXc M hconv (lowerBoxApprox i n)) (by
          filter_upwards [] with ω
          simpa [Measure.real_def] using lowerBoxApprox_integral_tendsto i _)
        simpa [coordinate, basisSet] using
          lowerBox_realMass_aemeasurable
  let coordinateMeas : Option (ℚ × ℚ) → Ω → ℝ :=
    fun i => (hcoordinate i).mk (coordinate i)
  have hbad : P {ω | ∃ i, coordinate i ω ≠ coordinateMeas i ω} = 0 := by
    simpa using (ae_iff.mp (ae_all_iff.mpr fun i => (hcoordinate i).ae_eq_mk))
  obtain ⟨badMeas, hbadSub, hbadMeasurable, hbadZero⟩ :=
    exists_measurable_superset_of_null hbad
  let good := badMeasᶜ
  have hgood : ∀ᵐ ω ∂P, ω ∈ good := by
    rw [ae_iff]
    simpa [good] using hbadZero
  have hcoordinate_eq : ∀ ω, ω ∈ good → ∀ i,
      coordinate i ω = coordinateMeas i ω := by
    intro ω hω i
    by_contra hne
    change ω ∉ badMeas at hω
    exact hω (hbadSub ⟨i, hne⟩)
  let N : Ω → Measure ℂ := fun ω => if ω ∈ good then M ω else 0
  have hNfinite : ∀ ω, IsFiniteMeasure (N ω) := by
    intro ω
    by_cases hω : ω ∈ good
    · simpa [N, hω] using hMfinite ω
    · simpa [N, hω] using (inferInstance : IsFiniteMeasure 0)
  have hEvalMeasurable (i : Option (ℚ × ℚ)) :
      Measurable (fun ω => N ω (basisSet i)) := by
    have hEval : (N · (basisSet i)) =
        fun ω => if ω ∈ good then ENNReal.ofReal (coordinateMeas i ω) else 0 := by
      funext ω
      by_cases hω : ω ∈ good
      · simp [N, hω]
        refine Eq.trans (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm ?_
        rw [← hcoordinate_eq ω hω i]
      · simp [N, hω]
    exact hEval ▸ Measurable.ite hbadMeasurable.compl
      (ENNReal.measurable_ofReal.comp ((fun i => (hcoordinate i).measurable_mk) i)) measurable_const
  refine ⟨N, (@Measurable.measure_of_isPiSystem Ω ℂ _ _ N hNfinite basisFamily
    (BorelSpace.measurable_eq.trans basisFamily_generate.symm) basisFamily_pi (by
      intro s hs
      rw [basisFamily_eq] at hs
      rcases hs with hs | hs
      · subst s
        exact hEvalMeasurable none
      · obtain ⟨i, hi⟩ := lowerBoxFamily_representation hs
        subst s
        exact hEvalMeasurable (some i)) (hEvalMeasurable none)), hNfinite, ?_⟩
  filter_upwards [hgood] with ω hω
  simp [N, hω]

end DOZZ.Proofs

end

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Expected test-mass bounds for admissible versions of circle cutoffs. -/

/-- A nonnegative compact circle test against any admissible limit has expected mass at most its
reference mass. The proof uses cutoff intensity and Fatou along convergence in measure. -/
theorem admissibleCircleVersion_expected_test_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M)
    (f : BoundedContinuousFunction ℂ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfc : HasCompactSupport f) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂M ω) ∂P ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂gmcReferenceMeasure := by
  classical
  rcases hM with ⟨_, _, _, hMlim⟩
  let φ : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hφ := ENNReal.measurable_ofReal.comp f.continuous.measurable
  let F : ℝ → Ω → ℝ := fun r ω =>
    (∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω).toReal
  let G : Ω → ℝ := fun ω => ∫ x, f x ∂M ω
  have hIntegral : ∀ r, ∀ᵐ ω ∂P,
      F r ω = ∫ x, f x ∂regularizedGMC P Xc γ r ω := by
    intro r
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite
    let μ := regularizedGMC P Xc γ r ω
    let _ := hfinite
    have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := ae_of_all _ f.norm_coe_le_norm
    have hint :=
      (MemLp.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖ hbound).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    have hnonneg : 0 ≤ᵐ[μ] f := ae_of_all _ hf
    have hlin := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    change (∫⁻ x, φ x ∂μ).toReal = ∫ x, f x ∂μ
    exact hlin.symm ▸ ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)
  have hOfRealIntegral : ∀ r : ℝ, ∀ᵐ ω ∂P,
      ENNReal.ofReal (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
        ∫⁻ x, φ x ∂regularizedGMC P Xc γ r ω := by
    intro r
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite
    let _ := hfinite
    have hbound : ∀ᵐ x ∂(regularizedGMC P Xc γ r ω), ‖f x‖ ≤ ‖f‖ := ae_of_all _ f.norm_coe_le_norm
    exact ofReal_integral_eq_lintegral_ofReal ((MemLp.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖ hbound).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)) (ae_of_all _ hf)
  have hbound (r : ℝ) : ∫⁻ ω, ENNReal.ofReal (F r ω) ∂P ≤
      ∫⁻ x, φ x ∂gmcReferenceMeasure := by
    refine le_of_eq_of_le ?_ (le_of_eq
      (regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r φ hφ))
    apply lintegral_congr_ae
    filter_upwards [hIntegral r, hOfRealIntegral r] with ω hω hlin
    exact hω ▸ hlin
  simpa [G, φ] using lintegral_ofReal_limit_le_of_tendstoInMeasure
    P F G _ (by
      intro r
      exact ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral hφ).comp
          (regularizedGMC_measurable P X hX Xc hXc γ r))) (by
            apply TendstoInMeasure.congr (by
              intro r
              filter_upwards [hIntegral r] with ω hω
              rw [circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r ω f, ← hω]) (Filter.Eventually.of_forall fun _ => rfl) (hMlim f hfc (Set.subset_univ _))) hbound

end DOZZ.Proofs

section

/-! An admissible whole-plane circle-chaos version has finite expected total mass. -/

open MeasureTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Distributions CompactlySupported

noncomputable section

namespace DOZZ.Proofs

private def massCutoffFun (n : ℕ) : ℂ → ℝ :=
  fun x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

private theorem massCutoffFun_continuous (n : ℕ) : Continuous (massCutoffFun n) := by
  change Continuous (fun x => max 0 (min 1 (n + 1 - ‖x‖)))
  fun_prop

private theorem massCutoffFun_support (n : ℕ) :
    Function.support (massCutoffFun n) ⊆ Metric.closedBall 0 (n + 1) := by
  intro x hx
  change _ ≠ 0 at hx
  by_contra hout
  apply hx
  dsimp [massCutoffFun]
  rw [max_eq_left (le_trans (min_le_right _ _) (by
    rw [Metric.mem_closedBall] at hout
    conv at hout => rhs; lhs; simp
    linarith))]

private def massCutoffCc (n : ℕ) : C_c(ℂ, ℝ) := by
  let f : C(ℂ, ℝ) := ⟨massCutoffFun n, massCutoffFun_continuous n⟩
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) (massCutoffFun_support n)
  exact ⟨f, hcompact⟩

private def massCutoff (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (massCutoffCc n).toBoundedContinuousFunction

private theorem massCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (massCutoff n) := (massCutoffCc n).hasCompactSupport

private theorem massCutoff_nonneg (n : ℕ) (x : ℂ) : 0 ≤ massCutoff n x := by
  simp [massCutoff, massCutoffCc, massCutoffFun,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]

private theorem massCutoff_le_one (n : ℕ) (x : ℂ) : massCutoff n x ≤ 1 := by
  simp only [massCutoff, massCutoffCc,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change max 0 _ ≤ 1
  norm_num

private def cutoffTest (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    BoundedContinuousFunction ℂ ℝ := f * massCutoff R

private theorem cutoffTest_hasCompactSupport (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    HasCompactSupport (cutoffTest f R) := by
  let g : ℂ → ℝ := fun x => f x * massCutoff R x
  have hgcont := f.continuous.mul (massCutoff R).continuous
  have hgsupport : Function.support g ⊆ Metric.closedBall 0 (R + 1) := by
    intro x hx
    change _ ≠ 0 at hx
    by_contra hout
    exact hx (by simp [g, show massCutoff R x = 0 by
        have hnorm := lt_of_not_ge (by simpa using hout)
        have harg : R + 1 - ‖x‖ ≤ 0 := by linarith
        simp [massCutoff, massCutoffCc, massCutoffFun,
          CompactlySupportedContinuousMap.toBoundedContinuousFunction,
          max_eq_left (le_trans (min_le_right _ _) harg)]])
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 _) (by assumption)

/-- A bounded continuous test changes by at most its sup norm times the mass outside the radius-R
disk when cut off by the compact radial exhaustion. -/
private theorem circleIntegral_cutoff_error_le
    (μ : Measure ℂ) [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    ‖∫ x, f x ∂μ - ∫ x, cutoffTest f R x ∂μ‖ ≤
      ‖f‖ * (μ (Metric.closedBall 0 R)ᶜ).toReal := by
  classical
  let tail : Set ℂ := (Metric.closedBall 0 R)ᶜ
  have htail : MeasurableSet tail :=
    (Metric.isClosed_closedBall).measurableSet.compl
  have hfmem : MemLp f 1 μ :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ f.norm_coe_le_norm)
  have hfint : Integrable f μ := hfmem.integrable (by norm_num)
  have hgmem : MemLp (cutoffTest f R) 1 μ :=
    MemLp.of_bound (cutoffTest f R).continuous.measurable.aestronglyMeasurable ‖cutoffTest f R‖
      (ae_of_all _ (cutoffTest f R).norm_coe_le_norm)
  have hgint : Integrable (cutoffTest f R) μ := hgmem.integrable (by norm_num)
  let d : ℂ → ℝ := fun x => f x - cutoffTest f R x
  have hdint : Integrable d μ := hfint.sub hgint
  have htailConst : Integrable (tail.indicator (fun _ => ‖f‖)) μ := by
    have hcLp : MemLp (fun _ => ‖f‖) 1 μ :=
      MemLp.of_bound (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : ℂ => ‖f‖) μ) ‖f‖ (ae_of_all _ fun _ => by simp)
    have hc : Integrable (fun _ => ‖f‖) μ := hcLp.integrable (by norm_num)
    exact hc.indicator htail
  have hpoint : ∀ x, ‖d x‖ ≤ tail.indicator (fun _ => ‖f‖) x := by
    intro x
    by_cases hx : x ∈ tail
    · have hχnonneg : 0 ≤ massCutoff R x := massCutoff_nonneg R x
      have hχle : massCutoff R x ≤ 1 := massCutoff_le_one R x
      have habs : |1 - massCutoff R x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [show d x = f x * (1 - massCutoff R x) by
        change f x - f x * massCutoff R x = _
        ring,
        Real.norm_eq_abs, abs_mul]
      simp [Set.indicator, hx]
      refine le_trans ?_ (f.norm_coe_le_norm x)
      bound
    · have hχ : massCutoff R x = 1 := by
        have hnorm : ‖x‖ ≤ R := by
          simpa using (by simpa [tail, Set.mem_compl_iff] using hx)
        have harg : 1 ≤ R + 1 - ‖x‖ := by linarith
        simp [massCutoff, massCutoffCc, massCutoffFun,
          CompactlySupportedContinuousMap.toBoundedContinuousFunction, min_eq_left harg]
      have hdzero : d x = 0 := by simp [d, cutoffTest, hχ]
      simp [Set.indicator, hx, hdzero]
  calc
    ‖∫ x, f x ∂μ - ∫ x, cutoffTest f R x ∂μ‖ = ‖∫ x, d x ∂μ‖ := by
      rw [integral_sub hfint hgint]
    _ ≤ ∫ x, ‖d x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, tail.indicator (fun _ => ‖f‖) x ∂μ :=
      integral_mono hdint.norm htailConst hpoint
    _ = ‖f‖ * (μ tail).toReal := by
      rw [integral_indicator_const ‖f‖ htail, Measure.real_def]
      ring

private theorem massCutoff_mono (x : ℂ) : Monotone (massCutoff · x) := by
  intro n m hnm
  simp only [massCutoff, massCutoffCc,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change max 0 (min 1 (n + 1 - ‖x‖)) ≤
    max 0 (min 1 (m + 1 - ‖x‖))
  gcongr

private theorem massCutoff_tendsto_one (x : ℂ) :
    Tendsto (massCutoff · x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hEvent : ∀ᶠ n : ℕ in atTop, n + 1 - ‖x‖ ≥ 1 := Filter.eventually_atTop.2 ⟨N, fun n hn => by
      have hnorm : ‖x‖ < N := by exact_mod_cast hN
      have hnReal : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hnonneg := sub_nonneg.mpr (le_trans hnorm.le hnReal)
      linarith⟩
  have hEq : ∀ᶠ n : ℕ in atTop, massCutoff n x = 1 := by
    filter_upwards [hEvent] with n hn
    simp [massCutoff, massCutoffCc,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction, massCutoffFun, hn]
  exact tendsto_const_nhds.congr' (hEq.mono fun _ hn => hn.symm)

private theorem massCutoff_lintegral_tendsto (μ : Measure ℂ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂μ) atTop
      (𝓝 (μ Set.univ)) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (massCutoff n x)) μ := by
    fun_prop
  have h := lintegral_tendsto_of_tendsto_of_monotone hmeas (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (massCutoff_mono x hnm)) (by
    filter_upwards [] with x
    simpa using ENNReal.tendsto_ofReal (massCutoff_tendsto_one x))
  simpa using h

private def tailInnerFun (R : ℕ) (x : ℂ) : ℝ :=
  max 0 (min 1 (‖x‖ - (R : ℝ)))

private theorem tailInnerFun_continuous (R : ℕ) : Continuous (tailInnerFun R) := by
  change Continuous (fun x => max 0 (min 1 (‖x‖ - R)))
  fun_prop

private theorem tailInnerFun_nonneg (R : ℕ) (x : ℂ) : 0 ≤ tailInnerFun R x :=
  le_max_left _ _

private theorem tailInnerFun_le_one (R : ℕ) (x : ℂ) : tailInnerFun R x ≤ 1 := by
  dsimp [tailInnerFun]
  norm_num

private def tailTestFun (R n : ℕ) (x : ℂ) : ℝ :=
  tailInnerFun R x * massCutoffFun n x

private theorem tailTestFun_continuous (R n : ℕ) : Continuous (tailTestFun R n) := (tailInnerFun_continuous R).mul (massCutoffFun_continuous n)

private theorem tailTestFun_support (R n : ℕ) :
    Function.support (tailTestFun R n) ⊆ Metric.closedBall 0 (n + 1) := by
  intro x hx
  change _ ≠ 0 at hx
  by_contra hout
  have hcut : massCutoffFun n x = 0 := by
    by_contra hne
    apply hout
    exact massCutoffFun_support n (by assumption)
  exact hx (by simp [tailTestFun, hcut])

private def tailTestCc (R n : ℕ) : C_c(ℂ, ℝ) := by
  let f : C(ℂ, ℝ) := ⟨tailTestFun R n, tailTestFun_continuous R n⟩
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)) (tailTestFun_support R n)
  exact ⟨f, hcompact⟩

private def tailTest (R n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (tailTestCc R n).toBoundedContinuousFunction

private theorem tailTest_hasCompactSupport (R n : ℕ) :
    HasCompactSupport (tailTest R n) := (tailTestCc R n).hasCompactSupport

private theorem tailTest_nonneg (R n : ℕ) (x : ℂ) : 0 ≤ tailTest R n x := by
  exact mul_nonneg (tailInnerFun_nonneg R x) (massCutoff_nonneg n x)

private theorem tailTest_le_inner (R n : ℕ) (x : ℂ) :
    tailTest R n x ≤ tailInnerFun R x := by
  simp only [tailTest, tailTestCc, CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  change tailInnerFun R x * massCutoffFun n x ≤ _
  have hleft := tailInnerFun_nonneg R x
  have hcut := massCutoff_le_one n x
  bound

private theorem tailTest_mono (R : ℕ) (x : ℂ) :
    Monotone (tailTest R · x) := by
  intro n m hnm
  simp only [tailTest, tailTestCc,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction]
  exact mul_le_mul_of_nonneg_left (massCutoff_mono x hnm) (tailInnerFun_nonneg R x)

private theorem tailTest_lintegral_tendsto (R : ℕ) (μ : Measure ℂ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (tailTest R n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (tailInnerFun R x) ∂μ)) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (tailTest R n x)) μ :=
    (ENNReal.measurable_ofReal.comp (tailTest R n).continuous.measurable).aemeasurable
  exact lintegral_tendsto_of_tendsto_of_monotone hmeas (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (tailTest_mono R x hnm)) (by
    filter_upwards [] with x
    exact ENNReal.tendsto_ofReal (by
        simpa [tailTest, tailTestCc, tailTestFun,
          massCutoff, massCutoffCc, massCutoffFun,
          CompactlySupportedContinuousMap.toBoundedContinuousFunction] using tendsto_const_nhds.mul (massCutoff_tendsto_one x)))

private theorem tailInner_one_of_mem_compl_closedBall (R : ℕ) (x : ℂ)
    (hx : x ∈ (Metric.closedBall 0 (R + 1))ᶜ) : tailInnerFun R x = 1 := by
  have hnorm := lt_of_not_ge (by simpa using hx)
  have hsub : 1 ≤ ‖x‖ - R := by linarith
  simp only [tailInnerFun, min_eq_left hsub]
  simp

/-- Fatou's compact-test bound controls total expected mass for an admissible whole-plane
circle-chaos version. -/
theorem admissibleCircleVersion_expected_total_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∫⁻ ω, M ω Set.univ ∂P ≤ gmcReferenceMeasure Set.univ := by
  classical
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂M ω
  have hAmeas (n : ℕ) := (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (massCutoff n).continuous.measurable))
      |>.comp hM.1
  have hABound (n : ℕ) : ∫⁻ ω, A n ω ∂P ≤ gmcReferenceMeasure Set.univ := by
    trans ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂gmcReferenceMeasure
    · refine le_of_eq_of_le ?_ (admissibleCircleVersion_expected_test_le P X hX Xc hXc γ M hM
        _ (massCutoff_nonneg n) (massCutoff_hasCompactSupport n))
      apply lintegral_congr_ae
      apply ae_of_all _
      intro ω
      have hlocal : IsFiniteMeasureOnCompacts (M ω) := ⟨fun K hK =>
        hM.2.2.1 ω K hK (Set.subset_univ K)⟩
      have hlin := ofReal_integral_eq_lintegral_ofReal (@Continuous.integrable_of_hasCompactSupport ℂ ℝ _ _ _ (M ω) inferInstance
        (massCutoff n) hlocal (massCutoff n).continuous (massCutoff_hasCompactSupport n)) (ae_of_all _ (massCutoff_nonneg n))
      exact hlin.symm
    calc
      ∫⁻ x, ENNReal.ofReal (massCutoff n x) ∂gmcReferenceMeasure ≤
          ∫⁻ x, 1 ∂gmcReferenceMeasure := by
            apply lintegral_mono
            intro x
            simpa using ENNReal.ofReal_le_ofReal (massCutoff_le_one n x)
      _ = gmcReferenceMeasure Set.univ := by simp
  have hAmono : ∀ᵐ ω ∂P, Monotone (A · ω) := by
    apply ae_of_all
    intro ω n m hnm
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (massCutoff_mono x hnm)
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hAmeas n).aemeasurable) hAmono (by
      apply ae_of_all
      intro ω
      exact massCutoff_lintegral_tendsto _)) hABound

/-- Expected mass outside a growing disk for an admissible whole-plane version is bounded by the
reference tail, uniformly with a one-unit exhaustion offset. -/
theorem admissibleCircleVersion_expected_tail_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) (R : ℕ) :
    ∫⁻ ω, M ω (Metric.closedBall 0 (R + 1))ᶜ ∂P ≤
      gmcReferenceMeasure (Metric.closedBall 0 R)ᶜ := by
  classical
  let tail : Set ℂ := (Metric.closedBall 0 R)ᶜ
  let tailLarge : Set ℂ := (Metric.closedBall 0 (R + 1))ᶜ
  have htail : MeasurableSet tail := by
    measurability
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∫⁻ x, ENNReal.ofReal (tailTest R n x) ∂M ω
  let B : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, ENNReal.ofReal (tailInnerFun R x) ∂M ω
  have hAmeas (n : ℕ) := (Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp (tailTest R n).continuous.measurable)).comp hM.1
  have hABound (n : ℕ) : ∫⁻ ω, A n ω ∂P ≤ gmcReferenceMeasure tail := by
    have hcompare (x : ℂ) :
        ENNReal.ofReal (tailTest R n x) ≤ tail.indicator (fun _ => 1) x := by
      by_cases hx : x ∈ tail
      · simpa [Set.indicator, hx] using ENNReal.ofReal_le_ofReal
          (tailTest_le_inner R n x |>.trans (tailInnerFun_le_one R x))
      · have hzero : tailTest R n x = 0 := by
          have hle := tailTest_le_inner R n x
          rw [show tailInnerFun R x = 0 by
            have hsub := sub_nonpos.mpr (by simpa using (by simpa [tail, Set.mem_compl_iff] using hx))
            dsimp [tailInnerFun]
            grind] at hle
          exact le_antisymm hle (tailTest_nonneg R n x)
        simp [Set.indicator, hx, hzero]
    trans ∫⁻ x, ENNReal.ofReal (tailTest R n x) ∂gmcReferenceMeasure
    · refine le_of_eq_of_le ?_ (admissibleCircleVersion_expected_test_le P X hX Xc hXc γ M hM
        _ (tailTest_nonneg R n) (tailTest_hasCompactSupport R n))
      apply lintegral_congr_ae
      apply ae_of_all _
      intro ω
      have hlocal : IsFiniteMeasureOnCompacts (M ω) := ⟨fun K hK =>
        hM.2.2.1 ω K hK (Set.subset_univ K)⟩
      exact (ofReal_integral_eq_lintegral_ofReal (@Continuous.integrable_of_hasCompactSupport ℂ ℝ _ _ _ (M ω) inferInstance
        (tailTest R n) hlocal (tailTest R n).continuous (tailTest_hasCompactSupport R n)) (ae_of_all _ (tailTest_nonneg R n))).symm
    refine le_of_le_of_eq (lintegral_mono hcompare) ?_
    simp [lintegral_indicator_const htail]
  have hAmono : ∀ᵐ ω ∂P, Monotone (A · ω) := by
    apply ae_of_all
    intro ω n m hnm
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (tailTest_mono R x hnm)
  have houter := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hAmeas n).aemeasurable) hAmono (by
      apply ae_of_all
      intro ω
      exact tailTest_lintegral_tendsto R _)
  have hpoint (ω : Ω) : M ω tailLarge ≤ B ω := by
    have hcompare (x : ℂ) :
        tailLarge.indicator (fun _ => 1) x ≤
          ENNReal.ofReal (tailInnerFun R x) := by
      by_cases hx : x ∈ tailLarge
      · simp [Set.indicator, hx, tailInner_one_of_mem_compl_closedBall R x (by assumption)]
      · simp [Set.indicator, hx]
    refine le_of_eq_of_le ?_ (lintegral_mono hcompare)
    rw [lintegral_indicator_const (by measurability)]
    simp
  exact le_trans (lintegral_mono hpoint) (le_of_tendsto' houter hABound)

/-- An admissible whole-plane circle version, after modification on one null set, satisfies the
global bounded-continuous-test convergence predicate `IsGMCOf`. -/
theorem admissibleCircleVersion_to_IsGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∃ N : Ω → Measure ℂ,
      (∀ ω, IsFiniteMeasure (N ω)) ∧ IsGMCOf P X γ N ∧ ∀ᵐ ω ∂P, N ω = M ω := by
  classical
  /- An admissible whole-plane circle-chaos version is finite almost surely. -/
  have hMfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (M ω) := by
    filter_upwards [ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hM.1) (ne_of_lt (lt_of_le_of_lt (admissibleCircleVersion_expected_total_le P X hX Xc hXc γ M hM) (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)))] with ω hω
    exact ⟨hω⟩
  obtain ⟨N, hNmeas, hNfinite, hNM⟩ :=
    exists_everywhere_finite_measure_version P M hM.1 hMfinite
  have hNtail (n : ℕ) :
      ∫⁻ ω, N ω (Metric.closedBall 0 (n + 1))ᶜ ∂P ≤
        gmcReferenceMeasure (Metric.closedBall 0 n)ᶜ := by
    refine le_of_eq_of_le ?_ (admissibleCircleVersion_expected_tail_le P X hX Xc hXc γ M hM n)
    apply lintegral_congr_ae
    filter_upwards [hNM] with ω hω
    rw [hω]
  have hGlobal : ∀ f : BoundedContinuousFunction ℂ ℝ,
      TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂N ω) := by
    intro f
    apply (tendstoInMeasure_iff_norm).2
    intro ε hε
    let B : ℝ := ‖f‖ + 1
    let q : ℝ≥0∞ := ENNReal.ofReal (ε / (3 * B))
    have hB : 0 < B := by linarith [norm_nonneg f]
    have hqpos : 0 < q := ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
    have hq0 : q ≠ 0 := ne_of_gt hqpos
    have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
    let tail : ℕ → Set ℂ := fun n =>
      (Metric.closedBall 0 (n + 1 : ℕ))ᶜ
    let referenceTail : ℕ → Set ℂ := fun n => (Metric.closedBall 0 n)ᶜ
    let cutoffTail : ℕ → ℝ → Ω → ℝ≥0∞ := fun n r ω =>
      regularizedGMC P Xc γ r ω (tail n)
    have htailSubset (n : ℕ) : tail n ⊆ referenceTail n := by
      intro x hx
      have hlarge : n + 1 < ‖x‖ := by
        have hnot : ¬ ‖x‖ ≤ (n + 1 : ℕ) := by
          simpa [tail, Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff] using hx
        have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by
          norm_num
        have hnot' : ¬ ‖x‖ ≤ n + 1 := by simpa using hnot
        exact lt_of_not_ge hnot'
      have hlarge' : n < ‖x‖ := by linarith
      simpa [referenceTail, Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff] using
        (not_le_of_gt hlarge')
    have hcutMeas (n : ℕ) (r : ℝ) : Measurable (cutoffTail n r) := by
      exact (Measure.measurable_coe
        ((Metric.isClosed_closedBall (x := (0 : ℂ))
          (ε := ((n + 1 : ℕ) : ℝ))).measurableSet.compl)).comp
          (regularizedGMC_measurable P X hX Xc hXc γ r)
    have hcutExp (n : ℕ) (r : ℝ) :
        ∫⁻ ω, cutoffTail n r ω ∂P = gmcReferenceMeasure (tail n) := by
      exact regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r (tail n)
        ((Metric.isClosed_closedBall (x := (0 : ℂ))
          (ε := ((n + 1 : ℕ) : ℝ))).measurableSet.compl)
    have hrefReference : Tendsto (fun n => gmcReferenceMeasure (referenceTail n))
        atTop (𝓝 0) := by
      exact gmcReferenceMeasure_compl_closedBall_tendsto_zero
    have hprobCore (n : ℕ) : Tendsto
        (fun r : ℝ => P {ω | ε / 3 ≤ ‖
          (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
          (∫ x, cutoffTest f (n + 1) x ∂N ω)‖}) atTop (𝓝 0) := by
      let fc := cutoffTest f (n + 1)
      have hfc : HasCompactSupport fc := cutoffTest_hasCompactSupport f _
      have hMlim := hM.2.2.2 fc hfc (Set.subset_univ _)
      have hcut : ∀ r : ℝ,
          (fun ω => regularizedLogChaosTestMass P Set.univ
            (fun x => normPlus x ^ (-4 : ℝ))
            (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ r ω fc) =ᵐ[P]
            fun ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω := by
        intro r
        exact Filter.Eventually.of_forall fun ω =>
          circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r ω fc
      have hcoreM : TendstoInMeasure P
          (fun r ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω) atTop
          (fun ω => ∫ x, fc x ∂M ω) := by
        exact TendstoInMeasure.congr hcut
          (Filter.Eventually.of_forall fun _ => rfl) hMlim
      have hcoreN : TendstoInMeasure P
          (fun r ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω) atTop
          (fun ω => ∫ x, fc x ∂N ω) :=
        tendstoInMeasure_integral_after_ae_measure_change
          (fun r ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω) M N fc hNM hcoreM
      simpa [fc, norm_sub_rev] using (tendstoInMeasure_iff_norm.mp hcoreN (ε / 3) (by positivity))
    have hboundError (n : ℕ) (r : ℝ) :
        P {ω | ε / 3 ≤ ‖
          (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
          (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q := by
      have hIncl : ∀ᵐ ω ∂P,
          ω ∈ {ω | ε / 3 ≤ ‖
              (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
              (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖} →
          ω ∈ {ω | q ≤ cutoffTail n r ω} := by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfinite hω
        have herr := @circleIntegral_cutoff_error_le
          (regularizedGMC P Xc γ r ω) hfinite f (n + 1)
        have hreal : ε / (3 * B) ≤ (cutoffTail n r ω).toReal := by
          have hlarge : ε / 3 ≤ ‖f‖ * (cutoffTail n r ω).toReal := by
            bound
          apply (div_le_iff₀ (by positivity)).2
          dsimp [B]
          have ht : 0 ≤ (cutoffTail n r ω).toReal := ENNReal.toReal_nonneg
          linarith only [hlarge, ht]
        have htailtop : cutoffTail n r ω ≠ ∞ := by
          finiteness
        exact (ENNReal.ofReal_le_iff_le_toReal htailtop).2 hreal
      refine le_trans (measure_mono_ae hIncl) ?_
      refine le_trans (meas_ge_le_lintegral_div (hcutMeas n r).aemeasurable hq0 hqtop) ?_
      rw [hcutExp]
      apply ENNReal.div_le_div_right
      exact measure_mono (htailSubset n)
    have hboundLimitError (n : ℕ) :
        P {ω | ε / 3 ≤ ‖
          (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q := by
      have hNtail' : ∫⁻ ω, N ω (tail n) ∂P ≤
          gmcReferenceMeasure (referenceTail n) := by
        simpa [tail, referenceTail, Nat.cast_add, Nat.cast_one] using hNtail n
      have hIncl : ∀ᵐ ω ∂P,
          ω ∈ {ω | ε / 3 ≤ ‖
              (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖} →
          ω ∈ {ω | q ≤ N ω (tail n)} := by
        filter_upwards [] with ω
        intro hω
        have herr := @circleIntegral_cutoff_error_le (N ω) (hNfinite ω) f (n + 1)
        have herr' : ‖(∫ x, cutoffTest f (n + 1) x ∂N ω) -
            (∫ x, f x ∂N ω)‖ ≤ ‖f‖ * (N ω (tail n)).toReal := by
          simpa [norm_sub_rev, tail, Nat.cast_add, Nat.cast_one] using herr
        have hreal : ε / (3 * B) ≤ (N ω (tail n)).toReal := by
          have hlarge : ε / 3 ≤ ‖f‖ * (N ω (tail n)).toReal := by
            bound
          apply (div_le_iff₀ (by positivity)).2
          dsimp [B]
          have ht : 0 ≤ (N ω (tail n)).toReal := ENNReal.toReal_nonneg
          linarith only [hlarge, ht]
        exact (ENNReal.ofReal_le_iff_le_toReal
          (measure_ne_top _ _)).2 hreal
      refine le_trans (measure_mono_ae hIncl) ?_
      trans (∫⁻ ω, N ω (tail n) ∂P) / q
      · exact meas_ge_le_lintegral_div
          ((Measure.measurable_coe
            (Metric.isClosed_closedBall
             ).measurableSet.compl).comp
            hNmeas).aemeasurable hq0 hqtop
      gcongr
    have hEventBound (n : ℕ) (r : ℝ) :
        P {ω | ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖} ≤
          gmcReferenceMeasure (referenceTail n) / q +
            P {ω | ε / 3 ≤ ‖
              (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
              (∫ x, cutoffTest f (n + 1) x ∂N ω)‖} +
            gmcReferenceMeasure (referenceTail n) / q := by
      let E₁ : Set Ω := {ω | ε / 3 ≤ ‖
        (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
        (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖}
      let E₂ : Set Ω := {ω | ε / 3 ≤ ‖
        (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
        (∫ x, cutoffTest f (n + 1) x ∂N ω)‖}
      let E₃ : Set Ω := {ω | ε / 3 ≤ ‖
        (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖}
      have hsubset :
          {ω | ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖} ⊆
            E₁ ∪ (E₂ ∪ E₃) := by
        intro ω hω
        by_contra hnot
        have hnot₁ : ω ∉ E₁ := fun h => hnot (Or.inl h)
        have hnot₂ : ω ∉ E₂ := fun h => hnot (Or.inr (Or.inl h))
        have hnot₃ : ω ∉ E₃ := fun h => hnot (Or.inr (Or.inr h))
        have h₁ : ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖ < ε / 3 :=
          lt_of_not_ge (by assumption)
        have h₂ : ‖
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂N ω)‖ < ε / 3 := by
          exact lt_of_not_ge (by assumption)
        have h₃ : ‖
            (∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖ < ε / 3 :=
          lt_of_not_ge (by assumption)
        have htriangle :
            ‖(∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖ ≤
              ‖(∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂N ω)‖ +
              ‖(∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω)‖ := by
          calc
            _ = ‖((∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)) +
                  ((∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                    (∫ x, cutoffTest f (n + 1) x ∂N ω)) +
                  ((∫ x, cutoffTest f (n + 1) x ∂N ω) -
                    (∫ x, f x ∂N ω))‖ := by ring
            _ ≤ _ := by
              exact le_trans (norm_add_le
                (((∫ x, f x ∂regularizedGMC P Xc γ r ω) -
                  (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω)) +
                  ((∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
                    (∫ x, cutoffTest f (n + 1) x ∂N ω)))
                ((∫ x, cutoffTest f (n + 1) x ∂N ω) - (∫ x, f x ∂N ω))) (add_le_add
                (norm_add_le
                  _
                  _)
                (le_refl _))
        have hmain : ε ≤ ‖
            (∫ x, f x ∂regularizedGMC P Xc γ r ω) - (∫ x, f x ∂N ω)‖ := by
          assumption
        exact (not_lt_of_ge hmain) (lt_of_le_of_lt htriangle (by linarith))
      have hmeasE (s t : Set Ω) : P (s ∪ t) ≤ P s + P t := measure_union_le _ _
      refine le_trans (measure_mono hsubset) ?_
      refine le_trans (hmeasE _ _) ?_
      trans P E₁ + P E₂ + P E₃
      · calc
          _ ≤ P E₁ + (P E₂ + P E₃) :=
            add_le_add (le_refl _) (hmeasE E₂ E₃)
          _ = P E₁ + P E₂ + P E₃ := by ac_rfl
      grw [hboundError n r, hboundLimitError n]
    have hCoreTend (n : ℕ) : Tendsto (fun r : ℝ => P {ω | ε / 3 ≤ ‖
          (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
          (∫ x, cutoffTest f (n + 1) x ∂N ω)‖}) atTop (𝓝 0) :=
      hprobCore n
    have hTailDiv : Tendsto (fun n => gmcReferenceMeasure (referenceTail n) / q)
        atTop (𝓝 0) := by
      have ht := ENNReal.Tendsto.div_const hrefReference (Or.inr hq0)
      simpa using ht
    have hSum (n : ℕ) :
        Tendsto (fun r : ℝ => gmcReferenceMeasure (referenceTail n) / q +
          P {ω | ε / 3 ≤ ‖
            (∫ x, cutoffTest f (n + 1) x ∂regularizedGMC P Xc γ r ω) -
            (∫ x, cutoffTest f (n + 1) x ∂N ω)‖} +
          gmcReferenceMeasure (referenceTail n) / q) atTop
          (𝓝 (gmcReferenceMeasure (referenceTail n) / q + 0 +
            gmcReferenceMeasure (referenceTail n) / q)) := by
      exact (tendsto_const_nhds.add (hCoreTend n)).add tendsto_const_nhds
    have hSumZero : Tendsto
        (fun n => gmcReferenceMeasure (referenceTail n) / q + 0 +
          gmcReferenceMeasure (referenceTail n) / q)
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
      have h := (hTailDiv.add hzero).add hTailDiv
      simpa using h
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    have hδnhds : Set.Iio δ ∈ 𝓝 0 :=
      ENNReal.nhds_zero_basis.mem_iff.mpr ⟨δ, hδ, Set.Subset.rfl⟩
    have hsmallEvent := hSumZero.eventually hδnhds
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hsmallEvent
    have hn' : gmcReferenceMeasure (referenceTail n) / q + 0 +
        gmcReferenceMeasure (referenceTail n) / q < δ := hn n (Nat.le_refl n)
    have hcoreEvent := hSum n
    have heventually := hcoreEvent.eventually (Iio_mem_nhds hn')
    filter_upwards [heventually] with r hr
    exact le_of_lt (lt_of_le_of_lt (hEventBound n r) hr)
  refine ⟨N, hNfinite, ⟨hNfinite, ⟨Xc, hXc, hGlobal⟩⟩, hNM⟩

end DOZZ.Proofs

end

end
