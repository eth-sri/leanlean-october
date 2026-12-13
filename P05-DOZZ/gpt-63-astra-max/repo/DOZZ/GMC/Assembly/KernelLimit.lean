/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.BarrierCauchyMass

@[expose] public noncomputable section

section

/-! Omitted coarse barriers of two separated roots for one admissible regularization: self-compatibility, a charge-uniform double-root barrier tail, and truncation of the growing barrier at a fixed level. -/

/-! ### Self-compatibility

An admissible logarithmic regularization is compatible with itself, so the mixed-family
barrier estimates apply to one regularization with independently varying cutoffs. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Every admissible regularization is compatible with itself. -/
theorem isCompatibleAdmissibleRegularizations_self
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) :
    IsCompatibleAdmissibleRegularizations P U ε₀ ε₀ Y Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n q hq
    simpa using hY.gaussian n _
      (fun i => ⟨(hq i).1, (hq i).2.trans (min_le_left _ _)⟩)
  · intro K hK hKU
    obtain ⟨C, hC, hcov⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hmix⟩ := hY.coarseMixedBound K hK hKU
    grind
  · intro K _ _ s _ η hη
    exact ⟨1, one_pos, fun ε δ' _ _ _ _ x _ y _ _ => by simp [hη]⟩
  · intro K _ _ k _ η hη
    exact ⟨1, one_pos, fun ε _ _ x _ y _ => by simp [hη]⟩

end DOZZ.Assembly

/-! ### Charge-uniform double-root tail

Omitted coarse barriers for two separated Wick roots of one admissible regularization.

The threshold on the coarse scale is linear in the charge, so the estimate is uniform when the
charge ranges over a compact interval below the barrier slope. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Two separated Wick roots of one admissible regularization: the first root's coarse barrier at
scale `k` fails with exponentially small weight. The constant `C` depends only on the
regularization and the compact chart, and the scale condition is explicit in the charge. -/
theorem admissible_separated_double_root_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, C < k → Real.exp (-k) ≤ ε₀ →
      ∀ x ∈ K, ∀ y ∈ K, ∀ L : ℝ, 0 < ‖x - y‖ → Real.log (1 / ‖x - y‖) ≤ L →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ Real.exp (-k) → 0 < δ → δ ≤ ε₀ →
      ∀ g a : ℝ, 0 < g → g < a → g * (|L| + 2 * C) ≤ (a - g) * k / 2 →
      ∫⁻ ω, admissibleLogWickWeight P Y g ε x ω * admissibleLogWickWeight P Y g δ y ω *
          Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x}
            (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
        ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) *
          ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
  obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
  obtain ⟨Cm, hCm, hmix⟩ := hY.coarseMixedBound K hK hKU
  obtain ⟨Cc, hCc, hcov⟩ := hY.covarianceBound K hK hKU
  refine ⟨max Cv (max Cm Cc), le_max_of_le_left hCv, ?_⟩
  intro k hkC hkcut x hx y hy L hxy hL ε δ hε hεk hδ hδcut g a hg hga hgap
  set C := max Cv (max Cm Cc) with hCdef
  have hCv' : Cv ≤ C := le_max_left _ _
  have hCm' : Cm ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc' : Cc ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 ≤ C := le_trans hCv hCv'
  have hεcut : ε ≤ ε₀ := hεk.trans hkcut
  have hkpos : 0 < (k : ℝ) := lt_of_le_of_lt hC0 hkC
  let q : Fin 3 → ℝ × ℂ := fun i =>
    if i = 0 then (Real.exp (-k), x) else if i = 1 then (ε, x) else (δ, y)
  let V : Ω → Fin 3 → ℝ := fun ω i => Y ω (q i).1 (q i).2
  have hV : IsCenteredJointlyGaussian P V := by
    apply hY.gaussian 3 q
    intro i
    fin_cases i
    · grind
    · exact ⟨hε, hεcut⟩
    · exact ⟨hδ, hδcut⟩
  have hV0 : (V · 0) = fun ω => Y ω (Real.exp (-k)) x := by
    funext ω; simp [V, q]
  have hV1 : (V · 1) = (Y · ε x) := by
    funext ω; simp [V, q]
  have hV2 : (V · 2) = (Y · δ y) := by
    funext ω; simp [V, q]
  -- covariance estimates for the three coordinates
  have hvarV : |gaussianVariance P (fun ω => V ω 0) - (k : ℝ)| ≤ C := by
    exact (hvar k hkcut x hx).trans hCv'
  have hcov01 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) ≤ (k : ℝ) + C := by
    rw [hV0, hV1]
    have h := (abs_le.mp ((hmix k hkcut ε hε hεk x hx).trans hCm')).2
    linarith
  have hlogmax (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      Real.log (1 / max ‖x - y‖ (max u v)) ≤ L := by
    have hρpos : 0 < max ‖x - y‖ (max u v) := lt_of_lt_of_le hxy (le_max_left _ _)
    have harg : 1 / max ‖x - y‖ (max u v) ≤ 1 / ‖x - y‖ :=
      one_div_le_one_div_of_le hxy (le_max_left _ _)
    have _ := hu; have _ := hv
    exact (Real.log_le_log (one_div_pos.mpr hρpos) harg).trans hL
  have hcov02 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) ≤ L + C := by
    rw [hV0, hV2]
    have h := (abs_le.mp ((hcov _ δ (Real.exp_pos _) hkcut hδ hδcut
      x hx y hy).trans hCc')).2
    have hl := hlogmax (Real.exp (-(k : ℝ))) δ (Real.exp_pos _) hδ
    linarith
  have hcov12 : gaussianCovariance P (fun ω => V ω 1) (fun ω => V ω 2) ≤ L + C := by
    rw [hV1, hV2]
    have h := (abs_le.mp ((hcov ε δ hε hεcut hδ hδcut x hx y hy).trans hCc')).2
    have hl := hlogmax ε δ hε hδ
    linarith
  -- the two-root tilt identity and the tilted Gaussian tail
  let B : Ω → ℝ≥0∞ := fun ω =>
    Set.indicator {ω | a * k < V ω 0} (fun _ => 1) ω
  have hident := finite_gaussian_two_root_wick_tilt_integral_identity P V 1 2
    (by decide) g B
  let tilt : Fin 3 → ℝ := twoRootTilt 1 2 g
  have hmUpper : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω j) * tilt j) ≤ g * (k : ℝ) + g * (|L| + 2 * C) := by
    conv_lhs => equals g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) +
      g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) =>
      simp [Fin.sum_univ_three, tilt, twoRootTilt]
      ring
    have h1 := mul_le_mul_of_nonneg_left hcov01 hg.le
    have h2 := mul_le_mul_of_nonneg_left hcov02 hg.le
    have hLabs : L ≤ |L| := le_abs_self L
    have h3 : g * L ≤ g * |L| := mul_le_mul_of_nonneg_left hLabs hg.le
    linarith only [h1, h2, h3]
  have hgapStrict : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω j) * tilt j) < a * (k : ℝ) := by
    have hpos : 0 < (a - g) * k / 2 := by
      have := sub_pos.mpr hga
      positivity
    linarith only [hmUpper, hgap, hpos]
  have hvpos : 0 < gaussianVariance P (fun ω => V ω 0) := by
    have h := (abs_le.mp hvarV).1
    linarith
  have hvle : gaussianVariance P (fun ω => V ω 0) ≤ 2 * (k : ℝ) := by
    have h := (abs_le.mp hvarV).2
    linarith
  have htail := finite_gaussian_tilt_barrier_tail_bound P V hV tilt 0 (a * (k : ℝ))
    hgapStrict hvpos
  have hrate := gaussian_barrier_tail_rate a g _
    _
    _ _ hga hkpos hgap hmUpper hvpos hvle
  have htilted : ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ i, twoRootTilt 1 2 g i * V ω i) -
          (∑ i, ∑ j, twoRootTilt 1 2 g i *
            gaussianCovariance P (fun ω => V ω i) (fun ω => V ω j) *
            twoRootTilt 1 2 g j) / 2)) * B ω ∂P ≤
      ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
    refine le_trans htail ?_
    apply ENNReal.ofReal_le_ofReal
    simpa using hrate
  conv_lhs => equals ∫⁻ ω, ENNReal.ofReal (Real.exp
      (g * V ω 1 - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω 1))) *
    ENNReal.ofReal (Real.exp
      (g * V ω 2 - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω 2))) * B ω ∂P =>
    rw [hV1, hV2]
    rfl
  rw [hident]
  gcongr

end DOZZ.Assembly

/-! ### Truncating the growing barrier

Truncating the growing barrier at a fixed coarse level costs only the omitted barriers.

For two separated roots the omitted barriers have an exponentially small total weight, with a
threshold that is uniform for charges in a compact interval below the barrier slope. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Some coarse barrier strictly above level `m` and at most `r` fails at the point `x`. -/
def omittedBarrierEvent {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (m : ℕ) (r : ℝ)
    (x : ℂ) : Set Ω :=
  {ω | ∃ k : ℕ, m < k ∧ (k : ℝ) ≤ r ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x}

/-- The growing barrier through level `r` holds whenever the level-`m` barrier holds and no
omitted barrier between `m` and `r` fails. -/
theorem mem_admissibleGrowingBarrierSet_of_not_omitted
    {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ m : ℕ) (r : ℝ) (ω : Ω) (x : ℂ)
    (hm : (ω, x) ∈ admissibleGrowingBarrierSet Y a k₀ m)
    (hno : ω ∉ omittedBarrierEvent Y a m r x) :
    (ω, x) ∈ admissibleGrowingBarrierSet Y a k₀ r := by
  intro k hk₀ hkr
  by_cases hkm : k ≤ m
  · exact hm k hk₀ (by exact_mod_cast hkm)
  · by_contra hbad
    exact hno ⟨k, Nat.lt_of_not_le hkm, hkr, lt_of_not_ge hbad⟩

/-- Pointwise comparison of barrier indicators at two roots. -/
theorem barrier_indicator_pair_le
    {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ m : ℕ) (r s : ℝ) (ω : Ω) (x y : ℂ) :
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ m) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => 1) (ω, y) ≤
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ s) (fun _ => 1) (ω, y) +
        Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => 1) ω +
        Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases hmx : (ω, x) ∈ admissibleGrowingBarrierSet Y a k₀ m
  · by_cases hmy : (ω, y) ∈ admissibleGrowingBarrierSet Y a k₀ m
    · rw [Set.indicator_of_mem hmx, Set.indicator_of_mem hmy, one_mul]
      by_cases hox : ω ∈ omittedBarrierEvent Y a m r x
      · rw [Set.indicator_of_mem hox]
        exact le_trans le_add_self le_self_add
      · by_cases hoy : ω ∈ omittedBarrierEvent Y a m s y
        · rw [Set.indicator_of_mem hoy]
          exact le_add_self
        · rw [Set.indicator_of_mem (mem_admissibleGrowingBarrierSet_of_not_omitted Y a k₀ m r ω x hmx hox), Set.indicator_of_mem (mem_admissibleGrowingBarrierSet_of_not_omitted Y a k₀ m s ω y hmy hoy), one_mul]
          exact le_trans le_self_add le_self_add
    · simp [Set.indicator_of_notMem hmy]
  · simp [Set.indicator_of_notMem hmx]

/-- The Wick weight is measurable in the sample at each fixed point. -/
theorem admissibleLogWickWeight_measurable_sample
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) (x : ℂ) :
    Measurable (fun ω => admissibleLogWickWeight P Y g ε x ω) := by
  have hfield : Measurable (fun ω => Y ω ε x) :=
    (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const)
  unfold admissibleLogWickWeight
  fun_prop

/-- The coarse field at a fixed point is measurable in the sample. -/
theorem admissible_field_measurable_sample
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (ε : ℝ) (x : ℂ) :
    Measurable (fun ω => Y ω ε x) :=
  (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const)

/-- Countable union bound for the omitted barriers at one root. -/
theorem lintegral_wick_pair_omitted_le_tsum
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (w : Ω → ℝ≥0∞) (hw : Measurable w) (a : ℝ) (m : ℕ) (r : ℝ) (x : ℂ) :
    ∫⁻ ω, w ω * Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => 1) ω ∂P ≤
      ∑' k : ℕ, Set.indicator {k : ℕ | m < k ∧ k ≤ r}
        (fun k => ∫⁻ ω, w ω * Set.indicator
          {ω | a * k < Y ω (Real.exp (-k)) x} (fun _ => 1) ω ∂P) k := by
  classical
  let bad : ℕ → Ω → Prop := fun k ω =>
    m < k ∧ k ≤ r ∧ a * k < Y ω (Real.exp (-k)) x
  have hset (k : ℕ) : MeasurableSet {ω | bad k ω} := by
    have hlt : MeasurableSet {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x} :=
      measurableSet_lt measurable_const
        (admissible_field_measurable_sample P U dens ε₀ Y hY _ x)
    by_cases hk : m < k ∧ k ≤ r
    · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
        ext ω; simp [bad, hk]
      measurability
    · have hEq : {ω | bad k ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
      measurability
  have hmeas (k : ℕ) : AEMeasurable (fun ω => w ω *
      Set.indicator {ω | bad k ω} (fun _ => 1) ω) P :=
    (hw.mul (measurable_const.indicator (hset k))).aemeasurable
  have hbound := lintegral_mul_indicator_exists_le_tsum P w bad hmeas
  rw [show {ω | ∃ k, bad k ω} = omittedBarrierEvent Y a m r x by
    ext ω; simp [bad, omittedBarrierEvent]] at hbound
  refine hbound.trans (le_of_eq (tsum_congr fun k => ?_))
  by_cases hk : m < k ∧ k ≤ r
  · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
      ext ω; simp [bad, hk]
    simp_all
  · have hEq : {ω | bad k ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
    simp_all

/-- Reindex a tail sum supported strictly above `m`. -/
theorem tsum_indicator_gt_le_tsum_nat_add (m : ℕ) (T f : ℕ → ℝ≥0∞) (S : Set ℕ)
    (hS : S ⊆ {k | m < k}) (hT : ∀ k ∈ S, T k ≤ f k) :
    ∑' k : ℕ, Set.indicator S T k ≤ ∑' j : ℕ, f (j + (m + 1)) := by
  classical
  have hle : ∀ k, Set.indicator S T k ≤ Set.indicator {k | m < k} f k := by
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hS hk)]
      exact hT k hk
    · rw [Set.indicator_of_notMem hk]
      exact zero_le
  refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
  have hinj : Function.Injective (· + (m + 1)) := fun i j h => by
    simpa using h
  rw [← hinj.tsum_eq (by
    intro k hk
    have hkm : m < k := by
      by_contra h
      exact hk (Set.indicator_of_notMem h f)
    exact ⟨k - (m + 1), by grind⟩)]
  apply tsum_congr
  intro j
  rw [Set.indicator_of_mem (show j + (m + 1) ∈ {k : ℕ | m < k} from
    show m < j + (m + 1) by omega)]

/-- Truncating the growing barrier of a separated root pair at level `m` costs at most the
summed omitted-barrier tails. The constant depends only on the regularization and chart. -/
theorem finiteBarrierPairKernel_le_growing_add_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₀ m : ℕ, C < m → Real.exp (-m) ≤ ε₀ →
      ∀ r s : ℝ, m ≤ r → m ≤ s →
      ∀ x ∈ K, ∀ y ∈ K, ∀ L : ℝ, 0 < ‖x - y‖ → Real.log (1 / ‖x - y‖) ≤ L →
      ∀ g a : ℝ, 0 < g → g < a → g * (|L| + 2 * C) ≤ (a - g) * m / 2 →
      compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) x y true true ≤
        compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
            true true +
          2 * (ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) *
            ∑' j : ℕ, ENNReal.ofReal
              (Real.exp (-((a - g) ^ 2 * ((j + (m + 1) : ℕ) : ℝ) / 16)))) := by
  classical
  obtain ⟨C, hC, htail⟩ := admissible_separated_double_root_tail_uniform P U dens ε₀ Y hY K hK hKU
  refine ⟨C, hC, ?_⟩
  intro k₀ m hmC hmcut r s hmr hms x hx y hy L hxy hL g a hg hga hgap
  let Wx : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-r)) x ω
  let Wy : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-s)) y ω
  have hWx : Measurable Wx := admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x
  have hWy : Measurable Wy := admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ y
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (g ^ 2 * (L + C)))
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16)))
  -- monotonicity of the scale conditions above `m`
  have hscale (k : ℕ) (hk : m < k) :
      C < k ∧ Real.exp (-k) ≤ ε₀ ∧
        g * (|L| + 2 * C) ≤ (a - g) * k / 2 := by
    have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk.le
    refine ⟨lt_of_lt_of_le hmC hkm, le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut, ?_⟩
    have hag : 0 ≤ a - g := (sub_pos.mpr hga).le
    linarith only [hgap, mul_le_mul_of_nonneg_left hkm hag]
  have hlogyx : Real.log (1 / ‖y - x‖) ≤ L := by rwa [norm_sub_rev]
  have hxy' : 0 < ‖y - x‖ := by rwa [norm_sub_rev]
  -- the omitted-barrier sums at both roots
  have hfirst : ∫⁻ ω, Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      c * ∑' j : ℕ, f (j + (m + 1)) := by
    refine (lintegral_wick_pair_omitted_le_tsum P U dens ε₀ Y hY (fun ω => Wx ω * Wy ω)
      (hWx.mul hWy) a m r x).trans ?_
    have hT := tsum_indicator_gt_le_tsum_nat_add m
      (fun k => ∫⁻ ω, Wx ω * Wy ω * Set.indicator
        {ω | a * k < Y ω (Real.exp (-k)) x} (fun _ => 1) ω ∂P)
      (c * f ·) {k : ℕ | m < k ∧ k ≤ r} (fun k hk => hk.1) (by
        intro k hk
        obtain ⟨hkC, hkcut, hkgap⟩ := hscale k hk.1
        have hrk : Real.exp (-r) ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith [hk.2])
        have hscut : Real.exp (-s) ≤ ε₀ :=
          le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut
        bound)
    refine hT.trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left]
  have hsecond : ∫⁻ ω, Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => 1) ω ∂P ≤
      c * ∑' j : ℕ, f (j + (m + 1)) := by
    refine (lintegral_wick_pair_omitted_le_tsum P U dens ε₀ Y hY (fun ω => Wx ω * Wy ω)
      (hWx.mul hWy) a m s y).trans ?_
    have hT := tsum_indicator_gt_le_tsum_nat_add m
      (fun k => ∫⁻ ω, Wx ω * Wy ω * Set.indicator
        {ω | a * k < Y ω (Real.exp (-k)) y} (fun _ => 1) ω ∂P)
      (c * f ·) {k : ℕ | m < k ∧ k ≤ s} (fun k hk => hk.1) (by
        intro k hk
        obtain ⟨hkC, hkcut, hkgap⟩ := hscale k hk.1
        have hsk : Real.exp (-s) ≤ Real.exp (-k) := Real.exp_le_exp.mpr (by linarith [hk.2])
        have hrcut : Real.exp (-r) ≤ ε₀ :=
          le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut
        have h := htail k hkC hkcut y hy x hx L hxy' hlogyx _ _
          (Real.exp_pos _) hsk (Real.exp_pos _) hrcut g a hg hga hkgap
        refine le_of_eq_of_le ?_ h
        apply lintegral_congr
        intro ω
        ring)
    refine hT.trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left]
  -- assemble
  have hpoint (ω : Ω) :
      admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
          admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
            (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
            (fun _ => (1 : ℝ≥0∞)) (ω, y) ≤
        admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
            admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
              (fun _ => (1 : ℝ≥0∞)) (ω, x) *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
              (fun _ => (1 : ℝ≥0∞)) (ω, y) +
          Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m r x)
            (fun _ => 1) ω +
          Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m s y)
            (fun _ => 1) ω := by
    have h := barrier_indicator_pair_le Y a k₀ m r s ω x y
    simp only [ite_self, Wx, Wy]
    refine le_of_eq_of_le (b := admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
        admissibleLogWickWeight P Y g (Real.exp (-s)) y ω *
      (Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
        (fun _ => (1 : ℝ≥0∞)) (ω, x) *
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
        (fun _ => (1 : ℝ≥0∞)) (ω, y))) ?_ ?_
    · ring
    refine le_of_le_of_eq (mul_le_mul_right h _) ?_
    ring
  have hoMeas (t : ℝ) (z : ℂ) : MeasurableSet (omittedBarrierEvent Y a m t z) := by
    conv => rhs; equals ⋃ k : ℕ, {ω | m < k ∧ k ≤ t ∧ a * k < Y ω (Real.exp (-k)) z} =>
      ext ω; simp [omittedBarrierEvent]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : m < k ∧ k ≤ t
    · have hEq' : {ω | m < k ∧ k ≤ t ∧ a * k < Y ω (Real.exp (-k)) z} =
          {ω | a * k < Y ω (Real.exp (-k)) z} := by
        ext ω; simp [hk]
      exact hEq' ▸ measurableSet_lt measurable_const
        (admissible_field_measurable_sample P U dens ε₀ Y hY _ z)
    · have hEq' : {ω | m < k ∧ k ≤ t ∧ a * k < Y ω (Real.exp (-k)) z} =
          ∅ := Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
      exact hEq' ▸ MeasurableSet.empty
  have hthird : Measurable (fun ω => Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m s y) (fun _ => (1 : ℝ≥0∞)) ω) :=
    (hWx.mul hWy).mul (measurable_const.indicator (hoMeas s y))
  have hsecondMeas : Measurable (fun ω => Wx ω * Wy ω *
      Set.indicator (omittedBarrierEvent Y a m r x) (fun _ => (1 : ℝ≥0∞)) ω) :=
    (hWx.mul hWy).mul (measurable_const.indicator (hoMeas r x))
  trans compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
      true true +
    ∫⁻ ω, Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m r x)
      (fun _ => (1 : ℝ≥0∞)) ω ∂P +
    ∫⁻ ω, Wx ω * Wy ω * Set.indicator (omittedBarrierEvent Y a m s y)
      (fun _ => (1 : ℝ≥0∞)) ω ∂P
  · refine le_of_le_of_eq (lintegral_mono hpoint) ?_
    rw [lintegral_add_right _ hthird, lintegral_add_right _ hsecondMeas]
    rfl
  refine le_of_le_of_eq (b := compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
      true true +
    c * ∑' j : ℕ, f (j + (m + 1)) + c * ∑' j : ℕ, f (j + (m + 1))) ?_ ?_
  · gcongr
  ring

end DOZZ.Assembly

end

section

/-! Finite-barrier two-root kernels as tilted Gaussian rectangle probabilities, their uniform off-diagonal convergence, and the off-diagonal uniform Cauchy property of the growing-barrier kernels. -/

/-! ### Finite-barrier kernels

The finite-barrier two-root kernel as a tilted Gaussian rectangle probability.

The coarse barrier coordinates at the two roots between levels `k₀` and `m` are indexed by a
`Fin` type. In this form the uniform off-diagonal convergence of the compatible finite kernels
applies, uniformly for bounded charges. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- An admissible regularization is jointly Gaussian along any finite family of admissible
cutoffs and points, indexed by an arbitrary finite type. -/
theorem admissible_isCenteredJointlyGaussian_fintype
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    {ι : Type*} [Fintype ι] (q : ι → ℝ × ℂ) (hq : ∀ i, 0 < (q i).1 ∧ (q i).1 ≤ ε₀) :
    IsCenteredJointlyGaussian P (fun ω i => Y ω (q i).1 (q i).2) := by
  let e := Fintype.equivFin ι
  simpa using centeredJointlyGaussian_reindex P e _ (hY.gaussian (Fintype.card ι) (fun j => q (e.symm j)) (fun j => hq _))

/-- Number of coarse barrier coordinates for two roots between levels `k₀` and `m`. -/
def pairCoarseCount (k₀ m : ℕ) : ℕ := (m + 1 - k₀) * 2

/-- The integer scale of a coarse barrier coordinate. -/
def pairCoarseScale (k₀ m : ℕ) (i : Fin (pairCoarseCount k₀ m)) : ℕ :=
  k₀ + ((finProdFinEquiv.symm i).1 : ℕ)

/-- The root carrying a coarse barrier coordinate. -/
def pairCoarseCenter (k₀ m : ℕ) (p : ℂ × ℂ) (i : Fin (pairCoarseCount k₀ m)) : ℂ :=
  if (finProdFinEquiv.symm i).2 = 0 then p.1 else p.2

theorem pairCoarseScale_ge (k₀ m : ℕ) (i : Fin (pairCoarseCount k₀ m)) :
    k₀ ≤ pairCoarseScale k₀ m i := Nat.le_add_right _ _

theorem pairCoarseScale_le (k₀ m : ℕ) (i : Fin (pairCoarseCount k₀ m)) :
    pairCoarseScale k₀ m i ≤ m := by
  unfold pairCoarseScale
  omega

theorem pairCoarseCenter_mem (k₀ m : ℕ) (p : ℂ × ℂ) (K : Set ℂ) (hp : p ∈ K ×ˢ K)
    (i : Fin (pairCoarseCount k₀ m)) : pairCoarseCenter k₀ m p i ∈ K := by
  unfold pairCoarseCenter
  split_ifs
  · exact hp.1
  · exact hp.2

/-- The level-`m` barrier at both roots is the finite coarse rectangle. -/
theorem pair_barrier_iff {Ω : Type*} (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ m : ℕ) (ω : Ω)
    (p : ℂ × ℂ) :
    ((ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ m ∧
        (ω, p.2) ∈ admissibleGrowingBarrierSet Y a k₀ m) ↔
      ∀ i, Y ω (Real.exp (-pairCoarseScale k₀ m i)) (pairCoarseCenter k₀ m p i) ≤
        a * pairCoarseScale k₀ m i := by
  constructor
  · rintro ⟨hx, hy⟩ i
    have hge := pairCoarseScale_ge k₀ m i
    have hle : (pairCoarseScale k₀ m i : ℝ) ≤ m := by
      exact_mod_cast pairCoarseScale_le k₀ m i
    unfold pairCoarseCenter
    split_ifs
    · exact hx _ hge hle
    · exact hy _ hge hle
  · intro h
    have hcoord (k : ℕ) (hk₀ : k₀ ≤ k) (hkm : (k : ℝ) ≤ m) (c : Fin 2) :
        Y ω (Real.exp (-k)) (if c = 0 then p.1 else p.2) ≤ a * k := by
      have hkm' : k ≤ m := by exact_mod_cast hkm
      have hlt : k - k₀ < m + 1 - k₀ := by omega
      let i := finProdFinEquiv (⟨k - k₀, hlt⟩, c)
      have hi := h i
      have hsymm : finProdFinEquiv.symm i = (⟨k - k₀, hlt⟩, c) := by
        simp [i]
      have hscale : pairCoarseScale k₀ m i = k := by
        unfold pairCoarseScale
        simp [hsymm]
        omega
      rw [hscale] at hi
      convert hi using 2
      symm
      unfold pairCoarseCenter
      rw [hsymm]
    refine ⟨fun k hk₀ hkm => ?_, fun k hk₀ hkm => ?_⟩
    · exact hcoord k hk₀ hkm 0
    · exact hcoord k hk₀ hkm 1

/-- The rectangle indicator of a measurable finite family is measurable. -/
theorem gaussianRectangleIndicator_measurable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Z : Ω → ι → ℝ) (hZ : ∀ i, Measurable (fun ω => Z ω i)) (b c : ι → ℝ) :
    Measurable (gaussianRectangleIndicator Z b c) := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  have hEq : {ω | ∀ i, Z ω i + c i ≤ b i} = ⋂ i, {ω | Z ω i + c i ≤ b i} := by
    ext ω; simp
  exact hEq ▸ MeasurableSet.iInter fun i =>
    measurableSet_le ((hZ i).add measurable_const) measurable_const

/-- The finite-barrier kernel of two roots is the Wick covariance factor times a shifted Gaussian
rectangle probability. -/
theorem finiteBarrierPairKernel_eq_rectangle
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (g a : ℝ) (k₀ m : ℕ) (hk₀cut : Real.exp (-k₀) ≤ ε₀)
    (ε δ : ℝ) (hε : 0 < ε) (hεcut : ε ≤ ε₀) (hδ : 0 < δ) (hδcut : δ ≤ ε₀)
    (p : ℂ × ℂ) :
    compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2
        true true =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2)) *
        ∫ ω, gaussianRectangleIndicator
          (fun ω i => Y ω (Real.exp (-pairCoarseScale k₀ m i))
            (pairCoarseCenter k₀ m p i))
          (fun i => a * pairCoarseScale k₀ m i)
          (fun i => g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i : ℝ)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
            g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i : ℝ)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω δ p.2)) ω ∂P) := by
  classical
  let n := pairCoarseCount k₀ m
  let scale := pairCoarseScale k₀ m
  let center := pairCoarseCenter k₀ m p
  let tup : Fin n ⊕ Bool → ℝ × ℂ := fun i =>
    match i with
    | .inl j => (Real.exp (-scale j), center j)
    | .inr false => (ε, p.1)
    | .inr true => (δ, p.2)
  let V : Ω → Fin n ⊕ Bool → ℝ := fun ω i => Y ω (tup i).1 (tup i).2
  let barrier : Fin n → ℝ := fun j => a * scale j
  have htilt := finite_gaussian_wick_pair_tilt_with_coarse_rectangle P V (by
    apply admissible_isCenteredJointlyGaussian_fintype P U dens ε₀ Y hY tup
    intro i
    rcases i with j | b
    · exact ⟨Real.exp_pos _, (by
      have hge : (k₀ : ℝ) ≤ scale j := by exact_mod_cast pairCoarseScale_ge k₀ m j
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut)⟩
    · grind) (.inr false)
    (.inr true) g Sum.inl barrier
  have hVp : (V · (.inr false)) = (Y · ε p.1) := rfl
  have hVq : (V · (.inr true)) = (Y · δ p.2) := rfl
  have hVj (j : Fin n) : (V · (.inl j)) =
      fun ω => Y ω (Real.exp (-scale j)) (center j) := rfl
  -- the left side is the finite-barrier kernel
  have hleft : compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2
      true true =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (g * V ω (.inr false) - g ^ 2 / 2 *
          gaussianVariance P (fun ω => V ω (.inr false)))) *
        ENNReal.ofReal (Real.exp (g * V ω (.inr true) - g ^ 2 / 2 *
          gaussianVariance P (fun ω => V ω (.inr true)))) *
        Set.indicator {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i}
          (fun _ => (1 : ℝ≥0∞)) (V ω) ∂P := by
    apply lintegral_congr
    intro ω
    have hI : Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => 1) (ω, p.2) =
        Set.indicator {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i}
          (fun _ => (1 : ℝ≥0∞)) (V ω) := by
      by_cases hbar : ∀ i, V ω (Sum.inl i) ≤ barrier i
      · have hboth := (pair_barrier_iff Y a k₀ m ω p).mpr hbar
        simp_all
      · rw [Set.indicator_of_notMem (show V ω ∉ {z : Fin n ⊕ Bool → ℝ |
            ∀ i, z (Sum.inl i) ≤ barrier i} from hbar)]
        by_cases hx : (ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ m
        · rw [Set.indicator_of_notMem (fun hy => (fun h => hbar ((pair_barrier_iff Y a k₀ m ω p).mp h)) ⟨hx, hy⟩), mul_zero]
        · rw [Set.indicator_of_notMem hx, zero_mul]
    simp only [ite_self]
    rw [show ∀ u v w z : ℝ≥0∞, u * v * w * z = u * v * (w * z) from
      fun u v w z => by ring, hI]
    rfl
  -- the shifted rectangle
  let Z : Ω → Fin n → ℝ := fun ω j => Y ω (Real.exp (-scale j)) (center j)
  let shift : Fin n → ℝ := fun j =>
    g * gaussianCovariance P (fun ω => Z ω j) (fun ω => Y ω ε p.1) +
      g * gaussianCovariance P (fun ω => Z ω j) (fun ω => Y ω δ p.2)
  have hZmeas (j : Fin n) : Measurable (fun ω => Z ω j) :=
    admissible_field_measurable_sample P U dens ε₀ Y hY _ _
  have hrectMeas := gaussianRectangleIndicator_measurable Z hZmeas barrier shift
  rw [hleft]
  simp only at htilt
  rw [htilt]
  conv_lhs => rhs; equals ENNReal.ofReal (∫ ω, gaussianRectangleIndicator Z barrier shift ω ∂P) =>
    rw [ofReal_integral_eq_lintegral_ofReal (by
      refine Integrable.of_bound hrectMeas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      unfold gaussianRectangleIndicator
      split_ifs <;> simp) (ae_of_all _ fun ω => by
      unfold gaussianRectangleIndicator; positivity)]
    apply lintegral_congr
    intro ω
    have hiff : (∀ i, V ω (Sum.inl i) + g * gaussianCovariance P (fun ω => V ω (Sum.inl i))
        (fun ω => V ω (.inr false)) + g * gaussianCovariance P
          (fun ω => V ω (Sum.inl i)) (fun ω => V ω (.inr true)) ≤ barrier i) ↔
        (∀ i, Z ω i + shift i ≤ barrier i) := by
      apply forall_congr'
      intro i
      simp only [Z, shift, hVp, hVq, hVj, add_assoc]
      exact Iff.rfl
    by_cases hc : ∀ i, Z ω i + shift i ≤ barrier i
    · rw [Set.indicator_of_mem (show (fun i => V ω i + g *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr false)) + g *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr true))) ∈
          {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from hiff.mpr hc)]
      unfold gaussianRectangleIndicator
      simp [hc]
    · rw [Set.indicator_of_notMem (show (fun i => V ω i + g *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr false)) + g *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr true))) ∉
          {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from
            fun h => hc (hiff.mp h))]
      unfold gaussianRectangleIndicator
      simp [hc]
  conv_lhs => lhs; rhs; equals Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2)) =>
    rw [hVp, hVq, show gaussianCovariance P (fun ω => Y ω δ p.2) (fun ω => Y ω ε p.1) =
      gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2) by
      unfold gaussianCovariance
      congr 1
      funext ω
      ring]
    congr 1
    ring
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Pairs of points of `K` at distance at least `s₀`. -/
def separatedPairs (K : Set ℂ) (s₀ : ℝ) : Set (ℂ × ℂ) :=
  (K ×ˢ K) ∩ {p | s₀ ≤ ‖p.1 - p.2‖}

theorem isCompact_separatedPairs (K : Set ℂ) (hK : IsCompact K) (s₀ : ℝ) :
    IsCompact (separatedPairs K s₀) :=
  (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)

/-- Finite-barrier kernels are uniformly Cauchy off the diagonal as both cutoffs vanish,
uniformly for bounded charges. -/
theorem finiteBarrierPairKernel_toReal_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (a : ℝ) (k₀ m : ℕ) (hk₀m : k₀ ≤ m) (hk₀cut : Real.exp (-k₀) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (s₀ : ℝ) (hs₀ : 0 < s₀) (Γ : Set ℝ) (B : ℝ) (hB : 0 ≤ B) (hΓ : ∀ g ∈ Γ, |g| ≤ B)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ Γ,
      ∀ p ∈ separatedPairs K s₀,
      |(compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal -
        (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r')) (Real.exp (-s')) p.1 p.2 true true).toReal| < η := by
  have : Nonempty (Fin (pairCoarseCount k₀ m)) :=
    ⟨⟨0, by unfold pairCoarseCount; omega⟩⟩
  obtain ⟨H, _hH, coarseKernel, hconv⟩ := compatible_finite_mixed_pair_kernel_tendsto_uniformly
    P U dens ε₀ ε₀ Y Y hY hY (isCompatibleAdmissibleRegularizations_self P U dens ε₀ Y hY) K hK hKU (separatedPairs K s₀)
    (isCompact_separatedPairs K hK s₀) inter_subset_left s₀ hs₀ (fun p hp => hp.2)
    (pairCoarseScale k₀ m) (fun i => by simpa using (by
      have hge : (k₀ : ℝ) ≤ pairCoarseScale k₀ m i := by
        exact_mod_cast pairCoarseScale_ge k₀ m i
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut))
    (pairCoarseCenter k₀ m)
    (fun p hp => pairCoarseCenter_mem k₀ m p K hp.1)
    (fun p hp i => hvar _ (pairCoarseScale_ge k₀ m i) _ (pairCoarseCenter_mem k₀ m p K hp.1 i))
    (fun i => a * pairCoarseScale k₀ m i) true true Γ B hB hΓ
  obtain ⟨δ, hδ, hδconv⟩ := hconv (η / 2) (half_pos hη)
  refine ⟨-Real.log (min δ ε₀), ?_⟩
  intro r s r' s' hr hs hr' hs' g hg p hp
  have hexp (t : ℝ) (ht : -Real.log (min δ ε₀) ≤ t) :
      Real.exp (-t) ≤ min δ (min ε₀ ε₀) := by
    simpa using le_of_le_of_eq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log (lt_min hδ hY.cutoffPositive))
  have hle (t : ℝ) (ht : -Real.log (min δ ε₀) ≤ t) : Real.exp (-t) ≤ ε₀ := by
    have h := hexp t ht
    rw [min_self] at h
    exact h.trans (min_le_right _ _)
  have h1 := hδconv _ _ (Real.exp_pos _) (hexp r hr)
    (Real.exp_pos _) (hexp s hs) g hg p hp
  have h2 := hδconv _ _ (Real.exp_pos _) (hexp r' hr')
    (Real.exp_pos _) (hexp s' hs') g hg p hp
  simp only [ite_self] at h1 h2
  have hnonneg (ε δ' : ℝ) : 0 ≤ Real.exp (g ^ 2 * gaussianCovariance P
          (fun ω => Y ω ε p.1) (fun ω => Y ω δ' p.2)) *
        ∫ ω, gaussianRectangleIndicator
          (fun ω i => Y ω (Real.exp (-pairCoarseScale k₀ m i))
            (pairCoarseCenter k₀ m p i))
          (fun i => a * pairCoarseScale k₀ m i)
          (fun i => g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i : ℝ)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
            g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairCoarseScale k₀ m i : ℝ)))
                (pairCoarseCenter k₀ m p i)) (fun ω => Y ω δ' p.2)) ω ∂P := by
    apply mul_nonneg (Real.exp_pos _).le
    apply integral_nonneg
    intro ω
    unfold gaussianRectangleIndicator
    split_ifs <;> norm_num
  rw [finiteBarrierPairKernel_eq_rectangle P U dens ε₀ Y hY g a k₀ m hk₀cut _ _
      (Real.exp_pos _) (hle r hr) (Real.exp_pos _) (hle s hs) p,
    finiteBarrierPairKernel_eq_rectangle P U dens ε₀ Y hY g a k₀ m hk₀cut _ _
      (Real.exp_pos _) (hle r' hr') (Real.exp_pos _) (hle s' hs') p,
    ENNReal.toReal_ofReal (hnonneg _ _), ENNReal.toReal_ofReal (hnonneg _ _)]
  refine lt_of_le_of_lt (abs_sub_le _ (Real.exp (g ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2)) *
    (∫ ω, gaussianRectangleIndicator
      (fun ω i => Y ω (Real.exp (-pairCoarseScale k₀ m i)) (pairCoarseCenter k₀ m p i))
      (fun i => a * pairCoarseScale k₀ m i)
      (fun i => g * coarseKernel (pairCoarseScale k₀ m i) p.1 (pairCoarseCenter k₀ m p i) +
        g * coarseKernel (pairCoarseScale k₀ m i) p.2 (pairCoarseCenter k₀ m p i)) ω ∂P)) _) ?_
  refine lt_of_lt_of_eq (add_lt_add h1 (by rw [abs_sub_comm]; exact h2)) ?_
  ring

end DOZZ.Assembly

/-! ### Off-diagonal Cauchy property

Off the diagonal, the growing-barrier two-root kernels are uniformly Cauchy.

Truncate both growing barriers at a fixed level `m`; the omitted barriers cost a summable tail,
and the truncated kernels converge uniformly. Every estimate is uniform for charges in a compact
interval below the barrier slope. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The two-root growing-barrier Wick kernel of one admissible regularization. -/
abbrev growingPairKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s p.1 p.2 true true

/-- A real distance bound for two extended reals squeezed by an additive error. -/
theorem abs_toReal_sub_le_of_le_add {x y t : ℝ≥0∞} (hyx : y ≤ x) (hx : x ≤ y + t)
    (hxtop : x ≠ ⊤) (ht : t ≠ ⊤) : |x.toReal - y.toReal| ≤ t.toReal := by
  rw [← ENNReal.toReal_sub_of_le hyx hxtop, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ht (tsub_le_iff_left.mpr hx)

/-- The summed omitted-barrier rate is monotone in the charge. -/
theorem tsum_barrier_rate_le_of_le (g gHi a : ℝ) (hg : g ≤ gHi) (hga : gHi < a) (N : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * ((j + N : ℕ) : ℝ) / 16))) ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + N : ℕ) : ℝ) / 16))) := by
  gcongr

/-- Off-diagonal uniform Cauchy property of the growing-barrier kernels, uniformly for charges in
`[gLo, gHi]` with `gHi < a`. The kernels are finite there. -/
theorem growingPairKernel_offDiagonal_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (k₀ : ℕ) (hk₀cut : Real.exp (-k₀) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (s₀ : ℝ) (hs₀ : 0 < s₀) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' →
      ∀ g ∈ Icc gLo gHi, ∀ p ∈ separatedPairs K s₀,
        growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
        |(growingPairKernel P Y g a k₀ r s p).toReal -
          (growingPairKernel P Y g a k₀ r' s' p).toReal| < η := by
  obtain ⟨C, hC, htail⟩ := finiteBarrierPairKernel_le_growing_add_tail P U dens ε₀ Y hY K hK hKU
  let L : ℝ := Real.log (1 / s₀)
  have hL (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) :
      0 < ‖p.1 - p.2‖ ∧ Real.log (1 / ‖p.1 - p.2‖) ≤ L := by
    have hsep : s₀ ≤ ‖p.1 - p.2‖ := hp.2
    have hpos := lt_of_lt_of_le hs₀ hsep
    refine ⟨hpos, Real.log_le_log (one_div_pos.mpr hpos) ?_⟩
    exact one_div_le_one_div_of_le hs₀ hsep
  let cHi := ENNReal.ofReal (Real.exp (gHi ^ 2 * max (L + C) 0))
  let THi : ℕ → ℝ≥0∞ := fun N => ∑' j : ℕ,
    ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + N : ℕ) / 16)))
  have hTHi : Tendsto THi atTop (𝓝 0) :=
    tendsto_compatible_mixed_double_root_barrier_tail_sum gHi a hga
  have hcHi : cHi ≠ ⊤ := ENNReal.ofReal_ne_top
  have herr : Tendsto (fun m => 2 * (cHi * THi (m + 1))) atTop (𝓝 0) := by
    have h1 :=
      hTHi.comp (tendsto_add_atTop_nat 1)
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hcHi)
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [mul_zero] at h3
  have hη4 : 0 < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  -- choose the truncation level
  have hev : ∀ᶠ m : ℕ in atTop, k₀ ≤ m ∧ C < m ∧
      gHi * (|L| + 2 * C) ≤ (a - gHi) * m / 2 ∧
      2 * (cHi * THi (m + 1)) < ENNReal.ofReal (η / 4) := by
    have hlin : ∀ᶠ m : ℕ in atTop, gHi * (|L| + 2 * C) ≤ (a - gHi) * m / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (gHi * (|L| + 2 * C)) / (a - gHi))
      filter_upwards [eventually_ge_atTop N] with m hm
      have hpos := sub_pos.mpr hga
      have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
      have h := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hN hmN)
      nlinarith
    have hC' : ∀ᶠ m : ℕ in atTop, C < m := by
      obtain ⟨N, hN⟩ := exists_nat_gt C
      filter_upwards [eventually_ge_atTop N] with m hm
      exact lt_of_lt_of_le hN (by exact_mod_cast hm)
    filter_upwards [eventually_ge_atTop k₀, hC', hlin, herr.eventually (gt_mem_nhds hη4)]
      with m h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨m, hk₀m, hCm, hlinm, herrm⟩ := hev.exists
  have hmcut : Real.exp (-m) ≤ ε₀ := by
    have : (k₀ : ℝ) ≤ m := by exact_mod_cast hk₀m
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
  obtain ⟨R, hR⟩ := finiteBarrierPairKernel_toReal_uniform_cauchy P U dens ε₀ Y hY K hK hKU a
    k₀ m hk₀m hk₀cut hvar s₀ hs₀ (Icc gLo gHi) gHi (hgLo.le.trans hgLoHi)
    (fun g hg => by rw [abs_of_pos (lt_of_lt_of_le hgLo hg.1)]; exact hg.2) (η / 2) (half_pos hη)
  -- the truncation estimate at one cutoff pair
  have htrunc (r s : ℝ) (hmr : m ≤ r) (hms : m ≤ s) (g : ℝ) (hg : g ∈ Icc gLo gHi)
      (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) :
      growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
      compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true ≠ ⊤ ∧
      |(compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal -
        (growingPairKernel P Y g a k₀ r s p).toReal| < η / 4 := by
    have hgpos := lt_of_lt_of_le hgLo hg.1
    have hga' := lt_of_le_of_lt hg.2 hga
    obtain ⟨hpos, hLp⟩ := hL p hp
    have hfin : compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true ≠ ⊤ := by
      rw [finiteBarrierPairKernel_eq_rectangle P U dens ε₀ Y hY g a k₀ m hk₀cut _ _
        (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr (by linarith)) hmcut) p]
      exact ENNReal.ofReal_ne_top
    have hle := compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_le_finiteBarrier
      P Y Y g a k₀ m r s p.1 p.2 true true hmr hms
    have hlinG : g * (|L| + 2 * C) ≤ (a - g) * m / 2 := by
      have h1 : g * (|L| + 2 * C) ≤ gHi * (|L| + 2 * C) := mul_le_mul_of_nonneg_right hg.2 (by positivity)
      have h2 : (a - gHi) * m / 2 ≤ (a - g) * m / 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have := mul_le_mul_of_nonneg_right (show a - gHi ≤ a - g by linarith [hg.2]) hm0
        linarith
      linarith
    have hup := htail k₀ m hCm hmcut r s hmr hms _ hp.1.1 _ hp.1.2 L hpos hLp g a hgpos
      hga' hlinG
    have hcg : ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) ≤ cHi := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hg2 := pow_le_pow_left₀ hgpos.le hg.2 2
      have hmax0 : 0 ≤ max (L + C) 0 := le_max_right _ _
      exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg g)) (mul_le_mul_of_nonneg_right hg2 hmax0)
    have hTg := tsum_barrier_rate_le_of_le g gHi a hg.2 hga (m + 1)
    have herrfin : 2 * (cHi * THi (m + 1)) ≠ ⊤ := ne_top_of_lt herrm
    refine ⟨ne_top_of_le_ne_top hfin hle, hfin, ?_⟩
    refine lt_of_le_of_lt (abs_toReal_sub_le_of_le_add hle (hup.trans (add_le_add_right ?_ _)) hfin
      herrfin) ?_
    · gcongr
    have := (ENNReal.toReal_lt_toReal herrfin ENNReal.ofReal_ne_top).mpr herrm
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  refine ⟨max R m, ?_⟩
  intro r s r' s' hr hs hr' hs' g hg p hp
  obtain ⟨htop, -, h1⟩ := htrunc r s (le_trans (le_max_right _ _) hr) (le_trans (le_max_right _ _) hs) g hg p hp
  obtain ⟨-, -, h2⟩ := htrunc r' s' (le_trans (le_max_right _ _) hr') (le_trans (le_max_right _ _) hs') g hg p hp
  have h3 := hR r s r' s' (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hs)
    (le_trans (le_max_left _ _) hr') (le_trans (le_max_left _ _) hs') g hg p hp
  refine ⟨htop, ?_⟩
  set A := (growingPairKernel P Y g a k₀ r s p).toReal
  set A' := (growingPairKernel P Y g a k₀ r' s' p).toReal
  set F := (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
    (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal
  set F' := (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
    (Real.exp (-r')) (Real.exp (-s')) p.1 p.2 true true).toReal
  refine lt_of_le_of_lt (b := (|F - F'| + |F' - A'|) + |F - A|) ?_ ?_
  · trans |F - A'| + |F - A|
    · refine le_of_eq_of_le ?_ (abs_sub _ _)
      ring_nf
    gcongr
    exact abs_sub_le _ _ _
  refine lt_of_lt_of_eq (b := (η / 2 + η / 4) + η / 4) ?_ ?_
  · gcongr
  ring

end DOZZ.Assembly

end
