/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.BarrierCauchy

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

theorem isCompatibleAdmissibleRegularizations_self
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) :
    IsCompatibleAdmissibleRegularizations P U ε₀ ε₀ Y Y :=
  ⟨fun n q hq => by
    simpa only [ite_self] using hY.gaussian n (fun i => (q i).2)
      (fun i => ⟨(hq i).1, (hq i).2.trans (min_le_left _ _)⟩),
   fun K hK hKU => hY.covarianceBound K hK hKU,
   fun K hK hKU => by
     obtain ⟨C, hC, hmix⟩ := hY.coarseMixedBound K hK hKU
     exact ⟨C, hC, fun k hk ε hε hεk x hx => hmix k hk ε hε (hεk.trans (min_le_right _ _)) x hx⟩,
   fun _ _ _ _ _ _ hη => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => by simp [hη]⟩,
   fun _ _ _ _ _ _ hη => ⟨1, one_pos, fun _ _ _ _ _ _ _ => by simp [hη]⟩⟩

theorem admissible_field_measurable_sample
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (ε : ℝ) (x : ℂ) :
    Measurable (fun ω => Y ω ε x) :=
  (hY.measurableAtScale ε).comp (measurable_id.prodMk measurable_const)

theorem admissibleLogWickWeight_measurable_sample
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) (x : ℂ) :
    Measurable (fun ω => admissibleLogWickWeight P Y g ε x ω) := by
  have hfield := admissible_field_measurable_sample P U dens ε₀ Y hY ε x
  unfold admissibleLogWickWeight; fun_prop

theorem finiteBarrierPairKernel_le_growing_add_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₀ m : ℕ, C < (m : ℝ) → Real.exp (-(m : ℝ)) ≤ ε₀ →
      ∀ r s : ℝ, (m : ℝ) ≤ r → (m : ℝ) ≤ s →
      ∀ x ∈ K, ∀ y ∈ K, ∀ L : ℝ, 0 < ‖x - y‖ → Real.log (1 / ‖x - y‖) ≤ L →
      ∀ g a : ℝ, 0 < g → g < a → g * (|L| + 2 * C) ≤ (a - g) * (m : ℝ) / 2 →
      compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
          (Real.exp (-r)) (Real.exp (-s)) x y true true ≤
        compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y
            true true +
          2 * (ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) *
            ∑' j : ℕ, ENNReal.ofReal
              (Real.exp (-((a - g) ^ 2 * ((j + (m + 1) : ℕ) : ℝ) / 16)))) := by
  classical
  obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
  obtain ⟨Cm, hCm, hmix⟩ := hY.coarseMixedBound K hK hKU
  obtain ⟨Cc, hCc, hcov⟩ := hY.covarianceBound K hK hKU
  set C := max Cv (max Cm Cc)
  have hCv' : Cv ≤ C := le_max_left _ _
  have hCm' : Cm ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCc' : Cc ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := hCv.trans hCv'
  refine ⟨C, hC0, fun k₀ m hmC hmcut r s hmr hms x hx y hy L hxy hL g a hg hga hgap => ?_⟩
  let Wx : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-r)) x ω
  let Wy : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-s)) y ω
  have hWx : Measurable Wx := admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x
  have hWy : Measurable Wy := admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ y
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (g ^ 2 * (L + C)))
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (k : ℝ) / 16)))
  let omitted : ℝ → ℂ → Set Ω := fun t z =>
    {ω | ∃ k : ℕ, m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z}
  have htail : ∀ (k : ℕ), C < (k : ℝ) → Real.exp (-(k : ℝ)) ≤ ε₀ →
      ∀ u ∈ K, ∀ v ∈ K, 0 < ‖u - v‖ → Real.log (1 / ‖u - v‖) ≤ L →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) → 0 < δ → δ ≤ ε₀ →
      g * (|L| + 2 * C) ≤ (a - g) * (k : ℝ) / 2 →
      ∫⁻ ω, admissibleLogWickWeight P Y g ε u ω * admissibleLogWickWeight P Y g δ v ω *
          Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) u} (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
        c * f k := by
    intro k hkC hkcut u hu v hv huv hLuv ε δ hε hεk hδ hδcut hkgap
    have hεcut : ε ≤ ε₀ := hεk.trans hkcut
    have hkpos : 0 < (k : ℝ) := lt_of_le_of_lt hC0 hkC
    let q : Fin 3 → ℝ × ℂ := ![⟨Real.exp (-(k : ℝ)), u⟩, ⟨ε, u⟩, ⟨δ, v⟩]
    let V : Ω → Fin 3 → ℝ := fun ω i => Y ω (q i).1 (q i).2
    have hV : IsCenteredJointlyGaussian P V := hY.gaussian 3 q fun i => by
      fin_cases i
      · exact ⟨Real.exp_pos _, hkcut⟩
      · exact ⟨hε, hεcut⟩
      · exact ⟨hδ, hδcut⟩
    have hV0 : (fun ω => V ω 0) = fun ω => Y ω (Real.exp (-(k : ℝ))) u := rfl
    have hV1 : (fun ω => V ω 1) = fun ω => Y ω ε u := rfl
    have hV2 : (fun ω => V ω 2) = fun ω => Y ω δ v := rfl
    have hvarV : |gaussianVariance P (fun ω => V ω 0) - (k : ℝ)| ≤ C :=
      (hvar k hkcut u hu).trans hCv'
    have hcov01 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) ≤ (k : ℝ) + C := by
      rw [hV0, hV1]; have := (abs_le.mp ((hmix k hkcut ε hε hεk u hu).trans hCm')).2; linarith
    have hlogmax : ∀ a₁ a₂ : ℝ, Real.log (1 / max ‖u - v‖ (max a₁ a₂)) ≤ L := fun a₁ a₂ =>
      (Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le huv (le_max_left _ _)))
        (one_div_le_one_div_of_le huv (le_max_left _ _))).trans hLuv
    have hcov02 : gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) ≤ L + C := by
      rw [hV0, hV2]
      have := (abs_le.mp ((hcov (Real.exp (-(k : ℝ))) δ (Real.exp_pos _) hkcut hδ hδcut u hu v hv).trans hCc')).2
      linarith [hlogmax (Real.exp (-(k : ℝ))) δ]
    have hcov12 : gaussianCovariance P (fun ω => V ω 1) (fun ω => V ω 2) ≤ L + C := by
      rw [hV1, hV2]
      have := (abs_le.mp ((hcov ε δ hε hεcut hδ hδcut u hu v hv).trans hCc')).2
      linarith [hlogmax ε δ]
    let B : Ω → ℝ≥0∞ := Set.indicator {ω | a * (k : ℝ) < V ω 0} (fun _ => (1 : ℝ≥0∞))
    let tilt : Fin 3 → ℝ := twoRootTilt 1 2 g
    have hmean : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω j) * tilt j) =
        g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 1) +
          g * gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω 2) := by
      simp [Fin.sum_univ_three, tilt, twoRootTilt]; ring
    have hmUpper : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω j) * tilt j) ≤
        g * (k : ℝ) + g * (|L| + 2 * C) := by
      rw [hmean]
      linarith [mul_le_mul_of_nonneg_left hcov01 hg.le, mul_le_mul_of_nonneg_left hcov02 hg.le,
        mul_le_mul_of_nonneg_left (le_abs_self L) hg.le]
    have hgapS : (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω j) * tilt j) <
        a * (k : ℝ) := by
      have : 0 < (a - g) * (k : ℝ) / 2 := by have := sub_pos.mpr hga; positivity
      linarith
    have hvpos : 0 < gaussianVariance P (fun ω => V ω 0) := by linarith [(abs_le.mp hvarV).1]
    have hvle : gaussianVariance P (fun ω => V ω 0) ≤ 2 * (k : ℝ) := by linarith [(abs_le.mp hvarV).2]
    have hrate := gaussian_barrier_tail_rate a g (g * (|L| + 2 * C))
      (∑ j : Fin 3, gaussianCovariance P (fun ω => V ω 0) (fun ω => V ω j) * tilt j)
      (gaussianVariance P (fun ω => V ω 0)) (k : ℝ) hga hkpos hkgap hmUpper hvpos hvle
    have hgoal : (∫⁻ ω, admissibleLogWickWeight P Y g ε u ω * admissibleLogWickWeight P Y g δ v ω *
          Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) u} (fun _ => (1 : ℝ≥0∞)) ω ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (g * V ω 1 - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω 1))) *
          ENNReal.ofReal (Real.exp (g * V ω 2 - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω 2))) * B ω ∂P := rfl
    rw [hgoal, finite_gaussian_two_root_wick_tilt_integral_identity P V 1 2 (by decide) g B]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hcov12 (sq_nonneg g))))
      ((finite_gaussian_tilt_barrier_tail_bound P V hV tilt 0 (a * (k : ℝ)) hgapS hvpos).trans
        (ENNReal.ofReal_le_ofReal (by simpa using hrate)))
  have hbadMeas : ∀ (t : ℝ) (z : ℂ) (k : ℕ),
      MeasurableSet {ω | m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} :=
    fun t z k => by
      by_cases hk : m < k ∧ (k : ℝ) ≤ t
      · rw [show {ω | m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} =
            {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} by ext ω; simp [hk]]
        exact measurableSet_lt measurable_const (admissible_field_measurable_sample P U dens ε₀ Y hY _ z)
      · rw [show {ω | m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z} = ∅ from
            Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩]
        exact MeasurableSet.empty
  have hside : ∀ (t₁ t₂ : ℝ) (u v : ℂ), (m : ℝ) ≤ t₁ → (m : ℝ) ≤ t₂ → u ∈ K → v ∈ K →
      0 < ‖u - v‖ → Real.log (1 / ‖u - v‖) ≤ L →
      ∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-t₁)) u ω *
          admissibleLogWickWeight P Y g (Real.exp (-t₂)) v ω *
          Set.indicator (omitted t₁ u) (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
        c * ∑' j : ℕ, f (j + (m + 1)) := by
    intro t₁ t₂ u v ht₁ ht₂ hu hv huv hLuv
    let w : Ω → ℝ≥0∞ := fun ω =>
      admissibleLogWickWeight P Y g (Real.exp (-t₁)) u ω *
      admissibleLogWickWeight P Y g (Real.exp (-t₂)) v ω
    have hw : Measurable w := (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ u).mul
      (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ v)
    let bad : ℕ → Ω → Prop := fun k ω =>
      m < k ∧ (k : ℝ) ≤ t₁ ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) u
    have h1 := lintegral_mul_indicator_exists_le_tsum P w bad
      fun k => (hw.mul (measurable_const.indicator (hbadMeas t₁ u k))).aemeasurable
    have h2 : (∑' k : ℕ, ∫⁻ ω, w ω * Set.indicator {ω | bad k ω} (fun _ => (1 : ℝ≥0∞)) ω ∂P) ≤
        ∑' k : ℕ, Set.indicator {k : ℕ | m < k} (fun k => c * f k) k := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : m < k ∧ (k : ℝ) ≤ t₁
      · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | m < k} from hk.1),
          show {ω | bad k ω} = {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) u} by ext ω; simp [bad, hk]]
        have hkm : (m : ℝ) ≤ k := by exact_mod_cast hk.1.le
        exact htail k (lt_of_lt_of_le hmC hkm)
          ((Real.exp_le_exp.mpr (by linarith)).trans hmcut) u hu v hv huv hLuv
          (Real.exp (-t₁)) (Real.exp (-t₂)) (Real.exp_pos _)
          (Real.exp_le_exp.mpr (by linarith [hk.2])) (Real.exp_pos _)
          ((Real.exp_le_exp.mpr (by linarith)).trans hmcut)
          (by linarith [mul_le_mul_of_nonneg_left hkm (sub_pos.mpr hga).le])
      · rw [show {ω | bad k ω} = ∅ from Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩]; simp
    have h3 : (∑' k : ℕ, Set.indicator {k : ℕ | m < k} (fun k => c * f k) k) =
        c * ∑' j : ℕ, f (j + (m + 1)) := by
      have hinj : Function.Injective (fun j : ℕ => j + (m + 1)) := fun i j h => by simpa using h
      have hsupp : Function.support (Set.indicator {k : ℕ | m < k} (fun k => c * f k)) ⊆
          Set.range (fun j : ℕ => j + (m + 1)) := fun k hk => by
        have hkm : m < k := by by_contra h; exact hk (Set.indicator_of_notMem h _)
        exact ⟨k - (m + 1), by show k - (m + 1) + (m + 1) = k; omega⟩
      rw [← hinj.tsum_eq hsupp, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun j => Set.indicator_of_mem (show m < j + (m + 1) by omega) _
    exact (h1.trans h2).trans_eq h3
  have hfirst := hside r s x y hmr hms hx hy hxy hL
  have hsecond : (∫⁻ ω, Wx ω * Wy ω * Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω ∂P) ≤
      c * ∑' j : ℕ, f (j + (m + 1)) := by
    have h := hside s r y x hms hmr hy hx (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    refine (lintegral_congr fun ω => by simp only [Wx, Wy]; ring).le.trans h
  have hpoint (ω : Ω) :
      admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
          admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, y) ≤
        admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
            admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ s) (fun _ => (1 : ℝ≥0∞)) (ω, y) +
          Wx ω * Wy ω * Set.indicator (omitted r x) (fun _ => (1 : ℝ≥0∞)) ω +
          Wx ω * Wy ω * Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω := by
    have hbi : Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, y) ≤
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ s) (fun _ => (1 : ℝ≥0∞)) (ω, y) +
          Set.indicator (omitted r x) (fun _ => (1 : ℝ≥0∞)) ω +
          Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω := by
      by_cases hmx : (ω, x) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ)
      · by_cases hmy : (ω, y) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ)
        · rw [Set.indicator_of_mem hmx, Set.indicator_of_mem hmy, one_mul]
          by_cases hox : ω ∈ omitted r x
          · rw [Set.indicator_of_mem hox]; exact le_add_self.trans le_self_add
          by_cases hoy : ω ∈ omitted s y
          · rw [Set.indicator_of_mem hoy]; exact le_add_self
          have hmem : ∀ t z, (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ) →
              ω ∉ omitted t z → (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ t :=
            fun t z hm hno k hk₀ hkt => if hkm : k ≤ m then hm k hk₀ (by exact_mod_cast hkm)
              else by_contra fun hbad => hno ⟨k, Nat.lt_of_not_le hkm, hkt, lt_of_not_ge hbad⟩
          rw [Set.indicator_of_mem (hmem r x hmx hox), Set.indicator_of_mem (hmem s y hmy hoy), one_mul]
          exact le_self_add.trans le_self_add
        · simp [Set.indicator_of_notMem hmy]
      · simp [Set.indicator_of_notMem hmx]
    simp only [ite_self, Wx, Wy]
    calc _ = Wx ω * Wy ω * (Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) (fun _ => (1 : ℝ≥0∞)) (ω, y)) := by ring
      _ ≤ Wx ω * Wy ω * _ := mul_le_mul_right hbi _
      _ = _ := by ring
  have hoMeas : ∀ t z, MeasurableSet (omitted t z) := fun t z => by
    rw [show omitted t z = ⋃ k : ℕ, {ω | m < k ∧ (k : ℝ) ≤ t ∧ a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) z}
      by ext ω; simp [omitted]]
    exact MeasurableSet.iUnion (hbadMeas t z)
  calc compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) x y true true
      ≤ ∫⁻ ω, (admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-r)) x ω *
            admissibleLogWickWeight P (if true = true then Y else Y) g (Real.exp (-s)) y ω *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x) *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ s) (fun _ => (1 : ℝ≥0∞)) (ω, y) +
          Wx ω * Wy ω * Set.indicator (omitted r x) (fun _ => (1 : ℝ≥0∞)) ω) +
          Wx ω * Wy ω * Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω ∂P := lintegral_mono hpoint
    _ = compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s x y true true +
          (∫⁻ ω, Wx ω * Wy ω * Set.indicator (omitted r x) (fun _ => (1 : ℝ≥0∞)) ω ∂P) +
          (∫⁻ ω, Wx ω * Wy ω * Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω ∂P) := by
      have hm1 : Measurable (fun ω => Wx ω * Wy ω * Set.indicator (omitted s y) (fun _ => (1 : ℝ≥0∞)) ω) :=
        (hWx.mul hWy).mul (measurable_const.indicator (hoMeas s y))
      have hm2 : Measurable (fun ω => Wx ω * Wy ω * Set.indicator (omitted r x) (fun _ => (1 : ℝ≥0∞)) ω) :=
        (hWx.mul hWy).mul (measurable_const.indicator (hoMeas r x))
      rw [lintegral_add_right _ hm1, lintegral_add_right _ hm2]
      rfl
    _ ≤ _ + c * ∑' j : ℕ, f (j + (m + 1)) + c * ∑' j : ℕ, f (j + (m + 1)) := by gcongr
    _ = _ := by simp only [c, f]; ring

end DOZZ.Assembly
