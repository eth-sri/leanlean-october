/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.CutoffCauchy

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

noncomputable def admissibleCutoffIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
    ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) ∂logRegularizationReference U dens

noncomputable abbrev cutoffIntegrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) (x : ℂ) : ℝ :=
  f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)

noncomputable abbrev chartUnitMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  chartMass P U dens K Y g r (fun _ => 1) ω

theorem ofReal_exp_eq_admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g ε : ℝ) (x : ℂ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (g * Y ω ε x - g ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)) =
      admissibleLogWickWeight P Y g ε x ω := by
  unfold admissibleLogWickWeight gaussianVariance gaussianCovariance; simp only [pow_two]

theorem admissibleCutoff_integrand_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g r : ℝ) (f : ℂ → ℝ)
    (hf : Measurable f) (ω : Ω) :
    Measurable (fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) := by
  have hv' : Measurable (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) := by
    rw [show (fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P) = fun x => gaussianVariance P (fun ω => Y ω (Real.exp (-r)) x) from
      funext fun x => by unfold gaussianVariance gaussianCovariance; simp only [pow_two]]
    exact admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY (Real.exp (-r))
  have hfield : Measurable (fun x : ℂ => Y ω (Real.exp (-r)) x) :=
    (hY.measurableAtScale (Real.exp (-r))).comp (measurable_const.prodMk measurable_id)
  fun_prop

theorem lintegral_cutoff_integrand_eq_chartMass
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (K : Set ℂ) (g r : ℝ) (f : ℂ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfK : ∀ x ∉ K, f x = 0) (ω : Ω) :
    ∫⁻ x, ENNReal.ofReal (f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
        ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) ∂logRegularizationReference U dens =
      chartMass P U dens K Y g r f ω := by
  rw [← setLIntegral_eq_of_support_subset (s := K) fun x hx => by by_contra hxK; exact hx (by simp [hfK x hxK])]
  exact lintegral_congr fun x => by
    rw [ENNReal.ofReal_mul (hf0 x), ofReal_exp_eq_admissibleLogWickWeight, Set.indicator_of_mem (Set.mem_univ _), mul_one]

theorem lintegral_admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) (hε : 0 < ε)
    (hεcut : ε ≤ ε₀) (x : ℂ) :
    ∫⁻ ω, admissibleLogWickWeight P Y g ε x ω ∂P = 1 := by
  simpa only [ite_self] using compatibleAdmissibleSelectedWickWeight_lintegral_eq_one P U dens ε₀ ε₀ Y Y hY hY
    true ε hε (by rw [min_self]; exact hεcut) x g

theorem lintegral_chartMass_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ)
    (hr : Real.exp (-r) ≤ ε₀) (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f) (hfL : ∀ x, f x ≤ L) :
    ∫⁻ ω, chartMass P U dens K Y g r f ω ∂P ≤
      ENNReal.ofReal L * logRegularizationReference U dens K := by
  unfold chartMass wickEventMass
  rw [lintegral_lintegral_swap (wickEventMass_integrand_measurable P U dens ε₀ Y hY g r Set.univ MeasurableSet.univ f hf).aemeasurable]
  calc _ = ∫⁻ x, ENNReal.ofReal (f x) ∂(logRegularizationReference U dens).restrict K :=
        lintegral_congr fun x => by
          simp only [Set.indicator_univ, mul_one]
          rw [lintegral_const_mul _ (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x),
            lintegral_admissibleLogWickWeight P U dens ε₀ Y hY g _ (Real.exp_pos _) hr x, mul_one]
    _ ≤ ∫⁻ _, ENNReal.ofReal L ∂(logRegularizationReference U dens).restrict K :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfL x)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

theorem admissibleCutoff_integrand_integrable_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) (g r : ℝ) (hr : Real.exp (-r) ≤ ε₀)
    (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f) (hfL : ∀ x, |f x| ≤ L) (hfK : ∀ x ∉ K, f x = 0) :
    ∀ᵐ ω ∂P, Integrable (fun x => f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) (logRegularizationReference U dens) := by
  have habs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  have hfin := ae_lt_top (wickEventMass_measurable P U dens ε₀ Y hY _ g r Set.univ MeasurableSet.univ _ habs)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU))
      (lintegral_chartMass_le P U dens ε₀ Y hY K g r hr L (fun x => |f x|) habs hfL))
  refine hfin.mono fun ω hω => ⟨(admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g r f hf ω).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [show (fun x => ‖f x * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)‖ₑ) =
      fun x => ENNReal.ofReal (|f x| * Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) from
    funext fun x => by rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)],
    lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r _ (fun _ => abs_nonneg _) (fun x hx => by rw [hfK x hx, abs_zero]) ω]
  exact hω

theorem admissibleCutoffIntegral_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (I : Set ℝ) (hI : IsCompact I) (hI2 : I ⊆ Ioo 0 2)
    (L : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ I, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, |f x| ≤ L) → (∀ x ∉ K, f x = 0) →
      ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y g r f ω -
        admissibleCutoffIntegral P U dens Y g s f ω| ∂P < ENNReal.ofReal ε := by
  classical
  set L' := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  have hloc : ∀ γ₀ : I, ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s →
      ∀ g ∈ Icc ((γ₀ : ℝ) - δ) ((γ₀ : ℝ) + δ), ∀ f : ℂ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L') →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P < ENNReal.ofReal (ε / 2) := fun γ₀ => by
    obtain ⟨a, κ, η, hγa, ha2, hκ, hκ2, hη, hη1, hexp⟩ :=
      exists_fixed_charge_robust_barrier_parameters γ₀ (hI2 γ₀.2).1 (hI2 γ₀.2).2
    set κ' := (κ + 2) / 2
    let φ : ℝ → ℝ := fun g => g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))
    let V : Set ℝ := {g | 0 < g} ∩ {g | g < a} ∩ {g | a < 2 * g} ∩ {g | φ g < κ'}
    have hV : IsOpen V := (((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))).inter (isOpen_lt (by fun_prop : Continuous φ) continuous_const)
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp hV γ₀ ⟨⟨⟨(hI2 γ₀.2).1, hγa⟩, ha2⟩, lt_of_le_of_lt hexp (by dsimp [κ']; linarith)⟩
    have hmem (g : ℝ) (hg : g ∈ Icc ((γ₀ : ℝ) - δ' / 2) ((γ₀ : ℝ) + δ' / 2)) : g ∈ V :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hg.1, hg.2])
    have hlo := hmem ((γ₀ : ℝ) - δ' / 2) ⟨le_rfl, by linarith⟩
    have hhi := hmem ((γ₀ : ℝ) + δ' / 2) ⟨by linarith, le_rfl⟩
    obtain ⟨R, hR⟩ := chartMass_L1_uniform_cauchy_interval P U dens ε₀ Y hY K hK hKU _ _ a η κ'
      hlo.1.1.1 (by linarith) hhi.1.1.2 hlo.1.2 hη hη1 (by dsimp [κ']; linarith) (by dsimp [κ']; linarith)
      (fun g hg => (hmem g hg).2.le) L' hL' (ε / 2) (by linarith)
    exact ⟨δ' / 2, half_pos hδ', R, hR⟩
  choose δ hδ R hR using hloc
  obtain ⟨t, ht⟩ := hI.elim_finite_subcover (fun γ₀ : I => Ioo ((γ₀ : ℝ) - δ γ₀) ((γ₀ : ℝ) + δ γ₀)) (fun _ => isOpen_Ioo)
    fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, by constructor <;> linarith [hδ ⟨g, hg⟩]⟩
  set R₁ := ∑ i ∈ t, |R i|
  have hR₁ : ∀ r s : ℝ, R₁ ≤ r → R₁ ≤ s → ∀ g ∈ I, ∀ f : ℂ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L') →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P < ENNReal.ofReal (ε / 2) := by
    intro r s hr hs g hg f hf hf0 hfL
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (ht hg)
    have hRi : R i ≤ R₁ := (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) hi)
    exact hR i r s (hRi.trans hr) (hRi.trans hs) g ⟨hgi.1.le, hgi.2.le⟩ f hf hf0 hfL
  refine ⟨max R₁ (-Real.log ε₀), fun r s hr hs g hg f hf hfL hfK => ?_⟩
  have hcut (u : ℝ) (hu : max R₁ (-Real.log ε₀) ≤ u) : Real.exp (-u) ≤ ε₀ :=
    (Real.exp_le_exp.mpr (by linarith [le_trans (le_max_right _ _) hu])).trans_eq (Real.exp_log hY.cutoffPositive)
  let fp : ℂ → ℝ := fun x => max (f x) 0
  let fm : ℂ → ℝ := fun x => max (-f x) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfm : Measurable fm := hf.neg.max measurable_const
  have hfp0 : ∀ x, 0 ≤ fp x := fun _ => le_max_right _ _
  have hfm0 : ∀ x, 0 ≤ fm x := fun _ => le_max_right _ _
  have hfpL : ∀ x, fp x ≤ L' := fun x => max_le_max ((le_abs_self _).trans (hfL x)) le_rfl
  have hfmL : ∀ x, fm x ≤ L' := fun x => max_le_max ((neg_le_abs _).trans (hfL x)) le_rfl
  have hfpK : ∀ x ∉ K, fp x = 0 := fun x hx => by simp [fp, hfK x hx]
  have hfmK : ∀ x ∉ K, fm x = 0 := fun x hx => by simp [fm, hfK x hx]
  have htoReal : ∀ (u : ℝ) (h : ℂ → ℝ), Measurable h → (∀ x, 0 ≤ h x) → (∀ x ∉ K, h x = 0) → ∀ ω,
      admissibleCutoffIntegral P U dens Y g u h ω = (chartMass P U dens K Y g u h ω).toReal := fun u h hh hh0 hhK ω => by
    unfold admissibleCutoffIntegral
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg (hh0 x) (Real.exp_pos _).le)
      (admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g u h hh ω).aestronglyMeasurable,
      lintegral_cutoff_integrand_eq_chartMass P U dens Y K g u h hh0 hhK ω]
  have hdecomp (u : ℝ) (hu : max R₁ (-Real.log ε₀) ≤ u) : ∀ᵐ ω ∂P,
      admissibleCutoffIntegral P U dens Y g u f ω =
        (chartMass P U dens K Y g u fp ω).toReal - (chartMass P U dens K Y g u fm ω).toReal := by
    filter_upwards [admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU g u (hcut u hu)
        L' fp hfp (fun x => by rw [abs_of_nonneg (hfp0 x)]; exact hfpL x) hfpK,
      admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU g u (hcut u hu)
        L' fm hfm (fun x => by rw [abs_of_nonneg (hfm0 x)]; exact hfmL x) hfmK] with ω hp hm
    rw [← htoReal u fp hfp hfp0 hfpK ω, ← htoReal u fm hfm hfm0 hfmK ω]
    unfold admissibleCutoffIntegral; rw [← integral_sub hp hm]
    exact integral_congr_ae (ae_of_all _ fun x => by
      have : f x = fp x - fm x := by
        simp only [fp, fm]; rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      dsimp only; rw [this]; ring)
  have hdist : ∀ x y : ℝ≥0∞, ENNReal.ofReal |x.toReal - y.toReal| ≤ ennDist x y := fun x y => by
    by_cases hx : x = ⊤
    · subst hx; by_cases hy : y = ⊤ <;> simp [hy, ennDist, ENNReal.top_sub]
    by_cases hy : y = ⊤
    · subst hy; simp [ennDist, ENNReal.top_sub hx]
    rw [ennDist_eq_ofReal_abs hx hy]
  have hptwise : ∀ᵐ ω ∂P, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y g r f ω -
      admissibleCutoffIntegral P U dens Y g s f ω| ≤
      ennDist (chartMass P U dens K Y g r fp ω) (chartMass P U dens K Y g s fp ω) +
        ennDist (chartMass P U dens K Y g r fm ω) (chartMass P U dens K Y g s fm ω) := by
    filter_upwards [hdecomp r hr, hdecomp s hs] with ω hrω hsω
    rw [hrω, hsω]
    exact ((ENNReal.ofReal_le_ofReal (by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_sub ((chartMass P U dens K Y g r fp ω).toReal - (chartMass P U dens K Y g s fp ω).toReal)
          ((chartMass P U dens K Y g r fm ω).toReal - (chartMass P U dens K Y g s fm ω).toReal))).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))).trans (add_le_add (hdist _ _) (hdist _ _))
  have hmp (u : ℝ) : Measurable (chartMass P U dens K Y g u fp) :=
    wickEventMass_measurable P U dens ε₀ Y hY _ g u Set.univ MeasurableSet.univ fp hfp
  calc _ ≤ ∫⁻ ω, ennDist (chartMass P U dens K Y g r fp ω) (chartMass P U dens K Y g s fp ω) +
        ennDist (chartMass P U dens K Y g r fm ω) (chartMass P U dens K Y g s fm ω) ∂P := lintegral_mono_ae hptwise
    _ = _ := lintegral_add_left (ennDist_measurable (hmp r) (hmp s)) _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add (hR₁ r s (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hs) g hg fp hfp hfp0 hfpL)
          (hR₁ r s (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hs) g hg fm hfm hfm0 hfmL)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

private theorem cutoffIntegrand_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L : ℝ) (f : ℂ → ℝ) (hf : Measurable f)
    (hfL : ∀ x, |f x| ≤ L) (hfK : ∀ x ∉ K, f x = 0) :
    Integrable (cutoffIntegrand P Y g r f ω) (logRegularizationReference U dens) := by
  refine ⟨(admissibleCutoff_integrand_measurable P U dens ε₀ Y hY g r f hf ω).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [show (fun x => ‖cutoffIntegrand P Y g r f ω x‖ₑ) = fun x => ENNReal.ofReal (|f x| *
      Real.exp (g * Y ω (Real.exp (-r)) x - g ^ 2 / 2 * ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P)) from
    funext fun x => by rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)],
    lintegral_cutoff_integrand_eq_chartMass P U dens Y K g r _ (fun _ => abs_nonneg _) (fun x hx => by rw [hfK x hx, abs_zero]) ω]
  have hle : chartMass P U dens K Y g r (fun x => |f x|) ω ≤ ENNReal.ofReal L * chartUnitMass P U dens K Y g r ω := by
    unfold chartUnitMass chartMass wickEventMass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => by
      beta_reduce; rw [ENNReal.ofReal_one, one_mul, ← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfL x)) _) _
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hω))

theorem admissibleCutoffIntegral_add
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L₁ L₂ : ℝ) (f₁ f₂ : ℂ → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁)
    (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0) :
    admissibleCutoffIntegral P U dens Y g r (fun x => f₁ x + f₂ x) ω =
      admissibleCutoffIntegral P U dens Y g r f₁ ω + admissibleCutoffIntegral P U dens Y g r f₂ ω := by
  unfold admissibleCutoffIntegral
  rw [← integral_add (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₁ f₁ hf₁ hf₁L hf₁K)
    (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₂ f₂ hf₂ hf₂L hf₂K)]
  congr 1; funext x; ring

theorem admissibleCutoffIntegral_smul
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (g r c : ℝ) (f : ℂ → ℝ) (ω : Ω) :
    admissibleCutoffIntegral P U dens Y g r (fun x => c * f x) ω =
      c * admissibleCutoffIntegral P U dens Y g r f ω := by
  unfold admissibleCutoffIntegral; rw [← integral_const_mul]; congr 1; funext x; ring

theorem admissibleCutoffIntegral_mono
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ) (g r : ℝ) (ω : Ω)
    (hω : chartUnitMass P U dens K Y g r ω ≠ ⊤) (L₁ L₂ : ℝ) (f₁ f₂ : ℂ → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₁L : ∀ x, |f₁ x| ≤ L₁)
    (hf₂L : ∀ x, |f₂ x| ≤ L₂) (hf₁K : ∀ x ∉ K, f₁ x = 0) (hf₂K : ∀ x ∉ K, f₂ x = 0)
    (hle : ∀ x, f₁ x ≤ f₂ x) :
    admissibleCutoffIntegral P U dens Y g r f₁ ω ≤ admissibleCutoffIntegral P U dens Y g r f₂ ω :=
  integral_mono (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₁ f₁ hf₁ hf₁L hf₁K)
    (cutoffIntegrand_integrable P U dens ε₀ Y hY K g r ω hω L₂ f₂ hf₂ hf₂L hf₂K)
    fun x => mul_le_mul_of_nonneg_right (hle x) (Real.exp_pos _).le

theorem chartUnitMass_ne_top_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) (g r : ℝ) (hr : Real.exp (-r) ≤ ε₀) :
    ∀ᵐ ω ∂P, chartUnitMass P U dens K Y g r ω ≠ ⊤ :=
  (ae_lt_top (wickEventMass_measurable P U dens ε₀ Y hY _ g r Set.univ MeasurableSet.univ _ measurable_const)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU))
      (lintegral_chartMass_le P U dens ε₀ Y hY K g r hr 1 (fun _ => 1) measurable_const fun _ => le_rfl))).mono
    fun _ h => h.ne

end DOZZ.Assembly
